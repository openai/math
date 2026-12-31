module

public import OAI.Geometry.Langlands.EF.Assembly.Outer
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Router fabric

Internal layout. Each bin consists of an equal-width strip from each lane,
with one common reindexing to its chunk sources. Axis bins are homogeneous
and together carry one axis. Remaining bins carry side payload and two
copies of bus. Each worker receives replies from all bins. Replies from one
axis group are split as a worker rail word and a narrow spill.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

structure Shape where
  s : Scale
  m : ℕ
  k : ℕ
  x : ℕ
  y : ℕ

namespace Shape

variable (d : Shape)

abbrev Axis := Fin d.k × Bool
abbrev Index := (d.Axis × Fin d.x) ⊕ Fin d.y

def count := Nat.card d.Index

def num : d.Index ≃ Fin d.count := Finite.equivFin _

abbrev Port (α : Type) := Rail d.s d.k × α
abbrev AxisWord := BitVec (d.s.e / d.s.H)

def busWidth := d.s.e / 2^(d.m + 6) / d.s.H
def span := src d.s * d.s.Q / d.s.H

abbrev Strip := Fin d.span → Bool
abbrev Cable := Fin d.busWidth → Bool

abbrev Demand := Fin (slots d.s) → BitVec (d.s.n^12)
abbrev Reply := Fin (slots d.s) → Chunk d.s
abbrev Spill := BitVec (d.s.r / d.s.T)

/-- Non-rail worker argument. -/
abbrev Aux := Prog d.s × (Fin d.y → d.Reply) × (d.Axis → d.Spill)
abbrev Arg := In d.s d.k d.Aux

abbrev Cmd := Commands d.s d.count

end Shape

structure Fabric (d : Shape) {α : Type} [Bits α] (p : Page.Layout d.s (d.Port α))
    (e : Flatten d.s) where
  /-- Transversal replies from axis bins at one worker. -/
  bundle : (Fin d.x → d.Reply) ≃ BitVec d.s.r × d.Spill
  bundle_wire : Rewire bundle.symm
  /-- Assigned source coordinates and arrival slots. -/
  map : d.Index × Fin (src d.s) ≃ Coord d.s d.m p.count
  addr : Fin d.count × Fin (slots d.s) ↪ Fin (G d.s)
  /-- Arrangement of bus bits and of sources in each bin. -/
  tie : (d.s.Lane → d.Cable) ≃ Bus d.s d.m
  feed : d.Index → d.Port α × d.Cable → d.Strip
  feed_wire (i) : Rewire (feed i)
  unpack : (d.s.Lane → d.Strip) → Fin (src d.s) → Chunk d.s
  unpack_wire : Rewire unpack
  unpack_eq (z b i j) : unpack (fun l => feed i (z l, b l)) j =
    stream e (p.pins z) (tie b) (map (i,j))
  /-- Homogeneity. -/
  stripe : Fin d.x → d.AxisWord → d.Strip
  sideways : Fin d.y → α → d.Cable → d.Strip
  axis (a i z b) : feed (.inl (a, i)) (z, b) = stripe i (z.1 a)
  side (i z b) : feed (.inr i) (z, b) = sideways i z.2 b

namespace Fabric

variable {d : Shape} {α : Type} [Bits α]
  {p : Page.Layout d.s (d.Port α)} {e : Flatten d.s}

variable (F : Fabric d p e)

abbrev buckets : Buckets d.s d.m p.count where
  bins := d.count
  map := (d.num.symm.prodCongr (.refl _)).trans F.map
  addr := F.addr

def view (y : d.Arg) : d.Index → d.Reply
  | .inl (a, i) => F.bundle.symm (y.1 a, y.2.2.2 a) i
  | .inr i => y.2.2.1 i

theorem view_wire (i : d.Index) : Rewire (fun y => F.view y i) := by
  rcases i with ⟨a,i⟩|i
  · exact (Rewire.eval i).comp (F.bundle_wire.comp
      (((Rewire.eval a).comp .fst).pair ((Rewire.eval a).comp
        (Rewire.snd.comp (Rewire.snd.comp .snd)))))
  · exact (Rewire.eval i).comp (Rewire.fst.comp (Rewire.snd.comp .snd))

def decode (y : d.Arg) : File d.s × Prog d.s :=
  (Function.extend F.addr (fun x => F.view y (d.num.symm x.1) x.2)
    (fun _ _ => false), y.2.1)

theorem decode_wire : Rewire F.decode := by
  classical
  refine Rewire.pair (Rewire.pi fun i => ?_) (Rewire.fst.comp .snd)
  by_cases hi : ∃ x, F.addr x = i
  · obtain ⟨x,rfl⟩ := hi
    simpa only [F.addr.injective.extend_apply] using (Rewire.eval x.2).comp (F.view_wire _)
  · simp only [Function.extend, dite_eq_right hi]
    exact .const _

def store (prog : Prog d.s) (r : d.Index → d.Reply) : d.Arg :=
  let rail (a) := F.bundle (fun i => r (.inl (a,i)))
  (fun a => (rail a).1, prog, fun i => r (.inr i), fun a => (rail a).2)

theorem view_store (prog r) : F.view (F.store prog r) = r := by
  funext i
  rcases i with ⟨a,i⟩|i
  · simp [view, store]
  · rfl

theorem store_view (y : d.Arg) : F.store y.2.1 (F.view y) = y := by
  simp [store, view]

theorem store_iff (prog r y) :
    y = F.store prog r ↔ y.2.1 = prog ∧ ∀ i, F.view y i = r i := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun i => congrFun (F.view_store ..) i⟩
  · rintro ⟨rfl, h⟩
    rw [← funext h, F.store_view]

def deliver (q : d.Demand) (s : d.s.Lane → d.Strip) : d.Reply :=
  fun j => gather (F.unpack s) (q j)

def replies (c : d.Cmd) (z : d.s.Lane → d.Port α) (b : d.s.Lane → d.Cable)
    (w : Workers d.s) (i : d.Index) : d.Reply :=
  F.deliver ((c w).2 (d.num i)) (fun l => F.feed i (z l, b l))

def target (c : d.Cmd) (z : d.s.Lane → d.Port α) (b : d.s.Lane → d.Cable)
    (w : Workers d.s) : d.Arg :=
  F.store (c w).1 (F.replies c z b w)

theorem decode_target (c z b w) : F.decode (F.target c z b w) =
    (F.buckets.file c (stream e (p.pins z) (F.tie b)) w, (c w).1) := by
  simp only [target, decode, F.view_store, replies, deliver, Equiv.apply_symm_apply]
  simp_rw [show ∀ i, F.unpack (fun l => F.feed i (z l, b l)) =
    (fun j => stream e (p.pins z) (F.tie b) (F.map (i,j))) from fun i => funext (F.unpack_eq z b i)]
  rfl

end Fabric

/-- The XOR linking tensor: low trivalent volume, command semantics
at the settings corresponding to commands. -/
structure Harness {d : Shape} {α : Type} [Bits α] {p : Page.Layout d.s (d.Port α)}
    {e : Flatten d.s} (F : Fabric d p e) where
  enc : d.Cmd → d.s.Lane → Setting d.s
  rewire : Rewire enc
  link : (d.s.Lane → Setting d.s) → (d.s.Lane → d.Port α) →
    (Workers d.s → d.Arg) → ℤ
  xv : XV (d.s.e * d.s.t^8 / d.s.H) (fun x :
        d.s.Lane → Setting d.s × d.Port α × (d.s.Core → d.Arg) =>
      link (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i.1).2.2 i.2))
  spec (c z y) : link (enc c) z y = ∑ᶠ b, iv (y = F.target c z b)

end OAI.Geometry.Langlands.EF.Assembly.Outer
