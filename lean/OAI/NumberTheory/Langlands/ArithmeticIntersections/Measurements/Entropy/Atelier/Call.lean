module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Shuttle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Airplay

/-!
# Equivariant resolution calls

Specification of resolution desk continuation; also at every
later reception. Packet-style signals: functions of the
present symbol. The finite set of intermediate signals includes
the extra pad alphabet, in the sense that it generates it.
No ordering of additions within the batch.

All bounds are on the **actual signals** needed for the
continuation (not e.g. for unused partial computations).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

open Kaleid Film

section
omit [VerticalSystem] [Finite L] [Nonempty L]

/-- Call for all boxes of a given arity. -/
structure Call (L : Type) where
  s : Finset ℕ
  x : ℕ → L → ℤ
  blank : ∀ i, i ∉ s → x i = 0
  z : L → ℤ
  stripe : Stripe

def Small (R : ℝ) (x : L → ℤ) :=
  ∀ l, |(x l : ℝ)| ≤ R

namespace Call

def Sized (c : Call L) (M : ℝ) :=
  (∀ i ∈ c.s, Small M (c.x i)) ∧ Small M c.z

def code (c : Call L) :=
  info c.z ⊔ ⨆ i : c.s, info (c.x i)

lemma sub (c : Call L) (i) : info (c.x i) ≤ c.code := by
  by_cases h : i ∈ c.s
  · exact le_sup_of_le_right (le_iSup_of_le ⟨i,h⟩ le_rfl)
  · rw [c.blank _ h]
    exact (info_const _).le.trans bot_le


variable {a : Bundle V} {A : Angle V}

def Open (a : Bundle V) (A : Angle V) (c : Call a.file.L) :=
  c.code ≤ a.port.code ∧
  ∀ ρ, a.file.A.Realizes ρ → ∀ w, ∀ i ∈ c.s,
    A.Wall w (a.page ρ) .ab 1 true (info (c.x i))

end Call

end

variable {a : Bundle V} {A : Angle V} {H : ℕ}

/-- Shuttle with outputs and a finite list-as-set of signals:
inputs, outputs, and everything else actually used,
including coordinates for the new pad alphabet. -/
structure Reel (a : Bundle V) (A : Angle V) (c : Call a.file.L) (H : ℕ) where
  B : Spools
  m : Shuttle a A.o B
  wires : Set (a.file.L × B.both → ℤ)
  many : wires.Finite
  y : Cellar c.s H → a.file.L × B.both → ℤ
  out b : y b ∈ wires

def Angle.weight (A : Angle V) := (Cone.broad A.big).arch

namespace Reel

variable {c : Call a.file.L} (r : Reel a A c H)

abbrev Channel := a.file.L × r.B.both

abbrev floor := c.code.pull (@Prod.fst a.file.L r.B.both)
abbrev span := r.floor ⊔ info Prod.snd

/-- Wires are exactly equivalent jointly to the inputs plus the new
pad symbol.
When the stripe ends by 2, every output varies in each pad color.
Every side instruction uses one wire, at a slope in
bounds. All wires small. -/
structure Size (R : ℝ) : Prop where
  link : (⨆ x ∈ r.wires, info x) = r.span
  input i : i ∈ c.s → (c.x i ∘ Prod.fst) ∈ r.wires
  touch (small : c.stripe.b ≤ 2) b u : ∃ x y, r.y b x ≠ r.y b y ∧
    ∀ j, j ≠ some u → r.m.step.pr j x = r.m.step.pr j y
  extra : c.z ∘ Prod.fst ∈ r.wires

  small : ∀ x ∈ r.wires, Small R x
  rays : ∀ s ∈ r.m.sides, ∃ i, s.a = A.ap i
  sides : ∀ s ∈ r.m.sides, |s.edge.slope| ≤ A.M*R ∧ ∃ x ∈ r.wires, s.y = info x

variable [DigitLaws]


/-- Later use of this reel at raster t, view w;
retaining the desk up to fresh vertical displacement.
Need only hold the *inputs*, not even the output symbol. -/
def Plays (w : View V) (t : Raster V L) (f : L → r.Channel) :=
  w.Home t (r.floor.pull f) ∧
  ∃ ρ, r.m.step.frame.Realizes ρ ∧
    ∃ d, Later (r.m.next ρ) d ∧
      w.Free t (((r.m.finish.page ρ).pull f).vert d)

/-- All wires work. -/
structure Performance (K : Device H) (k : ℕ) (R : ℝ)
    {t : Raster V L} (G : Audience t) (f : L → r.Channel) : Prop where
  root : A.Root G (r.span.pull f)
  clip : ∀ x ∈ r.wires, ∀ i, Sector A G i (-R) R (info (x ∘ f))
  sector b : Sector A G .ab c.stripe.a c.stripe.b (info (r.y b ∘ f))
  agree : Gloss A G K k c.stripe c.s (fun i => c.x i ∘ Prod.fst ∘ f)
    (c.z ∘ Prod.fst ∘ f) (fun b => r.y b ∘ f)
  quiet : G.Quiet A.o (r.floor.pull f) → G.Quiet A.o (r.span.pull f)

/-- The call was achieved on the desk at loss at most δ (ω units).
The new desk is the shuttle's finish: so every wire readable on its
port symbol. -/

structure Staged (K : Device H) (sp : File V → Prop) (e δ R : ℝ) : Prop where
  size : r.Size R
  made : Generated sp r.m.finish.file
  cheap : ∃ e', r.m.finish.Ready true A.o e' ∧ e-e' ≤ δ*A.weight
  plays : ∀ᶠ k in atTop, ∀ (L : Type) [Finite L] [Nonempty L],
    ∀ (t : Raster V L) (G : Audience t) f, (∀ w ∈ G.team, r.Plays w t f) → r.Performance K k R G f

section
omit [DigitLaws]

variable (op : c.Open a A)
include op

lemma span_le : r.span ≤ r.m.finish.port.code :=
  sup_le_sup (Code.pull_mono op.1 Prod.fst) le_rfl

lemma signal {R} (ok : r.Size R) {x} (hx : x ∈ r.wires) :
    info x ≤ r.m.finish.port.code := by
  refine le_trans ?_ (r.span_le op)
  rw [← ok.link]
  exact le_iSup₂_of_le x hx le_rfl

omit op in
lemma home_port (a : Bundle V) (ρ) (w : View V) :
    w.Home (a.page ρ) a.port.code := by
  change w.Free _ (Desk.still (axis a.port.code 0))
  apply w.free
  intro σ
  rw [Bundle.page,File.pad]
  simpa [vert_axis,Desk.still] using Pad.vert_mono
    ((a.port.axis_le a.axial (σ ∘ ρ)).trans (Quiver.le_board _ a.mem _))
    (-a.port.y (σ ∘ ρ))

lemma at_once {ρ} (h : r.m.step.frame.Realizes ρ) (w : View V) :
    r.Plays w (r.m.finish.page ρ) id := by
  refine ⟨(home_port _ _ _).mono (le_trans le_sup_left (r.span_le op)),
    ρ,h,0,fun _ _ _ => rfl,w.free ?_⟩
  intro σ
  simp [Raster.vert,Raster.pull,pad_pull_id]

end


variable {r} {K : Device H} {k : ℕ} {R : ℝ} {t : Raster V L} {G : Audience t} {f : L → r.Channel}

omit [Nonempty L] in
lemma Performance.hushed (p : r.Performance K k R G f) (op : c.Open a A)
    (q : G.Quiet A.o (a.port.code.pull (Prod.fst ∘ f))) :
    G.Quiet A.o (r.m.finish.port.code.pull f) :=
  by
    rw [r.m.finish_code,joint,Code.pull_sup]
    exact q.sup ((p.quiet (q.mono (Code.pull_mono op.1 _))).mono (Code.pull_mono le_sup_right f))

omit [Nonempty L] in
lemma Performance.clip_span (p : r.Performance K k R G f) (h : r.Size R) (i) :
    Sector A G i (-R) R (r.span.pull f) := by
  let : Finite r.wires := r.many.to_subtype
  have eq : r.span = ⨆ x : r.wires, info x.val := by rw [iSup_subtype,h.link]
  rw [eq, Code.pull_iSup]
  exact ⟨fun _ s => .iSup fun x => (p.clip x x.2 i).lo _ s,
         fun _ s => .iSup fun x => (p.clip x x.2 i).hi _ s⟩

end Reel

/-- Common implementation guarantee, for this system. -/
def Realizable [DigitLaws] (sp : File V → Prop) (N d : ℕ) (K : Device H) :=
  ∀ {a : Bundle V} {A : Angle V} {rigid e}, Generated sp a.file → a.Ready rigid A.o e →
    ∀ {c : Call a.file.L}, c.Open a A → c.s.card ≤ N →
      ∀ {M}, 1 ≤ M → c.Sized M → ∀ δ, 0 < δ → δ ≤ 1 →
        ∃ r : Reel a A c H, r.Staged K sp e δ (limit N H d M δ)



end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
