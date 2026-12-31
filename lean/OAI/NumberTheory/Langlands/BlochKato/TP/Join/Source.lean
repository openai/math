module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock.Splice
public import OAI.ArithmeticGeometry.Langlands.Script.ULScalar
public import OAI.ArithmeticGeometry.Langlands.LAND.Region
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridTensorLaws
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.TwinUL

/-!
# Unary step with a unit-scale marker

Feed the Room step. Carry a marker grid forward for use on other axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open TP.Script Twist ArithmeticGeometry.Langlands.Script
open scoped Ac

/-- Common marker actors (abstract for this iteration step). -/
structure Recipe (μ : Type) where
  S : Type
  [ring : CommRing S]
  fee : S → Base μ → Prop
  bounded (x) : ∃ s, fee x s

attribute [instance] Recipe.ring

variable {P J μ : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup J] [Lattice J] [IsOrderedAddMonoid J]
  {A : Anch}

structure Source (A : Anch) (r : Recipe μ) (C : StageCat) where
  B : Grid C.cat (Context A μ)
  rect : Rect B 1
  act : r.S →+* B.Actor
  shift {x s} : r.fee x s → Shift (act x) s

variable {b : Piers P} {k : Beacon P A} {C : StageCat} {r : Recipe μ}
  (m : Source A r C)

namespace Source

include m in
theorem lengths [Finite μ] (x : ℝ) (h : 0 ≤ x) :
    ∃ S : C.cat, len C.cat S = x := by
  refine ⟨m.B.obj ((x • Pin.H, ⊤), fun _ => (1, 0)), ?_⟩
  simp [m.rect.length, vol, wWidth, bandVol, A.width_top, h]

variable [Serre.Available.{0}] {I : Type} (u : UFrame I)

omit [Serre.Available] in
theorem ok (p) : (u.ranked (fun _ => C.cat)).ok (fun _ => m.B.obj p) :=
  ⟨_, .of_forall fun _ => le_rfl⟩

/-- Carry source to the next stage. -/
@[instance_reducible] def diag : Source A r (StageCat.rank u (fun _ => C)) where
  B := Grid.ul _ (fun _ => m.B) (m.ok u)
  rect := {
    length p := tendsto_nhds_unique (u.ranked_transfers _ _)
      (tendsto_const_nhds.congr' (.of_forall fun _ => (m.rect.length p).symm))
    inf := Grid.ul_meet _ _ _ (fun _ => m.rect.inf)
  }
  act := Grid.ulHom _ _ _ (fun _ => m.act) (fun x p => by
    obtain ⟨q, h⟩ := (m.act x).exists_sends p
    exact ⟨q, .of_forall fun _ => h⟩)
  shift h p := by
    erw [Grid.ulHom_apply]
    exact Grid.ulActor_sends _ _ _ _ (.of_forall fun _ => m.shift h p)

end Source

namespace Dock

variable (d : Dock C.cat b k J μ)

private theorem tow
    (n : k.I) (f : P → Form P J μ) (mf : Monotone f) (i : Band μ) (e : ∀ x, (f x).2 = i)
    (w : Band μ)
    (h : Twin b k (d.W.reindex _ (monotone_fst.comp mf)) (window m.B w)) :
    Twin b k ((d.bowGrid n).reindex f mf) (window m.B w) := by
  let p := Prod.fst ∘ f
  have mp : Monotone p := monotone_fst.comp mf
  have step (p : P → P × J) (mp : Monotone p)
      (h : Twin b k (d.W.reindex p mp) (window m.B w)) :
      Twin b k ((d.bowGrid n).reindex (fun x => (p x, i)) (fun _ _ h => ⟨mp h, le_rfl⟩))
        (window m.B w) := by
    refine h.left (S := (d.M n).obj (Base.full (k.coin n, i))) {
      mono := monotone_id
      exactF := tRight_exact _
      frame := fun _ => .refl _
      natural := ?_
    }
    intro x y hx
    let s : Context A μ := Base.full (k.coin n, i)
    change (tRight ((d.M n).obj s)).Carries (.refl _) (.refl _)
      (d.W.inc (mp hx)) (d.W.inc (mp hx) ⊗ₐ (d.M n).inc (le_refl s))
    rw [Grid.inc_self]
    exact (tRight _).carries_map _
  have eq : f = fun x => (p x, i) := funext fun x => Prod.ext rfl (e x)
  simpa only [← eq] using step p mp h

theorem splice_twin [Serre.Available.{0}]
    (f : P → Form P J μ) (mf : Monotone f) (i : Band μ) (e : ∀ x, (f x).2 = i)
    (w : Band μ)
    (h : Twin b k (d.W.reindex _ (monotone_fst.comp mf)) (window m.B w)) :
    Twin b k (d.splice.reindex f mf) (window (m.diag k.u).B w) :=
  Twin.ul k.u (C := fun _ => C.cat)
    (fun n => (d.bowGrid n).reindex f mf) (fun _ => window m.B w)
    (fun _ => d.ok _) (fun _ => m.ok k.u _)
    (fun n => tow m d n f mf i e w h)

end Dock

open Dock

variable {R : LAND.Region}

structure Trip (b : Piers P) (k : Beacon P A) (m : Source A r C)
    (W : Grid C.cat (P × J)) (R : LAND.Region) where
  D : StageCat
  region : R D.cat
  src : Source A r D
  g : Grid D.cat (Form P J μ)
  meet : g.Meet
  length (p) : len _ (g.obj p) = len _ (W.obj p.1) * bandVol p.2
  lift : W.Actor →+* g.Actor
  sends {a p q} (h : Grid.Actor.Sends a p q) (i) : (lift a).Sends (p, i) (q, i)
  mark : r.S →+* g.Actor
  shift {x s} : r.fee x s → (mark x).Shifts ((b.pin s.1, 0), s.2)
  commute (x) {a t} : Grid.Actor.Shifts a t → Commute (mark x) (lift a)
  twin (f : P → Form P J μ) (mf : Monotone f) (i : Band μ) (e : ∀ x, (f x).2 = i)
    (w : Band μ) :
    Twin b k (W.reindex _ (monotone_fst.comp mf)) (window m.B w) →
    Twin b k (g.reindex f mf) (window src.B w)

theorem trip [Serre.Available.{0}] [Finite μ] (v : k.Valid b)
    (W : Grid C.cat (P × J)) (meet : W.Meet)
    (vol : ∃ wt : J → ℝ, ∀ p, len _ (W.obj p) = b.size p.1 * wt p.2)
    (move : ∀ p, b.mass p = 0 →
      ∃ a c : W.Actor, a*c = 1 ∧ c*a = 1 ∧ a.Shifts (p, 0) ∧ c.Shifts (-(p, 0)))
    (twin : ∀ j i, Twin b k (slice W j) (window m.B i))
    (hr : R.Closed) (reg : R C.cat) :
    Nonempty (Trip b k m W R) := by
  obtain ⟨wt, lenW⟩ := vol
  choose S hs using fun n => m.lengths _ (inv_pos.mpr (v.pos n)).le
  let d : Dock C.cat b k J μ := {
    valid := v
    wt := wt
    W := W
    meet := meet
    lenW := lenW
    move := move
    M := fun n => m.B.map (tRight (S n)) (tRight_exact _)
    rect := fun n => {
      length := fun p => by
        change len _ (m.B.obj p ⊗ₒ S n) = _
        rw [TensorMeasured.len_tObj, m.rect.length, hs, one_mul, mul_comm]
      inf := Grid.Meet.map m.rect.inf _ _
    }
    twin := fun n j i => (twin j i).right ((window m.B i).viewMap _ (tRight_exact (S n)))
  }
  let act (n : k.I) : r.S →+* (d.M n).Actor :=
    (m.B.mapActor _ (tRight_exact (S n))).comp m.act
  have shifts {x s} (h : r.fee x s) (n) : Shift (act n x) s :=
    fun c => (m.shift h c).mapActor _ _
  obtain ⟨mark, shift, c⟩ := d.lift act fun x => (r.bounded x).imp fun _ h => shifts h
  exact ⟨{
    D := StageCat.rank k.u (fun _ => C)
    region := hr _ _ (fun _ => reg)
    src := m.diag k.u
    g := d.splice
    meet := d.meet_splice
    length := d.len_splice
    lift := d.word
    sends := fun h => d.word_sends h
    mark := mark
    shift := fun h => shift _ _ (shifts h)
    commute := fun x _ _ h => c x _ _ h
    twin := splice_twin m d
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Join
