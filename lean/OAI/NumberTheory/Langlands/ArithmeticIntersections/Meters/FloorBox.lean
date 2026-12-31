module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmSpot

/-!
# Columns and joining gates on raw registers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Patchwork Measurements Filter Cuts Epoch
open scoped SG

variable {rawFog : UFrame ℕ} [RawFree rawFog]

/-- Equivalences at all sufficiently good raw indices. -/
structure Recut (a b : ℕ → Type) where
  ok : ℕ → Prop
  often : ∀ᶠ s in haze.f, ok s
  eqv : ∀ s, ok s → a s ≃ b s

namespace Recut

variable {S T : Floor}

open Classical in
def extend (w : Recut S.flat T.flat) (s) : S.flat s → T.flat s :=
  if h : w.ok s then w.eqv s h else fun _ => Classical.ofNonempty

def gate (S T : Floor) (w : Recut S.flat T.flat) : GA S T :=
  Specs.Gate.of (w.extend (S := S) (T := T)) (w.often.mono fun _ h =>
    ⟨w.eqv _ h, Floor.allows S T _ _, by rw [extend,dite_eq_left h]⟩)

lemma mark (w : Recut S.flat T.flat) :
    ∀ᶠ s in haze.f, ∃ h : w.ok s, (w.gate S T).rep s = w.eqv s h := by
  have m : (w.gate S T).Mark (w.extend (S := S) (T := T)) := rfl
  filter_upwards [w.often, m.ae] with s h he
  exact ⟨h, by rw [funext he,extend,dite_eq_left h]⟩

end Recut

namespace Spool

/-- A single column as a belt. -/
abbrev single (P : Spool) : Belt Unit := ⟨fun _ => P⟩

variable (X : Lab finiteKit)

/-- Its raw register. -/
abbrev roll (P : Spool) : Floor := P.single.register X

/-- Letter coordinates. -/
def tape (P : Spool) (s) : (P.roll X).flat s ≃ (P.index s → X) :=
  ((P.single.plot X).see s).trans
    ⟨fun f => f (), fun x _ => x, fun _ => rfl, fun _ => rfl⟩

variable {P Q R : Spool}

/-- A concatenation of two repetition sets, or more generally any
regrouping. -/
def Splice (P Q R : Spool) :=
  Recut (fun s => P.index s ⊕ Q.index s) R.index

namespace Splice

variable (e : Splice P Q R)

def sew : Recut ((P.roll X) ⋄₉ (Q.roll X)).flat (R.roll X).flat :=
  ⟨e.ok, e.often, fun s h =>
    ((P.tape X s).prodCongr (Q.tape X s)).trans <|
      (Equiv.sumArrowEquivProdArrow _ _ X).symm.trans <|
        (Equiv.arrowCongr (e.eqv s h) (.refl X)).trans (R.tape X s).symm⟩

def joint : GA (P.roll X ⋄₉ Q.roll X) (R.roll X) :=
  (e.sew X).gate _ _

lemma mark :
    ∀ᶠ s in haze.f, ∃ h : e.ok s, ∀ x i,
      R.tape X s ((e.joint X).rep s x) (e.eqv s h i) =
        Sum.elim (P.tape X s x.1) (Q.tape X s x.2) i := by
  filter_upwards [(e.sew X).mark] with s ⟨h,k⟩
  refine ⟨h, fun x i => ?_⟩
  rw [joint,k]
  unfold sew
  simp
  rfl

end Splice

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}

/-- The raw clip on repeated letters. -/
def reel (P : Spool) (x : r.Clip (fun _ => X)) : r.Clip (P.roll X).flat :=
  belt P.single X (fun _ => x)

variable {x : r.Clip (fun _ => X)}

lemma tame_reel (P : Spool) (hx : r.Tame (fun _ => 1) x) :
    r.Tame norming (P.reel X x) :=
  Tame.belt P.single X (fun _ => hx)

lemma pull_reel (P : Spool) (x : r.Clip (fun _ => X)) (s) {L : Type} [Finite L]
    (f : L → (P.roll X).flat s) :
    (P.reel X x s).pull f = ⨆ i, (x s).pull (fun w => P.tape X s (f w) i) := by
  rw [reel,pull_belt, iSup_unique]
  rfl

lemma Splice.reel_joint (e : Splice P Q R) :
    ∀ᶠ s in haze.f, (R.reel X x s).pull ((e.joint X).rep s) =
      bothClip (P.reel X x) (Q.reel X x) s := by
  filter_upwards [e.mark X] with s ⟨h,k⟩
  simp only [bothClip,twin,pull_reel]
  rw [← (e.eqv s h).iSup_comp]
  simp [k,iSup_sum]
  rfl

variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]

/-- Raw register point of repeated letters. -/
def emit (P : Spool) (w : Stand L r) (k : w.film.price.Recovery)
    (x : r.Clip (fun _ => X)) : k.S (L.sensorRow (P.roll X)) :=
  w.mark k _ (P.reel X x)

def Splice.link (L : LabelCat C Floor) [L.Law] (e : Splice P Q R) :=
  (L.sensorMul (P.roll X) (Q.roll X)).trans (L.sensorMap (e.joint X))

variable {w : Stand L r} {k : w.film.price.Recovery}

lemma emit_empty (scan : w.Scans k) (x : r.Clip (fun _ => X)) :
    empty.emit X w k x = 0 := by
  have e : empty.reel X x = empty.reel X (r := r) r.blank := by
    funext s
    rw [reel, reel, belt_eq, belt_eq]
    exact iSup_congr fun _ => iSup_congr fun i => Empty.elim i
  rw [emit,e]
  exact scan.blank_spot empty.single X

lemma Splice.division (e : Splice P Q R) (scan : w.Scans k) (ht : r.Tame (fun _ => 1) x) :
    k.S.act (e.link X L) (k.S.mul (P.emit X w k x) (Q.emit X w k x)) = R.emit X w k x := by
  have u := P.tame_reel X ht
  have v := Q.tame_reel X ht
  rw [link, LMS.act_trans, emit, emit, scan.prod _ _ u v]
  exact scan.gate _ (u.pair v) (R.tame_reel X ht) (e.reel_joint X)

end Spool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
