module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CordFiberOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Card.Twice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Triangle

/-!
# Tilting to critical coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical

open Common Hang

namespace Card
variable {m d : ℤ} {b : Beat m}
variable {R : Type} [CommRing R] {T D : Dia (VI R)} {c : footD R d ⟶ᵈ T}
variable {f : c.cone ⟶ᵈ D} {k r : ℕ} (s : Card b f k r)
variable (a : ℚ →+* R) (ha : a.Smooth) (ξ : R →+* Qbar)

local notation "A" => f.cone
local notation "N" => (2*(r:ℤ))

open Rig Cord
open scoped Common.Analytic

/-- Basis dual to shifts of the root, with known leading structure constants. -/
lemma coord (e) (h : s.Root e) (d : s.Dark a ha ξ) :
    ∃ c : b.X → high k a ha ξ N A →ₗ[ℚ] ℚ,
      (∀ z, z = ∑ x, c x z • s.opL a ha ξ x e) ∧
      (∀ x y, c x (s.opL a ha ξ y e) = if x = y then 1 else 0) ∧
      ∀ x y z, b.wt x ≤ b.wt y + b.wt z →
        c x (s.opL a ha ξ y (cap f k r a ha ξ (s.opL a ha ξ z e))) = b.q x y z := by
  obtain ⟨r⟩ := s.detectorsA a ha ξ
  obtain ⟨c,t,q,p⟩ := triangular b _ _ _ (s.detect d r) (s.unit_ne a ha ξ)
    (s.gen r) (s.test r h)
  refine ⟨c,t,q,fun x y z le => smul_left_injective _ (s.unit_ne a ha ξ x) ?_⟩
  dsimp only
  rw [← p _ _ (fun w lt => ?_),s.pair h _ _ _ _ le]
  have v : b.q w y z = 0 := by_contra fun ne => (lt.trans_le le).ne (b.weight ne)
  rw [s.pair h _ _ _ _ (by omega),v,zero_smul]

open Mesh
local notation "F" d:arg n:arg => Dia.cordFiberN (space k a ha d) ξ placeAlg n

private lemma desus_move (s) (p) (z) :
    move k a ha ξ A p ((line k a ha s).sus ξ A z) =
      (line k a ha s).sus ξ A (move k a ha ξ _ p z) :=
  (line k a ha s).travel ⟦p⟧ (space_threaded k a ha A) (space_threaded k a ha _) z

private lemma desus_cord (s : ℕ) (n t : ℤ) (e : n+-(2*s)=t) :
    ((F ((A).map (VI.plus s)) n).twist s).Hom (F A t)
      (fun v => ((line k a ha s).sus (spot ξ v) A).sliceMapQ n t e) := by
  let X := space k a ha ((A).map (VI.plus s))
  let Y := space k a ha (A)
  refine ((X.cordFiberKit ξ placeAlg).twist s).sliceMapQ (Y.cordFiberKit ξ placeAlg)
    (fun v => (line k a ha s).sus (spot ξ v) A) ?_ n t e
  let r := alongPre ξ placeAlg
  have h := ((line k a ha s).hom (preplace ξ placeAlg) A).restrict r
  have i := (over_restrict_twist _ r _).comp h
  have j := (Over.twist_cancel _ _ _ (neg_add_cancel _)).comp (i.twist s)
  exact (Y.cordFiber_bc ξ placeAlg).total.comp
    (j.comp ((X.cordFiber_bc ξ placeAlg).total.symm.twist s))

private lemma pull_hom {w : ℤ} (hw : 0 ≤ w) (g : Shift A D w) :
    ((viewBand k a ha ξ r D).twist w).Hom (viewBand k a ha ξ r A)
      (fun v => pull k a ha (spot ξ v) N hw g) := by
  have t := (desus_cord (f:=f) (k:=k) a ha ξ w.toNat (N+2*w) N (by omega)).comp
    (((through k a ha g).cordFiber_B_sliceMap ξ placeAlg N _ rfl).twist w.toNat)
  exact (t.twist r).comp ((over_twist_twist (F D N) w.toNat r ((r:ℤ)+w) (by omega)).symm.comp
    (over_twist_twist (F D N) r w _ rfl))

private lemma pull_move {w : ℤ} (hw : 0 ≤ w) (g : Shift A D w) (p) (z) :
    (move k a ha ξ A p).sliceQ N (pull k a ha ξ N hw g z) =
      pull k a ha ξ N hw g ((move k a ha ξ D p).sliceQ N z) := by
  apply Subtype.ext
  change move k a ha ξ A p (pull k a ha ξ N hw g z).val = _
  rw [pull_val, pull_val, desus_move]
  exact congrArg ((line k a ha _).sus ..) ((space_threaded k a ha _).motionQ_natural
    (space_threaded k a ha _) ℚ (through k a ha g) ⟦p⟧ z.val)

lemma lens : Lens k a ha r b f s.t s.bill := by
  intro x e he hcap
  choose c total dual leading using fun v => s.coord a ha (spot x v) (e v) (he v) (hcap v)
  let S : Sheet b (look k a ha x r f.ι) := {
    e
    L := fun y v => s.opL a ha (spot x v) y
    c := fun y v => c v y
    hom := fun y => pull_hom a ha x (b.pos y).le (s.L y)
    total
    dual
    leading := fun v => leading v _ _ _ }
  refine ⟨S,rfl,(fun v p y z => pull_move a ha (spot x v) (b.pos y).le (s.L y) p z),fun v => ?_⟩
  exact s.final_value (a:=a) (ha:=ha) (ξ:=spot x v) (z:=e v) (he v)

end Card
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
