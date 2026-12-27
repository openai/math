module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Compositum.Compositum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Embed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Descent

/-!
# Descent from sharp extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing

namespace BSD.P4.Disk.Pairs

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {C K : Type} [Field C] [Field K] {V : ValuationSubring K}

section
variable {F : Type} [Field F]

private lemma equation (x y : K →+* F) (B : MIso ι ι (W p K)) (c : W p K) :
    Equation (wm x c)
      ((c • (B.inv.map phi * B.val)).map (wm x))
      (B.inv.map (wm x) * B.val.map (wm y))
      ((B.inv * B.val.map phi).map (wm y)) := by
  unfold Equation
  rw [scaleMap, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    wm_phi_matrix, wm_phi_matrix, Matrix.smul_mul, Matrix.smul_mul]
  let X := B.map (wm x)
  let Y := B.map (wm y)
  congr 1
  change X.inv.map phi * Y.val.map phi =
    X.inv.map phi * X.val * (X.inv * Y.val) * (Y.inv * Y.val.map phi)
  rw [Matrix.mul_assoc (X.inv.map phi), X.val_inv_mul, Matrix.mul_assoc, Y.val_inv_mul]

/-- Frobenius modification with a bounded denominator. -/
structure Stable (c : W p V) (B : MIso ι ι (W p K)) : Prop where
  strong : Strong c
  upper : (B.inv * B.val.map phi).Descends (wi V)
  lower : (wi V c • (B.inv.map phi * B.val)).Descends (wi V)

private lemma improve [CharP F p] (c : W p V) (B : MIso ι ι (W p K))
    (hs : Stable c B)
    {U R : ValuationSubring F} (h : U ≤ R) (L : Subfield (ResidueField R))
    (hl : ∀ z ∈ L, z ∈ induced h)
    (x y : K →+* F) (xu : ∀ z ∈ V, x z ∈ U) (yu : ∀ z ∈ V, y z ∈ U)
    (hx : ∀ z, red h (cut x xu z) ∈ L) (hy : ∀ z, red h (cut y yu z) ∈ L)
    (same : (B.map (wm x)).SameLattice (wi R) (B.map (wm y))) :
    (B.inv.map (wm x) * B.val.map (wm y)).Descends (wi U) := by
  obtain ⟨M,hM⟩ := hs.lower
  obtain ⟨N,hN⟩ := hs.upper
  refine control h L hl _ _ hx hy c hs.strong M N _ same.val ?_
  have e := equation x y B (wi V c)
  rw [← hM, ← hN] at e
  exact e

end

variable [CharP C p] [IsAlgClosed C] {O : ValuationSubring C}

lemma descend_sharp (hm : maximalIdeal O ≠ ⊥) (g : C →+* K) (hg : Sharp O V g)
    (c : W p V) (B : MIso ι ι (W p K)) (stable : Stable c B)
    (unique : ∀ {F : Type} [Field F] [CharP F p] (R : ValuationSubring F)
      (x y : K →+* F), Above V R x → Above V R y → y.comp g = x.comp g →
      Sharp O R (x.comp g) → (B.map (wm x)).SameLattice (wi R) (B.map (wm y))) :
    ∃ A : MIso ι ι (W p C), B.SameLattice (wi V) (A.map (wm g)) := by
  obtain ⟨u,j,jg,jv⟩ := hg.above.embedding_field hm
  let U := upVal u V
  let x : K →+* Up u K := diag u
  let y := (upMap u g).comp j
  have yg (z) : y (g z) = diag u (g z) := congrArg (upMap u g) (DFunLike.congr_fun jg z)
  have e : y.comp g = x.comp g := RingHom.ext yg
  have xu : ∀ z ∈ V, x z ∈ U := fun z => (diag_mem ..).mpr
  have yu : ∀ z ∈ V, y z ∈ U := fun z hz => upMap_mem u g hg.above.maps _ (jv z hz)
  have yl (z) : y z ∈ Set.range (upMap u g) := ⟨j z,rfl⟩
  apply descend u g V y yg yu yl
  obtain ⟨R,h,hR⟩ := (hg.above.diag u).coarsen
  have xr := hg.reflect x (fun z hz => h (xu z hz)) hR.above
  have yr := hg.reflect y (fun z hz => h (yu z hz)) (by rw [e]; exact hR.above)
  obtain ⟨L,hx,hy,hl⟩ := Compositum.both h x y xu yu xr yr
    (Compositum.up_line u g hg.above y yg yu yl)
  have : CharP (Up u K) p := charP_of_injective_ringHom (x.comp g).injective _
  have same := unique R x y xr yr e hR
  apply sameW
  · exact improve c B stable h L hl x y xu yu hx hy same
  · exact improve c B stable h L hl y x yu xu hy hx same.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
