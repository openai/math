module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tuple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Rational points and coordinates over any field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

variable {K : Type} [Field K] [Algebra ℚ K] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)

local notation "K'" => AlgebraicClosure K

abbrev χj (σ : GalAbs K) : ZMod n := W.χm (GalAbs.restrict j σ)

lemma coord_res (σ : GalAbs K) (i : ZMod n) (x : W.X.pts K') :
    W.coord j (i + W.χj j σ) (σ.restrictScalars ℚ • x) = σ.restrictScalars ℚ • W.coord j i x :=
  (W.map_coord j j (σ.restrictScalars ℚ).toAlgHom _ (AlgHom.ext fun _ =>
    (GalAbs.restrict_apply j σ _).symm) _ _).symm

lemma slot_res (σ : GalAbs K) (i : ZMod n) (y : E.pts K') :
    W.slot j (i + W.χj j σ) (σ.restrictScalars ℚ • y) = σ.restrictScalars ℚ • W.slot j i y :=
  (W.map_slot j j (σ.restrictScalars ℚ).toAlgHom _ (AlgHom.ext fun _ =>
    (GalAbs.restrict_apply j σ _).symm) _ _).symm

lemma rat_fixed (G : GS ℚ) (σ : GalAbs K) (x : G.pts K) :
    σ.restrictScalars ℚ • G.extend K K' x = G.extend K K' x :=
  (G.bc (algebraMap ℚ K)).smul_extend σ x

lemma rat_desc (G : GS ℚ) (x : G.pts K') (h : ∀ σ : GalAbs K, σ.restrictScalars ℚ • x = x) :
    ∃ y, G.extend K K' y = x := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  exact (G.bc (algebraMap ℚ K)).gal_descend x h

def tuple (i : ZMod n) : W.X.pts K →+ E.pts K' := (W.coord j i).comp (W.X.extend K K')

lemma tuple_res (σ : GalAbs K) (i : ZMod n) (x : W.X.pts K) :
    W.tuple j (i + W.χj j σ) x = σ.restrictScalars ℚ • W.tuple j i x := by
  simpa [tuple, rat_fixed] using W.coord_res j σ i (W.X.extend K K' x)

lemma exists_tuple (u : ZMod n → E.pts K')
    (h : ∀ (σ : GalAbs K) i, σ.restrictScalars ℚ • u i = u (i + W.χj j σ)) :
    ∃ x : W.X.pts K, ∀ i, W.tuple j i x = u i := by
  obtain ⟨x, hx⟩ := W.exists_coord j u
  obtain ⟨x₀, rfl⟩ := rat_desc _ x fun σ => W.coord_ext j fun i => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + W.χj j σ := ⟨_, (sub_add_cancel i _).symm⟩
    rw [coord_res, hx, h, hx]
  exact ⟨x₀,hx⟩

lemma tuple_ext {x x' : W.X.pts K} (h : ∀ i, W.tuple j i x = W.tuple j i x') :
    x = x' := W.X.extend_injective K K' (W.coord_ext j h)

lemma sum_tuple (x : W.X.pts K) :
    ∑ i, W.tuple j i x = E.extend K K' (W.aug.onPts K x) :=
  (W.aug_onPts j _).symm.trans (W.aug.onPts_mapPts _ _)

lemma tuple_pow (a : ℕ) (i : ZMod n) (x : W.X.pts K) :
    W.tuple j i ((W.s ^ a).onPts K x) = W.tuple j (i - a) x := by
  simp only [tuple, AddMonoidHom.coe_comp, Function.comp_apply, GS.extend, ← onPts_mapPts, coord_pow]

lemma tuple_diag (i : ZMod n) (y : E.pts K) :
    W.tuple j i (W.diag.onPts K y) = E.extend K K' y := by
  simp only [tuple, AddMonoidHom.coe_comp, Function.comp_apply, GS.extend, ← onPts_mapPts, coord_diag]

namespace Step

variable {W} {V : Wheel E m} (L : W.Step V)

lemma tuple_tr (i : ZMod m) (x : W.X.pts K) :
    V.tuple j i (L.tr.onPts K x) = ∑ a ∈ L.fiber i, W.tuple j a x := by
  simp only [tuple, AddMonoidHom.coe_comp, Function.comp_apply, GS.extend, ← onPts_mapPts, coord_tr]

lemma tuple_Δ (i : ZMod n) (y : V.X.pts K) :
    W.tuple j i (L.Δ.onPts K y) = V.tuple j (L.red i) y := by
  simp only [tuple, AddMonoidHom.coe_comp, Function.comp_apply, GS.extend, ← onPts_mapPts, coord_Δ]

lemma tr_surj_of_split (h : ∀ σ, W.χj j σ = 0) : Function.Surjective (L.tr.onPts K) := by
  intro y
  have v (σ) : V.χj j σ = 0 := by
    rw [χj, ← L.lower, show W.χm (GalAbs.restrict j σ) = 0 from h σ, map_zero]
  choose f hf using L.red_surjective
  obtain ⟨x,hx⟩ := W.exists_tuple j (fun i => if f (L.red i) = i then V.tuple j (L.red i) y else 0)
    (fun σ i => by rw [h, add_zero]; split <;> simp [← tuple_res, v])
  refine ⟨x, V.tuple_ext j fun i => ?_⟩
  rw [tuple_tr, Finset.sum_eq_single_of_mem (f i) ((L.mem_fiber ..).mpr (hf i))]
  · rw [hx,hf,_root_.ite_eq_left rfl]
  · intro a ha e
    rw [hx, (L.mem_fiber ..).mp ha, _root_.ite_eq_right (Ne.symm e)]

end Step

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
