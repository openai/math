module

public import OAI.CategoryTheory.Langlands.Skew.Glance
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.Serre.Data.FractionsTensor
import OAI.CategoryTheory.Langlands.Skew.Action
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tensor on the localization

Compare defects of exactness, at the windows. Descend by fractions.
Deduce additivity of evaluated ranks using squares.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open MeasureTheory NumberTheory.Langlands.Depths
open scoped NumberTheory.Langlands.Ac NNReal

set_option autoImplicit false

namespace Glance

open NumberTheory.Langlands

open Filter Topology

variable {M : Model} (G : Glance M)
variable {A B C : Bundle M}

private def error (l : Length M.C ℝ) (d : ℝ≥0) (f : Mor A B) (g : Mor B C) :=
  l (win d B) - (spanAt l f d + spanAt l g d)

private theorem integral (d : ℝ≥0) (f : Mor A B) (g : Mor B C) :
    Integrable (fun e => error (M.w.ev e) d f g) M.w.μ ∧
    ∫ e, error (M.w.ev e) d f g ∂M.w.μ = error (len M.C) d f g := by
  refine ⟨(M.integrable _).sub ((M.integrable _).add (M.integrable _)), ?_⟩
  unfold error spanAt Length.rk Length.sb
  rw [integral_sub (M.integrable _) (by exact (M.integrable _).add (M.integrable _)),
    integral_add (M.integrable _) (M.integrable _), M.w.mean, M.w.mean, M.w.mean]

private theorem tends (f : Mor A B) (g : Mor B C) :
    Tendsto (fun d => error (len M.C) d f g / d) atTop
      (𝓝 (len G.cat (G.F B) - ((len G.cat).rk (G.F.map f) + (len G.cat).rk (G.F.map g)))) := by
  refine (tendsto_const_nhds.sub ((G.behavior.tends f).add (G.behavior.tends g))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [error, sub_div, add_div, length_win B d,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hd.ne'), G.behavior.bulk_eq]
  rfl

private theorem inequality (X : Bundle M) {k : ℝ} (hk : ∀ e, size e X ≤ k)
    {f : Mor A B} {g : Mor B C} (z : f ≫ₐ g = 0) (d : ℝ≥0) :
    error (len M.C) d (f ▷ₐ X) (g ▷ₐ X) ≤ error (len M.C) d f g * k := by
  rw [← (integral ..).2, ← (integral ..).2, ← integral_mul_const]
  refine integral_mono (integral ..).1 ((integral ..).1.mul_const _) fun e => ?_
  have hz : 0 ≤ error (M.w.ev e) d f g :=
    sub_nonneg.mpr ((M.w.ev e).rk_add_le_of_seq_zero (by rw [← AF.map_seq, z, AF.map_zero]))
  apply le_trans _ (mul_le_mul_of_nonneg_left (hk e) hz)
  unfold error spanAt
  rw [win_tensor_map, win_tensor_map, AF.map_aid,
    rank_passive _ _ (killed B d), rank_passive _ _ (killed C d),
    ← add_mul, sub_mul]
  rw [win_tensor, eval_passive _ _ (killed B d)]

theorem on_right (X : Bundle M) {f : Mor A B} {g : Mor B C}
    (h : ExactA (G.F.map f) (G.F.map g)) :
    ExactA (G.F.map (f ▷ₐ X)) (G.F.map (g ▷ₐ X)) := by
  have z : f ≫ₐ g = 0 :=
    G.behavior.faithful (by rw [AF.map_seq, AF.map_zero, h.seq_eq_zero])
  have z' : G.F.map (f ▷ₐ X) ≫ₐ G.F.map (g ▷ₐ X) = 0 := by
    rw [← AF.map_seq, ← wr_seq, z, show (0 : Mor A C) ▷ₐ X = 0 from (tRight X).map_zero _ _,
      AF.map_zero]
  obtain ⟨k, hk⟩ := (isCompact_range (size_continuous X)).bddAbove
  have e := le_of_tendsto_of_tendsto' (G.tends (f ▷ₐ X) (g ▷ₐ X)) ((G.tends f g).mul_const k)
    (fun d => by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (inequality X (fun e => hk ⟨_, rfl⟩) z d) d.coe_nonneg)
  rw [(len G.cat).rk_add h, sub_self, zero_mul] at e
  exact (len_faithful G.cat).exact_of_rk_add z'
    (le_antisymm ((len G.cat).rk_add_le_of_seq_zero z') (sub_nonpos.mp e))

theorem on_left (X : Bundle M) {f : Mor A B} {g : Mor B C}
    (h : ExactA (G.F.map f) (G.F.map g)) :
    ExactA (G.F.map (X ◁ₐ f)) (G.F.map (X ◁ₐ g)) :=
  (G.on_right X h).of_iso (G.F.iso (tBraid A X)) (G.F.iso (tBraid B X)) (G.F.iso (tBraid C X))
    (by simp [← AF.map_seq, tBraid_nat]) (by simp [← AF.map_seq, tBraid_nat])

theorem monoidal : G.d.Monoidal FullRank := by
  intro X Y Z s hs
  have i := (G.behavior.iso _).mpr hs
  have z : G.F.map (X ◁ₐ (0 : Mor Z Y)) = 0 := by
    rw [show X ◁ₐ (0 : Mor Z Y) = 0 from (tLeft X).map_zero _ _, AF.map_zero]
  change (G.F.map _).IsIso
  refine Mor.isIso_iff.mpr ⟨(G.on_left X ?_).monic_iff.mpr z, (G.on_left X ?_).epic_iff.mpr z⟩
  · simp [(len_faithful G.cat).exact_iff, Length.rk_monic _ i.monic]
  · simp [(len_faithful G.cat).exact_iff, Length.rk_epic _ i.epic]

theorem clear {X : G.cat} (f : Mor X (G.F B)) :
    ∃ (A : Bundle M) (i : IsoA (G.F A) X) (a : Mor A B), i.hom ≫ₐ f = G.F.map a := by
  obtain ⟨A, s, a, hs, e⟩ := G.loc.roof (X := G.rep X) (Y := B) f
  exact ⟨A, ((G.behavior.iso s).mpr hs).iso, a, e⟩

theorem exact_of_integral (H : AF G.cat G.cat)
    (k : ∀ {A B C : Bundle M} (f : Mor A B) (g : Mor B C),
      ExactA (G.F.map f) (G.F.map g) →
        ExactA (H.map (G.F.map f)) (H.map (G.F.map g))) :
    H.Exact := by
  apply AF.exact_iff.mpr
  intro X Y Z f g h
  obtain ⟨B, j, b, p⟩ := G.clear (B := G.rep Z) g
  obtain ⟨A, i, a, q⟩ := G.clear (f ≫ₐ j.inv)
  have x : ExactA (G.F.map a) (G.F.map b) := h.of_iso i.symm j.symm (.refl _)
    (i.hom_seq_eq_iff.mp q) (by simpa using j.hom_seq_eq_iff.mp p)
  refine (k _ _ x).of_iso (H.iso i) (H.iso j) (.refl _) ?_ ?_
  · simpa using congrArg H.map (j.seq_hom_eq_iff.mpr (q.symm.trans (Mor.seq_assoc ..).symm))
  · simpa using congrArg H.map p.symm

instance : Tensor G.cat := G.loc.tensor G.monoidal

/-- The localization as tensor functor. -/
@[instance_reducible] def tensorFunctor : TFun (Bundle M) G.cat :=
  G.loc.tFun G.monoidal

theorem tensor_map {D : Bundle M} (f : Mor A B) (g : Mor C D) :
    G.F.map (f ⊗ₐ g) = G.F.map f ⊗ₐ G.F.map g :=
  (G.loc.tensor_map G.monoidal f g).symm

instance exactTensor : TensorExact G.cat where
  tLeft_exact X := G.exact_of_integral _ fun _ _ h => by
    have e := G.on_left (G.rep X) h
    rw [tensor_map, tensor_map, AF.map_aid] at e
    exact e
  tRight_exact X := G.exact_of_integral _ fun _ _ h => by
    have e := G.on_right (G.rep X) h
    rw [tensor_map, tensor_map, AF.map_aid] at e
    exact e

def ev (e : M.w.Ω) : Length G.cat ℝ where
  toFun X := size e (G.rep X)
  nonneg _ := (M.w.ev e).nonneg _
  zero := (M.w.ev e).zero
  add := by
    intro X Y Z _ _ h
    rw [← size_bip]
    apply size_eq _ e
    intro W
    rw [← G.behavior.bulk_eq, ← G.behavior.bulk_eq]
    have k := tRight_exact (G.F W)
    exact ((len G.cat).add (k h)).trans
      ((len G.cat).add (k (bip.short_inl (X := X) (Y := Z)))).symm

theorem continuous (X : G.cat) : Continuous (fun e => G.ev e X) :=
  size_continuous (G.rep X)

theorem mean (X : G.cat) : ∫ e, G.ev e X ∂M.w.μ = len G.cat X :=
  (size_mean (G.rep X)).trans (G.behavior.bulk_eq _).symm

theorem ev_tensor (e : M.w.Ω) (X Y : G.cat) :
    G.ev e (X ⊗ₒ Y) = G.ev e X * G.ev e Y := size_tensor _ _ _

theorem ev_unit (e : M.w.Ω) : G.ev e (tUnit G.cat) = 1 := size_unit e

end Glance
end OAI.CategoryTheory.Langlands.Skew
