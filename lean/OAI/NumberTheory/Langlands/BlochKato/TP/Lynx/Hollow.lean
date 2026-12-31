module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Paw
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.BlochKato.Price.Post
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Arithmetic

/-!
# Thermal representation of a measured arithmetic category
-/


noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price TwoPositions
open scoped Ac

variable (C : Ac.{0}) [Tensor C] [Abel C] [Measured C]
  [QLinear C] [TensorMeasured C]

variable {w : ℝ} {X : Type}

public lemma pays (hw : 0 < w) :
    Rank.Pays (C := arithmetic C) (arithmeticRank C) w := by
  intro a
  change (len C).rk (toQ a • aid (tUnit C)) = _
  rcases eq_or_ne (a : k) 0 with z|z
  · simp [z, Real.zero_rpow (inv_pos.mpr hw).ne']
  · rw [(len C).rk_monic (Mor.isIso_qsmul_aid (tUnit C)
      ((map_ne_zero toQ).mpr z)).monic, len_tUnit,
      norm_one_of_ne z, Real.one_rpow]

variable {C} {s : Set X} {D : Room k s}

public structure Paw.Tight {x y : s} (p : Paw C w D x y) : Prop where
  input : p.B.IsEquiv
  output : p.A.IsEquiv
  onto (S T : C) (z : D.V) :
    D.toPre.gate y x (spot (p.B S.op)) (spot (p.A T)) z = z →
    ∃ f : Mor S T, p.m.val f = z

omit [TensorMeasured C] in
public theorem Paw.inj {x y : s} (p : Paw C w D x y)
    (hw : 0 < w) (S T : C) :
    Function.Injective (p.m.val : Mor S T →+ _) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply (len_faithful C).rk_eq_zero.mp
  exact (Real.rpow_eq_zero ((len C).rk_nonneg f) hw.ne').mp
    ((p.price f).symm.trans ((congrArg D.h hf).trans D.charge.zero))

public theorem paired (C : Ac.{0}) [Tensor C] [Abel C] [Measured C]
    [QLinear C] [TensorMeasured C] (realization : Realization)
    {x y : s} (ne : y.val ≠ x.val) (pair : {y.val, x.val} = s) (hw : 0 < w) :
    ∃ (D : Room k s) (p : Paw C w D x y), p.Tight ∧
      D.profile = Rank.profile (C := arithmetic C) (arithmeticRank C) y.val x.val w := by
  classical
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  change {y, x} = s at pair
  subst s
  obtain ⟨H⟩ := (realization ne hw _ (pays C hw)).2.1
  have smul {S T : C} (q : ℚ) (f : Mor S T) :
      H.m.val (q • f) = ofQ q • H.m.val f := by
    rw [show q • f = (arithmetic C).scale (whole (ofQ q)) f from
      (congrArg (· • f) (toQ_ofQ q).symm)]
    exact H.m.scale H.linear _ _
  refine ⟨H.R, ⟨H.B, H.A, H.m, fun f => H.price f, smul⟩,
    ⟨H.equivB, H.equiv, ?_⟩, ((realization ne hw _ (pays C hw)).2.2 H).2.1⟩
  intro S T z hz
  obtain ⟨a, ha, f, hf⟩ := H.clears S T z hz
  refine ⟨toQ (a : k)⁻¹ • f, ?_⟩
  change H.m.val _ = _
  rw [smul, ofQ_toQ, hf, ← mul_smul, inv_mul_cancel₀ ha, one_smul]

omit [TensorMeasured C] in
public theorem Paw.bigger {x y : s} (p : Paw C w D x y)
    {t : Set X} {E : Room k t} (g : D.Hom E) :
    Nonempty (Paw C w E (Set.inclusion g.incl x) (Set.inclusion g.incl y)) := by
  refine ⟨⟨_, _, p.m.after g.toHom, ?_, ?_⟩⟩
  · intro S T f
    rw [PairMap.val_after, g.preserves, p.price]
  · intro S T a f
    rw [PairMap.val_after, PairMap.val_after, p.smul, map_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
