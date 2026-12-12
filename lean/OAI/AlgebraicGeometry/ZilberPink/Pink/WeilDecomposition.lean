module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightReality
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ProductInversion

/-!
# Decomposition at the doubled Weil element
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

def score : SDel :=
  let i := Units.mk0 (2 * Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  (i,-i)

lemma score_real : twist cc score.swap = score := by
  ext
  · change (starRingEnd ℂ) (-(2*Complex.I)) = 2*Complex.I
    simp [map_ofNat]
  · change (starRingEnd ℂ) (2*Complex.I) = -(2*Complex.I)
    simp [map_ofNat]

lemma score_zero {p q : ℤ} (hp : -1 ≤ p) (hq : -1 ≤ q)
    (e : char p q score = 1) : p = 0 ∧ q = 0 := by
  change (2*Complex.I) ^ (-p) * (-(2*Complex.I)) ^ (-q) = 1 at e
  have h : (2 : ℝ) ^ (-p + -q) = 2 ^ (0 : ℤ) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa using congrArg norm e
  have he := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h
  rcases (show (p = -1 ∧ q = 1) ∨ (p = 1 ∧ q = -1) ∨ (p = 0 ∧ q = 0) by omega)
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | h
  · rw [neg_neg,zpow_one,_root_.zpow_neg,zpow_one,inv_neg,mul_neg,mul_inv_cancel₀] at e
    · norm_num at e
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · rw [neg_neg,zpow_one,_root_.zpow_neg,zpow_one,mul_neg,inv_mul_cancel₀] at e
    · norm_num at e
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · exact h

namespace Hodge

open QGrp
open scoped RealApproximation Matrix.Norms.Operator

variable {G : QGrp} (h : Hodge G)

abbrev still := h.adj.piece (0,0)

def rustle := LinearMap.ker (h.adj.proj (0,0))

def axis : G.Lever := 1 - G.ad (h score)

lemma mem_still (X) : X ∈ h.still ↔ ∀ t, G.ad (h t) X = X := by
  rw [adj_mem_piece]
  simp [char]

lemma axis_mem (X) : h.axis X ∈ h.rustle := by
  change h.adj.proj (0,0) (X - h.adj.act score X) = 0
  rw [map_sub, h.adj.proj_act]
  simp [char]

lemma axis_zero (t : h.Types) (X) : h.axis X = 0 ↔ X ∈ h.still := by
  change X - h.adj.act score X = 0 ↔ _
  refine ⟨fun e => h.adj.internal.mem_of_proj ?_,fun hx => sub_eq_zero.mpr
    (((h.mem_still _).mp hx) score).symm⟩
  intro i
  have k : h.adj.proj i X ∈ h.adj.piece i := h.adj.internal.proj_mem i X
  by_cases z : h.adj.proj i X = 0
  · exact z.symm ▸ h.still.zero_mem
  obtain ⟨u,v,-⟩ := h.types_iff.mp t i _ k z
  have e' : char i.1 i.2 score = 1 := by
    apply smul_left_injective ℂ z
    dsimp only
    rw [← h.adj.proj_act,← sub_eq_zero.mp e,one_smul]
  obtain ⟨a,b⟩ := score_zero u v e'
  have s : i = (0,0) := Prod.ext a b
  subst i; exact k

lemma rustle_disjoint : Disjoint h.rustle h.still :=
  Submodule.disjoint_def.mpr fun _ hx hy => (h.adj.internal.proj_same hy).symm.trans hx

variable (V : Submodule ℝ G.lie)

def motion := V ⊓ h.rustle.restrictScalars ℝ

def calm := V ⊓ h.still.restrictScalars ℝ

lemma disjoint_motion : Disjoint (h.motion V) (h.calm V) :=
  Submodule.disjoint_def.mpr fun _ hx hy =>
    Submodule.disjoint_def.mp h.rustle_disjoint _ hx.2 hy.2

lemma motion_mono : Monotone h.motion := fun _ _ l => inf_le_inf l le_rfl
lemma calm_mono : Monotone h.calm := fun _ _ l => inf_le_inf l le_rfl

variable {V} {S : Subgroup G} (s : AnalyticSubgroup S V) (hs : h score ∈ S)
include s hs

lemma axis_motion {X} (hx : X ∈ V) : h.axis X ∈ h.motion V := by
  refine ⟨V.sub_mem hx ((s.mem_iff _).mpr fun t => ?_),h.axis_mem X⟩
  have e : t • (G.ad (h score)) X = G.ad (h score) (t • X) :=
    ((G.ad (h score)).restrictScalars ℝ).map_smul t X |>.symm
  rw [e,ex_ad]
  exact mul_mem (mul_mem hs (s.ex (V.smul_mem _ hx))) (inv_mem hs)

variable (t : h.Types)
include t

lemma axis_bij : BijOn h.axis (h.motion V) (h.motion V) := by
  let M := h.motion V
  have i : InjOn h.axis M := by
    intro x hx y hy e
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp h.rustle_disjoint _
      (M.sub_mem hx hy).2 ((h.axis_zero t _).mp (by rw [map_sub,e,sub_self])))
  refine ⟨fun _ hx => h.axis_motion s hs hx.1,i,?_⟩
  let f : M →ₗ[ℝ] M := (h.axis.restrictScalars ℝ).restrict fun _ hx => h.axis_motion s hs hx.1
  intro y hy
  obtain ⟨x,e⟩ := (LinearMap.injective_iff_surjective (f := f)).mp
    (fun a b e => Subtype.ext (i a.property b.property (congrArg Subtype.val e))) ⟨y,hy⟩
  exact ⟨_,x.property,congrArg Subtype.val e⟩

lemma sup_motion : h.motion V ⊔ h.calm V = V := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx => ?_
  obtain ⟨y,hy,e⟩ := (h.axis_bij s hs t).surjOn (h.axis_motion s hs hx)
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,
    ⟨V.sub_mem hx hy.1, (h.axis_zero t _).mp (by rw [map_sub,e,sub_self])⟩,add_sub_cancel _ _⟩

lemma axis_sew : Nonempty (ProductInversion h.axis (h.motion V) (h.calm V) S) :=
  ProductInversion.real s (h.disjoint_motion V) (h.sup_motion s hs t) (h.axis_bij s hs t)
