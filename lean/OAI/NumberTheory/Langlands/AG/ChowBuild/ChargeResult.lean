module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeTower
public import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlat
public import OAI.NumberTheory.Langlands.AG.SupOp.SupGlue
public import OAI.NumberTheory.Langlands.AG.ChowCharge

/-!
# Charge extension and characterization
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild
open Space

variable {k : Type} [Field k]
variable {X Y Z T U : Space k}
variable {s t : Set X.Pt} {i : Y ⟶ X}

section

variable [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [QSupport k]
variable {x x' : WK s} {a a' : SupOp s}

def Charges (x : WK s) (a : SupOp s) : Prop :=
  ∀ (T : Space k) (f : T ⟶ X), Approximable T →
    ChargeModel (WK.pull f .rfl x) (SupOp.pull f rfl a)

lemma ChargeModel.charges (h : ChargeModel x a) : Charges x a :=
  fun _ f _ => h.pull f rfl

namespace Charges

lemma testEq (h : Charges x a) (f : T ⟶ X) (ht : Approximable T)
    {s'} (e : ptMap f ⁻¹' s = s') :
    ChargeModel (WK.pull f e.subset x) (SupOp.pull f e a) := by
  subst s'; exact h _ f ht

lemma model (h : Charges x a) (hx : Approximable X) : ChargeModel x a := by
  simpa only [WK.pull_id, SupOp.pull_id] using h.testEq (𝟙 X) hx (locus.identity s)

lemma base (h : Charges x a) (f : T ⟶ X) {s'} (e : ptMap f ⁻¹' s = s') :
    Charges (WK.pull f e.subset x) (SupOp.pull f e a) := by
  subst s'
  intro U g hu
  have e : ptMap (g ≫ f) ⁻¹' s = ptMap g ⁻¹' (ptMap f ⁻¹' s) := by
    ext; simp only [Set.mem_preimage,ptMap_comp]
  rw [WK.pull_pull,SupOp.pull_pull _ _ _ _ e]
  exact h.testEq _ hu e

lemma smul (h : Charges x a) (d : ℚ) : Charges (d • x) (d • a) := by
  intro T f ht
  rw [map_smul,map_smul]
  exact (h _ f ht).smul d

variable [ChowField k] [TowerAPI k]

lemma add (h : Charges x a) (g : Charges x' a') : Charges (x + x') (a + a') := by
  intro T f ht
  rw [map_add,map_add]
  exact ChargeModel.add ht.some (h _ f ht) (g _ f ht)

variable [CycleAPI k]

lemma enlarge (h : Charges x a) (hs : IsClosed s) (ht : IsClosed t) (d : s ⊆ t) :
    Charges (WK.enlarge d x) (SupOp.enlarge d a) := by
  intro T f hx
  rw [pull_enlarge _ .rfl _ d (Set.preimage_mono d),
    SupOp.pull_enlarge hs ht d _ rfl rfl (Set.preimage_mono d)]
  exact ChargeModel.enlarge hx.some (h _ f hx) (ht.preimage (continuous_ptMap _)) _

lemma mult {y : WK t} {b} (h : Charges x a) (g : Charges y b)
    (hs : IsClosed s) (ht : IsClosed t) :
    Charges (WK.mul .rfl x y) (SupOp.mult .rfl a b) := by
  intro T f hx
  rw [WK.pull_mul (u := ptMap f ⁻¹' (s ∩ t)) f .rfl .rfl .rfl .rfl .rfl x y,
    SupOp.pull_mult (u' := ptMap f ⁻¹' (s ∩ t)) hs ht (hs.inter ht) _ f rfl rfl rfl .rfl]
  exact ChargeModel.mult hx.some (h _ f hx) (g _ f hx)

omit [ChowField k] [TowerAPI k] in
lemma one [QP (pt k)] (X : Space k) :
    Charges 1 ((Carries.id X).send (Op.unit X)) := by
  have h : Charges 1 (schUnit (pt k)) := by
    rw [← QSupport.unit]
    exact (ChargeModel.qp _ _).charges
  have g := h.base (toPt X) Set.preimage_univ
  rw [WK.pull_one,schUnit, ← (Carries.id _).send_base (.id_vert (toPt X))
    Set.preimage_univ (Carries.id X),Op.unit_base] at g
  exact g

variable [WK.ContinuityAPI k] [ChowModelAPI k]

lemma unique (h : Charges x a) (g : Charges x a') (hs : IsClosed s) : a = a' :=
  SupOp.ext_basis hs approx_basis fun _ f ht =>
    ChargeModel.unique ht.some (h _ f ht) (g _ f ht)

lemma exists_op (hs : IsClosed s) (x : WK s) : ∃ a, Charges x a := by
  obtain ⟨a,h⟩ := SupOp.glue_basis hs approx_basis
    (fun _ f => ChargeModel (WK.pull f .rfl x))
    (fun _ f ht => ChargeModel.exists_op ht.some (hs.preimage (continuous_ptMap f)) _)
    (by
      intro T L u f _ hl a b ha hb
      have e : ptMap f ⁻¹' (ptMap u ⁻¹' s) = ptMap (f ≫ u) ⁻¹' s := by
        ext; simp only [Set.mem_preimage,ptMap_comp]
      have g := ha.pull f e
      rw [WK.pull_pull] at g
      exact ⟨e,ChargeModel.unique hl.some g hb⟩)
  exact ⟨a,h⟩

end Charges

variable [CycleAPI k] [ChowField k] [TowerAPI k] [WK.ContinuityAPI k] [ChowModelAPI k]

private lemma exists_sendMap (i : Y ⟶ X) (s : Set X.Pt) :
    ∃ c : WK s →ₗ[ℚ] Op i, ∀ (hi : Carries i s) (x), Charges x (hi.send (c x)) := by
  by_cases hi : Carries i s
  · have ex (x : WK s) : ∃ o, Charges x (hi.send o) := by
      obtain ⟨a,h⟩ := Charges.exists_op hi.closed x
      obtain ⟨o,rfl⟩ := hi.bijective_send.surjective a
      exact ⟨o,h⟩
    choose c hc using ex
    refine ⟨⟨⟨c,fun x y => ?_⟩, fun r x => ?_⟩,fun _ => hc⟩
    · apply hi.bijective_send.injective
      rw [map_add]
      exact (hc _).unique ((hc x).add (hc y)) hi.closed
    · change c (r • x) = r • c x
      apply hi.bijective_send.injective
      rw [map_smul]
      exact (hc _).unique ((hc x).smul r) hi.closed
  · exact ⟨0,fun h => (hi h).elim⟩

variable [ChowCharge k]

private lemma laws [QP (pt k)]
    (h : ∀ {X Y : Space k} {i : Y ⟶ X} {s} (hi : Carries i s) (x),
      Charges x (hi.send (charge i s x))) :
    ChargeAPI k where
  charge_one X := by
    have hi := Carries.id X
    exact hi.bijective_send.injective ((h hi _).unique (Charges.one X) hi.closed)
  charge_base hi sq x := by
    have hj := hi.base sq
    apply hj.bijective_send.injective
    rw [hi.send_base sq rfl]
    exact ((h hi x).base _ rfl).unique (h hj _) hj.closed
  charge_post hi hj f e d x := by
    apply hj.bijective_send.injective
    rw [hi.send_post hj d]
    exact ((h hi x).enlarge hi.closed hj.closed d).unique (h hj _) hj.closed
  charge_mul {X _ _ i _ _ _ _} hi ht hj e x y := by
    subst_vars
    have hl := hi.comp ht hj
    have hr := Carries.of_closed ht
    have hy := h hr y
    have he := (hy.base i rfl).unique (h hj _) hj.closed
    apply hl.bijective_send.injective
    rw [hi.send_mult ht hj rfl hl _ _ _ he]
    exact (h hl _).unique ((h hi x).mult hy hi.closed ht) hl.closed

end

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]

variable (k) [ChowCharge k] in
class MatchCharge : Prop where
  charge_eq {X Y : Space k} [QP X] [QP Y] {i : Y ⟶ X} {s}
    (hi : Holds i s) (x) : charge i s x = qCharge i s x

variable [RedAPI k] [Refinement k] [TowerAPI k] [WK.ContinuityAPI k]

omit [RedAPI k] in
private lemma build [QSupport k] [QBears k] :
    ∃ _charge : ChowCharge k, ChargeAPI k ∧ MatchCharge k := by
  let : ChowCharge k := ⟨fun i s => (exists_sendMap i s).choose⟩
  have h {X Y : Space k} {i : Y ⟶ X} {s} (hi : Carries i s) (x) :
      Charges x (hi.send (charge i s x)) := (exists_sendMap i s).choose_spec hi x
  have := Refinement.pt (k := k)
  refine ⟨inferInstance,laws h,⟨?_⟩⟩
  intro _ _ _ _ _ _ hi x
  apply hi.carries.bijective_send.injective
  rw [← QBears.holds hi x]
  exact (h hi.carries x).unique (ChargeModel.qp _ _).charges hi.closed

theorem chargeResult [QOps k] [GPushAPI k] [CapAPI k] [CapProjectionAPI k] :
    ∃ _charge : ChowCharge k, ChargeAPI k ∧ MatchCharge k := by
  obtain ⟨_,_⟩ := qSupport (k := k)
  exact build

end ChowBuild
end OAI.NumberTheory.Langlands.AG
