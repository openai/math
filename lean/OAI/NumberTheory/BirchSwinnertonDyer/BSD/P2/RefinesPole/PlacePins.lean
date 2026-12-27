module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Caps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl

/-!
# Sending pins across a seam
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
  [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
variable {ι : Type} {u : ι → ℝ}

namespace RefinesPole

/-- Uniform pin, in a refined pole space. -/
def pinCut (v : Place ℚ) (w : Cut ℝ) : Cut P :=
  ⟨ordinary P (w.val • Pole.atBase v),
    map_nonneg _ (smul_nonneg w.2 (Pole.atBase_nonneg _))⟩

lemma coe_pinCut (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
    [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    (v : Place ℚ) (w : Cut ℝ) :
    (pinCut P v w).val = ordinary P (w.val • Pole.atBase v) := rfl

@[simp] lemma mass_pinCut (v : Place ℚ) (w : Cut ℝ) :
    mass (pinCut P v w).val = w.val := by simp [coe_pinCut]

lemma apart_pinCut {v v' : Place ℚ} (h : v ≠ v') (w w' : Cut ℝ) :
    apart (pinCut P v w).val (pinCut P v' w').val := by
  rw [coe_pinCut,coe_pinCut]
  apply apart_ordinary
  rintro (a|z)
  · by_cases ha : a.base = v
    · right; simp [Pole.atBase_inl,ha,h]
    · left; simp [Pole.atBase_inl,ha]
  · left; simp


lemma costPin_of_guards (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
    [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    (s : Seam) (v : Place ℚ) (w a : Cut ℝ)
    (h : Guards (.ofSeam s) (.ofX (w.val • Pole.atBase v)) (a.val • Pole.atBase v)) :
    costPin s (pinCut P v w).val (pinCut P v a).val :=
  (s.costPin_iff ..).mpr
    ⟨_,_,rfl,rfl,smul_nonneg w.2 (Pole.atBase_nonneg v), (Pole.isPin_atBase v).smul _, h⟩

private lemma log_nonneg (v : Place ℚ) : 0 ≤ Real.log v.size :=
  Real.log_nonneg (by exact_mod_cast v.size_pos)

private def cost (s : Cut Seam) (t : ℝ) (v : Place ℚ) (w : Cut ℝ) : Cut ℝ :=
  ⟨Real.exp t * (w.val + 2 * (3 * s.val.decayNorm (1/2) 1) * (1 + Real.log v.size)),
    by
      have := s.val.decayNorm_nonneg (1/2) 1
      have := w.2
      have := log_nonneg v
      positivity⟩

private lemma cost_good (s : Cut Seam) {t : ℝ} (hl : ∀ z, s.val z ≠ 0 → z.t ≤ t)
    (v : Place ℚ) (w : Cut ℝ) :
    costPin s.val (pinCut P v w).val (pinCut P v (cost s t v w)).val := by
  obtain ⟨_,h⟩ := s.val.level
  exact costPin_of_guards _ _ _ _ _ (guard_pin_decay s.2 h s.val.smooth
    (Real.exp_nonneg t) (fun z hz => Real.exp_le_exp.mpr (hl z hz.ne')) w.2 v).guards

lemma exists_costPin (s : Cut Seam) (hs : s.val.Capped)
    (v : Place ℚ) (w : Cut ℝ) :
    ∃ a, costPin s.val (pinCut P v w).val (pinCut P v a).val :=
  ⟨_,cost_good P s hs.choose_spec v w⟩

section Ctrl

def pinCutCtrl (v : ι → Place ℚ) (hv : ExpLin u (fun i => (v i).size))
    (w : Cut (Ctrl u ℝ)) : Cut (Ctrl u P) :=
  ⟨⟨fun i => (pinCut P (v i) ⟨w.val i,w.2 i⟩).val,
      RefinesPole.controlled ((Controlled.pole_atBase hv).pole_smul w.val.expLin)⟩,
    fun i => (pinCut P (v i) ⟨w.val i,w.2 i⟩).property⟩

lemma pinCutCtrl_apply (v : ι → Place ℚ) (hv : ExpLin u (fun i => (v i).size))
    (w : Cut (Ctrl u ℝ)) (i : ι) :
    (pinCutCtrl P v hv w).val i = (pinCut P (v i) ⟨w.val i,w.2 i⟩).val := rfl

@[simp] lemma mass_pinCutCtrl [ControlsMass P]
    (v : ι → Place ℚ) (hv : ExpLin u (fun i => (v i).size))
    (w : Cut (Ctrl u ℝ)) : mass (pinCutCtrl P v hv w).val = w.val :=
  Ctrl.ext (funext fun _ => mass_pinCut P _ _)

lemma apart_pinCutCtrl {v v' : ι → Place ℚ} (h : ∀ i, v i ≠ v' i) (hv hv')
    (w w' : Cut (Ctrl u ℝ)) :
    apart (pinCutCtrl P v hv w).val (pinCutCtrl P v' hv' w').val :=
  fun i => apart_pinCut P (h i) _ _

lemma exists_costPin_ctrl (s : Cut (Ctrl u Seam)) (hs : s.val.Capped)
    (v : ι → Place ℚ) (hv : ExpLin u (fun i => (v i).size)) (w : Cut (Ctrl u ℝ)) :
    ∃ a, costPin s.val (pinCutCtrl P v hv w).val (pinCutCtrl P v hv a).val := by
  obtain ⟨t,hl,ht⟩ := hs
  let f (i : ι) := cost ⟨s.val i,s.2 i⟩ (t i) (v i) ⟨w.val i,w.2 i⟩
  have he : ExpLin u (fun i => (f i).val) := by
    have hlog : ExpLin u (fun i => 1 + Real.log (v i).size) := by
      refine hv.of_le' (fun i => ?_)
      rw [abs_of_nonneg (add_nonneg zero_le_one (log_nonneg _)), ← le_sub_iff_add_le']
      exact Real.log_le_sub_one_of_pos (by exact_mod_cast (v i).size_pos)
    obtain ⟨_,ha,h⟩ := s.val.controlled.seam_decay
    exact hl.exp.mul (w.val.expLin.add (((ExpLin.const u 2).mul
      ((ExpLin.const u 3).mul ((h.mono ha.le).norm 1))).mul hlog))
  refine ⟨⟨⟨_,he⟩,fun i => (f i).property⟩, fun i => ?_⟩
  exact cost_good P ⟨s.val i,s.2 i⟩ (ht i) (v i) ⟨w.val i,w.2 i⟩

end Ctrl

private lemma guards_edges {s t : Seam} (hs : edge s) (ht : edge t)
    (h₁ : 0 ≤ s) (h₂ : 0 ≤ t) (ha : apart s t)
    {F K : Level} (hf : s.AtLevel F) (hk : t.AtLevel K) :
    Guards (.ofSeam s) (.ofSeam t)
      (leastGuard (F ⊔ K) (.ofSeam s) (.ofSeam t)) :=
  ((finiteCosts_apart h₁ h₂ ha hs ht).guardsAt
    ⟨hf.mono le_sup_left,.zero _,.zero _⟩ ⟨hk.mono le_sup_right,.zero _,.zero _⟩).guards

lemma exists_costEdges (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ]
    [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
    {s t : Cut Seam} (hs : edge s.val) (ht : edge t.val)
    (ha : apart s.val t.val) :
    ∃ p : Cut P, costEdges s.val t.val p.val := by
  obtain ⟨_,hf⟩ := s.val.level
  obtain ⟨_,hk⟩ := t.val.level
  have h := guards_edges hs ht s.2 t.2 ha hf hk
  exact ⟨⟨_,map_nonneg (ordinary P) h.nonneg⟩,_,rfl,h⟩

lemma exists_costEdges_ctrl {s t : Cut (Ctrl u Seam)} (hs : edge s.val) (ht : edge t.val)
    (ha : apart s.val t.val) :
    ∃ p : Cut (Ctrl u P), costEdges s.val t.val p.val := by
  obtain ⟨F,hf⟩ := s.val.controlled.seam_level
  obtain ⟨K,hk⟩ := t.val.controlled.seam_level
  let g : Ctrl u Pole := ⟨_,controlled_leastGuard (F := F ⊔ K)
    s.val.controlled t.val.controlled hs ht s.2 t.2 ha⟩
  have hg (i) : Guards (.ofSeam (s.val i)) (.ofSeam (t.val i)) (g i) :=
    guards_edges (Seam.Short.compact hs i) (Seam.Short.compact ht i)
      (s.2 i) (t.2 i) (ha i) (hf i) (hk i)
  have h0 : 0 ≤ g := fun i => (hg i).nonneg
  exact ⟨⟨_,map_nonneg (ordinaryCtrl P) h0⟩,fun i => ⟨_,rfl,hg i⟩⟩

private lemma two_places : ∃ v v' : Place ℚ, v ≠ v' :=
  ⟨.infinite ratInf,.finite (⟨2,Nat.prime_two⟩ : Nat.Primes),nofun⟩

lemma pays_costPin (s : Cut Seam) (hs : s.val.Capped) (w : Cut ℝ) :
    ∃ p q g h : Cut P,
      costPin s.val p.val g.val ∧ costPin s.val q.val h.val ∧ apart g.val h.val ∧
      w.val ≤ mass p.val ∧ w.val ≤ mass q.val := by
  obtain ⟨v,v',n⟩ := two_places
  obtain ⟨_,h⟩ := exists_costPin P s hs v w
  obtain ⟨_,h'⟩ := exists_costPin P s hs v' w
  exact ⟨_,_,_,_,h,h',apart_pinCut P n _ _,by simp,by simp⟩

lemma pays_costPin_ctrl [ControlsMass P]
    (s : Cut (Ctrl u Seam)) (hs : s.val.Capped) (w : Cut (Ctrl u ℝ)) :
    ∃ p q g h : Cut (Ctrl u P),
      costPin s.val p.val g.val ∧ costPin s.val q.val h.val ∧ apart g.val h.val ∧
      w.val ≤ mass p.val ∧ w.val ≤ mass q.val := by
  obtain ⟨v,v',n⟩ := two_places
  obtain ⟨_,h⟩ := exists_costPin_ctrl P s hs (fun _ => v) (.const ..) w
  obtain ⟨_,h'⟩ := exists_costPin_ctrl P s hs (fun _ => v') (.const ..) w
  exact ⟨_,_,_,_,h,h',apart_pinCutCtrl P (fun _ => n) _ _ _ _,by simp,by simp⟩

end RefinesPole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
