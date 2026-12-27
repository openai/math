module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HodgePeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarsPath
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Coarse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaJet

/-!
Core path approximation estimates for unary beads at thickness two:
scalar inputs for single-coordinate comparison.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Log Common _root_.CategoryTheory CategoryTheory P5.Lie

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)


theorem beta_mul_cut (τ) (l) :
    (B.path V p τ).beta l * (C.R.lie p).Fm (B.path V p τ).cut =
      (B.path V p τ).beta l :=
  (B.beta V p l τ).right_matrix

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)
    (l : Module.Dual ℚ Y.Lie)

theorem period_row (τ) :
    ((B.asc M.primary τ).real ≫ B.period M l τ).matrix =
      (B.path M.primary p τ).row (Disp.q M l) := by
  simp only [period,Preadditive.comp_sum,← Category.assoc,Raw.matrix_sum]
  rfl


private theorem separates_thick :
    ∃ e, (B.path V p 2).Separates e := by
  refine ⟨(B.projH.rational ≫ B.incH.rational).matrix, fun z hz => ?_⟩
  rw [path_arith]
  constructor
  · have eq := (B.layers.map (Raw.baseChange C.R.W.aAQ)).sum
    change B.projH.rational ≫ B.incH.rational +
      B.shortS.rational ≫ B.liftS.rational = 𝟙 _ at eq
    have : B.formal z 2 ≫ B.projH.rational ≫ B.incH.rational = B.formal z 2 := by
      conv_rhs => rw [←Category.comp_id (B.formal z 2), ← eq]
      rw [Preadditive.comp_add,B.formal_nil_short_assoc hz,Limits.zero_comp,add_zero]
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr (congrArg Proj.Hom.matrix this.symm)
  · change ((B.projH.rational ≫ B.incH.rational) ≫ B.formal z 2).matrix = 0
    rw [Category.assoc,B.incH_formal_nil hz,Limits.comp_zero]
    rfl

theorem path_cheap (τ) : (B.path V p τ).CheapPsi := by
  intro i
  simp only [path_psi,Proj.Hom.matrix_comp]
  have ha := Ops.Cheap.arith (O := C.R.lie p) (id : ℕ → ℕ)
    (B.asc V τ).rational.matrix
  have hp := ((C.R.lie_good_iff p).mp (shows_psi C B.toSpec V i τ).good).2.2
  exact ((hp.reindex (fun _ : ℕ => B.x)).cheap id (.const ..)).mul ha


open Hodge

def JetClear : Prop :=
  ∀ {I : Type} (x : I → GJet p 2), (∃ D, ∀ i, ‖x i‖ ≤ D) →
    (C.R.lie p).PClear (fun i => (B.jet p 2 (x i)).coeHom.matrix)

private theorem mkMatch (hj : B.JetClear p) :
    ∃ L : Disp.Match (B.path V p 2),
      ∀ x, L.jet x = (B.jet p 2 x).coeHom.matrix := by
  obtain ⟨ph,rep,h,h'⟩ := B.formal_jet p (.inr rfl)
  refine ⟨{
    jet := (endMatrix ℚ _).comp (B.jetQ p 2)
    ph := ph
    rep := (endMatrix ℚ _).comp rep
    formal := fun x => congrArg (endMatrix ℚ _) (h x)
    localize := fun y => congrArg (endMatrix ℚ _) (h' y)
    clear := hj
  }, fun _ => rfl⟩


theorem path_correct [Y.Separated] (hj : B.JetClear p) (h : M.points = 0)
    (col : M.shape → GJet p 2) (hb : Disp.DivisionBound M l col) :
    (B.path M.primary p 2).Correct M.labelRules (B.path M.primary p 2).support
      (fun i => (B.jet p 2 (col i)).coeHom.matrix)
      ((B.asc M.primary 2).real ≫ B.period M l 2).matrix := by
  rw [B.period_row p]
  obtain ⟨e,he⟩ := B.separates_thick M.primary p
  obtain ⟨L,hL⟩ := B.mkMatch M.primary p hj
  simp only [← hL]
  exact Disp.thick_correct L (B.path_ready M p (.inr rfl)).1 he
    (B.path_cheap _ _ _) h hb

open Hodge Filter Topology

theorem jetClear_of
    (he : ∀ᶠ x in 𝓝 (0 : GJet p 2), (B.jet p 2 x).coeHom.over (C.R.fi p)) :
    B.JetClear p := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  rintro I x ⟨D,hD⟩
  have ht : Tendsto (fun n : ℕ => ‖(p.val : ℚ_[p])^n‖ * D) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p := p.val))
    simpa [norm_pow] using ht.mul_const D
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨p.val^n,pow_pos p.prop.pos _,fun i => ?_⟩
  have hm : dist (p.val^n • x i) 0 < ε := by
    rw [dist_zero_right, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD i) (norm_nonneg _)) hn
  show Entries _ (p.val^n • endMatrix ℚ _ (B.jet p 2 (x i)))
  rw [←map_nsmul,←map_nsmul]
  exact h hm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
