module

public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Density
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.SlotBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.QMat.Cast
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Density of paired diagonal tests in all active widths

Finite real linear algebra and approximation. If A,B are positive definite
real symmetric widths, write A=XX*, B=(X⁻¹)*diag(t)X⁻¹. Then approximate X
and t by rationals.

Also the atomic determinant computation. Together with `Density` this proves
the volume extension task.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology
open scoped Classical

namespace Density

variable {ι : Type} [Fintype ι] {A B : HMat ι}

theorem spectral (ha : A.PosDef) (har : A.EntriesIn qReal) :
    ∃ (U : QMat ι ι) (t : ι → ℝ), U.EntriesIn qReal ∧
      U * U.adj = 1 ∧ IsUnit U ∧
      (∀ i, 0 < t i) ∧ A.pull U = HMat.diag t := by
  obtain ⟨M, hM⟩ := (QMat.exists_ofReal_iff _).mpr har
  have h : M.IsHermitian := by
    apply QMat.ofReal_injective
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← QMat.adj_ofReal, hM,
      HMat.adj_mat]
  let V : Matrix ι ι ℝ := h.eigenvectorUnitary
  let U := QMat.ofReal V
  have hvadj : QMat.ofReal (star V) = U.adj := by simp [U, Matrix.star_eq_conjTranspose]
  have hu : U * U.adj = 1 := by
    rw [← hvadj, show U = QMat.ofReal V from rfl, ← QMat.ofReal_mul]
    simp [V]
  have hi := QMat.isUnit_of_mul_eq_one hu
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  change star V * M * V = Matrix.diagonal h.eigenvalues at he
  have he' : A.pull U = HMat.diag h.eigenvalues := by
    apply HMat.ext
    rw [HMat.mat_pull, ← hvadj, ← hM, show U = QMat.ofReal V from rfl,
      ← QMat.ofReal_mul, ← QMat.ofReal_mul, he]
    ext i j : 1
    by_cases hij : i = j <;> simp [QMat.diag_apply, hij]
  refine ⟨U, _, QMat.entriesIn_ofReal _, hu, hi, HMat.posDef_diag.mp ?_, he'⟩
  rw [← he']
  exact ha.pull (QMat.isUnit_iff_isFullCol.mp hi)

theorem factor (ha : A.PosDef) (har : A.EntriesIn qReal) :
    ∃ Y : QMat ι ι, Y.EntriesIn qReal ∧ IsUnit Y ∧ Y.cov = A := by
  obtain ⟨U, t, hr, hu, hi, ht, he⟩ := spectral ha har
  let D := HMat.diag fun i => Real.sqrt (t i)
  have hd : D.EntriesIn qReal :=
    HMat.entriesIn_diag.mpr fun _ => coe_mem_qReal _
  have hdp : D.PosDef := HMat.posDef_diag.mpr fun _ => Real.sqrt_pos.mpr (ht _)
  have hsq : D.mat.cov = HMat.diag t := by
    apply HMat.ext
    rw [HMat.mat_cov, HMat.adj_mat]
    simp only [D, HMat.mat_diag, QMat.diag_mul_diag]
    congr 1
    funext i
    rw [← Quaternion.coe_mul, Real.mul_self_sqrt (ht i).le]
  refine ⟨U * D.mat, hr.mul hd, hi.mul hdp.isUnit, ?_⟩
  rw [QMat.cov_mul, hsq, ← he, ← HMat.pull_adj, ← HMat.pull_mul, hu, HMat.pull_one]

theorem spectral_pair (ha : A.PosDef) (har : A.EntriesIn qReal)
    (hb : B.PosDef) (hbr : B.EntriesIn qReal) :
    ∃ (X : QMat ι ι) (t : ι → ℝ), X.EntriesIn qReal ∧ IsUnit X ∧ (∀ i, 0 < t i) ∧
      X.cov = A ∧ (HMat.diag t).pull X⁻¹ = B := by
  obtain ⟨Y, hyr, hy, hya⟩ := factor ha har
  obtain ⟨U, t, hr, hu, hi, ht, he⟩ :=
    spectral (hb.pull (QMat.isUnit_iff_isFullCol.mp hy)) (hbr.pull hyr)
  refine ⟨Y * U, t, hyr.mul hr, hy.mul hi, ht, ?_, ?_⟩
  · have : U.cov = 1 := HMat.ext hu
    rw [QMat.cov_mul, this, HMat.one_push, hya]
  · rw [← he, ← HMat.pull_mul, ← HMat.pull_mul, ← QMat.mul_assoc,
      QMat.mul_inv (hy.mul hi), HMat.pull_one]

theorem approx (x : ℝ) : ∃ f : ℕ → ℚ, Tendsto (fun n => (f n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨g, hr, hg⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose f hf using hr
  exact ⟨f, (funext hf).symm ▸ hg⟩

theorem approx_matrix {X : QMat ι ι} (hr : X.EntriesIn qReal) :
    ∃ f : ℕ → QMat ι ι, (∀ n, (f n).EntriesIn qRat) ∧ Tendsto f atTop (𝓝 X) := by
  obtain ⟨M, rfl⟩ := (QMat.exists_ofReal_iff _).mpr hr
  choose g hg using fun i j => approx (M i j)
  refine ⟨fun n => QMat.ofRat (Matrix.of fun i j => g i j n),
    fun _ => QMat.entriesIn_ofRat _, QMat.tendsto_iff_apply.mpr fun i j => ?_⟩
  simpa [Function.comp_def, qcoe_ratCast] using
    (Quaternion.continuous_coe.tendsto _).comp (hg i j)

theorem closure_pairs (ha : A.PosDef) (har : A.EntriesIn qReal)
    (hb : B.PosDef) (hbr : B.EntriesIn qReal) :
    (A, B) ∈ closure {w | ∃ (X : QMat ι ι) (t : ι → ℚ),
      X.EntriesIn qRat ∧ IsUnit X ∧ (∀ i, 0 < t i) ∧
      w = (X.cov, (HMat.diag fun i => t i).pull X⁻¹)} := by
  obtain ⟨X, t, hr, hu, ht, rfl, rfl⟩ := spectral_pair ha har hb hbr
  obtain ⟨f, hfr, hf⟩ := approx_matrix hr
  choose g hg using fun i => approx (t i)
  have hdiag : Tendsto (fun n => HMat.diag fun i => (g i n : ℝ))
      atTop (𝓝 (HMat.diag t)) :=
    (HMat.continuous_diag.tendsto _).comp (tendsto_pi_nhds.mpr hg)
  have hlim := ((QMat.continuous_cov.tendsto _).comp hf).prodMk_nhds
    ((HMat.continuous_pull.tendsto _).comp (hdiag.prodMk_nhds
      ((QMat.continuousAt_inv hu).tendsto.comp hf)))
  apply mem_closure_of_tendsto hlim
  have hg' : ∀ᶠ n in atTop, ∀ i, 0 < g i n := eventually_all.mpr fun i => by
    filter_upwards [(hg i).eventually (lt_mem_nhds (ht i))] with n hn
    exact_mod_cast hn
  filter_upwards [hg', hf.eventually (Units.isOpen.mem_nhds hu)] with n ht hu
  exact ⟨_, _, hfr n, hu, ht, rfl⟩

end Density

namespace Density

variable {k : Kinds} {p : Pairs} {pool : Set ℕ}

/-- Atom diagonal test. -/
def Test (b : ℕ) (L : Slot k) : Prop :=
  ∃ (a : Fin b → AtomPair k) (t : Fin b → ℚ), (∀ i, 0 < t i) ∧ L = ∑ i, (a i).slot (t i)

theorem exists_leg (hp : p.Valid k pool) (b : ℕ) (c : Bool) (s : Shape k)
    (h : (k.coord (p.axes b)).Same s) :
    ∃ A : HMat (Fin b), A.PosDef ∧ A.EntriesIn qReal ∧
      A.pull (p.proj c b) = (s.part c).I := by
  let M := p.proj c b
  let t := s.part c
  have ht : (k.coord (p.axisSet c b)).Same t := by
    simpa [Kinds.part_coord, hp.part_axes] using h.part c
  refine ⟨t.I.pull M.adj, ?_, (t.valid_self false).real_entries.pull (p.entries_proj c b qReal).adj, ?_⟩
  · obtain ⟨e, he, he'⟩ := ht.strict
    have hMM : M.sq = (k.coord (p.axisSet c b)).I :=
      HMat.ext (hp.adj_mul_proj c b)
    rw [← hMM] at he'
    have hle := HMat.pull_mono M.adj he'
    dsimp only at hle
    rw [HMat.smul_pull, ← QMat.sq_mul, hp.proj_mul_adj] at hle
    have h1 : (1 : QMat (Fin b) (Fin b)).sq = 1 := HMat.ext (by simp)
    rw [h1] at hle
    exact (HMat.posDef_one.smul he).of_le hle
  · rw [← HMat.pull_mul, hp.adj_mul_proj]
    change _ = t.I
    have ht' : t.I.mat.RowLE (QMat.diagId (p.axisSet c b)) := ht.symm.fits
    simpa using HMat.pull_rowProj_eq_self.mpr ht'

variable {ι : Type} [Fintype ι]

theorem diag_unit (d : ι → ℝ) :
    HMat.diag d = ∑ i, d i • (QMat.unitRow i).sq := by
  rw [HMat.diag_eq_sum]
  simp_rw [← QMat.adj_unitCol, QMat.sq_adj]

theorem diag_pull (d : ι → ℝ) (M : QMat ι ℕ) :
    (HMat.diag d).pull M = ∑ i, d i • (QMat.unitRow i * M).sq := by
  rw [diag_unit, HMat.sum_pull]
  simp_rw [HMat.smul_pull, QMat.sq_mul]

public theorem cross (M N : QMat ι ℕ) :
    ∑ i : ι, (QMat.unitRow i * M).adj * (QMat.unitRow i * N) = M.adj * N := by
  have h := diag_unit (1 : ι → ℝ)
  simp only [HMat.diag_one, Pi.one_apply, one_smul] at h
  calc
    _ = M.adj * ((∑ i : ι, (QMat.unitRow i).sq).mat * N) := by
      rw [HMat.mat_sum, QMat.sum_mul, QMat.mul_sum]
      simp only [QMat.adj_mul, HMat.mat_sq, QMat.mul_assoc]
    _ = _ := by rw [← h, HMat.mat_one, QMat.one_mul]

variable [AtomAPI]

theorem diagonal (hp : p.Valid k pool) (b : ℕ) (X : QMat (Fin b) (Fin b))
    (t : Fin b → ℚ) (hr : X.EntriesIn qRat) (hu : IsUnit X) (ht : ∀ i, 0 < t i) :
    ∃ S, (p.run k 0 b).Same S ∧ Test b S ∧
      X.cov.pull (p.proj false b) +
        ((HMat.diag fun i => t i).pull X⁻¹).pull (p.proj true b) = S.width := by
  let M := X.adj * p.proj false b
  let N := X⁻¹ * p.proj true b
  have hM : M.Graded (fun _ => qRat) (fun _ => false) k :=
    QMat.Graded.mul ⟨by intros; rfl, hr.adj⟩ (hp.graded_proj _ _ _)
  have hN : N.Graded (fun _ => qRat) (fun _ => true) k :=
    QMat.Graded.mul ⟨by intros; rfl, hr.inv⟩ (hp.graded_proj _ _ _)
  let a (i : Fin b) : AtomPair k :=
    ⟨QMat.unitRow i * M, QMat.unitRow i * N,
      (QMat.Graded.unitRow _).mul hM, (QMat.Graded.unitRow _).mul hN⟩
  let S := ∑ i, (a i).slot (t i)
  have hMN : M.adj * N = p.pairing b := by
    unfold M N Pairs.pairing
    rw [QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc,
      ← QMat.mul_assoc X, QMat.mul_inv hu, QMat.one_mul]
  have he : S.pair = p.form b := by
    apply HMat.ext
    simp only [S, Slot.pair_sum, AtomPair.slot_pair, HMat.mat_sum,
      AtomPair.mat_pair, a, Finset.sum_add_distrib, cross, Pairs.mat_form]
    rw [← hMN, QMat.adj_mul M.adj N, QMat.adj_adj M]
  refine ⟨S, ?_, ⟨a, t, ht, rfl⟩, ?_⟩
  · refine Slot.Same.of_fits (hp.run_independent b) ?_ ((hp.run_pair b).trans he.symm) ?_
    · rw [hp.run_shape b]
      apply QMat.RowLE.trans _ S.pairing.rowLE
      rw [he]
      exact ⟨_, (hp.form_mul_form (le_refl b)).symm⟩
    · rw [Pairs.run_fin]
      simp only [S, Slot.size_sum, AtomPair.slot_size]
  · have hM' : X.cov.pull (p.proj false b) = ∑ i : Fin b, (QMat.unitRow i * M).sq := by
      rw [← QMat.sq_adj, ← QMat.sq_mul]
      simpa only [HMat.diag_one, HMat.one_pull, Pi.one_apply, one_smul] using
        diag_pull 1 M
    dsimp only [S]
    rw [hM', ← HMat.pull_mul, diag_pull, ← Finset.sum_add_distrib, Slot.width_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AtomPair.slot_width _ (ht i), AtomPair.width, Rat.cast_smul_eq_qsmul]

theorem thick (hp : p.Valid k pool) (b : ℕ) :
    Thick (p.run k 0 b) (Test b) := by
  intro L hL
  have hs := hL.shape
  rw [hp.run_shape] at hs
  obtain ⟨A, ha, har, hae⟩ := exists_leg hp b false L.shape hs
  obtain ⟨B, hb, hbr, hbe⟩ := exists_leg hp b true L.shape hs
  let f := fun w : HMat (Fin b) × HMat (Fin b) =>
    w.1.pull (p.proj false b) + w.2.pull (p.proj true b)
  have hf : Continuous f :=
    ((HMat.pullL _).continuous.comp continuous_fst).add
      ((HMat.pullL _).continuous.comp continuous_snd)
  have he : f (A,B) = L.width := by
    dsimp [f]; rw [hae, hbe, ← Shape.I_add, L.shape.part_add_part]
  rw [← he]
  refine closure_mono ?_ (mem_closure_image hf.continuousAt (closure_pairs ha har hb hbr))
  rintro _ ⟨w, ⟨X, t, hr, hu, ht, rfl⟩, rfl⟩
  exact diagonal hp b X t hr hu ht

end Density

namespace Density

variable {k : Kinds} [HMat.RegionTheory]

/-- Atomic determinant calculation, also used for `AtomAPI.area` at c=0. -/
public theorem atom_delta (a : AtomPair k) (ha : (a.width 1).mat.rank = 2)
    (t : ℚ) (c : ℝ) :
    (a.width 1).relDelta (a.width t + c • a.pair) = max ((t : ℝ) - c^2) 0 := by
  let X := QMat.vcat a.x a.y
  let I : HMat (Unit ⊕ Unit) := 1
  have he : I.pull X = a.width 1 := by
    apply HMat.ext
    simp [I, X, QMat.hcat_mul_vcat, AtomPair.width]
  let B : HMat Unit := 1
  let W := B.aug (c • 1) t
  have hw : W.pull X = a.width t + c • a.pair := by
    apply HMat.ext
    rw [AtomPair.width, ← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_pull, QMat.mul_assoc]
    simp [W, X, B, HMat.aug, HMat.scalar_eq_smul,
      QMat.hcat_mul_vcat, QMat.block, QMat.vcat_mul, AtomPair.mat_pair,
      QMat.mul_add, QMat.smul_mul, QMat.mul_smul]
    abel
  have hi : I.IsCost 0 := HMat.isCost_zero zero_le_one
  have hi' : (I.pull X).mat.rank = I.mat.rank := by rw [he, ha]; simp [I]
  have eq := hi.capacity_pull (W := W) (QMat.rowLE_one _) hi'
  rw [HMat.zero_pull, HMat.capacity_zero_cost, HMat.capacity_zero_cost,
    he, hw] at eq
  rw [eq, HMat.relDelta_one, HMat.detP_aug]
  have hb : B⁻¹ = 1 := HMat.ext QMat.inv_one
  rw [hb]
  simp [B, HMat.one_quad, QMat.norm_one]

variable [AtomAPI]

theorem atom_pred (a : AtomPair k) (t : ℚ) (ht : 0 < t)
    (hi : (a.slot t).Independent) (c : ℝ) :
    pred c (a.slot t) = max ((t : ℝ) - c^2) 0 / t := by
  have hi1 := hi.congr (a.same t 1)
  have hr : (a.width 1).mat.rank = 2 := by
    rw [← a.slot_width one_pos]
    exact hi1.dim.trans (a.slot_size _)
  have he := (a.same 1 t).shape.relDelta ((a.slot t).width + c • (a.slot t).pair)
  change (a.slot 1).width.relDelta _ =
    (a.slot 1).width.relDelta (a.slot t).width * pred c (a.slot t) at he
  rw [a.area hi1 ht, a.slot_width one_pos, a.slot_width ht, a.slot_pair, atom_delta a hr] at he
  rw [he, mul_div_cancel_left₀ _ (by positivity)]

end Density

open Density

public theorem volumeDensity [HMat.RegionTheory] [AtomAPI] : VolumeDensity := by
  constructor
  intro k p pool hp b _ u _ R hR T hT l ad v resp h κ hκ diag S hS
  subst T
  change Tendsto _ _ (𝓝 (pred (Real.sqrt κ) S))
  apply extend (thick hp b) (by rw [hR, Slot.pair_bare]) hS resp h
  rintro _ hm ⟨a, t, ht, rfl⟩
  have hi := (hp.run_independent b).congr hm
  specialize diag a (hm.trans (.sum fun i _ => (a i).same _ _)) t ht
  rwa [pred_sum _ _ _ hi, Finset.prod_congr rfl (g := fun i => max ((t i : ℝ) - κ) 0 / t i)
    (fun i hi' => by rw [atom_pred _ _ (ht i) (hi.of_mem hi'), Real.sq_sqrt hκ])]

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
