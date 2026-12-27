module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Desk.DeskModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice.SliceStable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank

/-!
# Rigidity using fresh tests

### Local tests from finite models

Models agreeing with the detector give residual tests for the
detector kernel. Polynomial-cut tests
are available even when no motion compatibility is required.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Koszul

open _root_.CategoryTheory CategoryTheory P3 Germ Precision Vol Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable {P : Probe.{0}} [P.Saturated] {W : Ban ℝ P}
variable {X Y : RList} {sx : Survey false X} {sy : Survey false Y}

private theorem scale (sx : Survey false X) (sy : Survey false Y) :
    ∃ C : ℝ, ∀ n (i : tiles sy n) (j : tiles sx n),
      ‖restore sy sx n i j‖ ≤ Real.exp (C * n) := by
  obtain ⟨C,hc,h⟩ := lvl_bound sx
  obtain ⟨D,hd,g⟩ := lvl_bound sy
  refine ⟨C + D, fun n i j => ?_⟩
  rw [restore, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hs : (cutoff n).sqrt ≤ n :=
    (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left n (Nat.sqrt_le_self n))).trans_eq (Nat.sqrt_eq n)
  calc
    _ ≤ (C+D) * (cutoff n).sqrt := by
      linarith [(abs_le.mp (h n j)).2, (abs_le.mp (g n i)).1]
    _ ≤ _ := by gcongr

private theorem absorb (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, C * n + -c * cutoff n ≤ -(n : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+1) / c)
  filter_upwards [eventually_ge_atTop (N*N)] with n hn
  have : C+1 ≤ (n.sqrt : ℝ) * c :=
    (div_le_iff₀ hc).mp (hN.le.trans (by exact_mod_cast Nat.le_sqrt.mpr hn))
  rw [cutoff, Nat.cast_mul]
  nlinarith [show (0 : ℝ) ≤ n by positivity]

variable {M : PMMF W sy.sh sx.sh} {f : RM W X Y}

private theorem flake_eq (n : ℕ) (i : tiles sy n) (j : tiles sx n) :
    flake sx sy f.complex (fun n i j => Desk.extend W (M (cutoff n) i j)) n i j =
      restore sy sx n i j • Desk.extend W (ModelError sx.toSpot sy.toSpot M f (cutoff n) i j) := by
  let F := Formal.map (Ban.complexify P)
  let T : Formal.of W ⟶ Formal.of W := f (sy.ι _ i) (sx.ι _ j)
  let b : Formal.of W ⟶ Formal.of W := M _ i j
  let r := restore sy sx n i j
  change F.map b - r • F.map T =
    r • F.map (Real.exp (sy.lvl (sy.ι _ i) - sx.lvl (sx.ι _ j)) • b - T)
  unfold r
  rw [Functor.map_sub, Functor.map_smul, smul_sub, smul_smul, restore, ← Real.exp_add,
    sub_add_sub_cancel, sub_self, Real.exp_zero, one_smul]

private theorem fits (h : ModelAgrees sx.toSpot sy.toSpot M f) :
    Fits sx sy f.complex (fun n i j => Desk.extend W (M (cutoff n) i j)) := by
  obtain ⟨C,hC⟩ := scale sx sy
  obtain ⟨B,c,_,hc,h⟩ := h
  refine ⟨_, absorb C hc, ?_⟩
  simp_rw [flake_eq]
  apply EWeight.smul _ (fun e => hC _ _ _)
  let I := Σ n, tiles sy n × tiles sx n
  have hp := h.entryAt (fun e : I => cutoff e.1) (fun e => e.2.1) (fun e => e.2.2)
  have hc := (PropCat.complexify_preserves P).map_pmweight hp
  exact (hc.entire (.const ..) (.const ..)).mono (moderate_cutoff.ell.comp Sigma.fst)

private def small (s : Spot X) : Survey false X where
  toSpot := s
  low := by
    obtain ⟨C,hc,h⟩ := s.bound_pos
    exact ⟨C,hc,fun n j => (h _).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.r_le _ j)) hc.le)⟩

/-- Local tests approximating a detector kernel. In particular the
motion certificate from a family of models applies. -/
public theorem local_tests (hw : W.Finite) {q : Detector W} (m : q.Model) {D : Disk} (hd : 0 < D.r) :
    Approx (mark D q) atTop (fun k n =>
      Motion.jumpBody q.p (m.T (cutoff n)) (m.h (cutoff n)) D.c (Desk.bump D k) k n) :=
  (Desk.jump_press (small m.spot) q.p m.step.complex m.col.complex q.rapid_h.complex
    (fun n => m.T (cutoff n)) (fun n => m.h (cutoff n))
    (fits m.agree_T) (fits m.agree_h) hw D hd (sound q.flat_T hw)).approx hw

open Motion Jensen

/-- A feasible test described by a supported matrix. -/
def Tested (A : Subalgebra ℝ (End W)) (n : ℕ) (p : W.obj.Part) : Prop :=
  ∃ (m : Type) (_ : Finite m) (F : Matrix m m (End W)) (i : m),
    (∀ x y, F x y ∈ A) ∧
    p = feasibleMat F i (Real.exp (-n)) + W.ball (Real.exp (-n))

section
variable (A : Subalgebra ℝ (End W)) (hc : IsClosed (A : Set (End W)))
include hc

private theorem big_mem (f : Series W W) (hf : ∀ n, f n ∈ A)
    (c r : ℂ) (n) (i j : JetIx n) : bigJet f c r n i j ∈ A := by
  change ∑' m, digit c r i j m • f m ∈ A
  by_cases h : Summable (fun m => digit c r i j m • f m)
  · exact hc.mem_of_tendsto h.hasSum (.of_forall fun _ =>
      A.sum_mem (fun _ _ => A.smul_mem (hf _) _))
  · rw [tsum_eq_zero_of_not_summable h]
    exact A.zero_mem

private theorem jump_tested {m : Type} [Finite m] [DecidableEq m] (p : End W)
    (T : Matrix m m (End (Formal.of W))) (h : Matrix m Unit (End (Formal.of W)))
    (c r : ℂ) (k n : ℕ) (hp : p ∈ A)
    (ht : ∀ i j n, T i j n ∈ A) (hh : ∀ i j n, h i j n ∈ A) :
    Tested A n (jumpBody p T h c r k n) := by
  refine ⟨_, _, residual p T h c r (k*n+1), .inl (), ?_, rfl⟩
  rintro (i|i) (j|j)
  · simpa [Motion.residual] using sub_mem A.one_mem hp
  · exact A.zero_mem
  · rw [Motion.residual, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.mul_apply]
    apply neg_mem
    apply A.sum_mem
    intro x _
    apply mul_mem
    · exact big_mem A hc _ (hh _ _) _ _ _ _ _
    · rw [baseInc, Matrix.of_apply]
      split
      · exact A.one_mem
      · exact A.zero_mem
  · rw [Motion.residual, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply]
    apply sub_mem
    · split
      · exact A.one_mem
      · exact A.zero_mem
    · exact big_mem A hc _ (ht _ _) _ _ _ _ _

end


private def large (s : Spot X) : Survey true X where
  toSpot := {s with lvl := fun _ => 0, bound := ⟨0, by simp⟩}
  low := ⟨1,one_pos,fun n _ => by
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]; positivity⟩

/-- Polynomial cutoff; use literal entries. -/
private def literal (s : Survey true X) (t : Survey true Y) (f : RM W X Y)
    (n : ℕ) : Matrix (tiles t n) (tiles s n) (End (Formal.of W)) :=
  fun i j => f (t.ι _ i) (s.ι _ j)

private theorem literal_fits {s : Survey true X} {t : Survey true Y}
    (hs : ∀ x, s.lvl x = 0) (ht : ∀ y, t.lvl y = 0) :
    Fits s t f.complex (fun n i j => Desk.extend W (literal s t f n i j)) := by
  refine ⟨fun n => -n, .of_forall (fun _ => le_rfl), ?_⟩
  convert EWeight.zero using 1
  funext x
  rw [flake,restore,hs,ht,sub_zero,Real.exp_zero,one_smul]
  exact sub_self _


/-- For the rigidity test we can use the literal polynomial cutoff system;
its capacity estimates follow by squeeze for **fixed** enlargement. -/
theorem supported_tests (hw : W.Finite) {q : Detector W} (m : q.Model)
    (A : Subalgebra ℝ (End W)) (hc : IsClosed (A : Set (End W))) (hq : q.Supported A)
    {D : Disk} (hd : 0 < D.r) :
    ∃ F : ℕ → ℕ → W.obj.Part, Press (mark D q) F ∧ ∀ k n, Tested A n (F k n) := by
  let s := large m.spot
  refine ⟨_, Desk.jump_press s q.p m.step.complex m.col.complex q.rapid_h.complex
    (literal s s q.T) (literal Survey.unit s q.h)
    (literal_fits (fun _ => rfl) (fun _ => rfl))
    (literal_fits (fun _ => rfl) (fun _ => rfl)) hw D hd (sound q.flat_T hw), ?_⟩
  intro k n
  exact jump_tested A hc _ _ _ _ _ _ _ hq.p
    (fun _ _ => hq.T _ _) (fun _ _ => hq.h _ _)

open Probe
open scoped ENNReal Topology

private abbrev ball (W : Ban ℝ P) (n : ℕ) := W.ball (Real.exp (-n))


/-- From the squeeze, an enlargement giving both capacity estimates.
The lower bound via the lower space, the upper using the fixed-disk kernel. -/
private theorem estimates {F : ℕ → ℕ → W.obj.Part} {K Z : W.Space} (hw : W.Finite)
    (s : Press K F) {c : ℝ≥0∞} (hc : c < K.rank) (hle : K ≤ Z) :
    ∃ k, (∀ᶠ n in atTop, c < h (F k n) (ball W n) / n) ∧
      Negl (fun n => h (F k n) (Z.part + ball W n)) := by
  obtain ⟨T,e,g⟩ := s
  obtain ⟨k,hk,hr⟩ := ((eventually_ge_atTop 1).and (e.eventually (lt_mem_nhds hc))).exists
  refine ⟨k,?_,?_⟩
  · have lo : Negl (fun n => h (pad (T k) n) (F k n)) := by
      apply negl_of_models_le
      intro i
      obtain ⟨U,m,a,-⟩ := (g k hk).2 i
      exact ⟨_,_, models_pad i hw _,m,a⟩
    have b := Tendsto.add_const c lo
    rw [zero_add] at b
    filter_upwards [b.eventually_lt (tendsto_pad_ball hw _) hr] with n hn
    exact lt_of_not_ge fun j => hn.not_ge
      ((ENNReal.div_le_div_right (h_triangle ..) _).trans
        (by rw [ENNReal.add_div]; exact add_le_add le_rfl j))
  · have hi : Negl (fun n => h (F k n) (pad K n)) := by
      apply negl_of_models_le
      intro i
      obtain ⟨U,m,-,a⟩ := (g k hk).2 i
      exact ⟨_,_,m,models_pad i hw _,a⟩
    exact hi.mono (.of_forall fun _ => h_mono le_rfl
      (add_le_add (inf_le_left.trans (Subobject.part_mono hle)) le_rfl))

end BSD.P6.Koszul

namespace BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory P2 Depth P3 Precision Vol Germ Filter Mask Probe
open scoped ENNReal Topology

variable (R : Realization)

public theorem mask_join (s) (T : Set R.W.arch.Space)
    (h : ∀ K ∈ T, TrekStable s K) :
    TrekStable s (sSup T) := by
  intro p hp U f hf
  apply BanSlice.Stable.sSup (f := f)
  exact fun K hk => h K hk p hp hf

variable [R.World]

/-- Apply the path rigidity estimate, producing fresh tests as follows:

* after E is fixed get a kernel and a probe away from E;
* apply fixed-enlargement jet estimates to it. -/
public theorem solid (Z : R.W.arch.Space)
    (D : Disk) (hd : 0 < D.r)
    (hs : ∀ e : Set ℝ, e.Countable → TrekStable e Z)
    (hp : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ e : Set ℝ, e.Countable →
      ∃ (a : Set ℝ) (q : Detector R.W.arch) (_ : q.Model),
        Disjoint a e ∧ q.Supported (R.realSupport a) ∧
        mark D q ≤ Z ∧ c < (mark D q).rank) :
    Z = ⊤ := by
  have path : PathStable Z := by
    apply TrekStable.path
    intro p _
    exact hs _ p.finite.countable p le_rfl
  obtain ⟨c,hc,hp⟩ := hp
  obtain ⟨d,hd0,dlt⟩ := exists_between hc
  have df : d ≠ ∞ := (dlt.trans_le le_top).ne
  by_contra hz
  obtain ⟨E,he,k,C,hk,hC,bill⟩ :=
    R.pathRigidity hz path (ENNReal.toReal_pos hd0.ne' df)
  obtain ⟨a,q,m,away,hq,sub,big⟩ := hp E he.countable
  obtain ⟨F,g,test⟩ := supported_tests R.W.finite m _ (R.realSupport_closed _) hq hd
  obtain ⟨j,u,v⟩ := estimates R.W.finite g big sub
  have lim := ENNReal.Tendsto.const_mul v (Or.inr hk)
  rw [mul_zero] at lim
  have hj := (Tendsto.const_add d lim).add (Negl.const hC)
  rw [add_zero,add_zero] at hj
  apply dlt.not_ge
  apply ge_of_tendsto hj
  filter_upwards [u,eventually_gt_atTop 0] with n hl hn
  obtain ⟨I,m',f,i,h,e⟩ := test j n
  have fresh := R.realSupport_mono
    (show a ⊆ Eᶜ from Set.disjoint_left.mp away)
  have b := bill f (fun _ _ => fresh (h _ _)) i (Nat.cast_nonneg n)
  apply le_trans hl.le
  rw [e]
  apply le_trans (ENNReal.div_le_div_right b _)
  rw [ENNReal.add_div, ENNReal.add_div, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal df, ENNReal.mul_div_cancel_right,
    mul_div_assoc]
  · exact (Nat.cast_pos.mpr hn).ne'
  · exact ENNReal.natCast_ne_top n

end BSD.P6.Koszul

end OAI.NumberTheory.BirchSwinnertonDyer
