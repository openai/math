module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIExterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Smoothness and locality of differential expressions

Helpers for fields on the cylinder. The action residual in divergence form,
raw conversion, and graph augmentation (ADS `xlocal`) send smooth fields to
smooth fields. They act pointwise on germs; thus also on restrictions of smooth
fields to any region with dense interior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

public section
noncomputable section

open scoped PolyFamily

open CEFE Filter Topology Set
open scoped ContDiff FastInstances FastInstances.Normed

/-! ## Germ calculations -/

variable {p : ESU} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma diff_germ {f g : ESU → E} (h : f =ᶠ[𝓝 p] g) (i : Fin 4) :
    Ederiv i f p = Ederiv i g p := by
  unfold Ederiv frD mderiv
  rw [(h.comp_tendsto ((ESU.chart p).tendsto_symm (ESU.mem p))).fderiv_eq]

lemma Ed_germ {f g : ESU → E} (h : f =ᶠ[𝓝 p] g) :
    Ed f p = Ed g p := by
  funext i; exact diff_germ h i

lemma ED₁_germ {f g : ESU → Frm E} (h : f =ᶠ[𝓝 p] g) :
    ED₁ f p = ED₁ g p := by
  funext i j
  unfold ED₁
  rw [diff_germ h, h.eq_of_nhds]

lemma ED₂_germ {f g : ESU → Two E} (h : f =ᶠ[𝓝 p] g) :
    ED₂ f p = ED₂ g p := by
  funext i
  unfold ED₂
  rw [diff_germ h, h.eq_of_nhds]

lemma Ed₁_germ {f g : ESU → Frm E} (h : f =ᶠ[𝓝 p] g) :
    Ed₁ f p = Ed₁ g p :=
  congrArg d₁ (ED₁_germ h)

lemma Ed₂_germ {f g : ESU → Two E} (h : f =ᶠ[𝓝 p] g) :
    Ed₂ f p = Ed₂ g p :=
  congrArg d₂ (ED₂_germ h)

lemma Ed₃_germ {f g : ESU → Tri E} (h : f =ᶠ[𝓝 p] g) :
    Ed₃ f p = Ed₃ g p :=
  congrArg d₃ (Ed_germ h)

lemma connDiff₀_germ {f g : ESU → TAlg} (h : f =ᶠ[𝓝 p] g) :
    connDiff₀ f p = connDiff₀ g p := by
  unfold connDiff₀
  rw [Ed_germ h, h.eq_of_nhds]

lemma connDiff_germ {f g : ESU → Frm TAlg} (h : f =ᶠ[𝓝 p] g) :
    connDiff f p = connDiff g p := by
  unfold connDiff
  rw [Ed₁_germ h, h.eq_of_nhds]

lemma connDiff₂_germ {f g : ESU → Two TAlg} (h : f =ᶠ[𝓝 p] g) :
    connDiff₂ f p = connDiff₂ g p := by
  unfold connDiff₂
  rw [Ed₂_germ h, h.eq_of_nhds]

lemma highDiff₀_germ {f g : ESU → LorAlg} (h : f =ᶠ[𝓝 p] g) :
    highDiff₀ f p = highDiff₀ g p := by
  unfold highDiff₀
  rw [Ed_germ h, h.eq_of_nhds]

lemma highDiff_germ {f g : ESU → Frm LorAlg} (h : f =ᶠ[𝓝 p] g) :
    highDiff f p = highDiff g p := by
  unfold highDiff
  rw [Ed₁_germ h, h.eq_of_nhds]

lemma highDiff₂_germ {f g : ESU → Two LorAlg} (h : f =ᶠ[𝓝 p] g) :
    highDiff₂ f p = highDiff₂ g p := by
  unfold highDiff₂
  rw [Ed₂_germ h, h.eq_of_nhds]

lemma connGrad_germ {f g : ESU → Frm TAlg} (h : f =ᶠ[𝓝 p] g) :
    connGrad f p = connGrad g p := by
  unfold connGrad
  rw [ED₁_germ h, h.eq_of_nhds]

lemma graph_germ {f g : ESU → Phase} (h : f =ᶠ[𝓝 p] g) :
    graph f p = graph g p :=
  Prod.ext h.eq_of_nhds (connGrad_germ (h.fun_comp Phase.a))

lemma high_germ {f g : ESU → Phase} (h : f =ᶠ[𝓝 p] g) :
    high f p = high g p :=
  congrArg₂ (· + ·) (highDiff_germ (h.fun_comp Phase.c)) (congrArg Phase.F h.eq_of_nhds)

lemma splitDeriv_germ {f g : ESU → Split} (h : f =ᶠ[𝓝 p] g) :
    splitDeriv f p = splitDeriv g p :=
  Prod.ext (Ed_germ (h.fun_comp Split.I))
    (Prod.ext (Ed₁_germ (h.fun_comp Split.U))
      (Prod.ext (Ed₂_germ (h.fun_comp Split.b)) (Ed₁_germ (h.fun_comp Split.a))))

lemma toRaw_germ {f g : ESU → Phase} (h : f =ᶠ[𝓝 p] g) :
    toRaw f p = toRaw g p := by
  have e : toSplit f =ᶠ[𝓝 p] toSplit g :=
    h.mono (fun {q} => congrArg (fun u : Phase => u.split q))
  dsimp only [toRaw]
  rw [splitDeriv_germ e, e.eq_of_nhds]

lemma residual_germ {f g : ESU → Phase} (h : f =ᶠ[𝓝 p] g) :
    residual f p = residual g p := by
  have e : toSplit f =ᶠ[𝓝 p] toSplit g :=
    h.mono (fun {q} => congrArg (fun u : Phase => u.split q))
  dsimp only [residual]
  rw [splitDeriv_germ e, e.eq_of_nhds]

/-! ## Local smoothness -/

variable {z : ESU} {n : ℕ∞ω}

private lemma down {f : ESU → E} (hf : CmAt ESU (n+1) f z) : CmAt ESU n f z :=
  hf.of_le (by simp)

private lemma mul_cmAt {f : ESU → E} (a : ℝ) (hf : CmAt ESU n f z) :
    CmAt ESU n (fun p => a • f p) z :=
  hf.postcomp (p := fun x => a • x) (contDiffAt_const.smul contDiffAt_id)

private lemma sum_cmAt {f : ESU → Fin 4 → E} (hf : ∀ i, CmAt ESU n (fun p => f p i) z) :
    CmAt ESU n (fun p => sum4 (f p)) z :=
  (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma row_cmAt {f g h k : ESU → E}
    (a : CmAt ESU n f z) (b : CmAt ESU n g z) (c : CmAt ESU n h z) (d : CmAt ESU n k z) :
    CmAt ESU n (fun p => row4 (f p) (g p) (h p) (k p)) z := by
  apply cmAt_pi.mpr
  intro i
  unfold row4
  split_ifs <;> assumption

private lemma get_cmAt {f : ESU → Two E} (hf : CmAt ESU n f z) (i j : Fin 4) :
    CmAt ESU n (fun p => (f p).get i j) z := by
  have x := cmAt_pi.mp hf.fst
  have y := cmAt_pi.mp hf.snd
  refine cmAt_pi.mp (cmAt_pi.mp ?_ i) j
  exact row_cmAt (row_cmAt cmAt_const (x _) (x _) (x _))
    (row_cmAt (x _).neg cmAt_const (y _) (y _).neg)
    (row_cmAt (x _).neg (y _).neg cmAt_const (y _))
    (row_cmAt (x _).neg (y _) (y _).neg cmAt_const)

private lemma two_cmAt {f : ESU → Frm (Frm E)} (hf : ∀ i j, CmAt ESU n (fun p => f p i j) z) :
    CmAt ESU n (fun p => two (f p)) z := by
  unfold two
  refine CmAt.prodMk (cmAt_pi.mpr (fun i => hf 0 i.succ)) (cmAt_pi.mpr (fun i => ?_))
  unfold row3
  split_ifs <;> apply hf

private lemma cyc_cmAt {f : ESU → Frm (Frm (Frm E))}
    (hf : ∀ i j k, CmAt ESU n (fun p => f p i j k) z) :
    CmAt ESU n (fun p => cyc (f p)) z := by
  unfold cyc tri
  apply row_cmAt <;> exact ((hf _ _ _).add (hf _ _ _)).add (hf _ _ _)

private lemma diff_cmAt {f : ESU → E} (hf : CmAt ESU (n+1) f z) (i : Fin 4) :
    CmAt ESU n (Ederiv i f) z :=
  hf.frD ESU.isDFrame i le_rfl

lemma Ed_cmAt {f : ESU → E} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (Ed f) z := by
  exact cmAt_pi.mpr (diff_cmAt hf)

lemma ED₁_cmAt {f : ESU → Frm E} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (ED₁ f) z := by
  unfold ED₁
  refine cmAt_pi.mpr (fun i => cmAt_pi.mpr (fun j =>
    (cmAt_pi.mp (diff_cmAt hf i) j).sub (sum_cmAt fun k => mul_cmAt _ (cmAt_pi.mp (down hf) k))))

lemma ED₂_cmAt {f : ESU → Two E} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (ED₂ f) z := by
  unfold ED₂
  refine cmAt_pi.mpr (fun i => (diff_cmAt hf i).sub (two_cmAt (fun j k => sum_cmAt fun _ => ?_)))
  exact (mul_cmAt _ (get_cmAt (down hf) _ _)).add (mul_cmAt _ (get_cmAt (down hf) _ _))

lemma Ed₁_cmAt {f : ESU → Frm E} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (Ed₁ f) z := by
  have h := fun i => cmAt_pi.mp (cmAt_pi.mp (ED₁_cmAt hf) i)
  unfold Ed₁ d₁
  exact two_cmAt (fun i j => (h i j).sub (h j i))

lemma Ed₂_cmAt {f : ESU → Two E} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (Ed₂ f) z := by
  unfold Ed₂ d₂
  exact cyc_cmAt (fun i => get_cmAt (cmAt_pi.mp (ED₂_cmAt hf) i))

lemma Ed₃_cmAt {f : ESU → Tri E} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (Ed₃ f) z := by
  unfold Ed₃ d₃
  exact sum_cmAt (fun i => cmAt_pi.mp (diff_cmAt hf i) i)

private lemma br_cmAt (x : TAlg) {f : ESU → TAlg} (hf : CmAt ESU n f z) :
    CmAt ESU n (fun p => x.br (f p)) z :=
  hf.postcomp (p := x.br) (by poly_fam)

private lemma op_cmAt (x : TAlg) {f : ESU → LorAlg} (hf : CmAt ESU n f z) :
    CmAt ESU n (fun p => x.op (f p)) z :=
  hf.postcomp (p := x.op) (by poly_fam)

lemma connDiff₀_cmAt {f : ESU → TAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (connDiff₀ f) z := by
  unfold connDiff₀
  exact (Ed_cmAt hf).add (cmAt_pi.mpr fun _ => br_cmAt _ (down hf))

lemma connDiff_cmAt {f : ESU → Frm TAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (connDiff f) z := by
  unfold connDiff w11
  exact (Ed₁_cmAt hf).add (two_cmAt fun i j =>
    (br_cmAt _ (cmAt_pi.mp (down hf) j)).sub (br_cmAt _ (cmAt_pi.mp (down hf) i)))

lemma connDiff₂_cmAt {f : ESU → Two TAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (connDiff₂ f) z := by
  unfold connDiff₂ w12
  exact (Ed₂_cmAt hf).add (cyc_cmAt fun _ j k => br_cmAt _ (get_cmAt (down hf) j k))

lemma highDiff₀_cmAt {f : ESU → LorAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (highDiff₀ f) z := by
  unfold highDiff₀
  exact (Ed_cmAt hf).add (cmAt_pi.mpr fun _ => op_cmAt _ (down hf))

lemma highDiff_cmAt {f : ESU → Frm LorAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (highDiff f) z := by
  unfold highDiff w11
  exact (Ed₁_cmAt hf).add (two_cmAt fun i j =>
    (op_cmAt _ (cmAt_pi.mp (down hf) j)).sub (op_cmAt _ (cmAt_pi.mp (down hf) i)))

lemma highDiff₂_cmAt {f : ESU → Two LorAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (highDiff₂ f) z := by
  unfold highDiff₂ w12
  exact (Ed₂_cmAt hf).add (cyc_cmAt fun _ j k => op_cmAt _ (get_cmAt (down hf) j k))

lemma connGrad_cmAt {f : ESU → Frm TAlg} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (connGrad f) z := by
  unfold connGrad
  exact cmAt_pi.mpr fun i => cmAt_pi.mpr fun j =>
    (cmAt_pi.mp (cmAt_pi.mp (ED₁_cmAt hf) i) j).add (br_cmAt _ (cmAt_pi.mp (down hf) j))

lemma graph_cmAt {f : ESU → Phase} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (graph f) z := by
  exact (down hf).prodMk (connGrad_cmAt hf.fst)

lemma high_cmAt {f : ESU → Phase} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (high f) z := by
  have hc : CmAt ESU (n+1) (fun x => (f x).c) z := hf.snd.snd.fst
  have hF : CmAt ESU n (fun x => (f x).F) z := (down hf).snd.snd.snd
  exact (highDiff_cmAt hc).add hF

lemma splitDeriv_cmAt {f : ESU → Split} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (splitDeriv f) z := by
  exact (Ed_cmAt hf.fst).prodMk ((Ed₁_cmAt hf.snd.fst).prodMk
    ((Ed₂_cmAt hf.snd.snd.fst).prodMk (Ed₁_cmAt hf.snd.snd.snd)))

lemma I₀_snd_cm {k : ℕ∞ω} (t : ℝ) : Cm S3 k (fun x => ESU.I₀ (t, x)) := by
  refine S3.cm_z.prodMk (Cm.prodMk ?_
    (S3.cm_z.postcomp (p := fun x => x/2) (contDiff_id.div_const _)))
  apply cm_pi.mpr
  intro i
  unfold vecT arr4
  split_ifs
  · exact cm_const
  all_goals exact cm_pi.mp S3.cm_xyz.neg _

lemma I₀_cm {k : ℕ∞ω} : Cm ESU k ESU.I₀ :=
  (I₀_snd_cm 0).comp (cd_snd S3.reg)

lemma toSplit_cmAt {f : ESU → Phase} (hf : CmAt ESU n f z) :
    CmAt ESU n (toSplit f) z :=
  I₀_cm.cmAt.prodMk ((CmAt.add cmAt_const hf.fst).prodMk (hf.snd.snd.snd.prodMk hf.snd.snd.fst))

lemma toRaw_cmAt {f : ESU → Phase} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (toRaw f) z := by
  have h := toSplit_cmAt hf
  exact ((down h).prodMk (splitDeriv_cmAt h)).postcomp
    (p := fun x => x.1.raw x.2.da) (by poly_fam)

lemma residual_cmAt {f : ESU → Phase} (hf : CmAt ESU (n+1) f z) :
    CmAt ESU n (residual f) z := by
  have h := toSplit_cmAt hf
  exact ((down h).prodMk (splitDeriv_cmAt h)).postcomp
    (p := fun x => x.1.resDiv x.2 0) (by poly_fam)

/-! ## Global smoothness -/

lemma Ed_cm {f : ESU → E} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (Ed f) :=
  fun _ => Ed_cmAt hf.cmAt

lemma ED₁_cm {f : ESU → Frm E} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (ED₁ f) :=
  fun _ => ED₁_cmAt hf.cmAt

lemma ED₂_cm {f : ESU → Two E} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (ED₂ f) :=
  fun _ => ED₂_cmAt hf.cmAt

lemma Ed₁_cm {f : ESU → Frm E} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (Ed₁ f) :=
  fun _ => Ed₁_cmAt hf.cmAt

lemma Ed₂_cm {f : ESU → Two E} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (Ed₂ f) :=
  fun _ => Ed₂_cmAt hf.cmAt

lemma Ed₃_cm {f : ESU → Tri E} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (Ed₃ f) :=
  fun _ => Ed₃_cmAt hf.cmAt

lemma connDiff₀_cm {f : ESU → TAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (connDiff₀ f) :=
  fun _ => connDiff₀_cmAt hf.cmAt

lemma connDiff_cm {f : ESU → Frm TAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (connDiff f) :=
  fun _ => connDiff_cmAt hf.cmAt

lemma connDiff₂_cm {f : ESU → Two TAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (connDiff₂ f) :=
  fun _ => connDiff₂_cmAt hf.cmAt

lemma highDiff₀_cm {f : ESU → LorAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (highDiff₀ f) :=
  fun _ => highDiff₀_cmAt hf.cmAt

lemma highDiff_cm {f : ESU → Frm LorAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (highDiff f) :=
  fun _ => highDiff_cmAt hf.cmAt

lemma highDiff₂_cm {f : ESU → Two LorAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (highDiff₂ f) :=
  fun _ => highDiff₂_cmAt hf.cmAt

lemma connGrad_cm {f : ESU → Frm TAlg} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (connGrad f) :=
  fun _ => connGrad_cmAt hf.cmAt

lemma graph_cm {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (graph f) :=
  fun _ => graph_cmAt hf.cmAt

lemma high_cm {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (high f) :=
  fun _ => high_cmAt hf.cmAt

lemma splitDeriv_cm {f : ESU → Split} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (splitDeriv f) :=
  fun _ => splitDeriv_cmAt hf.cmAt

lemma toSplit_cm {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (toSplit f) :=
  fun _ => toSplit_cmAt hf.cmAt

lemma toRaw_cm {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (toRaw f) :=
  fun _ => toRaw_cmAt hf.cmAt

lemma residual_cm {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (residual f) :=
  fun _ => residual_cmAt hf.cmAt

/-! ## Restrictions -/

variable {S : Set ESU}

lemma dense_congr {X : Type*} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : ESU → X} {A B : ESU → Y} (hA : Continuous A) (hB : Continuous B)
    (e : ∀ {x}, f =ᶠ[𝓝 x] g → A x = B x)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) : EqOn A B S :=
  (EqOn.closure
    (fun _ hx => e (h.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx))) hA hB).mono hs

lemma connDiff₀_congr {f g : ESU → TAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (connDiff₀ f) (connDiff₀ g) S :=
  dense_congr (connDiff₀_cm hf).continuous (connDiff₀_cm hg).continuous connDiff₀_germ hs h

lemma connDiff_congr {f g : ESU → Frm TAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (connDiff f) (connDiff g) S :=
  dense_congr (connDiff_cm hf).continuous (connDiff_cm hg).continuous connDiff_germ hs h

lemma connDiff₂_congr {f g : ESU → Two TAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (connDiff₂ f) (connDiff₂ g) S :=
  dense_congr (connDiff₂_cm hf).continuous (connDiff₂_cm hg).continuous connDiff₂_germ hs h

lemma highDiff₀_congr {f g : ESU → LorAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (highDiff₀ f) (highDiff₀ g) S :=
  dense_congr (highDiff₀_cm hf).continuous (highDiff₀_cm hg).continuous highDiff₀_germ hs h

lemma highDiff_congr {f g : ESU → Frm LorAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (highDiff f) (highDiff g) S :=
  dense_congr (highDiff_cm hf).continuous (highDiff_cm hg).continuous highDiff_germ hs h

lemma highDiff₂_congr {f g : ESU → Two LorAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (highDiff₂ f) (highDiff₂ g) S :=
  dense_congr (highDiff₂_cm hf).continuous (highDiff₂_cm hg).continuous highDiff₂_germ hs h

lemma connGrad_congr {f g : ESU → Frm TAlg} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (connGrad f) (connGrad g) S :=
  dense_congr (connGrad_cm hf).continuous (connGrad_cm hg).continuous connGrad_germ hs h

lemma graph_congr {f g : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (graph f) (graph g) S :=
  dense_congr (graph_cm hf).continuous (graph_cm hg).continuous graph_germ hs h

lemma high_congr {f g : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (high f) (high g) S :=
  dense_congr (high_cm hf).continuous (high_cm hg).continuous high_germ hs h

lemma splitDeriv_congr {f g : ESU → Split} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (splitDeriv f) (splitDeriv g) S :=
  dense_congr (splitDeriv_cm hf).continuous (splitDeriv_cm hg).continuous splitDeriv_germ hs h

lemma toRaw_congr {f g : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (toRaw f) (toRaw g) S :=
  dense_congr (toRaw_cm hf).continuous (toRaw_cm hg).continuous toRaw_germ hs h

lemma residual_congr {f g : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (hs : S ⊆ closure (interior S)) (h : EqOn f g S) :
    EqOn (residual f) (residual g) S :=
  dense_congr (residual_cm hf).continuous (residual_cm hg).continuous residual_germ hs h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
