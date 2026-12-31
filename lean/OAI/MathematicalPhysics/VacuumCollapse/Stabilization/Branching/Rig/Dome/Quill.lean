module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.DelayAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# From chart to physical shape

We realize the `Quills` in the shape estimates. As in Mn the key slot to
track specially is the TT rank-one principal term: in the cone chart it
comes solely from two normal derivatives. We also set up the derivative
calculations for comparing shifted pulses; the target quill there uses
a new label and polarization.

* `Shuttle`: chain rule bookkeeping for the slope/bend after carrying
a synthetic field to physical coordinates. Keeps the result of omitting a
rank one part.
* `Ink`: rank decomposition of the singular derivatives, as given by
polarization. We can keep the same principal data both for the full
pulse and its rough part.
* Thus we have shape for the original arrays before delaying.
* `Choir`: working at a spot with input single pulses. Includes
near-vertex inset calculations for both raw arrays.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.Render _root_.Matrix SmoothBranching.EAlg _root_.Filter
open SmoothBranching.Cyl hiding back
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "I" => Fin 4

/-! ## Chain rule bookkeeping -/

open SmoothBranching.WJ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contraction of a derivative index. -/
def hit (v : X) (g : I → E) : E :=
  ∑ k, v k • g k

/-- Derivative in source coordinates. -/
abbrev row (f : X → E) (x : X) : I → E := fun i => pd i f x

abbrev row₂ (f : X → E) (x : X) : Hess E := fun i j => pd i (pd j f) x

section
variable {x : X} {f : X → E} {τ : X → X}

lemma hit_smul (c : ℝ) (v : X) (g : I → E) :
    hit (c • v) g = c • hit v g := by
  simp only [hit, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma hit_smul_right (v : X) (c : ℝ) (g : I → E) :
    hit v (c • g) = c • hit v g := by
  simp only [hit, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]

lemma hit_add (v : X) (g k : I → E) :
    hit v (g + k) = hit v g + hit v k := by
  simp only [hit, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma hit_sub (v : X) (g k : I → E) :
    hit v (g - k) = hit v g - hit v k := by
  simp only [hit, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma hit_quill (v ξ : X) (a : E) :
    hit v (quill ξ a) = (v ⬝ᵥ ξ) • a := by
  simp only [hit, quill, smul_smul, dotProduct, Finset.sum_smul]

lemma hit_double (v w ξ : X) (a : E) :
    hit w (hit v (double ξ a)) = ((v ⬝ᵥ ξ) * (w ⬝ᵥ ξ)) • a := by
  have e : double ξ a = quill ξ (quill ξ a) := by
    funext i j; exact mul_smul ..
  rw [e, hit_quill, hit_smul_right, hit_quill, smul_smul]

lemma slope_comp (hf : DifferentiableAt ℝ f (τ x)) (ht : DifferentiableAt ℝ τ x)
    (i : I) :
    slope (fun y => f (τ y)) x i = hit (slope τ x i) (row f (τ x)) := by
  rw [slope_apply, rpd, slope_apply, rpd, pd_fun_comp hf ht, hit_smul,
    fderiv_apply_eq_sum_pd]
  rfl

lemma d2_pd (hf : ContDiffAt ℝ 2 f x) (i : I) :
    DifferentiableAt ℝ (pd i f) x :=
  (hf.pd i (m := 1) le_rfl).differentiableAt one_ne_zero

lemma d2_near (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)

lemma pd_pd_comp (hf : ContDiffAt ℝ 2 f (τ x)) (ht : ContDiffAt ℝ 2 τ x)
    (i j : I) :
    pd i (pd j (fun y => f (τ y))) x =
      hit (pd i (pd j τ) x) (row f (τ x)) +
      hit (pd j τ x) (hit (pd i τ x) (row₂ f (τ x))) := by
  have e : pd j (fun y => f (τ y)) =ᶠ[𝓝 x]
      (fun y => ∑ k, pd j τ y k • pd k f (τ y)) := by
    filter_upwards [d2_near ht, ht.continuousAt.eventually (d2_near hf)] with y ty fy
    rw [pd_fun_comp fy ty, fderiv_apply_eq_sum_pd]
  have td := ht.differentiableAt (by decide)
  have h (k : I) := differentiableAt_pi.mp (d2_pd ht j) k
  have g (k : I) : DifferentiableAt ℝ (fun y => pd k f (τ y)) x :=
    (d2_pd hf k).comp x td
  rw [e.pd_eq, pd_fun_sum (fun k _ => (h k).fun_smul (g k))]
  unfold hit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [pd_fun_smul (h k) (g k), pd_apply (d2_pd ht j),
    pd_fun_comp (d2_pd hf k) td, fderiv_apply_eq_sum_pd, Finset.sum_apply]
  rfl

lemma bend_comp (hf : ContDiffAt ℝ 2 f (τ x)) (ht : ContDiffAt ℝ 2 τ x)
    (i j : I) :
    bend (fun y => f (τ y)) x i j =
      hit (bend τ x i j) (row f (τ x)) +
      hit (slope τ x j) (hit (slope τ x i) (row₂ f (τ x))) := by
  rw [bend_apply, bend_apply, pd_pd_comp hf ht]
  simp only [smul_add, slope_apply, rpd, hit_smul, hit_smul_right, smul_smul, pow_two]

variable {n m : ℕ} {p : X → Mat n m} {u : X → V m}

lemma slope_mulVec (hp : DifferentiableAt ℝ p x) (hu : DifferentiableAt ℝ u x) (i : I) :
    slope (fun y => p y *ᵥ u y) x i =
      slope p x i *ᵥ u x + p x *ᵥ slope u x i := by
  simp only [slope_apply, rpd, pd_matrix_mulVec hp hu, smul_add, smul_mulVec, mulVec_smul]

lemma bend_mulVec (hp : ContDiffAt ℝ 2 p x) (hu : ContDiffAt ℝ 2 u x) (i j : I) :
    bend (fun y => p y *ᵥ u y) x i j =
      bend p x i j *ᵥ u x + slope p x j *ᵥ slope u x i +
        (slope p x i *ᵥ slope u x j + p x *ᵥ bend u x i j) := by
  have e : pd j (fun y => p y *ᵥ u y) =ᶠ[𝓝 x]
      (fun y => pd j p y *ᵥ u y + p y *ᵥ pd j u y) := by
    filter_upwards [d2_near hp, d2_near hu] with y py uy using pd_matrix_mulVec py uy
  have a := hp.differentiableAt (by decide)
  have b := hu.differentiableAt (by decide)
  rw [bend_apply, e.pd_eq, pd_fun_add ((d2_pd hp j).matrix_mulVec b)
    (a.matrix_mulVec (d2_pd hu j)), pd_matrix_mulVec (d2_pd hp j) b,
    pd_matrix_mulVec a (d2_pd hu j)]
  simp only [bend_apply, slope_apply, rpd, smul_mulVec, mulVec_smul, smul_smul, pow_two, smul_add]

end

/-- Derivatives of a carrying map from a synthetic chart, and jets of its frame action. -/
structure Shuttle where
  J : I → X
  K : Hess X
  P : Mat 10 10
  P' : I → Mat 10 10
  P'' : Hess (Mat 10 10)

def shuttle (τ : X → X) (p : X → Mat 10 10) (x : X) : Shuttle :=
  ⟨slope τ x, bend τ x, p x, slope p x, bend p x⟩

namespace Shuttle

def first (q : Shuttle) (a : H) (g : I → H) : I → H :=
  fun i => q.P' i *ᵥ a + q.P *ᵥ hit (q.J i) g

def second (q : Shuttle) (a : H) (g : I → H) (h : Hess H) : Hess H :=
  fun i j => q.P'' i j *ᵥ a + q.P' j *ᵥ hit (q.J i) g +
    (q.P' i *ᵥ hit (q.J j) g + q.P *ᵥ (hit (q.K i j) g + hit (q.J j) (hit (q.J i) h)))

def cov (q : Shuttle) (ξ : X) : X := fun i => q.J i ⬝ᵥ ξ

variable {x : X} {τ : X → X} {p : X → Mat 10 10} {f : Fabric}

lemma slope_eq (ht : DifferentiableAt ℝ τ x) (hp : DifferentiableAt ℝ p x)
    (hf : DifferentiableAt ℝ f (τ x)) :
    slope (fun y => p y *ᵥ f (τ y)) x =
      (shuttle τ p x).first (f (τ x)) (row f (τ x)) := by
  funext i
  rw [slope_mulVec hp (show DifferentiableAt ℝ (fun y => f (τ y)) x from hf.comp x ht),
    slope_comp hf ht]; rfl

lemma bend_eq (ht : ContDiffAt ℝ 2 τ x) (hp : ContDiffAt ℝ 2 p x)
    (hf : ContDiffAt ℝ 2 f (τ x)) :
    bend (fun y => p y *ᵥ f (τ y)) x =
      (shuttle τ p x).second (f (τ x)) (row f (τ x)) (row₂ f (τ x)) := by
  funext i j
  have g : ContDiffAt ℝ 2 (fun y => f (τ y)) x := hf.comp x ht
  rw [bend_mulVec hp g, bend_comp hf ht]
  simp only [slope_comp (hf.differentiableAt (by decide)) (ht.differentiableAt (by decide))]
  rfl

lemma first_quill (q : Shuttle) (a : H) (g : I → H) (ξ : X) (c : H) :
    q.first a g - quill (q.cov ξ) (q.P *ᵥ c) =
      q.first a (g - quill ξ c) := by
  funext i
  rw [Pi.sub_apply, first, first, hit_sub, hit_quill, mulVec_sub, mulVec_smul]
  simp only [← add_sub_assoc]
  rfl

lemma second_double (q : Shuttle) (a : H) (g : I → H) (h : Hess H) (ξ : X) (c : H) :
    q.second a g h - double (q.cov ξ) (q.P *ᵥ c) =
      q.second a g (h - double ξ c) := by
  funext i j
  rw [Pi.sub_apply, Pi.sub_apply, second, second, hit_sub, hit_sub, hit_double,
    ← add_sub_assoc, mulVec_sub, mulVec_smul]
  simp only [← add_sub_assoc]
  rfl

lemma label_cov (h : Half) (ht : DifferentiableAt ℝ τ x) (hz : 0 < ρ (τ x)) :
    slope (fun y => s h (τ y)) x =
      (shuttle τ p x).cov (wick (bearing h (τ x))) := by
  funext i
  have df := (smooth_s (n := 1) h hz).differentiableAt one_ne_zero
  rw [slope_apply, rpd, pd_fun_comp df ht, fderiv_s h hz]
  change rad x • (_ ⬝ᵥ _) = (slope τ x i ⬝ᵥ wick _)
  rw [slope_apply, rpd, smul_dotProduct, dotProduct_comm]
  rfl

end Shuttle

variable {β : Budget} {x : Hy X} {A B l : Hy ℝ}

protected lemma Joint.hit {v : Hy (Nil X)} {g : Hy (Nil (I → E))}
    (hv : Joint β A l v x) (hg : Joint β B l g x) :
    Joint β (A * B) l (fun t y => hit (v t y) (g t y)) x :=
  .sum fun i _ => (hv.apply i).smul (hg.apply i)

lemma Joint.mv {n m : ℕ} {p : Hy (Nil (Mat n m))} {g : Hy (Nil (V m))}
    (hp : Joint β A l p x) (hg : Joint β B l g x) :
    Joint β (A * B) l (fun t y => p t y *ᵥ g t y) x := by
  pjet [hp, hg]

/-- Bounds on this bookkeeping data. The first derivative J is bounded;
K and the frame jet have parameters. -/
structure Flying (β : Budget) (x : Hy X) (l K P P₁ P₂ : Hy ℝ) (q : Hy (Nil Shuttle)) :
    Prop where
  jac : AtScale β x l 1 (fun t y => (q t y).J)
  curve : AtScale β x l K (fun t y => (q t y).K)
  mat : AtScale β x l P (fun t y => (q t y).P)
  der : AtScale β x l P₁ (fun t y => (q t y).P')
  sec : AtScale β x l P₂ (fun t y => (q t y).P'')

namespace Flying

variable {K P P₁ P₂ D : Hy ℝ} {q : Hy (Nil Shuttle)}
  {a : Hy (Nil H)} {g : Hy (Nil (I → H))} {h : Hy (Nil (Hess H))}
  (w : Flying β x l K P P₁ P₂ q)
include w

lemma first (u : AtScale β x l A a) (v : AtScale β x l B g) :
    AtScale β x l (|P₁ * A|+|P * B|)
      (fun t y => (q t y).first (a t y) (g t y)) := by
  refine Joint.pi fun i => ?_
  unfold Shuttle.first
  pjet [w.der, u, w.mat, (w.jac.apply i).hit v]

lemma second (u : AtScale β x l A a) (v : AtScale β x l B g) (s : AtScale β x l D h) :
    AtScale β x l (|P₂ * A|+|P₁ * B|+|P * K * B|+|P * D|)
      (fun t y => (q t y).second (a t y) (g t y) (h t y)) := by
  refine Joint.pi fun i => Joint.pi fun j => ?_
  unfold Shuttle.second
  pjet [w.sec, w.der, w.mat, u, (w.jac.apply i).hit v, (w.jac.apply j).hit v,
    ((w.curve.apply i).apply j).hit v, (w.jac.apply j).hit ((w.jac.apply i).hit s)]

end Flying

/-! ## Synthetic rank-one jets -/

abbrev tip (h : Half) (c : Fabric) (z : X) := tt (bearing h z) *ᵥ c z

def nib (f : Fabric) : Fabric := pd 0 f
def nib₂ (f : Fabric) : Fabric := pd 0 (pd 0 f)

def husk (h : Half) (c f : Fabric) (z : X) :=
  row f z - quill (wick (bearing h z)) (tip h c z)

def husk₂ (h : Half) (c f : Fabric) (z : X) :=
  row₂ f z - double (wick (bearing h z)) (tip h c z)

/-- Thin field, with specified quills before TT projection. -/
structure Ink (β : Budget) (r : Hy ℝ) (h : Hy Half) (A : Hy ℝ)
    (c e f : Hy Fabric) (z : Hy X) : Prop where
  size : Thin β r A f z
  nib : Thin β r (A / d r z) c z
  nib₂ : Thin β r (A / d r z ^ 2) e z
  first : Thin β r (A / R r z) (husk h c f) z
  second : Thin β r (A / (R r z * d r z)) (husk₂ h e f) z

section
variable {r : Hy ℝ} {h : Hy Half} {z : Hy X} {f c e : Hy Fabric}

lemma Ink.mono (hf : Ink β r h A c e f z) (g : A ≲[β] B) :
    Ink β r h B c e f z :=
  ⟨hf.size.mono g, hf.nib.mono (by ugrow [g]), hf.nib₂.mono (by ugrow [g]),
    hf.first.mono (by ugrow [g]), hf.second.mono (by ugrow [g])⟩

lemma thin_row (hr : Ev (0 < r)) {g : Hy (X → E)} (hg : Thin β r A g z) :
    Thin β r (A / d r z) (row g) z :=
  Seen.pi (fun i => hg.pd hr i)

lemma ink_of_polar (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (hf : Polar β r A f z) :
    Ink β r h A (nib f) (nib₂ f) f z where
  size := hf.thin
  nib := hf.thin.pd hr 0
  nib₂ := ((hf.thin.pd hr 0).pd hr 0).mono (by ugrow [])
  first := Seen.pi fun i => by
    have hg : Thin β r (A / R r z)
        (fun y => tang h i f y + normal h i y • offTT h f y) z := by
      pjet [hf.thin.tang hr hc i, (reg_normal β hr hc i).thin hr, hf.off hc]
    apply hg.congr (.of_forall (.of_forall (fun y => ?_)))
    simp only [tang, normal, offTT, sub_mulVec, one_mulVec, smul_sub, ← add_sub_assoc,
      sub_add_cancel]
    rfl
  second := Seen.pi fun i => Seen.pi fun j => (hf.debited hr hc i j).mono (by ugrow [])

lemma soft_pd (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    {g : Hy (X → E)} (hg : Thin β r A g z)
    (hp : Thin β r (A / R r z) (pd 0 g) z) (i : I) :
    Thin β r (A / R r z) (pd i g) z := by
  have j : Thin β r (A / R r z)
      (fun y => tang h i g y + normal h i y • pd 0 g y) z := by
    pjet [hg.tang hr hc i, (reg_normal β hr hc i).thin hr, hp]
  simpa only [normal, tang_add_pd] using j

lemma Ink.similar (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (hf : Ink β r h A c e f z)
    {g : Hy Fabric} (hg : Thin β r A g z)
    (hp : Thin β r (A / R r z) (pd 0 (f - g)) z) :
    Ink β r h A c e g z := by
  have h₁ := soft_pd hr hc (g := f - g) (hf.size.sub hg) hp
  have eq (i : I) : Ev (pd i (f - g) =ᶠ[𝓝 z] pd i f - pd i g) := by
    filter_upwards [hf.size.diff hr, hg.diff hr] with _ hf hg
    filter_upwards [hf, hg] with y fy gy using pd_sub fy gy
  refine ⟨hg, hf.nib, hf.nib₂, Seen.pi fun i => ?_, Seen.pi fun i => Seen.pi fun j => ?_⟩
  · apply ((hf.first.apply i).sub (h₁ i)).congr
    filter_upwards [eq i] with _ hi
    filter_upwards [hi] with y ey
    simp only [husk, row, Pi.sub_apply, ey]
    abel
  · apply (((hf.second.apply i).apply j).sub (((h₁ j).pd hr i).mono (by ugrow []))).congr
    filter_upwards [eq j, (hf.size.pd hr j).diff hr, (hg.pd hr j).diff hr] with _ hj hf hg
    filter_upwards [hj.pd i, hf, hg] with y ey fy gy
    simp only [husk₂, row₂, Pi.sub_apply, ey, pd_sub fy gy]
    abel

end

/-! ## Chart transfer -/

variable [Zoom] [Depth] [Bench]

/-- Carrying synthetic fields into physical coordinates. -/
def carry : Hy (Kit → Lift → Fabric → Fabric) :=
  fun d i f y => project d i y *ᵥ f (back d i y)

/-- The unshifted derivative data of this map. -/
def standard : Hy (Kit → Lift → X → Shuttle) :=
  fun d i => shuttle (back d i) (project d i)

variable {d : Hy Kit} {i : Hy Lift} {h : Hy Half} {f : Hy Fabric}

namespace Sight

variable (p : Sight d i x)
include p

lemma everywhere {P : Hy (X → Prop)} (g : ∀ y : Hy X, Sight d i y → Ev (P y)) :
    Ev (∀ y, Screen 4 d i y → P y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hy => g _ (.of_screen p.prism hy)

lemma framed_readout (f : Hy Fabric) :
    Ev (framed (chart d i) f (back d i x) = readout d i x *ᵥ f x) :=
  p.right.mono fun e => by unfold framed; rw [e]; rfl

lemma of_framed (f : Hy Fabric) :
    Ev (carry d i (framed (chart d i) f) x = f x) := by
  filter_upwards [p.framed_readout f, p.read_project] with _ e g
  unfold carry; rw [e, mulVec_mulVec, g.2, one_mulVec]

variable [Early] [Slow] [Brief]

lemma around {P : Hy (X → Prop)} (g : ∀ y : Hy X, Sight d i y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  filter_upwards [p.everywhere g, p.eventually_full] with _ g p
  exact p.mono g

lemma eventually_carried (f : Hy Fabric) :
    Ev (f =ᶠ[𝓝 x] carry d i (framed (chart d i) f)) := by
  apply p.around; exact fun _ q => (q.of_framed f).mono Eq.symm

lemma fetch {g : Hy (X → E)} (hg : Thin subp r A g (back d i x)) :
    AtScale subp x (thin d i x) A (fun _ y => g (back d i y)) :=
  (p.solo_small (hg.small r_pos)).joint

lemma fetched {g : Hy (X → E)} (hg : Thin subp r A (g ∘ (chart d i).ψ) (back d i x)) :
    AtScale subp x (thin d i x) A (fun _ => g) :=
  ((p.solo_iff le_rfl (by ugrow [p.ticks]) (by ugrow [p.ticks])).mpr (hg.small r_pos)).joint

lemma carried (hf : Thin subp r A f (back d i x)) :
    AtScale subp x (thin d i x) A (fun _ => carry d i f) :=
  ((p.regular p.solo_project).mv (p.fetch hf)).mono (by ugrow [])

lemma flying :
    Flying subp x (thin d i x)
      (1 / age d i x) 1 (1 / age d i x) (1 / age d i x ^ 2)
      (fun _ => standard d i) where
  jac := p.age_thin le_rfl ((p.ageMeter.slope p.solo_back.joint).mono (by ugrow []))
  curve := p.age_thin le_rfl ((p.ageMeter.bend p.solo_back.joint).mono (by ugrow []))
  mat := p.regular p.solo_project
  der := p.age_thin le_rfl (p.ageMeter.slope p.solo_project.joint)
  sec := p.age_thin le_rfl (p.ageMeter.bend p.solo_project.joint)

lemma local_carry_cd (hf : Thin subp r A f (back d i x)) :
    Ev (∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 2 (back d i) y ∧ ContDiffAt ℝ 2 (project d i) y ∧
      ContDiffAt ℝ 2 f (back d i y)) := by
  filter_upwards [p.solo_back.cd p.ageMeter.nz 2, p.solo_project.cd p.ageMeter.nz 2, hf.cd r_pos 2]
    with _ b g h
  norm_num only [Nat.cast_ofNat] at b g h
  exact (b.eventually (by decide)).and ((g.eventually (by decide)).and
    (b.continuousAt.eventually (h.eventually (by decide))))

end Sight

namespace Shuttle

omit [Zoom] [Depth] [Bench]
variable {x : X} {τ : X → X} {p : X → Mat 10 10} {f : Fabric}
  (ht : ContDiffAt ℝ 2 τ x) (hp : ContDiffAt ℝ 2 p x)
  (hf : ContDiffAt ℝ 2 f (τ x)) (hz : 0 < ρ (τ x))
include ht hp hf hz

lemma slope_split (h : Half) (c : Fabric) :
    slope (fun y => p y *ᵥ f (τ y)) x -
      quill (slope (fun y => s h (τ y)) x) (p x *ᵥ tip h c (τ x)) =
      (shuttle τ p x).first (f (τ x)) (husk h c f (τ x)) := by
  have dt := ht.differentiableAt (by decide)
  rw [label_cov (p := p) h dt hz,
    slope_eq dt (hp.differentiableAt (by decide)) (hf.differentiableAt (by decide))]
  exact first_quill ..

lemma bend_split (h : Half) (c : Fabric) :
    bend (fun y => p y *ᵥ f (τ y)) x -
      double (slope (fun y => s h (τ y)) x) (p x *ᵥ tip h c (τ x)) =
      (shuttle τ p x).second (f (τ x)) (row f (τ x)) (husk₂ h c f (τ x)) := by
  rw [label_cov (p := p) h (ht.differentiableAt (by decide)) hz, bend_eq ht hp hf]
  exact second_double ..

end Shuttle

variable [Early] [Slow] [Brief]

namespace Sight

variable (p : Sight d i x)
include p

lemma carry_quills {c e : Hy Fabric} (hc : Ev (Cone d i h x))
    (hf : Ink subp r h A c e f (back d i x)) :
    Quills d i h x A (fun _ => carry d i f)
      (fun _ y => c (back d i y)) (fun _ y => e (back d i y)) where
  first := (p.fetch hf.nib).mono_budget subp_poly
  second := (p.fetch hf.nib₂).mono_budget subp_poly
  slope_err := by
    refine Joint.mono_budget ?_ subp_poly
    apply ((p.flying.first (p.fetch hf.size) (p.fetch hf.first)).mono (by ugrow [])).congr
    filter_upwards [p.local_carry_cd hf.size, p.eventually_cone hc] with _ g h
    filter_upwards [continuous_snd.continuousAt.eventually (g.and h)] with w gw
    rw [projectTT, ← mulVec_mulVec]
    exact Shuttle.slope_split gw.1.1 gw.1.2.1 gw.1.2.2 gw.2.pos _ _
  bend_err := by
    refine Joint.mono_budget ?_ subp_poly
    apply ((p.flying.second (p.fetch hf.size) (p.fetch (thin_row r_pos hf.size))
      (p.fetch hf.second)).mono (by ugrow [p.ticks])).congr
    filter_upwards [p.local_carry_cd hf.size, p.eventually_cone hc] with _ g h
    filter_upwards [continuous_snd.continuousAt.eventually (g.and h)] with w gw
    rw [projectTT, ← mulVec_mulVec]
    exact Shuttle.bend_split gw.1.1 gw.1.2.1 gw.1.2.2 gw.2.pos _ _

lemma carry_fluted (hf : Polar subp r A f (back d i x)) :
    Fluted d i x A (fun _ => carry d i f) where
  size := p.carried hf.thin
  shape hc _ := ⟨_, _, p.carry_quills hc (ink_of_polar r_pos hc hf)⟩

lemma fluted (hf : Polar subp r A (framed (chart d i) f) (back d i x)) :
    Fluted d i x A (fun _ => f) :=
  (p.carry_fluted hf).congr ((p.eventually_carried f).mono fun e =>
    e.comp_tendsto (continuous_snd.tendsto (0, x)))

protected lemma inset (f w : Hy Fabric)
    (hw : Thin subp r A (framed (chart d i) f - blow r⁻¹ w) (back d i x)) :
    AtScale subp x (thin d i x) A (fun _ => inset d i f w) := by
  apply (p.fetch hw).congr
  filter_upwards [p.eventually_right] with _ e
  filter_upwards [continuous_snd.continuousAt.eventually e] with w ew
  rw [Pi.sub_apply, framed, ew]
  rfl

end Sight

/-! ## The raw singles -/

structure Choir (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) : Prop where
  hd : Spot d
  singer : Soloist d k s

variable {s : Hy Suite} {k : Hy Keys}

section
variable {G : Type} [Zero G] {g : Hy (Fans G)} {w : ℝ}

lemma venue_voice (hd : Venue d) (hw : w ≤ 4)
    (hg : Voice d w g) (hx : Ev (x ∈ tsupport (g i))) : Ev (Screen w d i x) := by
  have h : Ev (d.has i ∧ x ∈ (chart d i).ψ '' (tube d i w).region) :=
    (hg.region.and hx).mono fun e => e.1 _ _ e.2
  have hi := h.mono And.left
  filter_upwards [h, screen_image (hd.prism hi) hi (.of_forall hw)] with _ h e
  exact Set.mem_ofPred.mp (e.symm ▸ h.2)

lemma plays_voice (hd : Venue d) (hw : w ≤ 2) (hg : Voice d w g) : Plays d g := by
  refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have h : Ev (x ∉ tsupport (g i)) := by
    apply ev_not.mpr; intro he
    apply ev_not.mp hx
    exact screen_nest (.of_forall hw) (.of_forall (by intro; norm_num))
      (venue_voice hd (by linarith only [hw]) hg he)
  exact h.mono fun h => notMem_tsupport_iff_eventuallyEq.mp h

end

omit [Early] [Slow] [Brief] in
lemma Plays.amplify {g : Hy (Fans E)} (hg : Plays d g) (a : Hy (Lift → ℝ)) :
    Plays d (fun i => a i • g i) :=
  hg.mono fun h i x hx => (h i x hx).mono fun _ ey => by
    dsimp only at ey ⊢; rw [Pi.smul_apply, ey, smul_zero]

omit [Early] [Slow] [Brief] in
lemma amp_zero (d : Hy Kit) : Ev (d.zero → ∀ i, d.has i → amp d i.1 = 0) := by
  apply Ev.of_forall
  intro _ hd i hi
  simp only [amp]
  split <;> simp [Kit.strongAmp, Kit.weakAmp, hd.1 i.1 hi]

namespace Choir

variable (c : Choir d k s)
include c

omit [Slow] in
lemma venue : Venue d := c.hd.venue

lemma plays₁ : Plays d s.h₁ := plays_voice c.venue (by norm_num) c.singer.voice₁
lemma plays₂ : Plays d s.h₂ := plays_voice c.venue (by norm_num) c.singer.voice₂
lemma plays : Plays d s.h := plays_voice c.venue (by norm_num) c.singer.voice
lemma color : Plays d s.dye := plays_voice c.venue (by norm_num) c.singer.color

lemma plays_weak : Plays d (weakField d s) :=
  (c.plays₁.amplify _).add (c.plays₂.amplify _)

omit [Early] [Slow] [Brief] in
lemma tone (p : Sight d i x) : Tone d i k s (back d i x) :=
  c.singer.tone p.has p.mem

omit [Early] [Slow] [Brief] in
lemma first (p : Sight d i x) :
    Polar subp r (r / age d i x) (framed (chart d i) (s.h₁ i)) (back d i x) := by
  simpa only [pow_zero, mul_one] using (c.tone p).first 0

lemma rapid (p : Sight d i x) (n : ℕ) :
    AtScale subp x (thin d i x) (r / age d i x * (r / thin d i x) ^ n) (fun _ => s.h₁ i) :=
  (p.fluted ((c.tone p).first n)).size

lemma first_mold : Mold d 1 s.h₁ :=
  ⟨c.plays₁.nil, fun hi => ((c.venue.sight hi).fluted (c.first (c.venue.sight hi))).mono (by ugrow [])⟩

lemma second_mold (hw : weak = true) : Mold d 1 s.h₂ :=
  ⟨c.plays₂.nil, fun hi =>
    let p := c.venue.sight hi
    (p.fluted ((c.tone p).second hw)).mono (by unfold ε; ugrow [])⟩

end Choir

omit [Bench] [Brief] in
lemma r_poly [Deep] : r ≺[poly] 1 := by ugrow [r_small, poly_far]

omit [Slow] in
lemma back_small (he : age d i x ≺[poly] 1) : Ev (rad (back d i x) ≤ δ / 8) := by
  have e : Ev (rad (back d i x) ≤ age d i x) := (R_tick r _).mono fun h => h.2.1
  ugrow [e, he, δ_tick, mac_subp, subp_poly]

omit [Early] [Slow] [Brief] in
lemma weak_framed :
    Ev (framed (chart d i) (weakField d s i) =
      amp d i.1 • framed (chart d i) (s.h₁ i) + amp d i.1 ^ 2 • framed (chart d i) (s.h₂ i)) := by
  apply Ev.of_forall
  intro; funext z
  simp only [weakField, framed, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]

namespace Choir

variable (c : Choir d k s)
include c

section
variable (hw : weak = true)
include hw

lemma weak_fluted (p : Sight d i x) :
    Fluted d i x (amp d i.1 * r / age d i x) (fun _ => weakField d s i) := by
  have ha := (c.hd.amp_weak hw p.has).mono mac_subp
  apply p.fluted
  have h₁ := (c.first p).const_smul (.refl (amp d i.1)) r_pos
  have h₂ := ((c.tone p).second hw).const_smul (.refl (amp d i.1 ^ 2)) r_pos
  refine Polar.congr ((h₁.mono (by ugrow [])).add
    (h₂.mono (by unfold ε; ugrow [ha, r_pos, r_lt])) r_pos) ?_
  exact weak_framed.mono fun e => EventuallyEq.of_eq e

lemma weak_mold : WeakMold d (weakField d s) where
  mold := ⟨c.plays_weak.nil, fun hi =>
    let p := c.venue.sight hi
    (c.weak_fluted hw p).mono (by ugrow [c.hd.amp_weak hw p.has, mac_subp])⟩
  small := Mold.sectionOf_intro true c.plays_weak fun ht hi =>
    (c.weak_fluted hw (c.venue.sight hi)).mono (by
      ugrow [c.hd.amp_tiny hw (ht.mono of_decide_eq_true), mac_subp])

lemma near_linear (p : Sight d i x) (he : age d i x ≺[poly] 1) :
    Thin subp r (r ^ (1.5 : ℝ) * age d i x)
      (fun z => amp d i.1 • (framed (chart d i) (s.h₁ i) z -
        Profile.wave (d.profile i.1) (r⁻¹ • z))) (back d i x) := by
  have h := ((c.tone p).first_near (back_small he)).thin
  have ha := (c.hd.amp_weak hw p.has).mono mac_subp
  simp only [ε, recoil, hw, ↓reduceIte] at h
  exact (h.const_smul ha).mono (by ugrow [p.ticks])

lemma near_big (p : Sight d i x) (he : age d i x ≺[poly] 1) :
    Thin subp r (r ^ (1.5 : ℝ) * age d i x + r ^ 2)
      (framed (chart d i) (weakField d s i) - blow r⁻¹ (weakModel d s i.1)) (back d i x) := by
  have ha := (c.hd.amp_weak hw p.has).mono mac_subp
  have h₂ := ((c.tone p).second_near hw (back_small he)).thin
  refine (((c.near_linear hw p he).mono (by ugrow [p.ticks])).add
    ((h₂.const_smul (.refl (amp d i.1 ^ 2))).mono (by ugrow [ha, p.ticks]))).congr ?_
  filter_upwards [weak_framed (d := d) (s := s) (i := i)] with _ e
  rw [e]; apply Eventually.of_forall; intro z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, blow, weakModel, Phase.quad, smul_sub]
  abel

lemma near_tiny (p : Sight d i x) (he : age d i x ≺[poly] 1) (ht : Ev (i.1 ∈ d.tiny)) :
    Thin subp r (r ^ (1.5 : ℝ) * age d i x + r ^ 2)
      (framed (chart d i) (weakField d s i) - blow r⁻¹ (tinyKey d i.1)) (back d i x) := by
  have ha := (c.hd.amp_tiny hw ht).mono mac_subp
  have h₂ := ((c.tone p).second hw).thin
  refine (((c.near_linear hw p he).mono (by ugrow [p.ticks])).add
    ((h₂.const_smul (.refl (amp d i.1 ^ 2))).mono
      (by unfold ε; ugrow [ha, p.ticks]))).congr ?_
  filter_upwards [weak_framed (d := d) (s := s) (i := i)] with _ e
  rw [e]; apply Eventually.of_forall; intro z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, blow, tinyKey, amp, hw, ↓reduceIte, smul_sub]
  abel

lemma weak_inset [Deep] : WeakInset d (weakField d s) (weakModel d s) where
  big _ hi hx :=
    let p := c.venue.sight hi
    (Joint.mono_budget (p.thin_boost le_rfl (p.inset _ _
      (c.near_big hw p (by ugrow [hx, r_poly, r_pos])))) subp_poly).solo
  tiny ht hi hx :=
    let p := c.venue.sight hi
    ((Joint.mono_budget (p.thin_boost le_rfl (p.inset _ _
      (c.near_tiny hw p (by ugrow [hx, r_poly]) ht))) subp_poly).mono
      (by ugrow [hx, r_poly, r_pos])).solo

end

variable (hw : weak = false)
include hw

lemma silent : Ev (d.zero → s.h = 0 ∧ s.dye = 0) := by
  have hv : Ev (∀ i, ¬d.has i → (s.h i = 0 ∧ s.dye i = 0)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      (c.plays.absent hi).and (c.color.absent hi)
  filter_upwards [hv, c.singer.silent hw, amp_zero d] with _ hv hs ha hd
  have h (i) : s.h i = 0 ∧ s.dye i = 0 := by
    by_cases hi : d.has i
    · exact hs i (ha hd i hi)
    · exact hv i hi
  exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

end Choir

/-- Base size in strong placement. -/
abbrev volume : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => √b * r / age d i x

/-- The raw strong field in the synthetic chart, including frame change. -/
def original : Hy (Kit → Suite → Lift → Fabric) :=
  fun d s i => framed (chart d i) (s.h i)

namespace Choir

variable (c : Choir d k s) (hw : weak = false)
include c hw

omit [Slow] [Brief] in
lemma volume_bound (p : Sight d i x) :
    amp d i.1 * ε (back d i x) ≲[subp] volume d i x := by
  unfold ε volume; ugrow [c.hd.amp_strong hw p.has, mac_subp]

omit [Slow] [Brief] in
lemma polar (p : Sight d i x) :
    Polar subp r (volume d i x) (original d s i) (back d i x) :=
  ((c.tone p).full hw).mono (c.volume_bound hw p)

lemma fluted (p : Sight d i x) : Fluted d i x (volume d i x) (fun _ => s.h i) :=
  p.fluted (c.polar hw p)

lemma raw_mold : Mold d √b s.h :=
  ⟨c.plays.nil, fun hi => c.fluted hw (c.venue.sight hi)⟩

lemma raw_inset (p : Sight d i x) (he : age d i x ≺[poly] 1) :
    AtScale subp x (thin d i x) r (fun _ => inset d i (s.h i) (strongModel d k i.1)) :=
  p.inset _ _ (((c.tone p).full_near hw (back_small he)).thin.mono
    (by ugrow [c.hd.amp_strong hw p.has, mac_subp, b_tick]))

omit [Slow] [Brief] in
lemma ax (p : Sight d i x) :
    Ax subp r (volume d i x) (original d s i) (back d i x) :=
  ((c.tone p).full_ax hw).mono (c.volume_bound hw p)

lemma grain (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Grain h (volume d i x) (original d s i) (back d i x) :=
  let g := c.singer.grain hw p.has p.mem hc
  let ha := c.volume_bound hw p
  ⟨g.base.mono ha, fun ho => (g.slim ho).mono (by ugrow [ha]), g.smooth.mono (by ugrow [ha])⟩

omit [Slow] [Brief] in
lemma ink (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Ink subp r h (volume d i x) (nib (original d s i)) (nib₂ (original d s i))
      (original d s i) (back d i x) :=
  ink_of_polar r_pos hc (c.polar hw p)

lemma rough_ink (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Ink subp r h (volume d i x) (nib (original d s i)) (nib₂ (original d s i))
      (rough h (original d s i)) (back d i x) :=
  let g := c.grain hw p hc
  (c.ink hw p hc).similar r_pos hc g.base g.smooth

end Choir

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
