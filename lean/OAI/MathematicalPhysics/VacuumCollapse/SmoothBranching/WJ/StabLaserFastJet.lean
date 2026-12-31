module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Jet operations including fast jets

All of `j2`, `jCov`, `jFast` are second-order constant-coefficient
operators (`ReadsJet`). Here we provide a common pointwise calculus;
in particular, taking jets in slice variables while retaining control
of joint derivatives.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

set_option autoImplicit false

noncomputable section

open Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed
open ContinuousLinearMap

section

variable {X Y P E F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate-free full data through second derivatives. -/
abbrev FullJet (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (X →L[ℝ] E) × (X →L[ℝ] X →L[ℝ] E)

def fullJet (f : X → E) (x : X) : FullJet X E :=
  (f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)

section

variable {f g : X → E} {x : X}

lemma fullJet_congr (h : f =ᶠ[𝓝 x] g) : fullJet f x = fullJet g x :=
  Prod.ext h.eq_of_nhds (Prod.ext h.fderiv_eq h.fderiv.fderiv_eq)

lemma fullJet_smul (c : ℝ) (f : X → E) (x : X) :
    fullJet (c • f) x = c • fullJet f x := by
  rw [fullJet, fderiv_const_smul_field, fderiv_const_smul_field]
  rfl

lemma fullJet_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fullJet (f+g) x = fullJet f x + fullJet g x := by
  have h : fderiv ℝ (f+g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with _ hf hg
    exact fderiv_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))
  refine Prod.ext rfl (Prod.ext h.eq_of_nhds (h.fderiv_eq.trans (fderiv_add ?_ ?_)))
  · exact (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  · exact (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

end

/-- Precompose full jet data in the source. -/
def FullJet.pre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Y →L[ℝ] X) :
    FullJet X E →L[ℝ] FullJet Y E :=
  let d := (compL ℝ Y X E).flip L
  let dd := ((compL ℝ Y X (Y →L[ℝ] E)).flip L).comp ((compL ℝ X _ _) d)
  (ContinuousLinearMap.id ℝ E).prodMap (d.prodMap dd)

lemma fullJet_pre {g : Y → X} {f : X → E} {y : Y}
    (L : Y →L[ℝ] X) (hg : ∀ᶠ y' in 𝓝 y, HasFDerivAt g L y')
    (hf : ContDiffAt ℝ 2 f (g y)) :
    fullJet (f ∘ g) y = FullJet.pre E L (fullJet f (g y)) := by
  let d := (compL ℝ Y X E).flip L
  have hy := hg.self_of_nhds
  have h : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] d ∘ fderiv ℝ f ∘ g := by
    filter_upwards [hg, hy.continuousAt.eventually (hf.eventually (by decide))] with t hg hf
    exact ((hf.differentiableAt (by decide)).hasFDerivAt.comp t hg).fderiv
  refine Prod.ext rfl (Prod.ext h.eq_of_nhds (h.fderiv_eq.trans ?_))
  have h2 := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  exact (d.hasFDerivAt.comp y (h2.hasFDerivAt.comp y hy)).fderiv

/-- An operator depending continuously and linearly on the jet data
where applied to twice-differentiable (here C²) inputs. -/
def ReadsJet (op : (X → E) → X → F) : Prop :=
  ∃ L : FullJet X E →L[ℝ] F, ∀ {f x}, ContDiffAt ℝ 2 f x → op f x = L (fullJet f x)

namespace ReadsJet

variable {op : (X → E) → X → F} {f g : X → E} {x : X}

lemma fullJet : ReadsJet (WJ.fullJet (X := X) (E := E)) :=
  ⟨ContinuousLinearMap.id .., fun _ => rfl⟩

lemma add (h : ReadsJet op) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    op (f+g) x = op f x + op g x := by
  obtain ⟨_,h⟩ := h
  rw [h (f := f+g) (hf.add hg), fullJet_add hf hg, map_add, h hf, h hg]

lemma smul (h : ReadsJet op) (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    op (c • f) x = c • op f x := by
  obtain ⟨_,h⟩ := h
  rw [h (f := c • f) ((contDiffAt_const (c := c)).smul hf), fullJet_smul, map_smul, h hf]

lemma zero (h : ReadsJet op) (x : X) : op 0 x = 0 := by
  simpa using h.smul (x := x) (f := 0) contDiffAt_const 0

lemma neg (h : ReadsJet op) (hf : ContDiffAt ℝ 2 f x) : op (-f) x = -op f x := by
  simpa using h.smul hf (-1)

lemma sub (h : ReadsJet op) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    op (f-g) x = op f x - op g x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, h.add (g := -g) hf hg.neg, h.neg hg]

lemma sum (h : ReadsJet op) {ι : Type*} {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    op (∑ i ∈ s, f i) x = ∑ i ∈ s, op (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add hf.1 ?_, ih hf.2]
    exact (ContDiffAt.sum hf.2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => Finset.sum_apply ..)

/-- Operate only in the second variable of a family. -/
lemma family (h : ReadsJet op) :
    ReadsJet fun (f : P × X → E) z => op (fun x => f (z.1, x)) z.2 := by
  obtain ⟨L,h⟩ := h
  refine ⟨L.comp (FullJet.pre E (inr ℝ P X)), ?_⟩
  rintro f ⟨p,x⟩ hf
  let i : X → P × X := fun u => (p,u)
  have cd : ContDiffAt ℝ 2 (f ∘ i) x := hf.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  change op (f ∘ i) x = _
  rw [h cd, fullJet_pre (inr ℝ P X) _ hf]
  · rfl
  exact Eventually.of_forall fun t => (hasFDerivAt_const p t).prodMk (hasFDerivAt_id t)

lemma cd (h : ReadsJet op) {m : ℕ∞ω} (hf : ContDiffAt ℝ (m+2) f x) :
    ContDiffAt ℝ m (op f) x := by
  obtain ⟨L,h⟩ := h
  rw [show m+2 = m+1+1 by rw [add_assoc]; rfl] at hf
  have h₁ := hf.fderiv_right le_rfl
  have h₂ := h₁.fderiv_right le_rfl
  have c : ContDiffAt ℝ m (WJ.fullJet f) x :=
    (hf.of_le (le_self_add.trans le_self_add)).prodMk ((h₁.of_le le_self_add).prodMk h₂)
  refine (L.contDiff.comp_contDiffAt x c).congr_of_eventuallyEq ?_
  have hm : (2 : ℕ∞ω) ≤ m + 1 + 1 := by rw [add_assoc]; exact le_add_self
  exact ((hf.of_le hm).eventually (by decide)).mono fun _ => h

lemma jetAt (h : ReadsJet op) {b : Budget} {k : Hy ℕ} {A : Hy ℝ}
    {f : Hy (X → E)} {x : Hy X} (hf : JetAt b (k+2) A f x) :
    JetAt b k A (op f) x := by
  obtain ⟨L,h⟩ := h
  have h₁ : JetAt b (k+1) A (fderiv ℝ f) x := hf.fderiv
  have h₂ := h₁.fderiv
  have j : JetAt b k A (WJ.fullJet f) x :=
    (hf.of_le (.of_forall (Nat.le_add_right ..))).prodMk
      ((h₁.of_le (.of_forall (Nat.le_add_right ..))).prodMk h₂)
  refine (j.map L).congr ?_
  filter_upwards [hf.cd] with _ hf
  have hcd : ContDiffAt ℝ 2 f x := hf.of_le (by exact_mod_cast Nat.le_add_left 2 k)
  exact (hcd.eventually (by decide)).mono fun _ => h

lemma allJetAt (h : ReadsJet op) {b : Budget} {A : Hy ℝ}
    {f : Hy (X → E)} {x : Hy X} (hf : AllJetAt b A f x) :
    AllJetAt b A (op f) x :=
  fun k => h.jetAt (hf (k+2))

lemma congr (h : ReadsJet op) (hf : ContDiffAt ℝ 2 f x) (e : f =ᶠ[𝓝 x] g) :
    op f x = op g x := by
  obtain ⟨_,h⟩ := h
  rw [h hf, h (hf.congr_of_eventuallyEq e.symm), fullJet_congr e]

private lemma commute (hf : ContDiffAt ℝ 2 f x) (v : X) :
    fderiv ℝ (fderiv ℝ f) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x := by
  have h := ((apply ℝ E v).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt).fderiv
  exact DFunLike.ext _ _ fun w =>
    ((hf.isSymmSndFDerivAt (by simp)).eq v w).trans (DFunLike.congr_fun h.symm w)

lemma directional (h : ReadsJet op) (hf : ContDiffAt ℝ 3 f x) (v : X) :
    fderiv ℝ (op f) x v = op (fun y => fderiv ℝ f y v) x := by
  obtain ⟨L,h⟩ := h
  have h₂ := hf.of_le (m := 2) (by decide)
  have h₁ := hf.fderiv_right (m := 2) (by decide)
  have hg : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y v) x :=
    (apply ℝ E v).contDiff.comp_contDiffAt _ h₁
  have e : op f =ᶠ[𝓝 x] L ∘ WJ.fullJet f :=
    (h₂.eventually (by decide)).mono fun _ => h
  have hder := (hf.differentiableAt (by decide)).hasFDerivAt.prodMk
    ((h₁.differentiableAt (by decide)).hasFDerivAt.prodMk
     ((h₁.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt)
  have hd : (fun y => fderiv ℝ (fderiv ℝ f) y v) =ᶠ[𝓝 x]
      fderiv ℝ (fun y => fderiv ℝ f y v) :=
    (h₂.eventually (by decide)).mono fun _ h => commute h v
  rw [h hg, e.fderiv_eq]
  exact (DFunLike.congr_fun (L.hasFDerivAt.comp x hder).fderiv v).trans
    (congrArg L (Prod.ext rfl (Prod.ext hd.eq_of_nhds ((commute h₁ v).trans hd.fderiv_eq))))

private lemma param' (h : ReadsJet op) {f : ℝ × X → E} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f (s,x))
    (hg : (fun y => deriv (fun t => f (t,y)) s) =ᶠ[𝓝 x] g) :
    HasDerivAt (fun t => op (fun y => f (t,y)) x) (op g x) s := by
  let v : ℝ × X := (1,0)
  have hi (y : X) : HasDerivAt (fun t => (t,y)) v s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const _ _)
  have hd : ContDiffAt ℝ 2 (fun y => fderiv ℝ f (s,y) v) x :=
    ((apply ℝ E v).contDiff.comp_contDiffAt _ (hf.fderiv_right (by decide))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have e : (fun y => fderiv ℝ f (s,y) v) =ᶠ[𝓝 x] (fun y => deriv (fun t => f (t,y)) s) := by
    have c : ContinuousAt (fun y => (s,y)) x := continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [c.eventually (hf.eventually (by decide))] with y hy
    exact ((hy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hi y)).deriv.symm
  exact (((h.family.cd (m := 1) hf).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    s (hi x)).congr_deriv ((h.family.directional hf v).trans (h.congr hd (e.trans hg)))

/-- Differentiate in a parameter. -/
lemma param (h : ReadsJet op) {f : ℝ × X → E} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f (s,x)) :
    HasDerivAt (fun t => op (fun y => f (t,y)) x)
      (op (fun y => deriv (fun t => f (t,y)) s) x) s :=
  h.param' hf .rfl

lemma variation (h : ReadsJet op)
    {f : ℝ → X → E} {s : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (s,x))
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f t y) (g y) s) :
    HasDerivAt (fun t => op (f t) x) (op g x) s :=
  h.param' hf (hg.mono fun _ h => h.deriv)

end ReadsJet

namespace ReadsJet

lemma value : ReadsJet (fun (f : X → E) x => f x) :=
  ⟨fst .., fun _ => rfl⟩

lemma first (u : X) : ReadsJet (fun (f : X → E) x => fderiv ℝ f x u) := by
  let ev : (X →L[ℝ] E) →L[ℝ] E := apply ℝ E u
  exact ⟨ev.comp ((fst ..).comp (snd ..)), fun _ => rfl⟩

lemma second (u v : X) :
    ReadsJet (fun (f : X → E) x => fderiv ℝ (fun y => fderiv ℝ f y v) x u) := by
  let evo : (X →L[ℝ] E) →L[ℝ] E := apply ℝ E v
  let evi : (X →L[ℝ] X →L[ℝ] E) →L[ℝ] X →L[ℝ] E := apply ℝ _ u
  refine ⟨(evo.comp evi).comp ((snd ..).comp (snd ..)), ?_⟩
  intro f x hf
  exact DFunLike.congr_fun (evo.hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt).fderiv u

lemma prod {op : (X → E) → X → F} {oq : (X → E) → X → Y}
    (h : ReadsJet op) (k : ReadsJet oq) :
    ReadsJet (fun f x => (op f x, oq f x)) := by
  obtain ⟨L,h⟩ := h
  obtain ⟨M,k⟩ := k
  exact ⟨L.prod M, fun hf => Prod.ext (h hf) (k hf)⟩

lemma pi {ι : Type*} [Fintype ι] {op : ι → (X → E) → X → F}
    (h : ∀ i, ReadsJet (op i)) :
    ReadsJet (fun f x i => op i f x) := by
  choose L h using h
  exact ⟨ContinuousLinearMap.pi L, fun hf => funext fun i => h i hf⟩

end ReadsJet

/-! ## The bounded operations -/

open ReadsJet in
lemma reads_j2 : ReadsJet (j2 (E := E)) := by
  exact prod (prod value (pi fun i => first (Pi.single i 1)))
    (pi fun i => pi fun j => second (Pi.single i 1) (Pi.single j 1))

open ReadsJet in
lemma reads_jCov : ReadsJet jCov := by
  exact prod (pi fun i => first (Pi.single i 1))
    (pi fun i => pi fun j => second (Pi.single i 1) (Pi.single j 1))

open ReadsJet in
lemma reads_jFast : ReadsJet (jFast (E := E)) := by
  let s (i : Fin 4) := ((Pi.single i 1 : V 4), (0 : ℝ))
  let t : V 4 × ℝ := (0,1)
  exact prod
    (prod (prod value (pi fun i => first (s i))) (pi fun i => pi fun j => second (s i) (s j)))
    (prod (prod (first t) (pi fun i => second (s i) t)) (second t t))

/-! ## Fast and covector jet algebra -/

section

variable {f g : V 4 × ℝ → E} {z : V 4 × ℝ}

lemma dTheta_congr (h : f =ᶠ[𝓝 z] g) : dTheta f =ᶠ[𝓝 z] dTheta g :=
  h.fderiv.mono fun _ hd => DFunLike.congr_fun hd _

lemma dSpace_congr (h : f =ᶠ[𝓝 z] g) (i) : dSpace i f =ᶠ[𝓝 z] dSpace i g :=
  h.fderiv.mono fun _ hd => DFunLike.congr_fun hd _

lemma jFast_congr (h : f =ᶠ[𝓝 z] g) : jFast f z = jFast g z :=
  Prod.ext
    (Prod.ext
      (Prod.ext h.eq_of_nhds (funext fun i => (dSpace_congr h i).eq_of_nhds))
      (funext fun i => funext fun j => (dSpace_congr (dSpace_congr h j) i).eq_of_nhds))
    (Prod.ext
      (Prod.ext (dTheta_congr h).eq_of_nhds
        (funext fun i => (dSpace_congr (dTheta_congr h) i).eq_of_nhds))
      (dTheta_congr (dTheta_congr h)).eq_of_nhds)

lemma dTheta_smul (c : ℝ) (f : V 4 × ℝ → E) : dTheta (c • f) = c • dTheta f := by
  funext z
  rw [dTheta, fderiv_const_smul_field]
  rfl

lemma dSpace_smul (i : Fin 4) (c : ℝ) (f : V 4 × ℝ → E) :
    dSpace i (c • f) = c • dSpace i f := by
  funext z
  rw [dSpace, fderiv_const_smul_field]
  rfl

lemma jFast_smul (c : ℝ) (f : V 4 × ℝ → E) (z : V 4 × ℝ) :
    jFast (c • f) z = c • jFast f z := by
  simp only [jFast, dTheta_smul, dSpace_smul]
  rfl

lemma jFast_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    jFast (f+g) z = jFast f z + jFast g z := reads_jFast.add hf hg

lemma jFast_sub (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    jFast (f-g) z = jFast f z - jFast g z := reads_jFast.sub hf hg

lemma jFast_zero (z : V 4 × ℝ) : jFast (0 : V 4 × ℝ → E) z = 0 := reads_jFast.zero z

end

section

variable {φ ψ : V 4 → ℝ} {x : V 4}

lemma jCov_congr (h : φ =ᶠ[𝓝 x] ψ) : jCov φ x = jCov ψ x :=
  congrArg (fun j : Jet2 ℝ => (j.1.2,j.2)) (j2_congr h)

lemma jCov_smul (c : ℝ) (φ : V 4 → ℝ) (x : V 4) : jCov (c • φ) x = c • jCov φ x := by
  have h (i : Fin 4) (f : V 4 → ℝ) : pd i (c • f) = c • pd i f := by
    funext y
    rw [pd, fderiv_const_smul_field]
    rfl
  unfold jCov grad hess
  simp only [h]
  rfl

lemma jCov_add (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    jCov (φ+ψ) x = jCov φ x + jCov ψ x := reads_jCov.add hφ hψ

lemma jCov_sub (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    jCov (φ-ψ) x = jCov φ x - jCov ψ x := reads_jCov.sub hφ hψ

lemma jCov_zero (x : V 4) : jCov 0 x = 0 := reads_jCov.zero x

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ
