module

public import OAI.Analysis.AsymptoticField.ChartIntegration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAndSupportConstructions
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse.Linker

open Analysis.AsymptoticField MovingDomain Set ProbeBudget
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
variable [Scale]

/-!
## Weak sources in physical coordinates

If `m=n+div r` is given via its compact negative representation,
pairing kernels with `m` may be done on `n, r`. Used for smooth
kernel bills and, with coordinate functions, torque.
-/

section
structure Weak (m n : AsymptoticVector3 → 𝓡) (r : AsymptoticVector3 → AsymptoticVector3) : Prop where
  eq : m = n + cdiv univ r
  regN : Regular n
  regR : Regular r
  suppN : BoundedSupport n
  suppR : BoundedSupport r

namespace Weak

variable {m n : AsymptoticVector3 → 𝓡} {r : AsymptoticVector3 → AsymptoticVector3}
variable (h : Weak m n r)
include h

lemma regDiv : Regular (cdiv univ r) := h.regR.cdiv uniqueDiffOn_univ

lemma suppDiv : BoundedSupport (cdiv univ r) := h.suppR.cdiv _

lemma pair {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {ψ : AsymptoticVector3 → E} (hg : Regular ψ) :
    spaceIntegral (fun x => m x • ψ x) =
      spaceIntegral (fun x => n x • ψ x) -
        ∑ j, spaceIntegral (fun x => r x j • dirDerivWithin univ (asymptoticUnitVec j) ψ x) := by
  have inN : Spaceable (fun x => n x • ψ x) :=
    ⟨(h.regN.smul hg).ni, h.suppN.smul_right ψ⟩
  have inD : Spaceable (fun x => cdiv univ r x • ψ x) :=
    ⟨(h.regDiv.smul hg).ni, h.suppDiv.smul_right ψ⟩
  rw [h.eq]
  simp only [Pi.add_apply, add_smul]
  rw [spaceIntegral_add inN inD, sub_eq_add_neg]
  refine congrArg (_ + ·) ?_
  simp only [cdiv, Finset.sum_smul]
  rw [spaceIntegral_sum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [spaceIntegral_smul_dirDerivWithin (h.regR.apply j) hg (.inl (h.suppR.apply j)), neg_neg]
    refine congrArg spaceIntegral (funext fun x => ?_)
    rw [(h.regR.cdr uniqueDiffOn_univ (mem_univ x)).dirDerivWithin_apply]
  · intro j _
    exact ⟨(((h.regR.cd uniqueDiffOn_univ (asymptoticUnitVec j)).apply j).smul hg).ni,
      ((h.suppR.cdWithin univ (asymptoticUnitVec j)).apply j).smul_right ψ⟩

lemma mean : spaceIntegral m = spaceIntegral n := by
  simpa [smul_eq_mul, dirDerivWithin_const, spaceIntegral_zero] using h.pair (.const (1 : 𝓡))

lemma moment (i : Fin 3) :
    spaceIntegral (fun x => m x * x i) =
      spaceIntegral (fun x => n x * x i) - spaceIntegral (fun x => r x i) := by
  have cd_pos (j) (x : AsymptoticVector3) : dirDerivWithin univ (asymptoticUnitVec j)
    (fun x : AsymptoticVector3 => x i) x = asymptoticUnitVec j i := by
    exact (HasRegularDerivAlongAt.id.apply i).eqn
  have hp := h.pair (RegularOn.id.apply i)
  simp only [smul_eq_mul, cd_pos] at hp
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hp
  · simpa [asymptoticUnitVec] using hp
  · exact fun j _ hj => by simp [asymptoticUnitVec, hj.symm, spaceIntegral_zero]

end Weak

end

/-!
## Compact parcels

Sources supported in `d.body`. This section needs no ledger estimates.
-/

section
variable [Params]

variable {E : Type} [NormedAddCommGroup E]

/-- `put`, slice in the active yard; zero off physical workspace. -/
def send (d : ProbeBudget) (f : ST → E) (t : 𝓡) : AsymptoticVector3 → E :=
  MovingDomain.put d.omega (MovingDomain.freeze d.Y t) (MovingDomain.freeze f t)

variable {d : ProbeBudget} {f g : ST → E} {t : 𝓡} {x : AsymptoticVector3}

lemma send_apply (c : d.Climate) (ht : t ∈ d.days) (hx : x ∈ d.omega) :
    send d f t (d.Y (t, x)) = f (t, x) :=
  (c.yard_place ht).put_apply hx

omit [Params] in
lemma send_off (hx : x ∉ MovingDomain.freeze d.Y t '' d.omega) : send d f t x = 0 :=
  MovingDomain.put_off hx

lemma send_congr (c : d.Climate) (ht : t ∈ d.days) (he : EqOn f g d.yard) :
    send d f t = send d g t :=
  (c.yard_place ht).put_congr (eqOn_refl _ _) fun _ hx => he ⟨ht, hx⟩

lemma send_zero (c : d.Climate) (ht : t ∈ d.days)
    (he : ∀ x ∈ d.omega, f (t, x) = 0) : send d f t = 0 :=
  (c.yard_place ht).put_unique (fun _ hx => (he _ hx).symm) fun _ _ => rfl

lemma send_early (c : d.Climate) (ht : t ∈ d.days) {K : Set AsymptoticVector3}
    (hi : MovingDomain.Inside d.yard (d.late ×ˢ K) f) (hl : t ∉ d.late) : send d f t = 0 :=
  send_zero c ht fun _ hx => hi.eq_zero ⟨ht, hx⟩ fun h => hl h.1

lemma send_support (c : d.Climate) (ht : t ∈ d.days) {I : Set 𝓡} {K : Set AsymptoticVector3}
    (hi : MovingDomain.Inside d.yard (I ×ˢ K) f) :
    Function.support (send d f t) ⊆ MovingDomain.freeze d.Y t '' K :=
  fun _ hn => (c.yard_place ht).inside_put
    (f := MovingDomain.freeze f t) (fun _ hx he => (hi ⟨ht, hx⟩ he).2) (mem_univ _) hn

section
omit [Params]

lemma send_add : send d (fun p => f p + g p) t = send d f t + send d g t :=
  MovingDomain.put_add

lemma send_coord {v : Vec} (i) :
    send d (fun p => v p i) t = fun x => send d v t x i :=
  funext fun _ => MovingDomain.put_map (fun z : AsymptoticVector3 => z i) rfl

end

variable [NormedSpace 𝓡 E] {E₀ : ℕ → Type} [Model E E₀]

/-- Regular, supported in the body. -/
structure Parcel (d : ProbeBudget) (f : ST → E) : Prop where
  reg : RegularOn f d.yard
  inside : MovingDomain.Inside d.yard (d.days ×ˢ d.body) f

namespace Parcel

lemma make (hr : RegularOn f d.yard) (hi : MovingDomain.Inside d.yard d.floor f) :
    Parcel d f :=
  ⟨hr, fun _ hp hn => ⟨hp.1, (hi hp hn).2⟩⟩

lemma compact (hf : Parcel d f) (ht : t ∈ d.days) :
    MovingDomain.Inside d.omega d.body (MovingDomain.freeze f t) :=
  fun _ hx hn => (hf.inside ⟨ht, hx⟩ hn).2

lemma slice (hf : Parcel d f) (ht : t ∈ d.days) :
    RegularOn (MovingDomain.freeze f t) d.omega :=
  hf.reg.holdLeft ht

variable [ModelVectorSpace E E₀]

lemma sent (hf : Parcel d f) (c : d.Climate) (ht : t ∈ d.days) :
    Regular (send d f t) :=
  (c.yard_place ht).regular_put c.body_inset (hf.slice ht) (hf.compact ht)

lemma spaceable (hf : Parcel d f) (c : d.Climate) (ht : t ∈ d.days) :
    Spaceable (send d f t) :=
  (c.yard_place ht).spaceable_put c.body_inset (hf.slice ht).ni (hf.compact ht)

lemma total (hf : Parcel d f) (c : d.Climate) (ht : t ∈ d.days) :
    spaceIntegral (send d f t) = d.total f t :=
  (c.yard_place ht).spaceIntegral_put c.body_inset (hf.slice ht).ni (hf.compact ht)

/-- Take a linear image through the integral. -/
lemma view [FiniteDimensional 𝓡 E]
    {F F₀} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]
    (hf : Parcel d f) (c : d.Climate) (ht : t ∈ d.days) (L : E →ₗ[𝓡] F) :
    spaceIntegral (send d (fun p => L (f p)) t) = L (d.total f t) := by
  rw [← hf.total c ht]
  refine Eq.trans ?_ (spaceIntegral_clm (hf.spaceable c ht) L.toContinuousLinearMap)
  exact congrArg spaceIntegral (funext fun _ => MovingDomain.put_map _ (map_zero L))

lemma coord {v : Vec} (hv : Parcel d v) (i) : Parcel d fun p => v p i :=
  ⟨hv.reg.apply i, hv.inside.of_imp fun _ _ he =>
    congrArg (fun z : AsymptoticVector3 => z i) he⟩

lemma row {S : Stress} (hv : Parcel d S) (i) : Parcel d fun p => S p i :=
  ⟨hv.reg.rowApply i, hv.inside.of_imp fun _ _ he =>
    congrArg (fun z : AsymptoticMatrix3 => z i) he⟩

lemma send_div {v : Vec} (hv : Parcel d v) (c : d.Climate) (ht : t ∈ d.days) :
    send d (MovingDomain.divY d.Y v) t = cdiv univ (send d v t) := by
  rw [send, MovingDomain.freeze_divY]
  exact ((c.yard_place ht).cdiv_put c.body_inset (hv.slice ht) (hv.compact ht)).symm

end Parcel

lemma weak {m n : ST → 𝓡} {r : Vec} (c : d.Climate) (hn : Parcel d n)
    (hr : Parcel d r) (he : EqOn m (n + MovingDomain.divY d.Y r) d.yard)
    (ht : t ∈ d.days) : Weak (send d m t) (send d n t) (send d r t) := by
  refine ⟨?_, hn.sent c ht, hr.sent c ht, (hn.spaceable c ht).supp,
    (hr.spaceable c ht).supp⟩
  rw [send_congr c ht he, ← hr.send_div c ht]
  exact send_add

end

/-!
## Pricing cargo

Operator of order `-m`, applied physically and evaluated on the motion.
If source and dot are paid, so are result and dot.
-/

section Cargo

variable [Params] {d : ProbeBudget} (c : d.Climate)
  {k : Rate} (e : d.Edition k) {r A : ℝ}
include c

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : ST → E}
  {F : Type} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}

lemma pull_eq : EqOn (fun p => T (send d f p.1) (d.Y p)) (MovingDomain.pullOp T d.yard d.Y f)
    d.yard := by
  intro p hp
  change T _ _ = T (MovingDomain.denPush (MovingDomain.fibre d.yard p.1)
    (MovingDomain.freeze d.Y p.1) (MovingDomain.freeze f p.1)) (d.Y p)
  rw [yard_fibre hp.1, (c.yard_place hp.1).denPush_eq]
  rfl

variable {E₀ : ℕ → Type} [Model E E₀]

lemma Parcel.lading (hf : Parcel d f) : MovingDomain.Lading d.days d.yard f :=
  c.yard_inlage.lading hf.reg hf.inside

variable [HarmonicTransfer.FarApart]
  [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {F₀ : ℕ → Type} [Model F F₀] [ModelVectorSpace F F₀] [FiniteDimensional 𝓡 F]
  {m : ℕ}
include e

omit [FiniteDimensional 𝓡 E] in
lemma cargo_post (hr : 1 ≤ r) (hf : Parcel d f)
    (hp : Post (d.press k) (1, 0) r f A) (h : MovingDomain.CargoOp m T) :
    Post (d.press k) (1, 0) r (fun p => T (send d f p.1) (d.Y p)) (d.tier.G ^ (m + 1) * A) := by
  have y := c.edition_passage e m
  have ha := h.lineExtensionBound_pull y (hf.lading c) hp.loan
  have hb := h.lineExtensionBound_dot y (hf.lading c) hp.loan hp.dot c.lips
  apply Post.congr _ y.ok.open_dom (pull_eq c)
  rw [pow_succ]
  have hg := y.nonneg
  refine Post.make y.ok.sheet (ha.mono (by ratify d.tier [hp.nonneg, hg])) ?_
  exact hb.mono (by ratify d.tier [hr, hp.nonneg, hg])

end Cargo

/-!
## Smooth pairings

Kernels on two physical points (target, source) with a time parameter.
-/

section
variable [Params]

abbrev Kernel (E : Type) := 𝓡 × AsymptoticVector3 × AsymptoticVector3 → E
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Smooth physical pairing. -/
def pair (d : ProbeBudget) (k : Kernel E) (f : ST → 𝓡) (t : 𝓡) (y : AsymptoticVector3) : E :=
  spaceIntegral fun x => send d f t x • k (t, y, x)

variable {d : ProbeBudget} {k : Kernel E} {f : ST → 𝓡} {t : 𝓡}

lemma pair_label (c : d.Climate) (hf : Parcel d f) (ht : t ∈ d.days) (y : AsymptoticVector3)
    (hr : Regular (fun x => k (t, y, x))) :
    pair d k f t y =
      spaceIntegral (d.omega.indicator (fun x => f (t, x) • k (t, y, d.Y (t, x)))) := by
  have H := c.yard_place ht
  refine Eq.trans ?_ (H.spaceIntegral_put c.body_inset ?_ ?_)
  · refine congrArg spaceIntegral (H.put_unique ?_ ?_).symm
    · intro x hx
      rw [send_apply c ht hx]
    · intro x hx
      rw [send_off hx, zero_smul]
  · exact (hf.slice ht).ni.smul (hr.ni.comp H.reg.ni fun _ _ => mem_univ _)
  · exact (hf.compact ht).of_imp fun x _ (he : f (t, x) = 0) => by rw [he, zero_smul]

omit [ModelVectorSpace E E₀] in
lemma row_regular (hr : RegularOn k (d.days ×ˢ univ)) (ht : t ∈ d.days) (y : AsymptoticVector3) :
    Regular (fun x => k (t, y, x)) :=
  hr.comp ((RegularOn.const t).prod ((RegularOn.const y).prod .id)) fun _ _ => ⟨ht, mem_univ _⟩

omit [ModelVectorSpace E E₀] in
private lemma kernel_at (c : d.Climate) (hr : RegularOn k (d.days ×ˢ univ))
    (ht : t ∈ d.days) (y x : AsymptoticVector3) : RegularAt k (t, y, x) :=
  hr.regAt ((c.open_days.isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)

lemma pair_weak {n : ST → 𝓡} {r : Vec} (c : d.Climate) (ht : t ∈ d.days)
    (h : Weak (send d f t) (send d n t) (send d r t)) (hr : RegularOn k (d.days ×ˢ univ)) (y) :
    pair d k f t y =
      pair d k n t y - ∑ j, pair d (dirDerivWithin univ (0, 0, asymptoticUnitVec j) k)
        (fun p => r p j) t y := by
  refine (h.pair (row_regular hr ht y)).trans ?_
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
  unfold pair
  rw [send_coord]
  refine congrArg spaceIntegral (funext fun x => congrArg (_ • ·) ?_)
  rw [(kernel_at c hr ht y x).holdLeft.dirDerivWithin_right,
    (kernel_at c hr ht y x).dirDerivWithin_right]

lemma dirDerivWithin_pair (c : d.Climate) (hf : Parcel d f) (hr : RegularOn k (d.days ×ˢ univ))
    (ht : t ∈ d.days) (y v : AsymptoticVector3) :
    HasRegularDerivAlongAt y v (pair d k f t) (pair d (dirDerivWithin univ (0, v, 0) k) f t y) := by
  have s : Moments.Source (send d f t) :=
    ⟨hf.sent c ht, (hf.spaceable c ht).supp⟩
  obtain ⟨reg, eq⟩ := s.apply_kernel (K := fun y x => k (t, y, x)) (hr.holdLeft ht)
  refine ⟨reg.regAt Filter.univ_mem, (eq y v).trans ?_⟩
  refine congrArg spaceIntegral (funext fun x => congrArg (_ • ·) ?_)
  rw [(kernel_at c hr ht y x).holdLeft.dirDerivWithin_left,
    (kernel_at c hr ht y x).dirDerivWithin_right]

end

/-!
## Moment bookkeeping

`moment` is defined in physical variables (position index comes first).
With `m=n+div r` it is also a regular-label integral with no derivatives
on `n, r`. A skew rebate can therefore be obtained by integrating the skew
part in time, without paying derivatives. Here we also compute effects on
mean and torque.
-/

section
variable [Params]

open Moments

/-- Spatial moment. -/
def moment (d : ProbeBudget) (m : Vec) (t : 𝓡) (i j : Fin 3) :=
  spaceIntegral fun x => x i * send d m t x j

/-- Desired skew rebate density. -/
def due (d : ProbeBudget) (m : Vec) (t : 𝓡) : AsymptoticMatrix3 :=
  Matrix.of fun i j => (2 : 𝓡)⁻¹ * (moment d m t j i - moment d m t i j)

variable {d : ProbeBudget} {m n : Vec} {r : Stress} {t : 𝓡}

omit [Params] in
lemma due_skew : (due d m t)ᵀ = -due d m t := by
  ext i j
  simp only [due, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  ring

omit [Params] in
lemma due_zero (h : send d m t = 0) : due d m t = 0 := by
  ext i j
  simp [due, moment, h]

variable (c : d.Climate) (ht : t ∈ d.days)
include c ht

private lemma torque (hm : Parcel d m)
    (hs : ∀ i j, moment d m t i j = moment d m t j i) : ZeroTorque (send d m t) := by
  have hb := hm.spaceable c ht
  have h i j : Spaceable (fun x => x i * send d m t x j) :=
    ⟨(NearlyInternalOn.id.apply i).mul (hb.ni.apply j), (hb.supp.apply j).mul_left _⟩
  exact fun i j => (spaceIntegral_sub (h i j) (h j i)).trans (sub_eq_zero.mpr (hs i j))

omit [Params] c ht in
private lemma moment_alt (i j) : moment d m t i j =
    spaceIntegral (fun x => send d (fun p => m p j) t x * x i) := by
  rw [send_coord]
  exact congrArg spaceIntegral (funext fun _ => mul_comm _ _)

lemma moment_total (hm : Parcel d m) (i j) :
    moment d m t i j = d.total (fun p => m p j * d.Y p i) t :=
  (moment_alt i j).trans
    (pair_label (k := fun p => p.2.2 i) c (hm.coord j) ht 0 (RegularOn.id.apply i))

private lemma mass_coord (hm : Parcel d m) (i) :
    spaceIntegral (send d (fun p => m p i) t) = d.total m t i :=
  hm.view c ht (LinearMap.proj i)

section Effects
variable (hn : Parcel d n) (hr : Parcel d r)
  (he : EqOn m (n + MovingDomain.sdivY d.Y r) d.yard)
include hn hr he

private lemma weak_coord (i) :
    Weak (send d (fun p => m p i) t) (send d (fun p => n p i) t)
      (send d (fun p => r p i) t) :=
  weak c (hn.coord i) (hr.row i) (fun _ hp => congrFun (he hp) i) ht

lemma effect_mean (hm : Parcel d m) :
    d.total m t = d.total n t := by
  ext i
  rw [← mass_coord c ht hm, ← mass_coord c ht hn]
  exact (weak_coord c ht hn hr he i).mean

lemma effect_moment (i j) :
    moment d m t i j = moment d n t i j - d.total r t j i := by
  rw [moment_alt, moment_alt, (weak_coord c ht hn hr he j).moment i,
    ← send_coord (v := fun p => r p j)]
  exact congrArg (_ - ·) (hr.view c ht (Matrix.entryLinearMap _ _ j i))

end Effects

lemma balanced_torque {r' : Stress} (hm : Parcel d m) (hn : Parcel d n)
    (hr : Parcel d r) (hr' : Parcel d r') (he : EqOn m (n + MovingDomain.sdivY d.Y r) d.yard)
    (hs : ∀ p ∈ d.yard, (r p - r' p).IsSymm)
    (hd : d.total r' t = due d n t) :
    ZeroTorque (send d m t) := by
  refine torque c ht hm fun i j => ?_
  rw [effect_moment c ht hn hr he i j, effect_moment c ht hn hr he j i]
  let L : AsymptoticMatrix3 →ₗ[𝓡] 𝓡 := Matrix.entryLinearMap _ _ i j - Matrix.entryLinearMap _ _ j i
  have hs' : L (d.total r t) = L (d.total r' t) := by
    rw [← hr.view c ht, ← hr'.view c ht]
    exact congrArg spaceIntegral (send_congr c ht fun p hp =>
      sub_eq_sub_iff_sub_eq_sub.mpr ((hs p hp).apply j i))
  simp only [hd, L, LinearMap.sub_apply, Matrix.entryLinearMap_apply, due,
    Matrix.of_apply] at hs'
  linear_combination hs'

end

/-!
## Negative representations

Scalar versions of the weak letter data, with adjustable rate
for use also against stress (whose time derivative need not be paid).
-/

section
variable [Params]

variable {d : ProbeBudget} {k : Rate} {r A : ℝ}

def Negative (d : ProbeBudget) (k : Rate) (r : ℝ) (f : ST → 𝓡) (A : ℝ) : Prop :=
  ∃ n v, Parcel d n ∧ Parcel d v ∧
    EqOn f (n + MovingDomain.divY d.Y v) d.yard ∧
    Post (d.press k) (1, 0) r n A ∧ Post (d.press k) (1, 0) r v A

lemma Negative.nonneg {f} (h : Negative d k r f A) : 0 ≤ A :=
  let ⟨_, _, _, _, _, hn, _⟩ := h; hn.nonneg

variable {core : Set AsymptoticVector3} {m : Vec}
variable (c : d.Climate)

variable [HarmonicTransfer.FarApart]
include c

lemma pack_parcel {E E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    [FiniteDimensional 𝓡 E] {f : ST → E}
    (hc : core ⊆ d.body) {I : Set 𝓡}
    (h : MovingDomain.LineExtensionBound d.journal f A)
      (hi : MovingDomain.Inside d.yard (I ×ˢ core) f) :
    Parcel d f :=
  ⟨h.reg c.journal_ok.sheet, fun _ hp ne => ⟨hp.1, hc (hi hp ne).2⟩⟩

lemma parcel_letter (h : d.Letter core m A) (hc : core ⊆ d.body) : Parcel d m :=
  pack_parcel c hc h.loan h.inside

lemma negative_letter (h : d.Letter core m A) (hc : core ⊆ d.body) (i) :
    Negative d d.L.cap d.tier.flick (fun p => m p i) A := by
  obtain ⟨n, T, he, hn, hT, hi, hj⟩ := h.weak
  have a := pack_parcel c hc hn.loan hi
  have b := pack_parcel c hc hT.loan hj
  exact ⟨_, _, a.coord i, b.row i, fun _ hp => congrFun (he hp) i, hn.apply i, hT.rowApply i⟩

lemma negative_stress {T} (h : Parcel d T) (ht : MovingDomain.LineExtensionBound d.magazine T 1) :
    ∃ r, 1 ≤ r ∧ ∀ i,
      Negative d d.paid.cap r (fun p => MovingDomain.sdivY d.Y T p i) 1 := by
  obtain ⟨A, ha⟩ := ht.filed.cd c.magazine_ok.sheet (1, 0)
  refine ⟨max 1 A, le_max_left .., fun i =>
    ⟨0, _, ⟨.const _, .zero⟩, h.row i, ?_, Post.zero.mono zero_le_one, ?_⟩⟩
  · rw [zero_add]; exact eqOn_refl _ _
  · exact (Post.make c.magazine_ok.sheet ht
      (ha.mono (by rw [mul_one]; exact le_max_right ..))).rowApply i

end

end PressureFeedback.StressInverse.Linker

end

end OAI.MathematicalPhysics.NavierStokes
