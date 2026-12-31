module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.SharpDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Filter
open scoped ContDiff

set_option maxSynthPendingDepth 3

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {H K L : E → ℝ} {m : ℕ∞ω}

namespace Sharp

variable {P : E → Bivec E}

theorem IsPoissonAt.skew (hp : IsPoissonAt P x) : IsSkew (P x) :=
  hp.eventually_skew.self_of_nhds

theorem IsPoissonAt.congr {Q : E → Bivec E} (hp : IsPoissonAt P x)
    (he : P =ᶠ[𝓝 x] Q) : IsPoissonAt Q x where
  diff := hp.diff.congr_of_eventuallyEq he.symm
  eventually_skew := (hp.eventually_skew.and he).mono fun _ ⟨h, h'⟩ => h' ▸ h
  cyclic a b c := by
    rw [← he.fderiv_eq, ← he.self_of_nhds]
    exact hp.cyclic a b c

theorem IsSkew.self {A : Bivec E} (ha : IsSkew A) (a : Lin E ℝ) : a (A a) = 0 :=
  eq_zero_of_neg_eq (ha a a).symm

theorem isPoissonAt_const {A : Bivec E} (ha : IsSkew A) (x : E) :
    IsPoissonAt (fun _ => A) x where
  diff := differentiableAt_const _
  eventually_skew := Eventually.of_forall fun _ => ha
  cyclic _ _ _ := by simp only [fderiv_const_apply, zero_apply, map_zero, add_zero]

/-! ### Hamiltonian vector fields and brackets -/

theorem poisson_skew (hs : IsSkew (P x)) (H K : E → ℝ) :
    poisson P H K x = -poisson P K H x :=
  hs _ _

theorem ham_clm (P : E → Bivec E) (a : Lin E ℝ) (x : E) :
    ham P a x = P x a :=
  congrArg (P x) a.fderiv

theorem poisson_clm (P : E → Bivec E) (a : Lin E ℝ) (H : E → ℝ) (x : E) :
    poisson P a H x = a (ham P H x) := by
  rw [poisson, a.fderiv]

theorem poisson_congr {H' K' : E → ℝ} (he : H =ᶠ[𝓝 x] H') (he' : K =ᶠ[𝓝 x] K') :
    poisson P H K x = poisson P H' K' x := by
  unfold poisson ham
  rw [he.fderiv_eq, he'.fderiv_eq]

theorem differentiableAt_ham (hp : DifferentiableAt ℝ P x) (hh : ContDiffAt ℝ 2 H x) :
    DifferentiableAt ℝ (ham P H) x :=
  hp.clm_apply (diff₂ hh)

theorem differentiableAt_poisson (hp : DifferentiableAt ℝ P x)
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) :
    DifferentiableAt ℝ (poisson P H K) x :=
  (diff₂ hh).clm_apply (differentiableAt_ham hp hk)

theorem fderiv_ham (hp : DifferentiableAt ℝ P x) (hh : ContDiffAt ℝ 2 H x) (u : E) :
    fderiv ℝ (ham P H) x u =
      fderiv ℝ P x u (fderiv ℝ H x) + P x (fderiv ℝ (fderiv ℝ H) x u) :=
  fderiv_eval hp (diff₂ hh) u

private theorem double (hp : DifferentiableAt ℝ P x) (hs : IsSkew (P x))
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) (L : E → ℝ) :
    poisson P (poisson P H K) L x =
      fderiv ℝ (fderiv ℝ H) x (ham P L x) (ham P K x) +
      (fderiv ℝ H x (fderiv ℝ P x (ham P L x) (fderiv ℝ K x)) +
      -fderiv ℝ (fderiv ℝ K) x (ham P H x) (ham P L x)) := by
  refine (fderiv_eval (diff₂ hh) (differentiableAt_ham hp hk) _).trans ?_
  rw [fderiv_ham hp hk, map_add, hs (fderiv ℝ H x), symm₂ hk (ham P H x)]
  rfl

theorem IsPoissonAt.jacobi (hp : IsPoissonAt P x)
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) (hl : ContDiffAt ℝ 2 L x) :
    poisson P (poisson P H K) L x + poisson P (poisson P K L) H x +
      poisson P (poisson P L H) K x = 0 := by
  rw [double hp.diff hp.skew hh hk, double hp.diff hp.skew hk hl, double hp.diff hp.skew hl hh]
  apply cancel
  exact hp.cyclic ..
where
  cancel {r s t a b c : ℝ} (h : r + s + t = 0) :
      a + (r + -b) + (b + (s + -c)) + (c + (t + -a)) = 0 := by
    linear_combination h

private theorem double_left (hp : DifferentiableAt ℝ P x) (a : Lin E ℝ)
    (hh : ContDiffAt ℝ 2 H x) (K : E → ℝ) :
    poisson P (poisson P a H) K x = a (fderiv ℝ (ham P H) x (ham P K x)) := by
  have he : poisson P a H = a ∘ ham P H := funext (poisson_clm P a H)
  rw [poisson, he, fderiv_comp x a.differentiableAt (differentiableAt_ham hp hh),
    a.fderiv, comp_apply]

private theorem double_clm (hp : DifferentiableAt ℝ P x) (a b c : Lin E ℝ) :
    poisson P (poisson P a b) c x = a (fderiv ℝ P x (P x c) b) := by
  rw [double_left hp a b.contDiff.contDiffAt, funext (ham_clm P b), ham_clm,
    fderiv_eval_const hp]

theorem isPoissonAt_of_jacobi_clm (hp : DifferentiableAt ℝ P x)
    (hs : ∀ᶠ y in 𝓝 x, IsSkew (P y))
    (hj : ∀ a b c : Lin E ℝ,
      poisson P (poisson P a b) c x + poisson P (poisson P b c) a x +
        poisson P (poisson P c a) b x = 0) : IsPoissonAt P x where
  diff := hp
  eventually_skew := hs
  cyclic a b c := by simpa only [double_clm hp] using hj a b c

private theorem double_skew (hp : IsPoissonAt P x) (H K L : E → ℝ) :
    poisson P (poisson P H K) L x = -poisson P (poisson P K H) L x := by
  have he : poisson P H K =ᶠ[𝓝 x] -poisson P K H :=
    hp.eventually_skew.mono fun _ hs => poisson_skew hs H K
  rw [poisson, he.fderiv_eq, fderiv_neg, neg_apply, poisson]

theorem IsPoissonAt.jacobi' (hp : IsPoissonAt P x)
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) (hl : ContDiffAt ℝ 2 L x) :
    poisson P H (poisson P K L) x =
      poisson P (poisson P H K) L x - poisson P (poisson P H L) K x := by
  rw [poisson_skew hp.skew]
  have h := hp.jacobi hh hk hl
  rw [double_skew hp L H] at h
  linear_combination -h

theorem IsPoissonAt.ham_poisson (hp : IsPoissonAt P x)
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) :
    ham P (poisson P H K) x = VectorField.lieBracket ℝ (ham P K) (ham P H) x := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun a => ?_
  rw [← poisson_clm, hp.jacobi' a.contDiff.contDiffAt hh hk,
    double_left hp.diff a hh, double_left hp.diff a hk, ← map_sub]
  rfl

/-! ### Projection and pushforward -/

theorem IsSkew.push {A : Bivec E} (ha : IsSkew A) (f : Lin E F) : IsSkew (push A f) :=
  fun a b => ha (a.comp f) (b.comp f)

section
variable {Q : F → Bivec F} {f : E → F} {G J : F → ℝ}

theorem map_ham
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ G (f x))
    (hm : push (P x) (fderiv ℝ f x) = Q (f x)) :
    fderiv ℝ f x (ham P (G ∘ f) x) = ham Q G (f x) := by
  unfold ham
  rw [fderiv_comp x hg hf, ← hm, push_apply]

theorem poisson_comp
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ G (f x))
    (hj : DifferentiableAt ℝ J (f x)) (hm : push (P x) (fderiv ℝ f x) = Q (f x)) :
    poisson P (G ∘ f) (J ∘ f) x = poisson Q G J (f x) := by
  rw [poisson, fderiv_comp x hg hf, comp_apply, map_ham hf hj hm, poisson]

/-- Poisson property projects along a C² map if the tensors are related.
Even works for embeddings of lower dimension (e.g. a parameter slice). -/
theorem IsPoissonAt.projects (hp : IsPoissonAt P x) (hf : ContDiffAt ℝ 2 f x)
    (hq : DifferentiableAt ℝ Q (f x)) (hs : ∀ᶠ y in 𝓝 (f x), IsSkew (Q y))
    (hm : ∀ᶠ y in 𝓝 x, push (P y) (fderiv ℝ f y) = Q (f y)) :
    IsPoissonAt Q (f x) := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun _ h => h.differentiableAt two_ne_zero
  have hdouble (a b c : Lin F ℝ) :
      poisson Q (poisson Q a b) c (f x) =
      poisson P (poisson P (a ∘ f) (b ∘ f)) (c ∘ f) x := by
    have hab := differentiableAt_poisson hq a.contDiff.contDiffAt b.contDiff.contDiffAt
    rw [← poisson_comp hd.self_of_nhds hab c.differentiableAt hm.self_of_nhds]
    symm
    exact poisson_congr
      ((hd.and hm).mono fun _ h => poisson_comp h.1 a.differentiableAt b.differentiableAt h.2)
      (EventuallyEq.refl _ _)
  refine isPoissonAt_of_jacobi_clm hq hs fun a b c => ?_
  rw [hdouble, hdouble, hdouble]
  have hj (a : Lin F ℝ) : ContDiffAt ℝ 2 (a ∘ f) x :=
    a.contDiff.contDiffAt.comp x hf
  exact hp.jacobi (hj a) (hj b) (hj c)

end

section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E → Bivec F} {A : E → Lin F G}

theorem differentiableAt_push (hb : DifferentiableAt ℝ B x) (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => push (B y) (A y)) x :=
  ha.clm_comp <| hb.clm_comp <| (compL ℝ F G ℝ).flip.differentiableAt.comp x ha

theorem contDiffAt_push (hb : ContDiffAt ℝ m B x) (ha : ContDiffAt ℝ m A x) :
    ContDiffAt ℝ m (fun y => push (B y) (A y)) x :=
  ha.clm_comp <| hb.clm_comp <| (compL ℝ F G ℝ).flip.contDiff.contDiffAt.comp x ha

end

theorem IsPoissonAt.push {f : E → F} {g : F → E} {y : F}
    (hp : IsPoissonAt P (g y)) (hf : ContDiffAt ℝ 2 f (g y)) (hg : DifferentiableAt ℝ g y)
    (hl : ∀ᶠ z in 𝓝 (g y), g (f z) = z) (hr : f (g y) = y) :
    IsPoissonAt (fun z => push (P (g z)) (fderiv ℝ f (g z))) y := by
  rw [← hr]
  apply hp.projects hf
  · rw [hr]
    exact differentiableAt_push (hp.diff.comp y hg) ((diff₂ hf).comp y hg)
  · rw [hr]
    exact (hg.continuousAt.eventually hp.eventually_skew).mono fun _ h => h.push _
  · filter_upwards [hl] with z hz
    rw [hz]

/-! ### Products -/

theorem IsSkew.add {A B : Bivec E} (ha : IsSkew A) (hb : IsSkew B) :
    IsSkew (A + B) := by
  intro a b
  rw [add_apply, map_add, ha a b, hb a b, add_apply, map_add, neg_add]

theorem IsSkew.prod {A : Bivec E} {B : Bivec F} (ha : IsSkew A) (hb : IsSkew B) :
    IsSkew (prod A B) :=
  (ha.push _).add (hb.push _)

section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : E → Bivec F} {B : E → Bivec G}

theorem differentiableAt_prod (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => prod (A y) (B y)) x :=
  (differentiableAt_push ha (differentiableAt_const (inl ℝ F G))).add
    (differentiableAt_push hb (differentiableAt_const _))

theorem contDiffAt_prod (ha : ContDiffAt ℝ m A x) (hb : ContDiffAt ℝ m B x) :
    ContDiffAt ℝ m (fun y => prod (A y) (B y)) x :=
  (contDiffAt_push ha contDiffAt_const).add (contDiffAt_push hb contDiffAt_const)

end

section
variable {Q : F → Bivec F} {y : F}

private theorem IsPoissonAt.eval (hp : IsPoissonAt P x) (a : Lin E ℝ) :
    HasFDerivAt (fun z => P z a) ((fderiv ℝ P x).flip a) x :=
  (apply ℝ E a).hasFDerivAt.comp x hp.diff.hasFDerivAt

theorem IsPoissonAt.prod (hp : IsPoissonAt P x) (hq : IsPoissonAt Q y) :
    IsPoissonAt (fun z => prod (P z.1) (Q z.2)) (x, y) := by
  let R (z : E × F) := Sharp.prod (P z.1) (Q z.2)
  have hd : DifferentiableAt ℝ R (x, y) :=
    differentiableAt_prod (hp.diff.comp _ differentiableAt_fst)
      (hq.diff.comp _ differentiableAt_snd)
  change IsPoissonAt R _
  refine ⟨hd, ?_, ?_⟩
  · filter_upwards [continuousAt_fst.eventually hp.eventually_skew,
      continuousAt_snd.eventually hq.eventually_skew]
      with z hz hz' using hz.prod hz'
  let l (a : Lin (E × F) ℝ) := a.comp (inl ℝ E F)
  let r (a : Lin (E × F) ℝ) := a.comp (inr ℝ E F)
  have he (z : E × F) (a : Lin (E × F) ℝ) :
      R z a = (P z.1 (l a), Q z.2 (r a)) := prod_apply ..
  -- Differentiate componentwise to split the Jacobi tensor.
  have hs (a b c : Lin (E × F) ℝ) :
      a (fderiv ℝ R (x, y) (R (x, y) c) b) =
        l a (fderiv ℝ P x (P x (l c)) (l b)) +
        r a (fderiv ℝ Q y (Q y (r c)) (r b)) := by
    rw [← fderiv_eval_const hd, he _ c]
    have e : (fun z => R z b) = Prod.map (fun s => P s (l b)) (fun t => Q t (r b)) :=
      funext fun z => he z b
    have ha (s : E) (t : F) : l a s + r a t = a (s, t) := by
      change a (s, 0) + a (0, t) = _
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [e, ((hp.eval (l b)).prodMap (p := (x, y)) (hq.eval (r b))).fderiv, ha]
    rfl
  intro a b c
  rw [hs, hs, hs]
  exact cancel (hp.cyclic _ _ _) (hq.cyclic _ _ _)
where
  cancel {a b c d e f : ℝ} (h : a + b + c = 0) (k : d + e + f = 0) :
      (a + d) + (b + e) + (c + f) = 0 := by rw [add_add_add_comm a, add_add_add_comm, h, k, add_zero]

end

end Sharp

/-! ### Compatibility with symplectic forms -/

theorem IsSymp.sharp_isSkew [FiniteDimensional ℝ E] {β : Bil E} (hs : IsSymp β) :
    Sharp.IsSkew β.inverse := hs.inverse_skew

section
variable {Ω : E → Bil E} [FiniteDimensional ℝ E]

theorem IsClosedAt.isPoissonAt (ho : IsClosedAt Ω x) (hs : IsSymp (Ω x)) :
    Sharp.IsPoissonAt (fun y => (Ω y).inverse) x := by
  have := FiniteDimensional.complete ℝ E
  let P (y : E) := (Ω y).inverse
  have hd : DifferentiableAt ℝ P x :=
    differentiableAt_inverse ho.diff hs.isInvertible
  have he := ho.eventually_isSymp hs
  change Sharp.IsPoissonAt P _
  refine ⟨hd, he.mono (fun _ h => h.sharp_isSkew), ?_⟩
  have hj (a b : Lin E ℝ) (u : E) :
      a (fderiv ℝ P x u b) = fderiv ℝ Ω x u (P x b) (P x a) := by
    have ev : (fun y => Ω y (P y b)) =ᶠ[𝓝 x] (fun _ => b) :=
      he.mono fun _ h => h.apply_inverse b
    have h : fderiv ℝ (fun y => Ω y (P y b)) x u (P x a) = 0 := by
      rw [ev.fderiv_eq, fderiv_const_apply, zero_apply, zero_apply]
    have ha : Ω x (P x a) = a := hs.apply_inverse a
    rw [fderiv_eval ho.diff (hd.clm_apply (differentiableAt_const b)),
      fderiv_eval_const hd, add_apply, hs.skew, ha, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  intro a b c
  rw [hj, hj, hj, add_comm (fderiv ℝ Ω x (P x c) _ _)]
  exact ho.cyclic _ _ _

theorem IsClosedAt.jacobi (ho : IsClosedAt Ω x) (hs : IsSymp (Ω x))
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) (hl : ContDiffAt ℝ 2 L x) :
    poisson Ω (poisson Ω H K) L x + poisson Ω (poisson Ω K L) H x +
      poisson Ω (poisson Ω L H) K x = 0 :=
  (ho.isPoissonAt hs).jacobi hh hk hl

theorem IsClosedAt.ham_poisson (ho : IsClosedAt Ω x) (hs : IsSymp (Ω x))
    (hh : ContDiffAt ℝ 2 H x) (hk : ContDiffAt ℝ 2 K x) :
    ham Ω (poisson Ω H K) x = VectorField.lieBracket ℝ (ham Ω K) (ham Ω H) x :=
  (ho.isPoissonAt hs).ham_poisson hh hk

end

end OAI.MathematicalPhysics.NewtonianGravity.Symp
