module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Dot

/-!
# Dots on jets

Here we prove the prolongation rule used to calculate effects of the
beat probes. See Md3–5.

The setting is an infinite-dimensional input (say a metric m). A dot D
is a derivation on finite-dimensional observables of m. When those have
extra parameters on the side (say, F m : X → Y), we can consider

* dot of the finite jet of F at a point x : X (always finite-dim X, Y).

We liken this to a variation of F itself, through the given order.
We say it is f : X → Y if it equals the jet of f:

* `D.Jet n F f x`.

This supports the expected calculations with variations. In particular:

* `Dot.exists_jet` – existence of representatives.
* `Dot.Jet.fderiv` – commutation with differentiation (demoting order).
* `Dot.Jet.comp` – full substitution rule.
* `Dot.Jet.congr_line` – restriction to supported variations.

In order zero we can use the simpler `D.Has F v` for F not depending on
extra parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {M X Y Z : Type}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {m : M} {x : X} {n i : ℕ} {F : M → X → Y} {f : X → Y}

-- As in FastInstances, but for FiniteDimensional inference as well.

namespace FastFinite

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

scoped instance (priority := 1001) : FiniteDimensional ℝ (X →L[ℝ] Y) := by infer_instance
scoped instance (priority := 1001) : FiniteDimensional ℝ (X × Y) := by infer_instance
scoped instance (priority := 1001) : FiniteDimensional ℝ ℝ := by infer_instance
scoped instance (priority := 1001) {ι : Type} [Fintype ι] :
    FiniteDimensional ℝ (ι → X) := by infer_instance

end FastFinite

open scoped FastFinite

scoped instance finiteJet [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] :
    FiniteDimensional ℝ (X [×i]→L[ℝ] Y) := by
  induction i with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.toLinearEquiv.finiteDimensional
  | succ i ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => X) Y).symm.toLinearEquiv.finiteDimensional

/-! ### Smoothness with parameter -/

/-- Jointly Cⁿ in parameter and argument at (m, x). -/
abbrev Joint (n : ℕ) (F : M → X → Y) (m : M) (x : X) : Prop :=
  ContDiffAt ℝ n (fun p : M × X => F p.1 p.2) (m, x)

namespace Joint

lemma trim (h : Joint n F m x) (hi : i ≤ n) : Joint i F m x :=
  h.of_le (by exact_mod_cast hi)

lemma ev (h : Joint n F m x) : ∀ᶠ p : M × X in 𝓝 (m, x), Joint n F p.1 p.2 :=
  h.eventually (by simp)

lemma ev_param (h : Joint n F m x) : ∀ᶠ a in 𝓝 m, Joint n F a x :=
  (continuousAt_id.prodMk_nhds continuousAt_const).eventually h.ev

lemma baseline (h : Joint n F m x) : ContDiffAt ℝ n (F m) x :=
  h.comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma param (h : Joint n F m x) : ContDiffAt ℝ n (fun a => F a x) m :=
  h.comp m (contDiffAt_id.prodMk contDiffAt_const)

lemma fixed (h : ContDiffAt ℝ n f x) : Joint n (fun _ => f) m x :=
  h.comp _ contDiffAt_snd

lemma pull {u : Z → M} {v : Z → X} {z : Z}
    (h : Joint n F m x)
    (hu : ContDiffAt ℝ n u z) (hv : ContDiffAt ℝ n v z) (hm : u z = m) (hx : v z = x) :
    ContDiffAt ℝ n (fun w => F (u w) (v w)) z := by
  subst m x
  exact h.comp (f := fun w => (u w, v w)) z (hu.prodMk hv)

lemma jointComp {G : M → Y → Z} (hg : Joint n G m (F m x)) (hf : Joint n F m x) :
    Joint n (fun a b => G a (F a b)) m x :=
  hg.pull contDiffAt_fst hf rfl rfl

lemma fd (h : Joint (n + 1) F m x) : Joint n (fun a => fderiv ℝ (F a)) m x :=
  ContDiffAt.fderiv (f := fun p : M × X => F p.1)
    (h.comp ((m, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd (by simp)

lemma iter {k : ℕ} (h : Joint k F m x) (hi : i + n ≤ k) :
    Joint n (fun a => iteratedFDeriv ℝ i (F a)) m x := by
  induction i generalizing Y k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff.contDiffAt.comp _
      (h.trim (by omega))
  | succ i ih =>
    have h' := ih (fd (n := i + n) (h.trim (by omega))) le_rfl
    let e := (continuousMultilinearCurryRightEquiv' ℝ i X Y).symm
    have : (fun a => iteratedFDeriv ℝ (i + 1) (F a)) =
        fun a b => e (iteratedFDeriv ℝ i (fderiv ℝ (F a)) b) :=
      funext fun _ => funext fun _ => iteratedFDeriv_succ_eq_comp_right
    rw [this]
    exact e.contDiff.contDiffAt.comp _ h'

end Joint

namespace Dot

/-! ### Order zero -/

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

/-- Dot value, with regularity. -/
structure Has (D : Dot m) (u : M → X) (v : X) : Prop where
  cd : ContDiffAt ℝ 2 u m
  eq : D.on u = v

variable {D : Dot m}

namespace Has

variable {u u' : M → X} {v v' : X}

lemma unique (h : D.Has u v) (h' : D.Has u v') : v = v' :=
  h.eq.symm.trans h'.eq

lemma const (v : X) : D.Has (fun _ => v) 0 :=
  ⟨contDiffAt_const, D.const v⟩

lemma congr (h : D.Has u v) (hu : u' =ᶠ[𝓝 m] u) : D.Has u' v :=
  ⟨h.cd.congr_of_eventuallyEq hu, (D.congr hu).trans h.eq⟩

lemma congr_line (h : D.Has u v) {S : Submodule ℝ M} (hS : D.In S)
    (h' : ContDiffAt ℝ 2 u' m)
    (hu : ∀ w ∈ S, ∀ᶠ t : ℝ in 𝓝 0, u' (m + t • w) = u (m + t • w)) :
    D.Has u' v :=
  ⟨h', (D.congr_line hS h' h.cd hu).trans h.eq⟩

lemma prodMk (h : D.Has u v) {u' : M → Y} {v' : Y} (h' : D.Has u' v') :
    D.Has (fun a => (u a, u' a)) (v, v') :=
  ⟨h.cd.prodMk h'.cd, by rw [D.prodMk h.cd h'.cd, h.eq, h'.eq]⟩

lemma chain (h : D.Has u v) (hF : Joint 2 F m (u m)) {v' : Y}
    (hv : D.Has (fun a => F a (u m)) v') :
    D.Has (fun a => F a (u a)) (v' + fderiv ℝ (F m) (u m) v) :=
  ⟨hF.pull contDiffAt_id h.cd rfl rfl, by rw [D.chain h.cd hF, h.eq, hv.eq]⟩

lemma post (h : D.Has u v) (hf : ContDiffAt ℝ 2 f (u m)) :
    D.Has (fun a => f (u a)) (fderiv ℝ f (u m) v) :=
  ⟨hf.comp m h.cd, by rw [D.post h.cd hf, h.eq]⟩

/-- Dot chain rule via ordinary tangent. -/
lemma via (h : D.Has u v) (hf : ContDiffAt ℝ 2 f (u m)) {w : Y} {c : ℝ → X}
    (hc : c 0 = u m) (hv : HasDerivAt c v 0) (hw : HasDerivAt (fun t => f (c t)) w 0) :
    D.Has (fun a => f (u a)) w := by
  have he := ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hv hc.symm).unique hw
  rw [← he]
  exact h.post hf

lemma clm (L : X →L[ℝ] Y) (h : D.Has u v) :
    D.Has (fun a => L (u a)) (L v) :=
  ⟨L.contDiff.contDiffAt.comp m h.cd, by rw [D.clm L h.cd, h.eq]⟩

lemma fst {u : M → X × Y} {v : X × Y} (h : D.Has u v) :
    D.Has (fun a => (u a).1) v.1 :=
  h.clm (ContinuousLinearMap.fst ..)

lemma snd {u : M → X × Y} {v : X × Y} (h : D.Has u v) :
    D.Has (fun a => (u a).2) v.2 :=
  h.clm (ContinuousLinearMap.snd ..)

lemma add (h : D.Has u v) (h' : D.Has u' v') :
    D.Has (fun a => u a + u' a) (v + v') :=
  (h.prodMk h').clm (ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..)

lemma neg (h : D.Has u v) : D.Has (fun a => -u a) (-v) :=
  h.clm (-ContinuousLinearMap.id ℝ X)

lemma sub (h : D.Has u v) (h' : D.Has u' v') :
    D.Has (fun a => u a - u' a) (v - v') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma bil (L : X →L[ℝ] Y →L[ℝ] Z) {u' : M → Y} {v' : Y}
    (h : D.Has u v) (h' : D.Has u' v') :
    D.Has (fun a => L (u a) (u' a)) (L (u m) v' + L v (u' m)) := by
  have hb := L.isBoundedBilinearMap
  have he := (h.prodMk h').post hb.contDiff.contDiffAt
  rw [(hb.hasFDerivAt _).fderiv, hb.deriv_apply] at he
  exact he

lemma smul {u : M → ℝ} {v : ℝ} (h : D.Has u v) (h' : D.Has u' v') :
    D.Has (fun a => u a • u' a) (u m • v' + v • u' m) :=
  h.bil (ContinuousLinearMap.lsmul ℝ ℝ) h'

lemma mul {u u' : M → ℝ} {v v' : ℝ} (h : D.Has u v) (h' : D.Has u' v') :
    D.Has (fun a => u a * u' a) (u m * v' + v * u' m) :=
  h.smul h'

lemma clm_apply {u : M → X →L[ℝ] Y} {v : X →L[ℝ] Y} (h : D.Has u v) (h' : D.Has u' v') :
    D.Has (fun a => u a (u' a)) (u m v' + v (u' m)) :=
  h.bil (ContinuousLinearMap.id ℝ _) h'

lemma pi {ι : Type} [Fintype ι] {K : ι → Type}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)]
    [∀ i, FiniteDimensional ℝ (K i)]
    {u : M → ∀ i, K i} {v : ∀ i, K i}
    (h : ∀ i, D.Has (fun a => u a i) (v i)) :
    D.Has u v := by
  have hd : ContDiffAt ℝ 2 u m := contDiffAt_pi.mpr (fun i => (h i).cd)
  have hu : D.Has u (D.on u) := ⟨hd, rfl⟩
  exact ⟨hd, funext fun i => (hu.clm (ContinuousLinearMap.proj i)).unique (h i)⟩

end Has

lemma has (D : Dot m) {u : M → X} (h : ContDiffAt ℝ 2 u m) : D.Has u (D.on u) :=
  ⟨h, rfl⟩

lemma Has.mem {u : M → X} {v : X} (h : D.Has u v) {S : Submodule ℝ X}
    (hu : ∀ᶠ a in 𝓝 m, u a ∈ S) : v ∈ S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),
    Submodule.mem_dualCoannihilator]
  intro l hl
  apply (h.clm l.toContinuousLinearMap).unique
  apply (Has.const 0).congr
  exact hu.mono fun _ ha => (Submodule.mem_dualAnnihilator _).mp hl _ ha

/-! ### Prolongation -/

/-- Dot on a jet, represented by another function (to the same order). -/
structure Jet (D : Dot m) (n : ℕ) (F : M → X → Y) (f : X → Y) (x : X) : Prop where
  left : Joint (n + 2) F m x
  right : ContDiffAt ℝ n f x
  eq (i : ℕ) (hi : i ≤ n) : D.on (fun a => iteratedFDeriv ℝ i (F a) x) = iteratedFDeriv ℝ i f x

namespace Jet

variable {F' : M → X → Y} {f' : X → Y}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private lemma obs (h : Joint (n + 2) F m x) (hi : i ≤ n) :
    ContDiffAt ℝ 2 (fun a => iteratedFDeriv ℝ i (F a) x) m :=
  (h.iter (show i + 2 ≤ n + 2 by omega)).param

lemma has_iter (h : D.Jet n F f x) (hi : i ≤ n) :
    D.Has (fun a => iteratedFDeriv ℝ i (F a) x) (iteratedFDeriv ℝ i f x) :=
  ⟨obs h.left hi, h.eq i hi⟩

lemma of_le (h : D.Jet n F f x) (hi : i ≤ n) :
    D.Jet i F f x :=
  ⟨h.left.trim (by omega), h.right.of_le (by exact_mod_cast hi),
    fun _ hj => h.eq _ (hj.trans hi)⟩

lemma trans (h : D.Jet n F f x) (h' : EqJet n f f' x) : D.Jet n F f' x :=
  ⟨h.left, h'.right, fun _ hi => (h.eq _ hi).trans (h'.eq _ hi)⟩

lemma unique (h : D.Jet n F f x) (h' : D.Jet n F f' x) : EqJet n f f' x :=
  ⟨h.right, h'.right, fun _ hi => (h.eq _ hi).symm.trans (h'.eq _ hi)⟩

lemma congr_right (h : D.Jet n F f x) (h' : f' =ᶠ[𝓝 x] f) : D.Jet n F f' x :=
  h.trans (.of_eventuallyEq h.right h'.symm)

lemma congr_left (h : D.Jet n F f x)
    (he : ∀ᶠ p : M × X in 𝓝 (m, x), F' p.1 p.2 = F p.1 p.2) : D.Jet n F' f x := by
  refine ⟨h.left.congr_of_eventuallyEq he, h.right, fun i hi => ?_⟩
  refine (D.congr ?_).trans (h.eq i hi)
  rw [nhds_prod_eq] at he
  have he' : ∀ᶠ a in 𝓝 m, F' a =ᶠ[𝓝 x] F a := he.curry
  exact he'.mono fun _ ha => (ha.iteratedFDeriv ℝ i).self_of_nhds

lemma congr_line (h : D.Jet n F f x) {S : Submodule ℝ M} (hS : D.In S)
    (h' : Joint (n + 2) F' m x)
    (he : ∀ w ∈ S, ∀ᶠ t : ℝ in 𝓝 0, F' (m + t • w) =ᶠ[𝓝 x] F (m + t • w)) :
    D.Jet n F' f x :=
  ⟨h', h.right, fun i hi => ((h.has_iter hi).congr_line hS (obs h' hi) fun w hw =>
    (he w hw).mono fun _ ht => (ht.iteratedFDeriv ℝ i).self_of_nhds).eq⟩

/-! ### Order reduction -/

private lemma iso {u : M → X} {v : X} (e : X ≃ₗᵢ[ℝ] Y) :
    D.Has (fun a => e (u a)) (e v) ↔ D.Has u v := by
  refine ⟨fun h => ?_, fun h => h.clm e.toContinuousLinearEquiv.toContinuousLinearMap⟩
  have hh : D.Has (fun a => e.symm (e (u a))) (e.symm (e v)) :=
    h.clm e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hh

private lemma iterZero :
    D.Has (fun a => iteratedFDeriv ℝ 0 (F a) x) (iteratedFDeriv ℝ 0 f x) ↔
    D.Has (fun a => F a x) (f x) := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  exact iso _

private lemma iterSucc :
    D.Has (fun a => iteratedFDeriv ℝ (i + 1) (F a) x) (iteratedFDeriv ℝ (i + 1) f x) ↔
    D.Has (fun a => iteratedFDeriv ℝ i (fderiv ℝ (F a)) x)
      (iteratedFDeriv ℝ i (fderiv ℝ f) x) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact iso _

lemma value (h : D.Jet n F f x) : D.Has (fun a => F a x) (f x) :=
  iterZero.mp (h.has_iter (Nat.zero_le _))

lemma of_zero (h : Joint 2 F m x) (hf : ContDiffAt ℝ 0 f x)
    (hv : D.Has (fun a => F a x) (f x)) : D.Jet 0 F f x :=
  ⟨h, hf, fun _ hi => (Nat.eq_zero_of_le_zero hi).symm ▸ (iterZero.mpr hv).eq⟩

protected lemma fderiv (h : D.Jet (n + 1) F f x) :
    D.Jet n (fun a => fderiv ℝ (F a)) (fderiv ℝ f) x :=
  ⟨h.left.fd, h.right.fderiv_right (by simp),
    fun _ hi => (iterSucc.mp (h.has_iter (Nat.succ_le_succ hi))).eq⟩

lemma of_succ (h : Joint (n + 3) F m x) (hf : ContDiffAt ℝ (n + 1 : ℕ) f x)
    (hv : D.Has (fun a => F a x) (f x))
    (hd : D.Jet n (fun a => fderiv ℝ (F a)) (fderiv ℝ f) x) :
    D.Jet (n + 1) F f x := by
  refine ⟨h, hf, fun i hi => ?_⟩
  cases i with
  | zero => exact (iterZero.mpr hv).eq
  | succ i => exact (iterSucc.mpr (hd.has_iter (Nat.le_of_succ_le_succ hi))).eq

/-! ### Substitution -/

lemma fixed (hf : ContDiffAt ℝ (n + 2 : ℕ) f x) :
    D.Jet n (fun _ => f) (fun _ => 0) x :=
  ⟨Joint.fixed hf, contDiffAt_const, fun i _ => by
    rw [D.const]
    simp⟩

lemma prodMk {G : M → X → Z} {g : X → Z} (h : D.Jet n F f x) (h' : D.Jet n G g x) :
    D.Jet n (fun a b => (F a b, G a b)) (fun b => (f b, g b)) x := by
  refine ⟨h.left.prodMk h'.left, h.right.prodMk h'.right, fun i hi => ?_⟩
  rw [iteratedFDeriv_prodMk h.right h'.right (by exact_mod_cast hi)]
  refine Has.eq (((iso (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => X) Y Z)).mpr
    ((h.has_iter hi).prodMk (h'.has_iter hi))).congr ?_)
  filter_upwards [h.left.ev_param, h'.left.ev_param] with a ha ha'
  exact iteratedFDeriv_prodMk ha.baseline ha'.baseline
    (by exact_mod_cast (show i ≤ n + 2 by omega))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
private lemma commute {A : X → Y} {g B : Y → Z}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x)
    (hB : ContDiffAt ℝ 2 B (A x)) (hg : DifferentiableAt ℝ g (A x)) :
    fderiv ℝ (fun b => g (A b) + fderiv ℝ B (A b) (f b)) x =
      0 + fderiv ℝ (fun p : (Y →L[ℝ] Z) × (X →L[ℝ] Y) => p.1.comp p.2)
        (fderiv ℝ B (A x), fderiv ℝ A x)
        (fderiv ℝ g (A x) + fderiv ℝ (fderiv ℝ B) (A x) (f x), fderiv ℝ f x) := by
  have hB' := ((hB.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h := (hg.hasFDerivAt.comp x hA.hasFDerivAt).add
    ((hB'.comp x hA.hasFDerivAt).clm_apply hf.hasFDerivAt)
  let L := ContinuousLinearMap.compL ℝ X Y Z
  have hb := L.isBoundedBilinearMap
  rw [show (fun p : (Y →L[ℝ] Z) × (X →L[ℝ] Y) => p.1.comp p.2) =
    fun p => L p.1 p.2 from rfl, (hb.hasFDerivAt _).fderiv, hb.deriv_apply, zero_add]
  apply h.fderiv.trans
  ext v
  simp [L]
  rw [hB.isSymmSndFDerivAt (by simp) _ (f x)]
  exact add_left_comm ..

variable {G : M → Y → Z} {g : Y → Z}

/-- Substitution. The proof inducts on jet order, using commutation of dot
with d, and expressing the next derivative by substitutions on the preceding
level (including bilinear substitution to compose two linear maps). -/
lemma comp (hg : D.Jet n G g (F m x)) (hf : D.Jet n F f x) :
    D.Jet n (fun a b => G a (F a b))
      (fun b => g (F m b) + fderiv ℝ (G m) (F m b) (f b)) x := by
  induction n using Nat.strong_induction_on generalizing Y Z with | _ n ih =>
  have h := hg.left.jointComp hf.left
  have ha : ContDiffAt ℝ n (F m) x := (hf.left.trim (by omega)).baseline
  have hb : ContDiffAt ℝ n (fderiv ℝ (G m)) (F m x) :=
    (hg.left.fd.trim (by omega)).baseline
  have hd := (hg.right.comp x ha).add ((hb.comp x ha).clm_apply hf.right)
  have hv := hf.value.chain (hg.left.trim (by omega)) hg.value
  cases n with
  | zero => exact of_zero h hd hv
  | succ n =>
    refine of_succ h hd hv ?_
    have h₁ := ih n (Nat.lt_succ_self n) hg.fderiv (hf.of_le (Nat.le_succ n))
    let C (p : (Y →L[ℝ] Z) × (X →L[ℝ] Y)) := p.1.comp p.2
    have hC : ContDiff ℝ (n + 2 : ℕ) C := contDiff_fst.clm_comp contDiff_snd
    have h₂ := ih n (Nat.lt_succ_self n) (fixed hC.contDiffAt) (h₁.prodMk hf.fderiv)
    refine (h₂.congr_left ?_).congr_right ?_
    · have ht := (contDiffAt_fst.prodMk hf.left).continuousAt
      filter_upwards [hf.left.ev, ht.eventually hg.left.ev] with p hp hq
      exact fderiv_comp p.2 (hq.baseline.differentiableAt (by simp))
        (hp.baseline.differentiableAt (by simp))
    · have hh : Joint 2 G m (F m x) := hg.left.trim (by omega)
      filter_upwards [ha.eventually (by simp), hf.right.eventually (by simp),
        ha.continuousAt.eventually (hh.baseline.eventually (by simp)),
        ha.continuousAt.eventually (hg.right.eventually (by simp))] with b hb hf' hq hg'
      exact commute (hb.differentiableAt (by simp)) (hf'.differentiableAt (by simp))
        hq (hg'.differentiableAt (by simp))

lemma comp_of_eq {y : Y} (hg : D.Jet n G g y) (hf : D.Jet n F f x) (he : F m x = y) :
    D.Jet n (fun a b => G a (F a b))
      (fun b => g (F m b) + fderiv ℝ (G m) (F m b) (f b)) x := by
  subst y
  exact hg.comp hf

lemma pre (hg : D.Jet n G g (f x)) (hf : ContDiffAt ℝ (n + 2 : ℕ) f x) :
    D.Jet n (fun a b => G a (f b)) (fun b => g (f b)) x := by
  simpa only [map_zero, add_zero] using hg.comp (fixed hf)

lemma post (hf : D.Jet n F f x) (hg : ContDiffAt ℝ (n + 2 : ℕ) g (F m x)) :
    D.Jet n (fun a b => g (F a b)) (fun b => fderiv ℝ g (F m b) (f b)) x := by
  simpa only [zero_add] using (fixed hg).comp hf

lemma clm (L : Y →L[ℝ] Z) (h : D.Jet n F f x) :
    D.Jet n (fun a b => L (F a b)) (fun b => L (f b)) x := by
  simpa only [L.hasFDerivAt.fderiv] using h.post L.contDiff.contDiffAt

lemma fst {F : M → X → Y × Z} {f : X → Y × Z} (h : D.Jet n F f x) :
    D.Jet n (fun a b => (F a b).1) (fun b => (f b).1) x :=
  h.clm (ContinuousLinearMap.fst ..)

lemma snd {F : M → X → Y × Z} {f : X → Y × Z} (h : D.Jet n F f x) :
    D.Jet n (fun a b => (F a b).2) (fun b => (f b).2) x :=
  h.clm (ContinuousLinearMap.snd ..)

lemma add (h : D.Jet n F f x) (h' : D.Jet n F' f' x) :
    D.Jet n (fun a b => F a b + F' a b) (fun b => f b + f' b) x :=
  (h.prodMk h').clm (ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..)

lemma neg (h : D.Jet n F f x) :
    D.Jet n (fun a b => -F a b) (fun b => -f b) x :=
  h.clm (-ContinuousLinearMap.id ℝ Y)

lemma sub (h : D.Jet n F f x) (h' : D.Jet n F' f' x) :
    D.Jet n (fun a b => F a b - F' a b) (fun b => f b - f' b) x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma bil {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : M → X → Z} {g : X → Z} (L : Y →L[ℝ] Z →L[ℝ] W)
    (h : D.Jet n F f x) (h' : D.Jet n G g x) :
    D.Jet n (fun a b => L (F a b) (G a b)) (fun b => L (F m b) (g b) + L (f b) (G m b)) x := by
  have hb := L.isBoundedBilinearMap
  apply ((h.prodMk h').post hb.contDiff.contDiffAt).congr_right
  exact Eventually.of_forall fun _ => by dsimp only; rw [(hb.hasFDerivAt _).fderiv, hb.deriv_apply]

lemma smul {F : M → X → ℝ} {f : X → ℝ} (h : D.Jet n F f x) (h' : D.Jet n F' f' x) :
    D.Jet n (fun a b => F a b • F' a b) (fun b => F m b • f' b + f b • F' m b) x :=
  h.bil (ContinuousLinearMap.lsmul ℝ ℝ) h'

lemma clm_apply {F : M → X → Y →L[ℝ] Z} {f : X → Y →L[ℝ] Z}
    (h : D.Jet n F f x) (h' : D.Jet n F' f' x) :
    D.Jet n (fun a b => F a b (F' a b)) (fun b => F m b (f' b) + f b (F' m b)) x :=
  h.bil (ContinuousLinearMap.id ℝ _) h'

open Taylor

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : M → (ι → ℝ) → Y} {f : (ι → ℝ) → Y}

lemma has_coeff (h : D.Jet n F f 0) {s : Multiset ι} (hs : s.card ≤ n) :
    D.Has (fun a => coeff (F a) s) (coeff f s) := by
  induction s using Quotient.inductionOn with | _ l =>
  have hl : l.length ≤ n := hs
  change D.Has (fun a => coeff (F a) l) (coeff f l)
  rw [coeff_coe (h.of_le hl).right, pds_eq_iteratedFDeriv (h.of_le hl).right]
  let L : ((ι → ℝ) [×l.length]→L[ℝ] Y) →L[ℝ] Y :=
    (ContinuousLinearMap.id ℝ ((ι → ℝ) [×l.length]→L[ℝ] Y)).flipMultilinear
      (fun k => Pi.single (l.get k) 1)
  apply ((h.has_iter hl).clm L).congr
  filter_upwards [h.left.ev_param] with a ha
  have hd := (ha.trim (show l.length ≤ n + 2 by omega)).baseline
  rw [coeff_coe hd, pds_eq_iteratedFDeriv hd]
  rfl

end Jet

/-! ### Existence

Attainable jets form a linear space. The dot output for the jet observation
lies in that same space by the order-zero calculus.
-/

private noncomputable def attainable (n : ℕ) (x : X) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (∀ i : Fin (n + 1), X [×i.val]→L[ℝ] Y) where
  carrier := {p | ∃ f : X → Y, ContDiffAt ℝ n f x ∧
    ∀ i : Fin (n + 1), iteratedFDeriv ℝ i f x = p i}
  zero_mem' := ⟨fun _ => 0, contDiffAt_const, fun _ => by simp⟩
  add_mem' := by
    rintro p q ⟨f, hf, hp⟩ ⟨g, hg, hq⟩
    refine ⟨f + g, hf.add hg, fun i => ?_⟩
    have hi : (i.val : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    rw [iteratedFDeriv_add_apply (hf.of_le hi) (hg.of_le hi), hp, hq]; rfl
  smul_mem' := by
    rintro a p ⟨f, hf, hp⟩
    refine ⟨a • f, contDiffAt_const.smul hf, fun i => ?_⟩
    have hi : (i.val : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    rw [iteratedFDeriv_const_smul_apply (hf.of_le hi), hp]; rfl

lemma exists_jet (D : Dot m) (h : Joint (n + 2) F m x) : ∃ f, D.Jet n F f x := by
  have hv : D.Has
      (fun a (i : Fin (n + 1)) => iteratedFDeriv ℝ i (F a) x)
      (fun i => D.on (fun a => iteratedFDeriv ℝ i (F a) x)) :=
    Has.pi fun i => D.has (Jet.obs h (Nat.le_of_lt_succ i.isLt))
  obtain ⟨f, hf, hp⟩ := hv.mem (S := attainable n x Y) (h.ev_param.mono fun a ha =>
    ⟨F a, (ha.trim (by omega)).baseline, fun _ => rfl⟩)
  exact ⟨f, h, hf, fun i hi => (hp ⟨i, Nat.lt_succ_of_le hi⟩).symm⟩

end Dot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
