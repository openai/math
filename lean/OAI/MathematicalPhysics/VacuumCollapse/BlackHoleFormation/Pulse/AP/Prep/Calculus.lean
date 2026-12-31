module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VIODE

/-!
# Calculus for characteristic preparation

Directional derivatives, their iterates, normal jets along coordinate
hypersurfaces, finite Taylor extension, and a line transport solver.
Including finite-order regularity and convergence jointly in parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open Set _root_.Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {D E F : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : D → E} {x : D} {j k n : ℕ}

@[expose] section

/-! ## Bookkeeping for finite differentiability orders and parameter dependence. -/

/-- Finite differentiability at a point. -/
abbrev CD (k : ℕ) (f : D → E) (x : D) : Prop := ContDiffAt ℝ k f x

lemma castBelow (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

namespace CD

lemma lower (h : CD k f x) (hj : j ≤ k) : CD j f x :=
  h.of_le (Nat.cast_le.mpr hj)

lemma da (h : CD k f x) (hk : 1 ≤ k) : DifferentiableAt ℝ f x :=
  h.differentiableAt ((zero_lt_one.trans_le (Nat.cast_le.mpr hk)).ne')

lemma diff (h : CD (k+1) f x) : DifferentiableAt ℝ f x :=
  h.da (Nat.succ_pos _)

lemma pred (h : CD (k+1) f x) : CD k f x :=
  h.lower (Nat.le_succ _)

lemma near (h : CD k f x) : ∀ᶠ x' in 𝓝 x, CD k f x' :=
  h.eventually (by simp)

lemma fd (h : CD (j+1) f x) : CD j (fderiv ℝ f) x :=
  h.fderiv_right le_rfl

end CD

/-- A family of problems approaching reference problems, parametrized
also by an ordinary Banach-space parameter varying near a base point.

The constructions below are all deterministic in the problem in `A`.
Working with general tests means we get convergence in families and
ordinary differentiability in a single problem (`Test.single`) by
the same arguments. -/
structure Test (A : Type) where
  Y : Type
  [group : NormedAddCommGroup Y]
  [space : NormedSpace ℝ Y]
  [complete : CompleteSpace Y]
  y : Y
  ι : Type
  l : Filter ι
  ref : Y → A
  seq : ι → Y → A

attribute [instance] Test.group Test.space Test.complete

section

variable {A : Type}

namespace Test

def base (T : Test A) : A := T.ref T.y

/-- Convergence at x for a field depending on the problem. -/
def At (T : Test A) (k : ℕ) (f : A → D → E) (x : D) : Prop :=
  TendsCAt k T.l
    (fun i z => f (T.seq i z.1) z.2) (fun z => f (T.ref z.1) z.2) (T.y, x)

def single (a : A) : Test A where
  Y := ℝ
  y := 0
  ι := Unit
  l := ⊤
  ref _ := a
  seq _ _ := a

end Test

variable {T : Test A} {f : A → D → E}

namespace Test.At

lemma tc (h : T.At k f x) :
    TendsCAt k T.l
      (fun i z => f (T.seq i z.1) z.2) (fun z => f (T.ref z.1) z.2) (T.y, x) := h

lemma cd (h : T.At k f x) : CD k (f T.base) x :=
  h.tc.contDiffAt.comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma lower (h : T.At k f x) (hj : j ≤ k) : T.At j f x :=
  h.tc.of_le (Nat.cast_le.mpr hj)

lemma pred (h : T.At (k+1) f x) : T.At k f x :=
  h.lower (Nat.le_succ _)

lemma fixed {f : D → E} (h : CD k f x) : T.At k (fun _ => f) x :=
  (h.comp (f := Prod.snd) (T.y, x) contDiffAt_snd).tendsCAt

lemma const {c : E} : T.At k (fun _ _ => c) x := fixed contDiffAt_const

lemma id : T.At k (fun _ p => p) x := fixed contDiffAt_id

@[elab_without_expected_type]
lemma post {g : E → F} (hf : T.At k f x) (hg : CD k g (f T.base x)) :
    T.At k (fun a p => g (f a p)) x := hf.tc.post hg

@[elab_without_expected_type]
lemma andThen {g : A → E → F} (hf : T.At k f x) (hg : T.At k g (f T.base x)) :
    T.At k (fun a p => g a (f a p)) x :=
  (tendsCAt_fst.prodMk hf.tc).andThen hg.tc

lemma pre {p : F} {v : F → D} (hf : T.At k f (v p)) (hv : CD k v p) :
    T.At k (fun a b => f a (v b)) p :=
  (fixed hv).andThen hf

lemma prod {g : A → D → F} (hf : T.At k f x) (hg : T.At k g x) :
    T.At k (fun a p => (f a p, g a p)) x :=
  hf.tc.prodMk hg.tc

lemma add {g : A → D → E} (hf : T.At k f x) (hg : T.At k g x) :
    T.At k (fun a p => f a p + g a p) x := hf.tc.add hg.tc

lemma neg (hf : T.At k f x) :
    T.At k (fun a p => -f a p) x := hf.tc.neg

lemma sub {g : A → D → E} (hf : T.At k f x) (hg : T.At k g x) :
    T.At k (fun a p => f a p - g a p) x := hf.tc.sub hg.tc

lemma smul {c : A → D → ℝ} (hc : T.At k c x) (hf : T.At k f x) :
    T.At k (fun a p => c a p • f a p) x := hc.tc.smul hf.tc

lemma map (hf : T.At k f x) (L : E →L[ℝ] F) :
    T.At k (fun a p => L (f a p)) x := hf.tc.clm L

lemma apply {L : A → D → E →L[ℝ] F} (hL : T.At k L x) (hf : T.At k f x) :
    T.At k (fun a p => L a p (f a p)) x := hL.tc.clm_apply hf.tc

lemma fd (hf : T.At (j+1) f x) :
    T.At j (fun a => fderiv ℝ (f a)) x :=
  hf.tc.fderiv2 le_rfl

end Test.At

lemma CD.single {a : A} (hf : CD k (f a) x) :
    (Test.single a).At k f x :=
  Test.At.fixed (T := Test.single a) hf

end

/-! ## Calculus of iterated directional derivatives. -/

/-- Directional derivative. -/
def dir (v : D) (f : D → E) (x : D) : E :=
  fderiv ℝ f x v

/-- Iterated directional derivative. -/
def dn (v : D) (n : ℕ) (f : D → E) : D → E :=
  (dir v)^[n] f

lemma dn_zero (v : D) (f : D → E) : dn v 0 f = f := rfl

lemma dn_one (v : D) (f : D → E) : dn v 1 f = dir v f := rfl

lemma dn_succ (v : D) (n : ℕ) (f : D → E) :
    dn v (n+1) f = dn v n (dir v f) := rfl

lemma dn_succ' (v : D) (n : ℕ) (f : D → E) :
    dn v (n+1) f = dir v (dn v n f) :=
  Function.iterate_succ_apply' _ _ _

namespace Test.At

variable {A : Type} {T : Test A} {u : A → D → E}

lemma dir (h : T.At (j+1) u x) (v : D) :
    T.At j (fun a => dir v (u a)) x :=
  h.fd.apply const

lemma dn (h : T.At k u x) (v : D) (hj : j+n ≤ k) :
    T.At j (fun a => dn v n (u a)) x := by
  induction n generalizing j with
  | zero => exact h.lower hj
  | succ n ih =>
    simp only [dn_succ']
    exact (ih (j := j+1) (by omega)).dir v

end Test.At

lemma CD.dir (h : CD (j+1) f x) (v : D) :
    CD j (dir v f) x :=
  h.fd.clm_apply contDiffAt_const

lemma CD.dn (h : CD k f x) (v : D) (hj : j+n ≤ k) :
    CD j (dn v n f) x :=
  ((Test.At.fixed (T := Test.single ()) h).dn v hj).cd

lemma CD.da_dn (h : CD (k+1) f x) (v : D) : DifferentiableAt ℝ (Prep.dn v k f) x :=
  (h.dn v (n := k) (j := 1) (by omega)).diff

lemma dn_zero_dir (n : ℕ) (f : D → E) (x : D) : dn 0 (n+1) f x = 0 := by
  rw [dn_succ', dir, map_zero]

lemma dir_congr (v : D) (he : f =ᶠ[𝓝 x] g) :
    dir v f =ᶠ[𝓝 x] dir v g :=
  he.fderiv (𝕜 := ℝ) |>.mono fun _ h => DFunLike.congr_fun h v

lemma dn_congr (v : D) (n : ℕ) (he : f =ᶠ[𝓝 x] g) :
    dn v n f =ᶠ[𝓝 x] dn v n g := by
  induction n with
  | zero => exact he
  | succ n ih => rw [dn_succ', dn_succ']; exact dir_congr v ih

lemma dn_congr_pt (v : D) (n : ℕ) (he : f =ᶠ[𝓝 x] g) :
    dn v n f x = dn v n g x :=
  (dn_congr v n he).self_of_nhds

lemma dn_zero_fun (v : D) (n : ℕ) :
    dn v n (fun _ => (0 : E)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dn_succ', ih]
    funext
    simp [dir]

lemma fd_of_affine_line {v : D} {w : E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ r : ℝ, f (x + r • v) = f x + r • w) :
    fderiv ℝ f x v = w := by
  apply (hf.hasFDerivAt.hasLineDerivAt v).unique
  rw [HasLineDerivAt, funext h]
  exact (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt.const_add _

lemma dir_chain (v : D) {h : E → F} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h (f x)) :
    dir v (fun p => h (f p)) x = fderiv ℝ h (f x) (dir v f x) :=
  DFunLike.congr_fun (fderiv_comp x hh hf) v

lemma dir_map (v : D) (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f x) :
    dir v (fun p => L (f p)) x = L (dir v f x) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

lemma dn_map (v : D) (L : E →L[ℝ] F) (hf : CD n f x) :
    dn v n (fun p => L (f p)) x = L (dn v n f x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [dn_succ, dn_succ, ← ih (hf.dir v)]
    exact dn_congr_pt v n (hf.near.mono fun _ h => dir_map v L h.diff)

lemma dn_prod (v : D) {g : D → F} (hf : CD n f x) (hg : CD n g x) :
    dn v n (fun p => (f p, g p)) x = (dn v n f x, dn v n g x) :=
  Prod.ext (dn_map v (.fst ..) (hf.prodMk hg)).symm
    (dn_map v (.snd ..) (hf.prodMk hg)).symm

lemma dn_add (v : D) (hf : CD n f x) (hg : CD n g x) :
    dn v n (fun p => f p + g p) x = dn v n f x + dn v n g x := by
  have h := dn_map v (.fst ℝ E E + .snd ..) (hf.prodMk hg)
  rw [dn_prod v hf hg] at h
  exact h

lemma dn_sub (v : D) (hf : CD n f x) (hg : CD n g x) :
    dn v n (fun p => f p - g p) x = dn v n f x - dn v n g x := by
  have h := dn_map v (.fst ℝ E E - .snd ..) (hf.prodMk hg)
  rw [dn_prod v hf hg] at h
  exact h

lemma dn_const_smul (v : D) (c : ℝ) (hf : CD n f x) :
    dn v n (fun p => c • f p) x = c • dn v n f x :=
  dn_map v (c • ContinuousLinearMap.id ℝ E) hf

lemma dir_fd (v : D) (hf : CD 2 f x) :
    dir v (fderiv ℝ f) x = fderiv ℝ (dir v f) x := by
  have hs := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)
  refine ContinuousLinearMap.ext fun w => (hs.eq v w).trans ?_
  exact (dir_map w (ContinuousLinearMap.apply ℝ E v) hf.fd.diff).symm

lemma dn_fd (v : D) (hf : CD (n+1) f x) :
    dn v n (fderiv ℝ f) x = fderiv ℝ (dn v n f) x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [dn_succ, dn_succ, ← ih (hf.dir v)]
    exact dn_congr_pt v n (hf.near.mono fun _ h => dir_fd v (h.lower (by omega)))

lemma dn_dir (v w : D) (hf : CD (n+1) f x) :
    dn v n (dir w f) x = dir w (dn v n f) x := by
  have h := dn_map v (ContinuousLinearMap.apply ℝ E w) hf.fd
  rw [dn_fd v hf] at h
  exact h

lemma dn_comm (v w : D) (hf : CD (j+n) f x) :
    dn v j (dn w n f) x = dn w n (dn v j f) x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [dn_succ w, dn_succ w, ih (hf.dir w)]
    exact dn_congr_pt w n (hf.near.mono fun _ h => dn_dir v w (h.lower (by omega)))

lemma dn_pre {h : D → E} {g : E → F} {v : D} {w : E}
    (hg : CD n g (h x)) (hh : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ h x' ∧ dir v h x' = w) :
    dn v n (fun p => g (h p)) x = dn w n g (h x) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [dn_succ, dn_succ, ← ih (hg.dir w)]
    have q := hh.self_of_nhds.1.continuousAt.eventually hg.near
    refine dn_congr_pt v n ((hh.and q).mono ?_)
    rintro y ⟨⟨hd, he⟩, q⟩
    rw [dir_chain v hd q.diff, he]
    rfl

/-! ### Top order chain rule for differences with matching lower jets

After one differentiation we have an expression in `(f, f')`.
Recurse with this higher dimensional input; at top order only
the vertical variation contributes. -/

private def push (h : E → F) (p : E × E) : F := fderiv ℝ h p.1 p.2

private lemma push_cd {h : E → F} {p : E × E} (hh : CD (n+1) h p.1) :
    CD n (push h) p :=
  (hh.fd.comp (f := Prod.fst) p contDiffAt_fst).clm_apply contDiffAt_snd

private lemma push_vertical {h : E → F} {y : E} (a b : E) (hh : CD 2 h y) :
    fderiv ℝ (push h) (y, a) (0, b) = fderiv ℝ h y b := by
  have hCD := push_cd (p := (y, a)) (n := 1) hh
  exact DFunLike.congr_fun ((fderiv_slice2 hCD.diff).symm.trans
    (fderiv ℝ h y).hasFDerivAt.fderiv) b

private lemma dn_push {h : E → F} (v : D) (hf : CD (n+1) f x)
    (hh : CD (n+1) h (f x)) :
    dn v (n+1) (fun p => h (f p)) x =
      dn v n (fun p => push h (f p, dir v f p)) x := by
  rw [dn_succ]
  refine dn_congr_pt v n ((hf.near.and (hf.continuousAt.eventually hh.near)).mono ?_)
  rintro y ⟨a, b⟩
  exact dir_chain v a.diff b.diff

/-- Comparing pure jets after postcomposition. If lower jets match,
the change of the top jet is given by linearization. -/
lemma dn_top {h : E → F} {v : D} (hf : CD (n+1) f x) (hg : CD (n+1) g x)
    (hh : CD (n+1) h (g x))
    (he : ∀ i ≤ n, dn v i f x = dn v i g x) :
    dn v (n+1) (fun p => h (f p)) x - dn v (n+1) (fun p => h (g p)) x =
      fderiv ℝ h (g x) (dn v (n+1) f x - dn v (n+1) g x) := by
  have h0 : f x = g x := he 0 (Nat.zero_le _)
  induction n generalizing E with
  | zero =>
    rw [dn_one, dn_one, dir_chain v hf.diff (h0.symm ▸ hh : CD 1 h (f x)).diff,
      dir_chain v hg.diff hh.diff, h0, map_sub]
    rfl
  | succ n ih =>
    rw [dn_push v hf (h0.symm ▸ hh), dn_push v hg hh]
    have hf' := hf.dir v
    have hg' := hg.dir v
    have fc := hf.pred
    have gc := hg.pred
    have e : ∀ i ≤ n, dn v i (fun p => (f p, dir v f p)) x =
        dn v i (fun p => (g p, dir v g p)) x := by
      intro i hi
      have hi' : i ≤ n+1 := hi.step
      rw [dn_prod v (fc.lower hi') (hf'.lower hi'), dn_prod v (gc.lower hi') (hg'.lower hi')]
      exact Prod.ext (he i hi') (he (i+1) (Nat.succ_le_succ hi))
    rw [ih (fc.prodMk hf') (gc.prodMk hg') (push_cd hh) e (e 0 (Nat.zero_le _)),
      dn_prod v fc hf', dn_prod v gc hg', he _ le_rfl, Prod.mk_sub_mk, sub_self]
    exact push_vertical _ _ (hh.lower (by omega))

lemma dn_post {h : E → F} {v : D} (hf : CD n f x) (hg : CD n g x)
    (hh : CD n h (g x)) (he : ∀ i ≤ n, dn v i f x = dn v i g x) :
    dn v n (fun p => h (f p)) x = dn v n (fun p => h (g p)) x := by
  cases n with
  | zero => exact congrArg h (he 0 le_rfl)
  | succ n =>
    rw [← sub_eq_zero, dn_top hf hg hh (fun i hi => he i hi.step), he _ le_rfl,
      sub_self, map_zero]

/-! ## Coordinate lines and hypersurfaces -/

/-- A linear coordinate with its associated coordinate vector. -/
structure Coord (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  get : D →L[ℝ] ℝ
  v : D
  unit : get v = 1

namespace Coord

variable (c : Coord D)

def tan : D →L[ℝ] D :=
  ContinuousLinearMap.id ℝ D - c.get.smulRight c.v

lemma tan_apply (w : D) : c.tan w = w - c.get w • c.v := rfl

lemma get_tan (w : D) : c.get (c.tan w) = 0 := by
  rw [tan_apply, map_sub, map_smul, c.unit, smul_eq_mul, mul_one, sub_self]

lemma tan_eq {w : D} (hw : c.get w = 0) : c.tan w = w := by
  rw [tan_apply, hw, zero_smul, sub_zero]

lemma tan_v : c.tan c.v = 0 := by rw [tan_apply, c.unit, one_smul, sub_self]

/-- Set the coordinate to t by moving along the associated line. -/
def put (t : ℝ) (x : D) : D :=
  c.tan x + t • c.v

lemma get_put (t : ℝ) (x : D) : c.get (c.put t x) = t := by
  rw [put, map_add, get_tan, map_smul, c.unit, zero_add, smul_eq_mul, mul_one]

lemma put_put (s t : ℝ) (x : D) : c.put s (c.put t x) = c.put s x := by
  unfold put
  rw [map_add, map_smul, tan_v, smul_zero, add_zero, c.tan_eq (c.get_tan x)]

lemma put_get (x : D) : c.put (c.get x) x = x := sub_add_cancel ..

lemma put_eq {t : ℝ} (h : c.get x = t) : c.put t x = x := h ▸ c.put_get x

lemma cd_put {t : E → ℝ} {p : E → D} {x : E} (ht : CD n t x) (hp : CD n p x) :
    CD n (fun y => c.put (t y) (p y)) x :=
  (c.tan.contDiff.comp_contDiffAt _ hp).add (ht.smul contDiffAt_const)

lemma cd_put_const (t : ℝ) : CD n (c.put t) x :=
  c.cd_put contDiffAt_const contDiffAt_id

lemma fd_put (t : ℝ) (x : D) : HasFDerivAt (c.put t) c.tan x :=
  c.tan.hasFDerivAt.add_const _

lemma deriv_put (t : ℝ) (x : D) : HasDerivAt (fun s => c.put s x) c.v t :=
  (ContinuousLinearMap.toSpanSingleton ℝ c.v).hasFDerivAt.const_add _

lemma deriv_field {t : ℝ} (hf : DifferentiableAt ℝ f (c.put t x)) :
    HasDerivAt (fun s => f (c.put s x)) (dir c.v f (c.put t x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (c.deriv_put t x)

lemma dn_put {t : ℝ} (v : D) (hf : CD n f (c.put t x)) :
    dn v n (fun p => f (c.put t p)) x = dn (c.tan v) n f (c.put t x) :=
  dn_pre hf (Eventually.of_forall fun p => ⟨(c.fd_put t p).differentiableAt,
    DFunLike.congr_fun (c.fd_put t p).fderiv v⟩)

end Coord

/-! Tangential derivatives on coordinate hypersurfaces. -/

/-- A portion of the hypersurface coordinate(c) = a, ruled by lines
along t starting from coordinate(t) = b. -/
structure Coord.Slab (c t : Coord D) (a b : ℝ) (S : Set D) : Prop where
  face : ∀ p ∈ S, c.get p = a
  along : ∀ p ∈ S, ∀ s ∈ uIcc b (t.get p), t.put s p ∈ S

/-- Agreement on S determines all tangential derivatives. -/
structure Coord.Determines (c : Coord D) (S : Set D) : Prop where
  dir_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : D → F}
    {p v : D} : p ∈ S → DifferentiableAt ℝ f p → DifferentiableAt ℝ g p →
    EqOn f g S → c.get v = 0 → dir v f p = dir v g p

/-- Tangential differential. -/
def Coord.tang (c : Coord D) (u : D → E) (p : D) : D →L[ℝ] E :=
  (fderiv ℝ u p).comp c.tan

lemma Test.At.tang {A : Type} {T : Test A} {k : ℕ} {u : A → D → E} {p : D}
    (h : T.At (k+1) u p) (c : Coord D) :
    T.At k (fun a => c.tang (u a)) p :=
  h.fd.tc.clm_comp tendsCAt_fixed

lemma Coord.cd_tang (c : Coord D) (h : CD (k+1) f x) : CD k (c.tang f) x :=
  h.fd.clm_comp contDiffAt_const

lemma Coord.tang_apply (c : Coord D) (f : D → E) (x v : D) :
    c.tang f x v = dir (c.tan v) f x := rfl

lemma Coord.Determines.tang_eq {c : Coord D} {S : Set D} (hs : c.Determines S)
    (hx : x ∈ S) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : EqOn f g S) : c.tang f x = c.tang g x :=
  ContinuousLinearMap.ext fun v => hs.dir_eq hx hf hg he (c.get_tan v)

lemma Coord.dn_tang (c : Coord D) (hf : CD (k+1) f x) :
    dn c.v k (c.tang f) x = c.tang (dn c.v k f) x :=
  ContinuousLinearMap.ext fun w =>
    (dn_map c.v (ContinuousLinearMap.apply ℝ E w) (c.cd_tang hf)).symm.trans (dn_dir _ _ hf)

/-! ## Finite Taylor lift on a hyperplane. -/

namespace Coord

variable (c : Coord D) {a : ℝ}

private lemma dir_mul (a : ℝ) (hf : DifferentiableAt ℝ f x) :
    dir c.v (fun p => (c.get p - a) • f p) x =
      (c.get x - a) • dir c.v f x + f x := by
  have h := ((c.get.hasFDerivAt.sub_const a).smul hf.hasFDerivAt).fderiv
  refine (DFunLike.congr_fun h c.v).trans ?_
  change _ + c.get c.v • f x = _
  rw [c.unit, one_smul]
  rfl

lemma cd_diff (a : ℝ) : CD n (fun p => c.get p - a) x :=
  c.get.contDiff.contDiffAt.sub contDiffAt_const

private lemma cd_mul (a : ℝ) (hf : CD n f x) :
    CD n (fun p => (c.get p - a) • f p) x := (c.cd_diff a).smul hf

lemma dn_mul (hx : c.get x = a) (hf : CD (n+1) f x) :
    dn c.v (n+1) (fun p => (c.get p - a) • f p) x =
      ((n+1 : ℕ) : ℝ) • dn c.v n f x := by
  induction n generalizing f with
  | zero =>
    rw [dn_one, c.dir_mul a hf.diff, hx, sub_self, zero_smul, zero_add,
      dn_zero, Nat.cast_one, one_smul]
  | succ n ih =>
    have h' := hf.dir c.v
    rw [dn_succ, dn_congr_pt _ _ (hf.near.mono fun _ h => c.dir_mul a h.diff),
      dn_add _ (c.cd_mul a h') hf.pred, ih h', ← dn_succ,
      Nat.cast_succ (n+1), add_smul, one_smul]

lemma dn_euler (hx : c.get x = a) (hf : CD (n+1) f x) :
    dn c.v n (fun p => (c.get p - a) • dir c.v f p) x =
      (n : ℝ) • dn c.v n f x := by
  cases n with
  | zero => rw [dn_zero, hx, sub_self, zero_smul, Nat.cast_zero, zero_smul]
  | succ n => exact c.dn_mul hx (hf.dir c.v)

end Coord

/-- The normalized monomial t^n / n!. -/
def mon : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, t => ((n+1 : ℕ) : ℝ)⁻¹ * t * mon n t

lemma cd_mon (n : ℕ) {k : ℕ∞ω} : ContDiff ℝ k (mon n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact (contDiff_const.mul contDiff_id).mul ih

namespace Coord

variable {A : Type} {T : Test A}
variable (c : Coord D) {a : ℝ}

def term (a : ℝ) (n : ℕ) (f : D → E) (p : D) : E :=
  mon n (c.get p - a) • f (c.put a p)

lemma term_zero (a : ℝ) (f : D → E) :
    c.term a 0 f = fun p => f (c.put a p) := by
  funext; rw [term, mon, one_smul]

lemma term_succ (a : ℝ) (n : ℕ) (f : D → E) :
    c.term a (n+1) f =
      fun p => ((n+1 : ℕ) : ℝ)⁻¹ • ((c.get p - a) • c.term a n f p) := by
  funext; rw [term, mon, term, mul_smul, mul_smul]

lemma at_term (n : ℕ) {f : A → D → E} (hf : T.At k f (c.put a x)) :
    T.At k (fun b => c.term a n (f b)) x :=
  .smul (.fixed ((cd_mon n).comp_contDiffAt _ (c.cd_diff a))) (hf.pre (c.cd_put_const a))

lemma cd_term (n : ℕ) (hf : CD k f (c.put a x)) :
    CD k (c.term a n f) x :=
  (c.at_term n (.fixed (T := Test.single ()) hf)).cd

lemma dn_term (n : ℕ) (hx : c.get x = a) (hf : CD k f x) :
    dn c.v k (c.term a n f) x = if k = n then f x else 0 := by
  induction n generalizing k with
  | zero =>
    rw [term_zero, c.dn_put c.v (by rw [c.put_eq hx]; exact hf), tan_v, c.put_eq hx]
    cases k with
    | zero => rfl
    | succ k => exact dn_zero_dir k f x
  | succ n ih =>
    have hc : CD k (c.term a n f) x := c.cd_term _ (by rwa [c.put_eq hx])
    rw [term_succ, dn_const_smul _ _ (c.cd_mul a hc)]
    cases k with
    | zero => rw [dn_zero, hx, sub_self, zero_smul, smul_zero]; rfl
    | succ k =>
      rw [c.dn_mul hx hc, ih hf.pred]
      by_cases h : k = n
      · subst k
        rw [ite_eq_left rfl, ite_eq_left rfl, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      · rw [ite_eq_right h, ite_eq_right (Nat.succ_ne_succ_iff.mpr h), smul_zero, smul_zero]

variable (a)

/-- Polynomial with prescribed jets of orders less than n. -/
def poly : ℕ → (ℕ → D → E) → D → E
  | 0, _, _ => 0
  | n+1, u, p => poly n u p + c.term a n (u n) p

variable {a}
variable {u : ℕ → D → E}

lemma poly_succ :
    c.poly a (n+1) u = fun p => c.poly a n u p + c.term a n (u n) p := rfl

lemma poly_at {u : A → ℕ → D → E}
    (h : ∀ i < n, T.At k (fun b => u b i) (c.put a x)) :
    T.At k (fun b => c.poly a n (u b)) x := by
  induction n with
  | zero => exact Test.At.const
  | succ n ih =>
    simp only [poly_succ]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).add (c.at_term n (h n (Nat.lt_succ_self n)))

lemma poly_cd (h : ∀ i < n, CD k (u i) (c.put a x)) :
    CD k (c.poly a n u) x :=
  (c.poly_at (T := Test.single ()) (u := fun _ => u) (n := n)
    (fun i hi => .fixed (h i hi))).cd

lemma poly_dn (hx : c.get x = a) (h : ∀ i < n, CD k (u i) x) :
    dn c.v k (c.poly a n u) x = if k < n then u k x else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero k)]
    exact congrFun (dn_zero_fun c.v k) x
  | succ n ih =>
    have h' := fun i (hi : i < n) => h i (Nat.lt_succ_of_lt hi)
    have hp : CD k (c.poly a n u) x := c.poly_cd (by rwa [c.put_eq hx])
    have hn := h n (Nat.lt_succ_self n)
    have ht : CD k (c.term a n (u n)) x := c.cd_term _ (by rwa [c.put_eq hx])
    rw [poly_succ, dn_add _ hp ht, ih h', c.dn_term n hx hn]
    rcases lt_trichotomy k n with e | rfl | e
    · rw [ite_eq_left e, ite_eq_right e.ne, add_zero, ite_eq_left (Nat.lt_succ_of_lt e)]
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add, ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right e.not_gt, ite_eq_right e.ne', zero_add, ite_eq_right (Nat.not_lt.mpr e : ¬ k < n+1)]

lemma poly_value (hx : c.get x = a) :
    c.poly a (n+1) u x = u 0 x := by
  induction n with
  | zero => simp only [poly, zero_add, term_zero, c.put_eq hx]
  | succ n ih =>
    rw [poly]
    simp only [ih, term_succ, hx, sub_self, zero_smul, smul_zero, add_zero]

end Coord

end

/-! ## Line solver for transport hierarchies

ODE `∂ᵥ y = f(p, y)`, with right hand side affine along
the segment of interest. We use the maximal flow, restricted
to the open set where f is C¹, with no affine assumption
off the segment.
-/

/-- Test for being affine (sufficient in presence of differentiability). -/
@[expose] def Homog (f : E → E) : Prop :=
  ∀ (r : ℝ) y, f (r • y) = r • (f y - f 0) + f 0

namespace Coord

private def rhs (c : Coord D) (f : D × E → E) (x : D) (z : ℝ × E) : E :=
  f (c.put z.1 x, z.2)

/-- Transporting initial data from coordinate value `a` along the coordinate line. -/
def solve (c : Coord D) (a : ℝ) (f : D × E → E) (g : D → E) (x : D) : E :=
  (odeC (c.rhs f x)).flow a (g (c.put a x)) (c.get x)

variable (c : Coord D) {a : ℝ} {f : D × E → E} {g : D → E}

theorem solve_init (f : D × E → E) (g : D → E) (hx : c.get x = a) :
    c.solve a f g x = g x := by
  rw [solve, hx, Evolution.flow_self, c.put_eq hx]

lemma solve_ray_congr {z : D} (he : c.get x = c.get z)
    (hi : g (c.put a x) = g (c.put a z))
    (hf : ∀ t y, f (c.put t x, y) = f (c.put t z, y)) :
    c.solve a f g x = c.solve a f g z := by
  rw [solve, solve, he, hi, show c.rhs f x = c.rhs f z from funext fun _ => hf ..]

private lemma cd_rhs {t : ℝ} {y : E} (hf : CD k f (c.put t x, y)) :
    CD k (c.rhs f x) (t, y) :=
  hf.comp (f := fun z => (c.put z.1 x, z.2)) (t, y)
    ((c.cd_put contDiffAt_fst contDiffAt_const).prodMk contDiffAt_snd)

variable [CompleteSpace E]

/-- Uniqueness wherever f is C¹ along the trajectory (no affineness needed). -/
theorem eq_solve {u : D → E} (hi : u (c.put a x) = g (c.put a x))
    (h : ∀ t ∈ uIcc a (c.get x), let p := c.put t x
      DifferentiableAt ℝ u p ∧ CD 1 f (p, u p) ∧ dir c.v u p = f (p, u p)) :
    u x = c.solve a f g x := by
  have hs : (odeC (c.rhs f x)).Sol (fun t => u (c.put t x)) (uIcc a (c.get x)) := by
    intro t ht
    obtain ⟨du, df, e⟩ := h t ht
    exact ⟨c.cd_rhs df, (e ▸ c.deriv_field du : HasDerivAt _ (f _) _).hasDerivWithinAt⟩
  have e := (odeC_good _).eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc
  rw [hi, c.put_get] at e
  exact e.symm

private lemma affine_lives {b : ℝ} {v : ℝ × E → E}
    (hd : ∀ t ∈ uIcc a b, ∀ y, CD 1 v (t, y))
    (ha : ∀ t ∈ uIcc a b, Homog (fun y => v (t, y))) (y₀ : E) :
    (odeC v).Lives a y₀ b := by
  let A (t : ℝ) := (fderiv ℝ v (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have he (t) (ht : t ∈ uIcc a b) (y) : v (t, y) = A t y + v (t, 0) := by
    rw [← sub_eq_iff_eq_add]
    symm
    apply fd_of_affine_line (hd t ht _).diff
    intro r
    change v ((t, 0) + r • (0, y)) = _
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, add_comm]
    exact ha t ht r y
  have hc : ContinuousOn A (uIcc a b) := by
    intro t ht
    have hh := (hd t ht 0).fd.comp (f := fun s => (s, 0)) t
      (contDiffAt_id.prodMk contDiffAt_const)
    exact (hh.clm_comp contDiffAt_const).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun t => v (t, 0)) (uIcc a b) := fun t ht =>
    ((hd t ht 0).comp (f := fun s => (s, 0)) t
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  obtain ⟨u, hi, hu⟩ := exists_linear_ode isPreconnected_uIcc hc hc' left_mem_uIcc y₀
  refine ⟨u, fun t ht => ⟨hd t ht _, ?_⟩, hi⟩
  rw [he t ht]
  exact hu t ht

private lemma lives
    (hd : ∀ t ∈ uIcc a (c.get x), ∀ y, CD 1 f (c.put t x, y))
    (ha : ∀ t ∈ uIcc a (c.get x), Homog (fun y => f (c.put t x, y))) (y₀ : E) :
    (odeC (c.rhs f x)).Lives a y₀ (c.get x) :=
  affine_lives (fun t ht y => c.cd_rhs (hd t ht y)) ha y₀

private lemma dir_solve
    (hl : (odeC (c.rhs f x)).Lives a (g (c.put a x)) (c.get x))
    (hu : DifferentiableAt ℝ (c.solve a f g) x) :
    dir c.v (c.solve a f g) x = f (x, c.solve a f g x) := by
  have e : (fun t => c.solve a f g (c.put t x)) =
      (odeC (c.rhs f x)).flow a (g (c.put a x)) := by
    funext t
    rw [solve, put_put, get_put, show c.rhs f (c.put t x) = c.rhs f x by
      funext z; rw [rhs, rhs, put_put]]
  have h₁ := c.deriv_field (t := c.get x) (x := x) (f := c.solve a f g) (by rwa [put_get])
  rw [e, put_get] at h₁
  have h₂ := (odeC_good _).hasDerivAt hl
  have he := h₁.unique h₂
  rw [rhs, put_get] at he
  exact he

variable [CompleteSpace D]

/-- Convergence of the line solver: apply stability of flows treating
the line as an additional parameter.

The affineness condition (giving existence on the whole
segment) is only needed on the reference trajectory's line. -/
theorem at_solve {A : Type} {T : Test A}
    {f : A → D × E → E} {g : A → D → E} (hk : 1 ≤ k)
    (hf : ∀ t ∈ uIcc a (c.get x), ∀ y, T.At k f (c.put t x, y))
    (ha : ∀ t ∈ uIcc a (c.get x), Homog (fun y => f T.base (c.put t x, y)))
    (hg : T.At k g (c.put a x)) :
    T.At k (fun b => c.solve a (f b) (g b)) x ∧
    dir c.v (c.solve a (f T.base) (g T.base)) x =
      f T.base (x, c.solve a (f T.base) (g T.base) x) := by
  let v (z : T.Y × D) := c.rhs (f (T.ref z.1)) z.2
  let w i (z : T.Y × D) := c.rhs (f (T.seq i z.1)) z.2
  have hv (t) (ht : t ∈ uIcc a (c.get x)) (y) : TendsCAt k T.l
      (fun i => Function.uncurry (w i)) (Function.uncurry v) ((T.y, x), t, y) := by
    have ch : CD k (fun z => (z.1.1, c.put z.2.1 z.1.2, z.2.2)) ((T.y, x), t, y) :=
      contDiffAt_fst.fst.prodMk
        ((c.cd_put contDiffAt_snd.fst contDiffAt_fst.snd).prodMk contDiffAt_snd.snd)
    exact ch.tendsCAt.andThen (hf t ht y).tc
  have hl := c.lives (fun t ht y => (hf t ht y).cd.lower hk) ha (g T.base (c.put a x))
  have hd := tendsCAt_odeC_param (a := (T.y, x)) (v := v) hl (Nat.cast_le.mpr hk)
    (by simp) (fun t ht => hv t ht _)
  have hc := (hg.pre (c.cd_put_const a)).prod (Test.At.fixed c.get.contDiff.contDiffAt)
  have h : T.At k (fun b => c.solve a (f b) (g b)) x :=
    (tendsCAt_id.prodMk ((tendsCAt_fixed (c := a)).prodMk hc.tc)).andThen hd
  exact ⟨h, c.dir_solve hl (h.cd.da hk)⟩

end Coord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
