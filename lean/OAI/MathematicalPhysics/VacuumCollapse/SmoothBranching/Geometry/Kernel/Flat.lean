module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Negative

/-!
# The frozen division

We work in a null frame `u,v,a,b`, `u` the ray direction and `a,b`
spacelike. `P` below is flat linearized Ricci. The aim is a ray-wise
decomposition of `h_uu` in which we factor out ∂u. We use two
Laplacians:

* Δ h_uu = L(P h) + ∂u(A h) + R h
* Δ' R h = -2 R(P h) + ∂u(R(C h))

Here Δ is Euclidean, Δ' is Euclidean omitting v (the transverse Laplacian);
L an algebraic combination; A,C first-order; R a transverse curvature.
Applying the compact reconstruction formula from `Negative`, we obtain
the decomposition into four pieces, using a logarithmic parametrization
of both smoothing scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Flat

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter MeasureTheory _root_.Set Radial
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "I" => Fin 4
local notation "M" => Mat 4 4

abbrev u : I := 0
abbrev v : I := 1
abbrev a : I := 2
abbrev b : I := 3

variable {E F Q S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-! ## Differential operators and joint regularity -/

section Jac

variable {ι : Type}

/-- Group first partial derivatives according to an index set. -/
def jac (σ : ι → I) (f : X → E) (y : X) : ι → E :=
  fun i => pd (σ i) f y

variable [Fintype ι] {y : X} {n k : ℕ}

lemma jac_cd (σ : ι → I) {f : X → E} (hf : ContDiffAt ℝ (n+1 : ℕ) f y) :
    ContDiffAt ℝ n (jac σ f) y :=
  contDiffAt_pi.mpr fun i => hf.pd (σ i) (by simp)

lemma pds_jac (σ : ι → I) (l : List I) {f : X → E}
    (hf : ContDiffAt ℝ (l.length+1 : ℕ) f y) :
    pds l (jac σ f) y = fun i => pds (l ++ [σ i]) f y := by
  funext i
  rw [pds_append]
  exact (pds_clm_comp (ContinuousLinearMap.proj i) (jac_cd σ hf)).symm

/-- Joint Cⁿ in parameters and space. -/
structure Joint (n : ℕ) (f : Q → X → E) (q : Q) (y : X) : Prop where
  cd : ContDiffAt ℝ n (Function.uncurry f) (q, y)

namespace Joint

variable {q : Q} {f g : Q → X → E}

lemma cut (h : Joint n f q y) (hk : k ≤ n) : Joint k f q y :=
  ⟨h.cd.of_le (by exact_mod_cast hk)⟩

lemma comp {s : S} {p : S → Q} {Y : S → X} (h : Joint n f (p s) (Y s))
    (hp : ContDiffAt ℝ n p s) (hy : ContDiffAt ℝ n Y s) :
    ContDiffAt ℝ n (fun z => f (p z) (Y z)) s :=
  h.cd.comp (f := fun z => (p z, Y z)) s (hp.prodMk hy)

lemma freeze (h : Joint n f q y) : ContDiffAt ℝ n (f q) y :=
  h.cd.comp y (contDiffAt_const.prodMk contDiffAt_id)

lemma pre {s : S} {p : S → Q} (h : Joint n f (p s) y)
    (hp : ContDiffAt ℝ n p s) :
    Joint n (fun z => f (p z)) s y :=
  ⟨h.cd.comp (s,y) ((hp.comp _ contDiffAt_fst).prodMk contDiffAt_snd)⟩

lemma fixed {F : X → E} (h : ContDiffAt ℝ n F y) :
    Joint n (fun _ => F) q y :=
  ⟨h.comp (q,y) contDiffAt_snd⟩

lemma map (C : E →L[ℝ] F) (h : Joint n f q y) :
    Joint n (fun z w => C (f z w)) q y :=
  ⟨C.contDiff.contDiffAt.comp _ h.cd⟩

lemma zero : Joint n (fun _ _ => (0 : E)) q y :=
  ⟨contDiffAt_const⟩

lemma add (h : Joint n f q y) (j : Joint n g q y) :
    Joint n (fun z w => f z w + g z w) q y :=
  ⟨h.cd.add j.cd⟩

lemma deriv (h : Joint (n+1) f q y) :
    Joint n (fun z => fderiv ℝ (f z)) q y := by
  have hf : Joint (n+1) (fun z : Q × X => f z.1) (q,y) y := h.pre contDiffAt_fst
  exact ⟨hf.cd.fderiv contDiffAt_snd (by simp)⟩

lemma pd (i : I) (h : Joint (n+1) f q y) :
    Joint n (fun z => pd i (f z)) q y :=
  h.deriv.map (ContinuousLinearMap.apply ℝ _ _)

lemma jac (σ : ι → I) (h : Joint (n+1) f q y) :
    Joint n (fun z => jac σ (f z)) q y :=
  ⟨contDiffAt_pi.mpr fun i => (h.pd (σ i)).cd⟩

end Joint

end Jac

/-! ## Null coordinates -/

/-- Flat metric and cometric. -/
def m : M :=
  Matrix.of fun i j =>
    if i = u then (if j = v then -1 else 0)
    else if i = v then (if j = u then -1 else 0)
    else if i = j then 1 else 0

lemma m_mul : m * m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp +decide [m]

lemma m_inv : m⁻¹ = m := Matrix.inv_eq_right_inv m_mul

def screen : Bool → I
  | false => a
  | true => b

def uu : M →L[ℝ] ℝ := entryL u u

/-! ## Flat operators -/

abbrev pr {ι : Type} [Fintype ι] (i : ι) : (ι → E) →L[ℝ] E :=
  ContinuousLinearMap.proj i

def L : M →L[ℝ] ℝ :=
  (-2:ℝ) • (uu + entryL u v) - entryL a a - entryL b b

def A' : (I → M) →L[ℝ] ℝ :=
  (uu - entryL v v - entryL a a - entryL b b).comp (pr u) +
    (2:ℝ) • ((entryL u v).comp (pr v) + (entryL u a).comp (pr a) +
      (entryL u b).comp (pr b))

def C' : (I → M) →L[ℝ] M :=
  pr u + (2:ℝ) • pr v

def R' : (Bool → Bool → M) →L[ℝ] ℝ :=
  (2:ℝ) • (entryL a b).comp ((pr true).comp (pr false)) -
    (entryL a a).comp ((pr true).comp (pr true)) -
    (entryL b b).comp ((pr false).comp (pr false))

def A (h : X → M) (y : X) : ℝ :=
  A' (jac id h y)

def C (h : X → M) (y : X) : M :=
  C' (jac id h y)

/-- Twice the ab-ab curvature. -/
def R (h : X → M) (y : X) : ℝ :=
  R' (jac screen (jac screen h) y)

/-- Linearized Ricci. -/
def P (h : X → M) (y : X) : M :=
  Coord.ric2 m (jac id (jac id h) y)

namespace Joint

variable {n : ℕ} {f : Q → X → M} {q : Q} {y : X}

lemma A (h : Joint (n+1) f q y) : Joint n (fun z => A (f z)) q y :=
  (h.jac id).map A'

lemma C (h : Joint (n+1) f q y) : Joint n (fun z => C (f z)) q y :=
  (h.jac id).map C'

lemma R (h : Joint (n+2) f q y) : Joint n (fun z => R (f z)) q y :=
  ((h.jac screen).jac screen).map R'

lemma P (h : Joint (n+2) f q y) : Joint n (fun z => P (f z)) q y :=
  ((h.jac id).jac id).map _

end Joint

/-! ### Derivative formulas -/

section

variable {h : X → M} {y : X}

lemma pds_A (l : List I) (hh : ContDiffAt ℝ (l.length+1 : ℕ) h y) :
    pds l (A h) y = A' (fun i => pds (l ++ [i]) h y) := by
  unfold A
  rw [pds_clm_comp _ (jac_cd _ hh), pds_jac _ _ hh]
  rfl

lemma pds_C (l : List I) (hh : ContDiffAt ℝ (l.length+1 : ℕ) h y) :
    pds l (C h) y = C' (fun i => pds (l ++ [i]) h y) := by
  unfold C
  rw [pds_clm_comp _ (jac_cd _ hh), pds_jac _ _ hh]
  rfl

lemma pds_jac₂ {ι : Type} [Fintype ι] (σ : ι → I) (l : List I)
    (hh : ContDiffAt ℝ (l.length+2 : ℕ) h y) :
    pds l (jac σ (jac σ h)) y = fun i j => pds (l ++ [σ i, σ j]) h y := by
  rw [pds_jac _ _ (jac_cd _ hh)]
  funext i
  rw [pds_jac _ _ (by simpa only [List.length_append, List.length_singleton] using hh)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma pds_R (l : List I) (hh : ContDiffAt ℝ (l.length+2 : ℕ) h y) :
    pds l (R h) y = R' (fun i j => pds (l ++ [screen i, screen j]) h y) := by
  unfold R
  rw [pds_clm_comp _ (jac_cd _ (jac_cd _ hh)), pds_jac₂ _ _ hh]

lemma pds_P (l : List I) (hh : ContDiffAt ℝ (l.length+2 : ℕ) h y) :
    pds l (P h) y = Coord.ric2 m (fun i j => pds (l ++ [i,j]) h y) := by
  unfold P
  rw [pds_clm_comp _ (jac_cd _ (jac_cd _ hh)), pds_jac₂ _ _ hh]
  rfl

lemma jac₂_jet (hh : ContDiffAt ℝ 2 h y) :
    jac id (jac id h) y = (Coord.jet2 h y).2 :=
  pds_jac₂ _ [] hh

lemma P_pd (k : I) (hh : ContDiffAt ℝ 3 h y) :
    P (pd k h) y = pd k (P h) y := by
  change pds [] (P (pd k h)) y = pds [k] (P h) y
  rw [pds_P [] (hh.pd k le_rfl), pds_P [k] hh]
  congr 1
  funext i j
  exact pds_perm (l := [i,j] ++ [k]) List.perm_append_comm hh

lemma symm_pds (l : List I) (hh : ContDiffAt ℝ l.length h y)
    (hs : ∀ᶠ z in 𝓝 y, (h z).IsSymm) :
    (pds l h y).IsSymm := by
  change transposeL (pds l h y) = _
  rw [← pds_clm_comp _ hh]
  exact (Filter.EventuallyEq.pds_eq hs)

end

/-! ## Algebraic identities -/

private lemma ric (d : Coord.DDG 4) (i j : I) :
    Coord.ric2 m d i j =
      -Coord.riem2 d v i u j + -Coord.riem2 d u i v j +
      Coord.riem2 d a i a j + Coord.riem2 d b i b j := by
  simp +decide [Coord.ric2_eq, Coord.ricContract_apply, Fin.sum_univ_four, m, u, v, a, b]

/-- Sort the partials and matrix indices separately. -/
private def sorted (d : List I → M) (l : List I) : M :=
  Matrix.of fun i j =>
    if i ≤ j then d (l.insertionSort (· ≤ ·)) i j
    else d (l.insertionSort (· ≤ ·)) j i

private lemma sort {h : X → M} {y : X} (l : List I)
    (hh : ContDiffAt ℝ l.length h y)
    (hs : ∀ᶠ z in 𝓝 y, (h z).IsSymm) :
    pds l h y = sorted (fun L => pds L h y) l := by
  have e := pds_perm (List.perm_insertionSort (· ≤ ·) l).symm hh
  ext i j
  simp only [sorted, Matrix.of_apply, ← e]
  split
  · rfl
  · exact (symm_pds l hh hs).apply _ _

private lemma isotropic_alg (d : List I → M) :
    (∑ i : I, uu (sorted d [i,i])) =
      L (Coord.ric2 m (fun i j => sorted d [i,j])) +
      A' (fun i => sorted d [u,i]) +
      R' (fun i j => sorted d [screen i, screen j]) := by
  rw [Fin.sum_univ_four]
  simp only [L, uu, A', R', pr, add_apply,
    sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.proj_apply, entryL_apply,
    smul_eq_mul, screen, ric, Coord.riem2_apply, u, v, a, b]
  simp +decide only [sorted, Matrix.of_apply, List.insertionSort_cons,
    List.insertionSort_nil, List.orderedInsert_nil, List.orderedInsert_cons, ↓reduceIte]
  ring

private lemma transverse_alg (d : List I → M) :
    (∑ i ∈ directions false, R' (fun s t => sorted d [i,i,screen s,screen t])) =
      -2 * R' (fun s t => Coord.ric2 m (fun i j => sorted d [screen s,screen t,i,j])) +
      R' (fun s t => C' (fun i => sorted d [u,screen s,screen t,i])) := by
  change (∑ i ∈ ({0,2,3} : Finset I), _) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [R', C', pr, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, entryL_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, screen, ric, Coord.riem2_apply, u, v, a, b]
  simp +decide only [sorted, Matrix.of_apply, List.insertionSort_cons,
    List.insertionSort_nil, List.orderedInsert_nil, List.orderedInsert_cons, ↓reduceIte]
  ring

section

variable {h : X → M} {y : X}

lemma isotropic (hh : ContDiffAt ℝ 2 h y) (hs : ∀ᶠ z in 𝓝 y, (h z).IsSymm) :
    lap true (fun z => uu (h z)) y =
      L (P h y) + pd u (A h) y + R h y := by
  change (∑ i : I, pds [i,i] (fun z => uu (h z)) y) =
    L (pds [] (P h) y) + pds [u] (A h) y + pds [] (R h) y
  rw [pds_P [] hh, pds_A [u] hh, pds_R [] hh]
  simp only [fun i => pds_clm_comp (l := [i,i]) uu hh, List.cons_append, List.nil_append]
  simpa only [← fun i j => sort [i,j] hh hs] using isotropic_alg (fun l => pds l h y)

lemma transverse (hh : ContDiffAt ℝ 4 h y) (hs : ∀ᶠ z in 𝓝 y, (h z).IsSymm) :
    lap false (R h) y = -2 * R (P h) y + pd u (R (C h)) y := by
  change (∑ i ∈ directions false, pds [i,i] (R h) y) =
    -2 * pds [] (R (P h)) y + pds [u] (R (C h)) y
  have hj : Joint 4 (fun _ => h) (0:ℝ) y := Joint.fixed hh
  rw [pds_R [] hj.P.freeze, pds_R [u] hj.C.freeze]
  simp only [fun i => pds_R [i,i] hh, List.cons_append, List.nil_append,
    fun i j => pds_P [i,j] hh, fun i j => pds_C [u,i,j] hh]
  simpa only [← fun i j s t => sort [i,j,s,t] hh hs] using transverse_alg (fun l => pds l h y)

end

/-! ## Shapes, widths and densities -/

abbrev Param := ℝ × ℝ

def square : Set Param := band ×ˢ band

lemma square_compact : IsCompact square :=
  band_compact.prod band_compact

inductive Shape where
  | low | outer | glancing | nested
deriving DecidableEq

open Shape

instance : Fintype Shape where
  elems := {low, outer, glancing, nested}
  complete := by intro s; cases s <;> simp

def index : Shape → ℕ
  | low => 0
  | outer => 1
  | glancing => 1
  | nested => 2

/-- Active parameters. -/
def active : Shape → Param → Param
  | low, _ => (1,0)
  | outer, p => (p.1,0)
  | glancing, p => (p.1,1)
  | nested, p => p

lemma active_cd (s : Shape) (n : ℕ∞ω) : ContDiff ℝ n (active s) := by
  cases s <;> unfold active <;> fun_prop

lemma active_mem (s : Shape) {p : Param} (hp : p ∈ square) :
    active s p ∈ square := by
  have h₀ : (0:ℝ) ∈ band := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ band := right_mem_Icc.mpr zero_le_one
  cases s
  · exact ⟨h₁, h₀⟩
  · exact ⟨hp.1, h₀⟩
  · exact ⟨hp.1, h₁⟩
  · exact hp

def stretch (f e σ : ℝ) : ℝ :=
  e ^ (1 - f * σ)

def width (f e σ : ℝ) : ℝ :=
  stretch f e σ - e

def speed (f e σ : ℝ) : ℝ :=
  stretch f e σ * (Real.log e * -f)

def factor (f e σ : ℝ) : ℝ :=
  speed f e σ * width f e σ

def offsets (e : ℝ) (p : Param) : Offset →L[ℝ] X :=
  shift (width 0.8 e p.1) (width 0.5 (stretch 0.8 e p.1) p.2)

def density : Shape → ℝ → Param → ℝ
  | low, _, _ => 1
  | outer, e, p => factor 0.8 e p.1
  | glancing, e, p => factor 0.8 e p.1
  | nested, e, p => factor 0.8 e p.1 * factor 0.5 (stretch 0.8 e p.1) p.2

lemma width_zero (f e : ℝ) : width f e 0 = 0 := by
  simp [width, stretch]

lemma stretch_pos (f : ℝ) {e : ℝ} (he : 0 < e) (σ : ℝ) :
    0 < stretch f e σ :=
  Real.rpow_pos_of_pos he _

lemma width_deriv (f : ℝ) {e : ℝ} (he : 0 < e) (σ : ℝ) :
    HasDerivAt (width f e) (speed f e σ) σ := by
  unfold width
  simp only [speed, stretch, Real.rpow_def_of_pos he]
  have h : HasDerivAt (fun t => 1 - f*t) (-f) σ := by
    simpa using ((hasDerivAt_id' σ).const_mul f).const_sub 1
  exact ((h.const_mul _).exp).sub_const _

section

variable {n : ℕ∞ω} {e σ : Q → ℝ} {p : Q → Param} {q : Q}

lemma stretch_cd (f : ℝ) (he : ContDiffAt ℝ n e q) (hpos : 0 < e q)
    (hσ : ContDiffAt ℝ n σ q) :
    ContDiffAt ℝ n (fun z => stretch f (e z) (σ z)) q :=
  he.rpow (contDiffAt_const.sub (contDiffAt_const.mul hσ)) hpos.ne'

lemma width_cd (f : ℝ) (he : ContDiffAt ℝ n e q) (hpos : 0 < e q)
    (hσ : ContDiffAt ℝ n σ q) :
    ContDiffAt ℝ n (fun z => width f (e z) (σ z)) q :=
  (stretch_cd f he hpos hσ).sub he

lemma factor_cd (f : ℝ) (he : ContDiffAt ℝ n e q) (hpos : 0 < e q)
    (hσ : ContDiffAt ℝ n σ q) :
    ContDiffAt ℝ n (fun z => factor f (e z) (σ z)) q :=
  ((stretch_cd f he hpos hσ).mul ((he.log hpos.ne').mul contDiffAt_const)).mul
    (width_cd f he hpos hσ)

lemma offsets_cd (he : ContDiffAt ℝ n e q) (hpos : 0 < e q)
    (hp : ContDiffAt ℝ n p q) :
    ContDiffAt ℝ n (fun z => offsets (e z) (p z)) q :=
  ((width_cd _ he hpos hp.fst).smul contDiffAt_const).add
    ((width_cd _ (stretch_cd _ he hpos hp.fst) (stretch_pos _ hpos _) hp.snd).smul
      contDiffAt_const)

lemma density_cd (s : Shape) (he : ContDiffAt ℝ n e q) (hpos : 0 < e q)
    (hp : ContDiffAt ℝ n p q) :
    ContDiffAt ℝ n (fun z => density s (e z) (p z)) q := by
  have ho := factor_cd 0.8 he hpos hp.fst
  cases s
  · exact contDiffAt_const
  · exact ho
  · exact ho
  · exact ho.mul (factor_cd _ (stretch_cd _ he hpos hp.fst) (stretch_pos _ hpos _) hp.snd)

end

/-! ## Gathering pieces

Each shape integrates only over its active parameters. For
convenience, integrate over the full square and project.
-/

def gather (f : Shape → Param → E) : E :=
  ∑ s, ∫ p in square, f s (active s p)

structure Across (n : ℕ) (f : Q → Shape → Param → E) (q : Q) : Prop where
  cd : ∀ s, ∀ p ∈ square, ContDiffAt ℝ n (fun z => f z.1 s z.2) (q,p)

namespace Across

variable {n k : ℕ} {f g : Q → Shape → Param → E} {q : Q}

lemma cut (hf : Across n f q) (hk : k ≤ n) : Across k f q where
  cd s p hp := (hf.cd s p hp).of_le (by exact_mod_cast hk)

lemma projected (hf : Across n f q) (s : Shape) (p : Param) (hp : p ∈ square) :
    ContDiffAt ℝ n (fun z => f z.1 s (active s z.2)) (q,p) :=
  (hf.cd s _ (active_mem s hp)).comp (q,p)
    (contDiffAt_fst.prodMk ((active_cd _ _).contDiffAt.comp _ contDiffAt_snd))

lemma integrable (hf : Across n f q) (s : Shape) :
    IntegrableOn (fun p => f q s (active s p)) square :=
  ContinuousOn.integrableOn_compact square_compact fun p hp =>
    ((hf.projected s p hp).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

lemma comp {r : S} {g : S → Q} (hf : Across n f (g r)) (hg : ContDiffAt ℝ n g r) :
    Across n (fun z => f (g z)) r where
  cd s p hp := (hf.cd s p hp).comp (r,p) ((hg.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma sub (hf : Across n f q) (hg : Across n g q) :
    Across n (fun z s p => f z s p - g z s p) q where
  cd s p hp := (hf.cd s p hp).sub (hg.cd s p hp)

lemma smul (hf : Across n f q) {w : Q → ℝ} (hw : ContDiffAt ℝ n w q) :
    Across n (fun z s p => w z • f z s p) q where
  cd s p hp := (hw.comp (q,p) contDiffAt_fst).smul (hf.cd s p hp)

lemma deriv (hf : Across (n+1) f q) :
    Across n (fun z s p => fderiv ℝ (fun t => f t s p) z) q where
  cd s p hp :=
    ContDiffAt.fderiv (f := fun z t => f t s z.2)
      ((hf.cd s p hp).comp ((q,p),q) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
      contDiffAt_fst (by simp)

lemma dir (hf : Across (n+1) f q) {d : Q → Q} (hd : ContDiffAt ℝ n d q) :
    Across n (fun z s p => fderiv ℝ (fun t => f t s p) z (d z)) q where
  cd s p hp := (hf.deriv.cd s p hp).clm_apply (hd.comp _ contDiffAt_fst)

lemma gather_cd (hf : Across n f q) :
    ContDiffAt ℝ n (fun z => gather (f z)) q :=
  .sum (f := fun s z => ∫ p in square, f z s (active s p)) fun s _ =>
    contDiffAt_setIntegral_compact (f := fun z p => f z s (active s p)) square_compact
      (hf.projected s) (by simp)

lemma gather_sub (hf : Across n f q) (hg : Across k g q) :
    gather (fun s p => f q s p - g q s p) = gather (f q) - gather (g q) := by
  rw [gather, gather, gather, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => integral_sub (hf.integrable s) (hg.integrable s)

lemma gather_deriv (hf : Across 1 f q) :
    fderiv ℝ (fun z => gather (f z)) q =
      gather (fun s p => fderiv ℝ (fun t => f t s p) q) := by
  apply HasFDerivAt.fderiv
  unfold gather
  exact HasFDerivAt.fun_sum fun s _ => hasFDerivAt_setIntegral_compact
    (f := fun z p => f z s (active s p)) square_compact (hf.projected s)

lemma gather_dir (hf : Across 1 f q) (d : Q) :
    fderiv ℝ (fun z => gather (f z)) q d =
      gather (fun s p => fderiv ℝ (fun t => f t s p) q d) := by
  rw [hf.gather_deriv, gather, sum_apply, gather]
  exact Finset.sum_congr rfl fun s _ => ContinuousLinearMap.integral_apply
    (hf.deriv.integrable s) d

end Across

lemma gather_smul (f : Shape → Param → E) (r : ℝ) :
    gather (fun s p => r • f s p) = r • gather f := by
  simp only [gather, integral_smul, Finset.smul_sum]

/-- Gather by active parameters only. -/
lemma gather_formula [CompleteSpace E] (f : Shape → Param → E)
    (hf : ∀ s, IntegrableOn (fun p => f s (active s p)) square) :
    gather f =
      f low (1,0) + ∫ σ in band,
        f outer (σ,0) + (f glancing (σ,1) + ∫ ρ in band, f nested (σ,ρ)) := by
  let F (s : Shape) (σ : ℝ) := ∫ ρ in band, f s (active s (σ,ρ))
  have hF (s : Shape) : IntegrableOn (F s) band :=
    Integrable.integral_prod_left (f := fun p => f s (active s p))
      (by rw [Measure.prod_restrict]; exact hf s)
  have eq (s : Shape) : (∫ p in square, f s (active s p)) = ∫ σ in band, F s σ :=
    setIntegral_prod (μ := volume) (ν := volume) _ (hf s)
  have const (x : E) : (∫ _ in band, x) = x := by
    rw [band_interval, intervalIntegral.integral_const, sub_zero, one_smul]
  have all : (Finset.univ : Finset Shape) = {low, outer, glancing, nested} := rfl
  simp only [gather, eq]
  rw [all, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ← integral_add' (hF glancing) (hF nested),
      ← integral_add (hF outer) ((hF glancing).add (hF nested))]
  simp only [Pi.add_apply, F, active, const]

/-! ## Pieces of the decomposition -/

/-- Residual integrands. -/
def rho : Shape → (X → M) → X → ℝ
  | low, h => fun y => uu (h y)
  | outer, h => fun y => L (P h y)
  | glancing, h => R h
  | nested, h => fun y => -2 * R (P h) y

/-- Correction integrands. -/
def chi : Shape → (X → M) → X → ℝ
  | low, _ => fun _ => 0
  | outer, h => A h
  | glancing, _ => fun _ => 0
  | nested, h => R (C h)

def total (s : Shape) (h : X → M) (y : X) : ℝ :=
  rho s h y + pd u (chi s h) y

/-- Integrate over offsets, including the density. -/
def read (s : Shape) (e : ℝ) (p : Param) (f : X → ℝ) : ℝ :=
  density s e p * moll (index s) (offsets e p) f

def piece (e : ℝ) (h : X → M) (s : Shape) (p : Param) : ℝ :=
  read s e p (total s h)

def fixPiece (e : ℝ) (h : X → M) (s : Shape) (p : Param) : ℝ :=
  read s e p (chi s h)

/-- The correction. -/
def repair (e : ℝ) (h : X → M) : ℝ :=
  gather (fixPiece e h)

namespace Joint

variable {n : ℕ} {f : Q → X → M} {q : Q} {y : X}

lemma rho (s : Shape) (h : Joint (n+4) f q y) :
    Joint n (fun z => rho s (f z)) q y := by
  cases s
  · exact (h.cut (by omega)).map uu
  · exact (h.P.cut (by omega)).map L
  · exact h.R.cut (by omega)
  · exact h.P.R.map ((-2:ℝ) • ContinuousLinearMap.id ℝ _)

lemma chi (s : Shape) (h : Joint (n+3) f q y) :
    Joint n (fun z => chi s (f z)) q y := by
  cases s
  · exact .zero
  · exact h.A.cut (by omega)
  · exact .zero
  · exact h.C.R

lemma total (s : Shape) (h : Joint (n+4) f q y) :
    Joint n (fun z => total s (f z)) q y :=
  (h.rho s).add ((h.chi s).pd u)

end Joint

/-! ### Regularity through the integration -/

section

variable {n : ℕ} {q : Q}

lemma integrand_cd (j : ℕ) {F : Q → X → ℝ} {c : Q → Offset →L[ℝ] X} {w : Offset}
    (hc : ContDiffAt ℝ n c q) (h : Joint n F q (c q w)) :
    ContDiffAt ℝ n (fun z => weight j z.2 • F z.1 (c z.1 z.2)) (q,w) :=
  (((contDiff_infty.mp (weight_cd _) n).contDiffAt).comp _ contDiffAt_snd).smul
    (h.comp (Y := fun z => c z.1 z.2) contDiffAt_fst
      ((hc.comp (q,w) contDiffAt_fst).clm_apply contDiffAt_snd))

lemma mollJoint_cd (j : ℕ) {F : Q → X → ℝ} {c : Q → Offset →L[ℝ] X}
    (hc : ContDiffAt ℝ n c q)
    (h : ∀ w ∈ cube Offset, Joint n F q (c q w)) :
    ContDiffAt ℝ n (fun z => moll j (c z) (F z)) q :=
  contDiffAt_setIntegral_compact (f := fun z w => weight j w • F z (c z w))
    cube_compact (fun w hw => integrand_cd _ hc (h w hw)) (by simp)

variable {e : Q → ℝ}

lemma read_across {F : Shape → Q → X → ℝ}
    (he : ContDiffAt ℝ n e q) (hpos : 0 < e q)
    (h : ∀ s, ∀ p ∈ square, ∀ w ∈ cube Offset, Joint n (F s) q (offsets (e q) p w)) :
    Across n (fun z s p => read s (e z) p (F s z)) q where
  cd s p hp := by
    have he' := he.comp (q,p) contDiffAt_fst
    exact (density_cd s he' hpos contDiffAt_snd).mul
      (mollJoint_cd (F := fun z => F s z.1) _ (offsets_cd he' hpos contDiffAt_snd)
        (fun w hw => (h s p hp w hw).pre (p := Prod.fst) contDiffAt_fst))

/-- Joint regularity at all offsets. -/
structure Fetch (n : ℕ) (e : Q → ℝ) (h : Q → X → E) (q : Q) : Prop where
  cd : ContDiffAt ℝ n e q
  pos : 0 < e q
  joint : ∀ p ∈ square, ∀ w ∈ cube Offset, Joint n h q (offsets (e q) p w)

lemma Fetch.cut {k : ℕ} {h : Q → X → E} (hf : Fetch n e h q) (hk : k ≤ n) :
    Fetch k e h q :=
  ⟨hf.cd.of_le (by exact_mod_cast hk), hf.pos, fun p hp w hw => (hf.joint p hp w hw).cut hk⟩

lemma Fetch.pd (i : I) {h : Q → X → E} (hf : Fetch (n+1) e h q) :
    Fetch n e (fun z => pd i (h z)) q :=
  ⟨(hf.cut (by omega)).cd, hf.pos, fun p hp w hw => (hf.joint p hp w hw).pd i⟩

variable {h : Q → X → M}

lemma Fetch.piece (hf : Fetch (n+4) e h q) :
    Across n (fun z => piece (e z) (h z)) q :=
  read_across (F := fun s z => total s (h z)) (hf.cut (by omega)).cd hf.pos
    fun s p hp w hw => (hf.joint p hp w hw).total s

lemma Fetch.fixPiece (hf : Fetch (n+3) e h q) :
    Across n (fun z => fixPiece (e z) (h z)) q :=
  read_across (F := fun s z => chi s (h z)) (hf.cut (by omega)).cd hf.pos
    fun s p hp w hw => (hf.joint p hp w hw).chi s

lemma Fetch.repair (hf : Fetch (n+3) e h q) :
    ContDiffAt ℝ n (fun z => repair (e z) (h z)) q :=
  hf.fixPiece.gather_cd

end

/-! ## Reconstruction -/

section

variable {c : Offset →L[ℝ] X} {f g : X → ℝ}

lemma moll_integrable (j : ℕ)
    (hf : ∀ w ∈ cube Offset, ContinuousAt f (c w)) :
    IntegrableOn (fun w => weight j w • f (c w)) (cube Offset) :=
  ContinuousOn.integrableOn_compact cube_compact fun w hw =>
    ((weight_cd _).continuous.continuousAt.smul
      ((hf w hw).comp c.continuous.continuousAt)).continuousWithinAt

lemma moll_add (j : ℕ)
    (hf : ∀ w ∈ cube Offset, ContinuousAt f (c w))
    (hg : ∀ w ∈ cube Offset, ContinuousAt g (c w)) :
    moll j c (fun y => f y + g y) = moll j c f + moll j c g := by
  simp only [moll, smul_add]
  exact integral_add (moll_integrable j hf) (moll_integrable j hg)

lemma moll_congr (j : ℕ) (he : ∀ w ∈ cube Offset, f (c w) = g (c w)) :
    moll j c f = moll j c g :=
  setIntegral_congr_fun cube_compact.measurableSet fun w hw =>
    congrArg (weight j w • ·) (he w hw)

end

lemma offsets_fst (e σ : ℝ) :
    offsets e (σ,0) = shift (width 0.8 e σ) 0 := by
  simp only [offsets, width_zero]

lemma total_glancing (h : X → M) : total glancing h = R h := by
  funext y
  simp only [total, rho, chi, pd_const, add_zero]

lemma piece_low (e : ℝ) (h : X → M) (p : Param) :
    piece e h low p = moll 0 (offsets e p) (fun z => uu (h z)) := by
  unfold piece read total
  simp only [density, one_mul, chi, pd_const, add_zero, rho, index]

section

variable {e : ℝ} {h : X → M}
  (he : 0 < e)
  (hh : ∀ p ∈ square, ∀ w ∈ cube Offset, ContDiffAt ℝ 4 h (offsets e p w))
  (hs : ∀ p ∈ square, ∀ w ∈ cube Offset,
    ∀ᶠ y in 𝓝 (offsets e p w), (h y).IsSymm)

include hh

private lemma fixed_joint (p : Param) (hp : p ∈ square) (w) (hw : w ∈ cube Offset) :
    Joint 4 (fun _ => h) (0:ℝ) (offsets e p w) :=
  Joint.fixed (hh p hp w hw)

include he hs

private lemma second_scale (σ) (hσ : σ ∈ band) :
    factor 0.8 e σ * moll 1 (offsets e (σ,0)) (R h) =
      piece e h glancing (σ,1) + ∫ ρ in band, piece e h nested (σ,ρ) := by
  have hd := stretch_pos 0.8 he σ
  have recn : moll 1 (offsets e (σ,0)) (R h) = moll 1 (offsets e (σ,1)) (R h) +
      ∫ ρ in band, factor 0.5 (stretch 0.8 e σ) ρ *
        moll 2 (offsets e (σ,ρ)) (lap false (R h)) :=
    reconstruction 1 false (width 0.8 e σ) (R h) (width 0.5 _) (speed 0.5 _)
      (fun _ _ => width_cd _ contDiffAt_const hd contDiffAt_id)
      (fun _ _ => width_deriv _ hd _)
      (fun ρ hρ w hw => (fixed_joint hh (σ,ρ) ⟨hσ,hρ⟩ w hw).R.freeze)
  rw [recn, mul_add, ← integral_const_mul, piece, read, total_glancing]
  congr 1
  refine setIntegral_congr_fun band_compact.measurableSet ?_
  intro ρ hρ
  dsimp only [piece, read, density, index]
  rw [mul_assoc]
  congr 2
  exact moll_congr 2 fun w hw =>
    transverse (hh (σ,ρ) ⟨hσ,hρ⟩ w hw) (hs (σ,ρ) ⟨hσ,hρ⟩ w hw)

/-- Exact frozen decomposition. -/
theorem reconstruct :
    uu (h 0) = gather (piece e h) := by
  have hf : Fetch 4 (fun _ => e) (fun _ => h) (0:ℝ) :=
    ⟨contDiffAt_const, he, fixed_joint hh⟩
  rw [gather_formula _ hf.piece.integrable, piece_low, offsets_fst]
  let f z := uu (h z)
  have hsq (σ) (hσ : σ ∈ band) : (σ,(0:ℝ)) ∈ square :=
    ⟨hσ, left_mem_Icc.mpr zero_le_one⟩
  have recn := reconstruction 0 true 0 f (width 0.8 e) (speed 0.8 e)
    (fun _ _ => width_cd _ contDiffAt_const he contDiffAt_id)
    (fun _ _ => width_deriv _ he _)
    (fun σ hσ w hw => by
      have hd := ((hf.joint _ (hsq σ hσ) w hw).map uu).freeze
      rw [offsets_fst] at hd
      exact hd.of_le (by decide))
  simp only [width_zero, move, ↓reduceIte, moll_zero] at recn
  change f 0 = _
  rw [recn]
  congr 1
  refine setIntegral_congr_fun band_compact.measurableSet ?_
  intro σ hσ
  dsimp only
  rw [← second_scale he hh hs σ hσ, ← offsets_fst]
  have hj := hf.joint _ (hsq σ hσ)
  have comb := moll_add (c := offsets e (σ,0)) (f := total outer h) (g := R h) 1
    (fun w hw => ((hj w hw).total outer).freeze.continuousAt)
    (fun w hw => (hj w hw).R.freeze.continuousAt)
  dsimp only [piece, read, density, index]
  rw [← mul_add, ← comb]
  exact congrArg (factor 0.8 e σ * ·) (moll_congr 1 fun w hw =>
    isotropic ((hj w hw).freeze.of_le (by decide)) (hs _ (hsq σ hσ) w hw))

end

/-! ## Drift and repair

Imagine differentiating in a parameter direction which effects
space translation along u. Estimate the discrepancy ("drift") of
the input. The derivative of the repair cancels a bad term in the
reconstruction, up to errors involving this drift.
-/

def axis (i : I) : X := Pi.single i 1

def drift (d : Q → Q) (f : Q → X → E) (q : Q) (y : X) : E :=
  fderiv ℝ (Function.uncurry f) (q,y) (d q, -axis u)

namespace Joint

variable {n : ℕ} {q : Q} {y : X} {f : Q → X → E}

lemma eventually (h : Joint n f q y) : ∀ᶠ z in 𝓝 (q,y), Joint n f z.1 z.2 :=
  (h.cd.eventually (by simp)).mono fun _ h => ⟨h⟩

lemma diff (h : Joint 1 f q y) :
    DifferentiableAt ℝ (Function.uncurry f) (q,y) :=
  h.cd.differentiableAt (by decide)

lemma deriv_eq (h : Joint 1 f q y) (w : X) :
    fderiv ℝ (f q) y w = fderiv ℝ (Function.uncurry f) (q,y) (0,w) := by
  exact DFunLike.congr_fun (h.diff.hasFDerivAt.comp y
    ((hasFDerivAt_const q y).prodMk (hasFDerivAt_id y))).fderiv w

lemma drift {d : Q → Q} (hd : ContDiffAt ℝ n d q) (h : Joint (n+1) f q y) :
    Joint n (drift d f) q y :=
  ⟨(h.cd.fderiv_right (by simp)).clm_apply
    ((hd.comp _ contDiffAt_fst).prodMk contDiffAt_const)⟩

end Joint

section

variable (d : Q → Q) {q : Q} {y : X} {f : Q → X → E}

lemma drift_map (B : E →L[ℝ] F) (h : Joint 1 f q y) :
    drift d (fun z w => B (f z w)) q y = B (drift d f q y) :=
  DFunLike.congr_fun (B.hasFDerivAt.comp _ h.diff.hasFDerivAt).fderiv _

lemma drift_pd (i : I) (h : Joint 2 f q y) :
    drift d (fun z => pd i (f z)) q y = pd i (drift d f q) y := by
  let J := fderiv ℝ (Function.uncurry f)
  let B (z : Q × X) := ContinuousLinearMap.apply ℝ E z
  let x : Q × X := (0, axis i)
  let w := (d q, -axis u)
  have e : Function.uncurry (fun z => pd i (f z)) =ᶠ[𝓝 (q,y)] B x ∘ J :=
    ((h.cut (by decide)).eventually).mono fun _ h => h.deriv_eq _
  have hJ : DifferentiableAt ℝ J (q,y) :=
    (h.cd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [drift, e.fderiv_eq, ((B x).hasFDerivAt.comp _ hJ.hasFDerivAt).fderiv]
  change fderiv ℝ J (q,y) w x = _
  have he := (h.cd.isSymmSndFDerivAt (by simp)) w x
  refine he.trans ?_
  exact (DFunLike.congr_fun ((B w).hasFDerivAt.comp _ (hJ.hasFDerivAt.comp y
    ((hasFDerivAt_const q y).prodMk (hasFDerivAt_id y)))).fderiv (axis i)).symm

lemma drift_jac {ι : Type} [Fintype ι] (σ : ι → I) (h : Joint 2 f q y) :
    drift d (fun z => jac σ (f z)) q y = jac σ (drift d f q) y := by
  funext i
  exact (drift_map d (pr i) (h.jac σ)).symm.trans (drift_pd d (σ i) h)

lemma drift_comp {Y : Q → X} (hY : DifferentiableAt ℝ Y q) (h : Joint 1 f q (Y q)) :
    fderiv ℝ (fun z => f z (Y z)) q (d q) =
      drift d f q (Y q) + pd u (f q) (Y q) +
        fderiv ℝ (f q) (Y q) (fderiv ℝ Y q (d q)) := by
  change _ = _ + fderiv ℝ (f q) (Y q) (axis u) + _
  rw [drift, h.deriv_eq, h.deriv_eq, ← map_add, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_cancel, zero_add]
  exact DFunLike.congr_fun (h.diff.hasFDerivAt.comp q
    ((hasFDerivAt_id _).prodMk hY.hasFDerivAt)).fderiv _

end

section

variable (d : Q → Q) {q : Q} {y : X}

lemma Joint.eventually_y {n : ℕ} {f : Q → X → E} (h : Joint n f q y) :
    ∀ᶠ w in 𝓝 y, Joint n f q w :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually

private lemma drift_jac_eq {ι : Type} [Fintype ι] (σ : ι → I)
    {f : Q → X → E} {g : X → E}
    (h : Joint 2 f q y) (he : drift d f q =ᶠ[𝓝 y] g) :
    drift d (fun z => jac σ (f z)) q =ᶠ[𝓝 y] jac σ g := by
  filter_upwards [h.eventually_y,
    he.eventuallyEq_nhds] with w hw e
  rw [drift_jac d σ hw]
  exact funext fun _ => e.pd_eq

variable {f : Q → X → M}

private lemma drift_C (h : Joint 2 f q y) :
    drift d (fun z => C (f z)) q =ᶠ[𝓝 y] C (drift d f q) := by
  filter_upwards [h.eventually_y]
    with w hw
  unfold C
  rw [drift_map d _ (hw.jac id), drift_jac d id hw]

lemma drift_chi (s : Shape) (h : Joint 4 f q y) :
    drift d (fun z => chi s (f z)) q y = chi s (drift d f q) y := by
  have h₂ := h.cut (show 2 ≤ 4 by decide)
  cases s with
  | low | glancing =>
    change fderiv ℝ (fun _ => (0 : ℝ)) _ _ = 0
    simp
  | outer =>
    simp only [chi]
    unfold A
    rw [drift_map d _ (h₂.jac id), drift_jac d id h₂]
  | nested =>
    have h₁ := drift_jac_eq d screen (h.C.cut (by decide)) (drift_C d h₂)
    simp only [chi]
    unfold R
    rw [drift_map d _ ((h.C.jac screen).jac screen),
      (drift_jac_eq d screen (h.C.jac screen) h₁).eq_of_nhds]

end

/-! ### Formula for the residual -/

section

variable (e : Q → ℝ) (h : Q → X → M) (d : Q → Q)

def densityRate (q : Q) (s : Shape) (p : Param) : ℝ :=
  fderiv ℝ (fun z => density s (e z) p) q (d q)

def offsetRate (q : Q) (p : Param) : Offset →L[ℝ] X :=
  fderiv ℝ (fun z => offsets (e z) p) q (d q)

/-- Transport error integrand (related estimates as the correction). -/
def cost (q : Q) (s : Shape) (p : Param) (w : Offset) (y : X) : ℝ :=
  densityRate e d q s p * chi s (h q) y +
  density s (e q) p * (chi s (drift d h q) y +
    fderiv ℝ (chi s (h q)) y (offsetRate e d q p w))

/-- Residual per piece. -/
def residual (q : Q) (s : Shape) (p : Param) : ℝ :=
  piece (e q) (h q) s p -
  fderiv ℝ (fun z => fixPiece (e z) (h z) s p) q (d q)

end

private lemma residual_step {q : Q} (d : Q) (T : Offset → ℝ) (C : Q → Offset → ℝ)
    (R : Offset → ℝ)
    (hT : IntegrableOn T (cube Offset))
    (hC : ∀ w ∈ cube Offset, ContDiffAt ℝ 1 (Function.uncurry C) (q,w))
    (he : ∀ w ∈ cube Offset, T w - fderiv ℝ (fun z => C z w) q d = R w) :
    (∫ w in cube Offset, T w) - fderiv ℝ (fun z => ∫ w in cube Offset, C z w) q d =
      ∫ w in cube Offset, R w := by
  have hc : ContinuousOn (fun w => fderiv ℝ (fun z => C z w) q) (cube Offset) :=
    fun w hw => (ContDiffAt.fderiv (m := 0) (f := fun w z => C z w)
      ((hC w hw).comp (w,q) (contDiffAt_snd.prodMk contDiffAt_fst))
      contDiffAt_const (by simp)).continuousAt.continuousWithinAt
  rw [(hasFDerivAt_setIntegral_compact cube_compact hC).fderiv,
    ContinuousLinearMap.integral_apply (hc.integrableOn_compact cube_compact),
    ← integral_sub hT ((hc.clm_apply continuousOn_const).integrableOn_compact cube_compact)]
  exact setIntegral_congr_fun cube_compact.measurableSet he

section

variable {e : Q → ℝ} {h : Q → X → M} {q : Q}

lemma residual_formula (hf : Fetch 4 e h q)
    (d : Q → Q) (s : Shape) {p : Param} (hp : p ∈ square) :
    residual e h d q s p =
      ∫ w in cube Offset, weight (index s) w *
        (density s (e q) p * rho s (h q) (offsets (e q) p w) -
          cost e h d q s p w (offsets (e q) p w)) := by
  simp only [residual, piece, fixPiece, read, moll, ← integral_const_mul]
  have he : ContDiffAt ℝ 1 e q := hf.cd.of_le (by decide)
  have ho := offsets_cd he hf.pos (contDiffAt_const (c := p))
  have hμ := density_cd s he hf.pos (contDiffAt_const (c := p))
  apply residual_step
  · exact (moll_integrable _ (fun w hw =>
      ((hf.joint p hp w hw).total s).freeze.continuousAt)).const_mul _
  · intro w hw
    exact (hμ.comp (q,w) contDiffAt_fst).mul
      (integrand_cd _ ho ((hf.joint p hp w hw).chi s))
  · intro w hw
    have hj := hf.joint p hp w hw
    have hY := (ContinuousLinearMap.apply ℝ _ w).hasFDerivAt.comp _
      (ho.differentiableAt one_ne_zero).hasFDerivAt
    have hy : DifferentiableAt ℝ (fun z => offsets (e z) p w) q := hY.differentiableAt
    have hf' : DifferentiableAt ℝ (fun z => chi s (h z) (offsets (e z) p w)) q :=
      (hj.chi s).diff.comp (f := fun z => (z, offsets (e z) p w)) q
        (differentiableAt_id.prodMk hy)
    have ev : fderiv ℝ (fun z => offsets (e z) p w) q (d q) = offsetRate e d q p w :=
      DFunLike.congr_fun hY.fderiv _
    rw [fderiv_fun_mul (hμ.differentiableAt one_ne_zero) (hf'.fun_const_smul _),
      fderiv_fun_const_smul hf']
    rw [add_apply, smul_apply, smul_apply, smul_apply, drift_comp d hy (hj.chi s), ev,
      drift_chi d s hj]
    simp only [total, cost, densityRate, smul_eq_mul]
    ring

lemma residual_across {n : ℕ} (hf : Fetch (n+4) e h q)
    {d : Q → Q} (hd : ContDiffAt ℝ n d q) :
    Across n (residual e h d) q :=
  hf.piece.sub (hf.fixPiece.dir hd)

/-- Repair decomposition in a transport direction. -/
theorem division (hf : Fetch 4 e h q) (d : Q → Q)
    (hs : ∀ p ∈ square, ∀ w ∈ cube Offset,
      ∀ᶠ y in 𝓝 (offsets (e q) p w), (h q y).IsSymm) :
    uu (h q 0) - fderiv ℝ (fun z => repair (e z) (h z)) q (d q) =
      gather (residual e h d q) := by
  unfold repair
  rw [reconstruct hf.pos (fun p hp w hw => (hf.joint p hp w hw).freeze) hs,
    hf.fixPiece.gather_dir]
  exact (hf.piece.gather_sub (hf.fixPiece.dir (contDiffAt_const (c := d q)))).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Flat
