module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DeletionAnchor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.HomogeneousDifferentialOperators
public import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Observer

open Analysis.AsymptoticField MaterialKernel Filter Set Metric
open Real (exp)
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastNormed FastCol FastMatrix

variable [Scale]

section Criterion

/-- Power in the viscosity parameter V (for Col norm estimates). -/
abbrev vpow (a : Aperture) (k : ℝ) := Real.exp (k * a.p)

/-- Radius for macroscopic velocity tests. -/
abbrev wide (a : Aperture) := vpow a (-0.0001)

/-- Radius for marker clusters. -/
abbrev fine (a : Aperture) := vpow a (-0.66)

/-- Symbol test on a closed ball: regularity + bounds through all fixed orders
at the (positive) scale of the ball. -/
structure BallJet {X E : Type} {X₀ E₀ : ℕ → Type} [Model X X₀] [Model E E₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (x : X) (r : ℝ) (f : X → E) (N : ℝ) : Prop where
  pos : 0 < r
  reg : RegularOn f (Metric.closedBall x r)
  jet : ∀ z ∈ Metric.closedBall x r, JetBound {v | ‖v‖ ≤ r} f z N

abbrev Velocity := AsymptoticVector3 → AsymptoticVector3

/-- Lie bracket of test velocities. -/
def br (u v : Velocity) : Velocity :=
  fun z => jacobianWithin univ v z *ᵥ u z - jacobianWithin univ u z *ᵥ v z

/-- Diffusion vector fields (using adjugate extension). -/
def b (m : Motion) (t : 𝓡) (i : Fin 3) : Velocity :=
  fun z => (m.A t z).adjugate.col i

/-- Sum of squared Lie derivatives along the diffusion directions. -/
def diffuse (m : Motion) (t : 𝓡) (v : Velocity) : Velocity :=
  ∑ i, br (br v (b m t i)) (b m t i)

/-- One triplet of endpoint functionals. We use linear extensions
from tests regular on the relevant ball. -/
abbrev Probe := Velocity →ₗ[𝓡] AsymptoticVector3

/-- Two-test measurement (includes viscosity factor). -/
abbrev Two := Velocity →ₗ[𝓡] Velocity →ₗ[𝓡] AsymptoticVector3

/-- At the anchor the nominal marker combinations are exact
for polynomial tests through degree three. -/
def Exact (x : AsymptoticVector3) (L : Probe) : Prop :=
  ∀ (j : Fin 4) (s : Multi j.val) (v : AsymptoticVector3),
    L (fun z => Multi.mono s (z - x) • v) = Multi.mono s (x - x) • v

variable (a : Aperture) (m : Motion)

/-- Small time-step used in Col increments. -/
abbrev stepSize := vpow a (-600)

/-- Tiny forward step not straddling a designated seam. (`Deletion`
uses this seam where two travel legs meet; value immaterial here.) -/
structure Tiny (s t : 𝓡) : Prop where
  le : s ≤ t
  slab : t ≤ Deletion.seam ∨ Deletion.seam ≤ s
  small : ‖t - s‖ ≤ stepSize a

/-- Evolution by a given rate, in a small-step sense. The increment
error is uniform even on much shorter steps. No internality condition
on the rate. With these weak assumptions we can still recover
increments up to `err` on integrating a close nearly-internal rate. -/
structure Evolves (state rate : 𝓡 → AsymptoticVector3) (err : ℝ) : Prop where
  ni : NearlyInternalOn state m.I
  step {s t} : s ∈ m.I → t ∈ m.I → Tiny a s t →
    ‖state t - state s - (t - s) • rate s‖ ≤ stepSize a * err

/-- Rate in terms of a time-independent two-test measurement.
Both for receivers and sources; one sees the diffusion operator
`diffuse` directly when applying the source rule. -/
def heatRate (B : Two) (v : Velocity) (t : 𝓡) : AsymptoticVector3 :=
  ∑ i, B (b m t i) (br v (b m t i))

def Sol (x : AsymptoticVector3) (v : Velocity) : Prop :=
  ∀ z ∈ Metric.closedBall x (wide a), cdiv univ v z = 0

/-- Receiver (`tx` false) or source (`tx` true) dynamics, with
an auxiliary bilinear probe supplying the heat correction.
The probes must be localized at fine scale **at the anchor**.
The dynamics are tested on fixed wide fields, only solenoidal
ones in the source case. Price bound `cost` (unit or larger
in applications) allows linear combinations of these data. -/
structure RateLaw (γ : 𝓡) (tx : Prop) (cost : ℝ) (x : AsymptoticVector3) (R : 𝓡 → Probe)
    (B : Two) : Prop where
  nonneg : 0 ≤ cost
  loc {v N} : BallJet x (fine a) v N → ‖R m.star v‖ ≤ vpow a 0.001 * cost * N
  bound {u v M N} : BallJet x (fine a) u M → BallJet x (fine a) v N →
    ‖B u v‖ ≤ vpow a (-1.329) * cost * M * N
  evolves {v N} : BallJet x (wide a) v N → (tx → Sol a x v) →
    Evolves a m (fun t => R t v) (heatRate m B v) (vpow a (-2.34) * cost * N)
  symm : ¬tx → ∀ u v, B u v = B v u
  source {u v M N} : tx → BallJet x (wide a) u M → BallJet x (wide a) v N →
    Sol a x u → Sol a x v → B u v = γ • R m.star (br v u)

/-- A probe obeying the endpoint dynamics. -/
def Admissible (γ : 𝓡) (tx : Prop) (cost : ℝ) (x : AsymptoticVector3) (R : 𝓡 → Probe) : Prop :=
  ∃ B, RateLaw a m γ tx cost x R B

/-- The differentiated kernel, including the variation of clock weight. -/
def J (t : 𝓡) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  m.dK t x y + m.clock t • m.K t x y

def columns (L : Probe) (f : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticMatrix3 :=
  .of fun i j => L (fun z => (f z).col j) i

def rows (L : Probe) (f : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticMatrix3 :=
  (columns L (fun z => (f z)ᵀ))ᵀ

/-- Three nominal probes (and their variations, including any
receiver-side row subtractions in the rank test). -/
structure Probes where
  nom : 𝓡 → Probe
  var : 𝓡 → Probe

/-- Endpoint hypothesis at one site. -/
structure Interpolates (γ : 𝓡) (tx : Prop) (x : AsymptoticVector3) (p : Probes) : Prop where
  nominal : Admissible a m γ tx 1 x p.nom
  variation : Admissible a m γ tx (vpow a 1.03) x p.var
  exact : Exact x (p.nom m.star)

/-- Source velocities at a distant site, one column per source. -/
def emit (s : Probes) (t : 𝓡) (z : AsymptoticVector3) : AsymptoticMatrix3 :=
  rows (s.nom t) (m.K t z)

/-- Velocity variation, including clock weight. -/
def dotEmit (s : Probes) (t : 𝓡) (z : AsymptoticVector3) : AsymptoticMatrix3 :=
  rows (s.nom t) (J m t z) + rows (s.var t) (m.K t z)

/-- Varied contribution an interaction makes to the reading. -/
def signal (r : Probes) (s : Probes) (t : 𝓡) : AsymptoticMatrix3 :=
  columns (r.nom t) (dotEmit m s t) + columns (r.var t) (emit m s t)

/-- Qualitative regularity for these two endpoints interacting. -/
structure Regular (x : AsymptoticVector3) (r : Probes) (s : Probes) : Prop where
  slow : ∀ t ∈ m.I, ∃ N, BallJet x (wide a) (emit m s t) N
  dot_slow : ∀ t ∈ m.I, ∃ N, BallJet x (wide a) (dotEmit m s t) N
  ni : NearlyInternalOn (signal m r s) m.I

abbrev coeffBudget := vpow a 0.0003

/-- Finite linear combinations of marker indices giving three probes at
each site. Nearly-internal in the grid address (for rank preservation). -/
structure Combinations (I : ℕ → Type) (G : Grid) where
  Index : Type
  [finite : Fintype Index]
  [occupied : Nonempty Index]
  marker : Index → AsymptoticVector3 → Ultra I
  coeff : Index → AsymptoticVector3 → AsymptoticVector3
  ni_marker : ∀ k, NearlyInternal (marker k ∘ G.loc)
  ni_coeff : ∀ k i, NearlyInternal fun r => coeff k (G.loc r) i
  bound : ∀ k, ∀ x ∈ G.sites, ‖coeff k x‖ ≤ coeffBudget a

attribute [instance] Combinations.finite Combinations.occupied

variable (C : SimultaneousObservation.Params)

def combine {R S : Grid} (p : Combinations a C.Row R) (q : Combinations a C.ColIx S)
    (M : C.Mat) (x y : AsymptoticVector3) : AsymptoticMatrix3 :=
  ∑ k, ∑ l, C.entry M (p.marker k x) (q.marker l y) •
    Matrix.vecMulVec (p.coeff k x) (q.coeff l y)

/-- Endpoint hypothesis for a (row-subtracted) marker matrix. -/
def Endpoints (R S : Grid) (M : C.Mat) : Prop :=
  ∃ (p : Combinations a C.Row R) (q : Combinations a C.ColIx S)
    (γ : 𝓡) (r : AsymptoticVector3 → Probes) (s : AsymptoticVector3 → Probes),
    ‖γ‖ ≤ vpow a (-1.999) ∧
    (∀ x ∈ R.sites, Interpolates a m γ False x (r x)) ∧
    (∀ y ∈ S.sites, Interpolates a m γ True y (s y)) ∧
    ∀ x ∈ R.sites, ∀ y ∈ S.sites,
      Regular a m x (r x) (s y) ∧
      intervalIntegral m.t₀ m.t₁ (signal m (r x) (s y)) = combine a C p q M x y

end Criterion

/-! ## Spatial testing toolkit -/

variable {r s M N : ℝ} {a : Aperture}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

omit [Scale] in
lemma vpos {k} : 0 < vpow a k := Real.exp_pos _

omit [Scale] in
lemma fine_le_wide : fine a ≤ wide a := by trop [lin% a.p_pos]

section
variable {X : Type} {x y : X}

omit [Scale] in
lemma test_open [PseudoMetricSpace X] [IsUltrametricDist X] (hr : 0 < r) :
    IsOpen (closedBall x r) :=
  IsUltrametricDist.isOpen_closedBall x hr.ne'

omit [Scale] in
lemma center [PseudoMetricSpace X] (hr : 0 < r) : x ∈ closedBall x r :=
  mem_closedBall_self hr.le

variable {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {f g : X → E}

namespace BallJet

lemma norm (h : BallJet x r f M) (hy : y ∈ closedBall x r) : ‖f y‖ ≤ M :=
  (h.jet y hy).norm

lemma centerJet (h : BallJet x r f M) : JetBound {v | ‖v‖ ≤ r} f x M :=
  h.jet x (center h.pos)

lemma nonneg (h : BallJet x r f M) : 0 ≤ M := h.centerJet.nonneg

lemma mono (h : BallJet x r f M) (hle : M ≤ N) : BallJet x r f N :=
  ⟨h.pos, h.reg, fun y hy => (h.jet y hy).mono hle⟩

lemma shrink (h : BallJet x r f M) (hs' : 0 < s) (hs : s ≤ r) : BallJet x s f M :=
  ⟨hs', h.reg.mono (closedBall_subset_closedBall hs), fun y hy =>
    (h.jet y (closedBall_subset_closedBall hs hy)).mono_set fun _ hv => le_trans hv hs⟩

lemma toFine (h : BallJet x (wide a) f M) : BallJet x (Observer.fine a) f M :=
  h.shrink vpos fine_le_wide

lemma const (hr : 0 < r) (v : E) : BallJet x r (fun _ => v) ‖v‖ :=
  ⟨hr, .const v, fun _ _ => .const v⟩

lemma row {A : X → AsymptoticMatrix3} (h : BallJet x r A N) (i) :
    BallJet x r (fun z => (A z).row i) N :=
  ⟨h.pos, h.reg.row i, fun _ hz => (h.jet _ hz).row i⟩

lemma col {A : X → AsymptoticMatrix3} (h : BallJet x r A N) (j) :
    BallJet x r (fun z => (A z).col j) N :=
  ⟨h.pos, h.reg.col j, fun _ hz => (h.jet _ hz).col j⟩

section
variable [ModelVectorSpace E E₀]

lemma add (hf : BallJet x r f M) (hg : BallJet x r g N) :
    BallJet x r (f + g) (max M N) :=
  ⟨hf.pos, hf.reg.add hg.reg, fun z hz => (hf.jet z hz).add (hg.jet z hz)⟩

lemma sub (hf : BallJet x r f M) (hg : BallJet x r g N) :
    BallJet x r (f - g) (max M N) :=
  ⟨hf.pos, hf.reg.sub hg.reg, fun z hz => (hf.jet z hz).sub (hg.jet z hz)⟩

lemma sum {ι : Type} {s : Finset ι} {f : ι → X → E} (hr : 0 < r)
    (hn : 0 ≤ N)
    (h : ∀ i ∈ s, BallJet x r (f i) N) :
    BallJet x r (∑ i ∈ s, f i) N := by
  rw [Finset.sum_fn]
  exact ⟨hr, .sum fun i hi => (h i hi).reg, fun z hz => .sum hn fun i hi => (h i hi).jet z hz⟩

lemma smul {p : X → 𝓡} (hp : BallJet x r p M) (hf : BallJet x r f N) :
    BallJet x r (fun z => p z • f z) (M * N) :=
  ⟨hp.pos, hp.reg.smul hf.reg, fun z hz => (hp.jet z hz).smul (hf.jet z hz)⟩

lemma const_smul (hf : BallJet x r f N) (c : 𝓡) :
    BallJet x r (c • f) (‖c‖ * N) :=
  (const hf.pos c).smul hf

end

/-! ## Bounds on derivatives -/

variable [IsUltrametricDist X]

lemma diff (hf : BallJet x r f N) (v : X) :
    BallJet x r (dirDerivWithin univ v f) (‖v‖ * (N / r)) :=
  ⟨hf.pos, hf.reg.cds_univ (test_open hf.pos) [v], fun z hz =>
    (hf.jet z hz).dirDerivWithin_of_ball_subset hf.pos (fun _ hu => mem_closedBall_zero_iff.mp hu) v⟩

lemma word (hf : BallJet x r f N) (vs : List X)
    (hv : ∀ v ∈ vs, ‖v‖ ≤ s) :
    BallJet x r (cds univ vs f) (N * (s / r) ^ vs.length) := by
  induction vs with
  | nil => simpa [cds] using hf
  | cons v vs ih =>
    obtain ⟨h, hv⟩ := List.forall_mem_cons.mp hv
    refine ((ih hv).diff v).mono ?_
    rw [List.length_cons, pow_succ]
    have hn := div_nonneg (ih hv).nonneg hf.pos.le
    exact (mul_le_mul_of_nonneg_right h hn).trans_eq (by ring)

variable [ModelVectorSpace X X₀] [ModelVectorSpace E E₀]

/-- Tightening the test bound requires estimating only values. -/
lemma interp (hf : BallJet x r f M) (hn : ∀ z ∈ closedBall x r, ‖f z‖ ≤ N) :
    BallJet x r f N :=
  ⟨hf.pos, hf.reg,
    hf.reg.interp (test_open hf.pos) Subset.rfl (JetThick.closedBall x r).step hf.jet hn⟩

/-- Taylor remainder with directional derivatives. -/
lemma taylor {z} (hf : BallJet z r f N)
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) (hd : ‖y - x‖ ≤ s) (k : ℕ) :
    ‖f y - ∑ i ∈ Finset.range k,
      (i.factorial : 𝓡)⁻¹ • cds univ (List.replicate i (y - x)) f x‖ ≤ N * (s / r) ^ k := by
  have seg t (ht : t ∈ uIcc (0 : 𝓡) 1) :=
    seg_closedBall' hx hy (by rwa [uIcc_of_le zero_le_one] at ht)
  have h := hf.word (List.replicate k (y - x)) (fun v hv => (List.mem_replicate.mp hv).2 ▸ hd)
  simpa using hf.reg.taylor_le_open (test_open hf.pos) k seg (fun t ht => h.norm (seg _ ht))

/-- Order-two remainder. -/
lemma first {z} (hf : BallJet z r f N)
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    ‖f y - f x - dirDerivWithin univ (y - x) f x‖ ≤ N / r ^ 2 * ‖y - x‖ ^ 2 := by
  have h := hf.taylor hx hy le_rfl 2
  simp [Finset.sum_range_succ] at h
  rw [sub_sub]
  exact h.trans_eq (by ring)

end BallJet
end

/-! ## Taylor testing -/

variable {x y : AsymptoticVector3} {f : AsymptoticVector3 → E}
variable {j : ℕ}

lemma BallJet.md_le (hf : BallJet x r f N) (m : Multi j) :
    ‖md m f x‖ ≤ N / r ^ j := by
  have h := hf.word (m.val.toList.map asymptoticUnitVec) (s := 1) (by simp [norm_asymptoticUnitVec])
  simpa only [List.length_map, Multiset.length_toList, m.prop, div_pow,
    one_pow, mul_one_div, md] using h.centerJet.norm

lemma BallJet.offset (hr : 0 < r) : BallJet x r (fun y => y - x) r :=
  ⟨hr, RegularOn.id.sub (.const x), fun _ hy =>
    ((CJetOffset.id_box _ hr.le).sub_const _).cjet (mem_closedBall_iff_norm.mp hy)⟩

lemma BallJet.monomial (hr : 0 < r) (m : Multi j) :
    BallJet x r (fun y => m.mono (y - x)) (r ^ j) := by
  induction j with
  | zero =>
    rw [m.eq_nil_of_card_zero]
    simp only [Multi.mono_nil, pow_zero]
    exact (BallJet.const hr _).mono (le_of_eq norm_one)
  | succ j ih =>
    obtain ⟨i, m, rfl⟩ := m.exists_eq_cons_of_succ
    simp only [Multi.mono_cons, pow_succ']
    have h := BallJet.offset (x := x) hr
    have hi : BallJet x r (fun y => (y - x) i) r :=
      ⟨h.pos, h.reg.apply i, fun z hz => (h.jet z hz).apply i⟩
    exact hi.smul (ih m)

/-- Multinomial coefficients via the recursion. -/
def multinomial : (j : ℕ) → Multi j → 𝓡
  | 0 => fun _ => 1
  | j + 1 => ∑ i, pshift i (multinomial j)

lemma multinomial_le (j) : ‖multinomial j‖ ≤ 1 := by
  induction j with
  | zero => simp [multinomial]
  | succ j ih =>
    rw [multinomial]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => (norm_pshift i _).trans_le ih)

lemma directional [ModelVectorSpace E E₀] (hf : RegularAt f x) (u : AsymptoticVector3) (j) :
    cds univ (List.replicate j u) f x =
      ∑ m, multinomial j m • m.mono u • md m f x := by
  induction j generalizing f with
  | zero =>
    rw [Fintype.sum_subsingleton _ Sym.nil]
    simp [multinomial, cds]
  | succ j ih =>
    rw [List.replicate_succ', cds_append, cds_singleton, ih (hf.cd u), multinomial]
    simp_rw [md_comm hf]
    conv_lhs => enter [2, m]; rw
      [dirDerivWithin_eq_sum_asymptoticUnitVec, Finset.smul_sum, Finset.smul_sum]
    simp_rw [Finset.sum_apply, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pshift_sum i _ (fun m a => a • m.mono u • md m f x) (by simp)]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Multi.mono_cons, md_cons hf, mul_comm, mul_smul]

/-- Divided monomial (Taylor normalization). -/
def divided (x : AsymptoticVector3) (m : Multi j) : AsymptoticVector3 →ₗ[𝓡] Velocity where
  toFun v := ((j.factorial : 𝓡)⁻¹ * multinomial j m) •
    fun y => m.mono (y - x) • v
  map_add' v w := funext fun _ => by simp only [Pi.smul_apply, smul_add, Pi.add_apply]
  map_smul' c v := funext fun _ => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm _ c, smul_comm _ c]

lemma divided_apply (x) (m : Multi j) (v) :
    divided x m v = ((j.factorial : 𝓡)⁻¹ * multinomial j m) •
      fun y => m.mono (y - x) • v := rfl

lemma divided_nil (x v) : divided x Sym.nil v = fun _ => v := by
  rw [divided_apply]
  simp [multinomial]

lemma BallJet.divided (hr : 0 < r) (m : Multi j) (v) :
    BallJet x r (divided x m v) (r ^ j * ‖v‖) := by
  exact (((monomial hr m).smul (.const hr v)).const_smul _).mono
    (mul_le_of_le_one_left (by positivity) (by
      rw [norm_mul, norm_inv, norm_natCast_col (Nat.factorial_ne_zero j), inv_one, one_mul]
      exact (norm_le_pi_norm _ _).trans (multinomial_le _)))

/-- Taylor polynomial through degree k-1. -/
def series (k : ℕ) (x : AsymptoticVector3) (v : Velocity) : Velocity :=
  ∑ j : Fin k, ∑ m : Multi j.val, divided x m (md m v x)

lemma series_eq {v : Velocity} (hv : RegularAt v x) (k) :
    series k x v y = ∑ j ∈ Finset.range k,
      (j.factorial : 𝓡)⁻¹ • cds univ (List.replicate j (y - x)) v x := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [series, Finset.sum_apply, divided_apply, Pi.smul_apply,
    directional hv, Finset.smul_sum, mul_smul]

/-- On shrinking the test ball, the Taylor approximation error in test norm
gains k powers of the radius ratio. -/
lemma BallJet.remainder {v : Velocity} (h : BallJet x r v N) (hs : 0 < s) (hsr : s ≤ r) (k) :
    BallJet x s (v - series k x v) (N * (s / r) ^ k) := by
  have hr := h.pos
  have ht : BallJet x r (series k x v) N := by
    have hn := h.nonneg
    refine BallJet.sum hr hn fun i _ => BallJet.sum hr hn fun m _ => (divided hr m _).mono ?_
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hr _)).mp (h.md_le m)
  refine ((h.sub ht).shrink hs hsr).interp fun z hz => ?_
  rw [Pi.sub_apply, series_eq h.centerJet.reg]
  exact h.taylor (center hr) (closedBall_subset_closedBall hsr hz)
    (mem_closedBall_iff_norm.mp hz) k

lemma BallJet.vary {v : Velocity} (hv : BallJet x r v N) (hs : 0 < s) (hsr : s ≤ r) :
    BallJet x s (v - fun _ => v x) (N * (s / r)) := by
  have eq : series 1 x v = fun _ => v x := by
    unfold series
    rw [Fin.sum_univ_one]
    change (∑ m : Multi 0, Observer.divided x m (md m v x)) = _
    rw [Fintype.sum_subsingleton _ Sym.nil, md_nil, divided_nil]
  simpa only [eq, pow_one] using hv.remainder hs hsr 1

/-! ## Matrix helpers -/

section
variable (A B : AsymptoticMatrix3) (i : Fin 3) {c : 𝓡}

lemma col_add : (A + B).col i = A.col i + B.col i := rfl
lemma col_sub : (A - B).col i = A.col i - B.col i := rfl
lemma col_smul : (c • A).col i = c • A.col i := rfl

lemma row_add : (A + B).row i = A.row i + B.row i := rfl
lemma row_sub : (A - B).row i = A.row i - B.row i := rfl
lemma row_smul : (c • A).row i = c • A.row i := rfl
lemma row_mul : (A * B).row i = A.row i ᵥ* B := rfl

lemma col_le : ‖A.col i‖ ≤ ‖A‖ :=
  (norm_le_pi_norm Aᵀ.row i).trans_eq A.norm_transpose

lemma by_rows {A : AsymptoticMatrix3} (h : ∀ i, ‖A.row i‖ ≤ N) : ‖A‖ ≤ N :=
  (pi_norm_le_iff_of_nonempty A.row).mpr h

lemma by_cols {A : AsymptoticMatrix3} (h : ∀ i, ‖A.col i‖ ≤ N) : ‖A‖ ≤ N :=
  A.norm_transpose.symm.trans_le (by_rows h)

end

end StableCascade.Observer

end

end OAI.MathematicalPhysics.NavierStokes
