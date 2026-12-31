module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import Mathlib.Analysis.Calculus.SmoothSeries
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox

/-!
# Harmonic series and exact representation of divided vertices

The angle-adapted symbols of `Shift` represent Fourier entries of a normal
form and its commutation error. Here:

* Smooth Fourier series bounds and reconstruction of generators.
  `harmonic` gives rapid jet decay of the spatial coefficient with parameters;
  `jet_series`, `series_tail` sum such bounds. Use normalized frequency
  coordinates, then pull back along any allowed plot to get `resolves`.
* Exact Fourier bookkeeping: composition with each generator over a capped
  intermediate port amounts to taking a spatial Fourier coefficient of a
  sum over generator shifts, `slot_chain`. This gives us the formula
  `error_edge_capped` for the error, assuming cap compatibility and smoothness.
  Compatibility follows from support estimates.
* Thus we have a shift-wise symbol representative (`Record`) for each of
  the three main operators in play. Therefore temporal regularity and mask
  price, by rapid decay of off-plane coefficients.
* `conclude` assembles the division estimates given a deterministic price
  lemma for any such representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Micro Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Budget} {p q r A : Hy ℝ}

/-! ## Fourier series -/

theorem global_cd {f : Hy (X → Y)}
    (h : ∀ x : Hy X, AllJetAt b A f x) (n : ℕ) :
    Ev (ContDiff ℝ n f) :=
  (ev_forall.mpr fun x => (h x n).cd).mono fun h => contDiff_iff_contDiffAt.mpr h

section

variable {F : Hy (X → V 3 → ℂ)}

private theorem max_coord (x : Hy (V 3)) :
    ∃ i : Fin 3, Ev (‖x‖ ≤ ‖x i‖) := by
  by_contra! h
  have h' : Ev (∀ i, ¬ ‖x‖ ≤ ‖x i‖) := eventually_all.mpr fun i => ev_not.mpr (h i)
  apply ev_const.mp
  refine h'.mono fun h => ?_
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  exact h i ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ j))

private theorem pd_snd_eq {f : X → V 3 → ℂ} (h : ContDiff ℝ 1 (Function.uncurry f))
    (i : Fin 3) (z : X × V 3) :
    pd i (f z.1) z.2 = fderiv ℝ (Function.uncurry f) z (0,Pi.single i 1) := by
  have d := (h.differentiable one_ne_zero z).hasFDerivAt
  exact congrArg (· (Pi.single i 1))
    (d.comp (f := fun x => (z.1, x)) z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv

/-- Fourier decay with parameters. -/
theorem harmonic
    (per : Ev (∀ x, TPer (F x)))
    (h : ∀ z : Hy (X × V 3), AllJetAt b A (Function.uncurry F) z)
    (k : Hy (Λ 3)) (n : ℕ) (x : Hy X) :
    AllJetAt b (A / size k^n) (fun y => analyze (F y) k) x := by
  induction n generalizing F with
  | zero =>
    simp only [pow_zero, div_one]
    exact allJetAt_analyze (fun z _ n => (h _ n).cd)
      (fun z _ => (Steps.id.pair Steps.const).pull (h (x,z))) k
  | succ n ih =>
    by_cases lo : size k ≲[b] 1
    · exact (ih per h).mono (by simp only [pow_succ]; ugrow [lo, size_one k b])
    obtain ⟨i,hi⟩ := max_coord (freq k)
    let c : Hy ℂ := Complex.I * freq k i
    have big : size k ≲[b] ‖c‖ := by
      simp only [c,norm_mul,Complex.norm_I,Complex.norm_real,one_mul]
      ugrow [lo, hi, size_same k]
    have hf : Ev (ContDiff ℝ 1 (Function.uncurry F)) := global_cd h 1
    have dj := ih (F := fun y => pd i (F y)) (per.mono fun h x => (h x).pd i) fun z =>
      (((h z).fderiv.clm_apply_const (c := (0,Pi.single i 1)) (.const _)).mono (by ugrow [])).congr
        (hf.mono fun h => Eventually.of_forall (pd_snd_eq h i))
    have j : AllJetAt b (size k)⁻¹ (fun _ => c⁻¹) x := .const (by
      simp only [norm_inv]; ugrow [big, size_one k b])
    have hn : Ev (‖c‖ ≠ 0) := by ugrow [big, size_one k b]
    refine ((j.mul dj).mono (by simp only [pow_succ]; ugrow [])).congr ?_
    filter_upwards [per, hf, hn] with _ hp hf hc
    refine Eventually.of_forall fun y => ?_
    have cd : ContDiff ℝ 1 (F y) := hf.comp (contDiff_const.prodMk contDiff_id)
    beta_reduce
    rw [analyze_pd (hp y) cd, diffOp_apply]
    exact (inv_mul_cancel_left₀ (norm_ne_zero_iff.mp hc) _).symm

end

open scoped ENat

theorem jnorm_series [CompleteSpace Y] {ι : Type} {f : ι → X → Y} {u : ι → ℝ} (hu : Summable u)
    {n : ℕ} (h : ∀ i x, ContDiffAt ℝ n (f i) x ∧ jnorm n (f i) x ≤ u i) (x : X) :
    ContDiffAt ℝ n (fun y => ∑' i, f i y) x ∧
    jnorm n (fun y => ∑' i, f i y) x ≤ ∑' i, u i := by
  have hc (i) : ContDiff ℝ (n : ℕ∞) (f i) :=
    contDiff_iff_contDiffAt.mpr fun x => (h i x).1
  have hv : ∀ i : ℕ, (i : ℕ∞) ≤ n → Summable u := fun _ _ => hu
  have hb (k : ℕ) (i : ι) (y : X) (hk : (k : ℕ∞) ≤ n) :
      ‖iteratedFDeriv ℝ k (f i) y‖ ≤ u i :=
    (iteratedFDeriv_le_jnorm (show k ≤ n by exact_mod_cast hk)).trans (h i y).2
  refine ⟨(contDiff_tsum hc hv hb).contDiffAt, jnorm_le_iff.mpr fun k hk => ?_⟩
  have he : (k : ℕ∞) ≤ n := by exact_mod_cast hk
  rw [iteratedFDeriv_tsum_apply hc hv hb he]
  exact tsum_of_norm_bounded hu.hasSum fun i => hb k i x he

theorem jet_series [CompleteSpace Y] {ι : Type} [Nonempty ι] {f : Hy (ι → X → Y)}
    (u : ι → ℝ) (hu : Summable u)
    (h : ∀ (i : Hy ι) (x : Hy X), AllJetAt b (A * u i) (f i) x)
    (x : Hy X) :
    AllJetAt b A (fun y => ∑' i, f i y) x := by
  intro n
  obtain ⟨C,hC,_,hh⟩ := jetAt_uniform b (fun _ : ι × X => True) (fun _ => n)
    (fun z => A * u z.1) (fun z => f z.1) Prod.snd (fun z _ => h z.1 z.2 n)
  have hb : (C * |A|) * (∑' i, |u i|) ≲[b] A := by ugrow [hC]
  apply JetAt.of_bound hb
  filter_upwards [hh] with _ hh
  rw [← tsum_mul_left]
  refine jnorm_series (hu.abs.mul_left (C * |A|)) (fun i y => ?_) x
  simpa only [abs_mul, mul_assoc] using hh (i,y) trivial

theorem series_tail [CompleteSpace Y] {ι : Type} [Nonempty ι] {f : Hy (ι → X → Y)}
    {F : Hy (X → Y)} (hs : Ev (∀ x, HasSum (fun i => f i x) (F x)))
    (u : ι → ℝ) (hu : Summable u) (s : Hy (Finset ι))
    (h : ∀ i : Hy ι, Ev (i ∉ s) → ∀ x : Hy X, AllJetAt b (A * u i) (f i) x) (x : Hy X) :
    AllJetAt b A (fun y => ∑ i ∈ s, f i y - F y) x := by
  classical
  let g : Hy (ι → X → Y) := fun i y => (if i ∈ s then f i y else 0) - f i y
  refine (jet_series (A := A) (f := g) u hu (fun i y => ?_) x).congr ?_
  · by_cases hi : Ev (i ∈ s)
    · exact AllJetAt.zero.congr (hi.mono fun hi => Eventually.of_forall fun _ => by simp [g,hi])
    · have hn := ev_not.mpr hi
      exact (h i hn y).neg.congr (hn.mono fun hi => Eventually.of_forall fun _ => by simp [g,hi])
  · filter_upwards [hs] with _ hs
    refine Eventually.of_forall fun y => ?_
    have hf : HasSum (fun i => if i ∈ s then f i y else 0) (∑ i ∈ s, f i y) := by
      rw [← Finset.sum_congr (g := fun i => f i y) (s₁ := s) rfl (fun i hi => ite_eq_left (α := Y) hi)]
      exact hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right hi)
    exact (hf.sub (hs y)).tsum_eq.symm

theorem summable_size : Summable (fun k => (size k^4)⁻¹) := by
  refine (summable_sob (n := 3) (s := -4) (by norm_num)).congr ?_
  intro k
  rw [sob_apply, Real.rpow_neg (brk_pos _).le, Real.rpow_ofNat, size]

private theorem span_cost (hp : Ev (0 < p)) {l k : Hy (Λ 3)}
    (hk : Ev (k ∉ spanSet p l)) :
    A / size k^6 ≲[b] (A * (size l^2 / p)) * (size k^4)⁻¹ := by
  have low : Ev (Real.sqrt p ≤ ‖freq l‖ + ‖freq k‖) := by
    simp only [mem_span,freq_sub,not_le] at hk
    exact hk.mono fun h => h.le.trans (norm_sub_le ..)
  ugrow [hp, low, size_freq k b, size_freq l b, size_one k b, size_one l b]

theorem Steps.smul {c : Hy ℝ} {f : Hy (X → Y)} {x : Hy X} {B : Hy ℝ}
    (hf : Steps b A f x) (hle : c*A ≲[b] B) :
    Steps b B (fun y => c • f y) x := by
  unfold Steps
  simp only [← smul_sub]
  exact (hf.step.const_smul .rfl).mono hle

private abbrev Point := ℝ × V 3 × V 3

section

variable {g : Hy Gen} (hg : GenGood b q g) (hq : Ev (q ≠ 0))
include hg hq

private theorem gen_cd (n : ℕ) : Ev (∀ t ξ, ContDiff ℝ n (fun z => g t (z,ξ))) :=
  ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    global_cd (fun _ => gen_jet hg hq Steps.const Steps.id Steps.const) n

private theorem rise (k : Hy (Λ 3)) (n : ℕ) (x : Hy Point) :
    AllJetAt b (q / size k^n) (fun y => tone g k y.1 y.2.1 (q • y.2.2)) x := by
  let F : Hy (Point → V 3 → ℂ) := fun y z => g y.1 (z + y.2.1, q • y.2.2)
  have per : Ev (∀ y, TPer (F y)) := hg.per.mono fun hp y z l => by
    unfold F
    rw [add_right_comm]
    exact hp ..
  have h (z : Hy (Point × V 3)) : AllJetAt b q (Function.uncurry F) z :=
    gen_jet hg hq Steps.fst.proj₁ (Steps.snd.plus Steps.fst.proj₂.proj₁)
      (Steps.fst.proj₂.proj₂.smul (by ugrow []))
  refine (harmonic per h k n x).congr ?_
  filter_upwards [hg.per, gen_cd hg hq 0] with _ hp hc
  refine Eventually.of_forall fun y => ?_
  unfold tone
  exact ((hp y.1 (q • y.2.2)).analyze_comp_add (integrable_tvol (hc _ _).continuous) _ k).symm

private theorem rise_tail (hp : Ev (0 < p)) (l : Hy (Λ 3)) (x : Hy Point) :
    AllJetAt b (q * (size l^2 / p))
      (fun y => album g p l y.1 y.2.1 (q • y.2.2) - g y.1 (y.2.1,q • y.2.2)) x := by
  have hs : Ev (∀ y : Point, HasSum (fun k => tone g k y.1 y.2.1 (q • y.2.2))
      (g y.1 (y.2.1,q • y.2.2))) := by
    filter_upwards [hg.per, gen_cd hg hq 2] with _ hp hc y
    unfold tone
    exact hasSum_analyze (hp y.1 (q • y.2.2)) (hc _ _) (by norm_num) _
  unfold album
  exact series_tail hs _ summable_size (spanSet p l) (fun k hk y =>
    (rise hg hq k 6 y).mono (span_cost hp hk)) x

end

theorem resolves {g : Hy Gen} (hg : GenGood b q g) (hq : Ev (q ≠ 0)) (hp : Ev (0 < p)) :
    Resolves b p q g := by
  constructor
  · intro X _ _ t z u x ht hz hu k n
    refine ((ht.pair (hz.pair (hu.smul (c := q⁻¹) (by ugrow [])))).pull
      (rise hg hq k n _)).congr ?_
    exact hq.mono fun e => Eventually.of_forall fun y => by simp only [smul_inv_smul₀ e]
  · intro X _ _ t z u x ht hz hu l
    refine ((ht.pair (hz.pair (hu.smul (c := q⁻¹) (by ugrow [])))).pull
      (rise_tail hg hq hp l _)).congr ?_
    exact hq.mono fun e => Eventually.of_forall fun y => by simp only [smul_inv_smul₀ e]

theorem kit [Freq] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {d : Hy (Triad I J K)} {a c : Mode} {ω : Bool}
    (h : Triad.Good b a c ω d A) : Kit b a c ω d A :=
  ⟨h, resolves h.fst (scales h).np h.hp.pos, resolves h.snd (scales h).nq h.hp.pos,
    resolves h.out (scales h).nr h.hp.pos⟩

/-! ## Composition, shift by shift -/

section
variable {I J K P : Type} (T : Vertex I J K)

private theorem mat_fire (k i j) :
    mat T k (i,j) = fire T (unit i) (unit j) k := by rw [fire_unit]; rfl

theorem mat_pre_left {s : Set I} [Fintype s] {S : Op P I}
    (h : OutSupp s S) (k : K) (i : P) (j : J) :
    mat (T ∘ₗ onFst J S) k (i,j) = ∑ a : s, mat S a i * mat T k (a,j) := by
  rw [mat_fire, fire_pre_fst]
  calc
    _ = ∑ a : s, mat ((fire T).flip (unit j)) k a * mat S a i :=
      apply_eq_sum (T := (fire T).flip (unit j)) (.inr (h.write (unit i))) k
    _ = _ := Finset.sum_congr rfl fun a _ => by rw [mul_comm, mat_fire]; rfl

theorem mat_pre_right {s : Set J} [Fintype s] {S : Op P J}
    (h : OutSupp s S) (k : K) (i : I) (j : P) :
    mat (T ∘ₗ onSnd I S) k (i,j) = ∑ a : s, mat S a j * mat T k (i,a) := by
  rw [mat_fire, fire_pre_snd]
  calc
    _ = ∑ a : s, mat (fire T (unit i)) k a * mat S a j :=
      apply_eq_sum (.inr (h.write (unit j))) k
    _ = _ := Finset.sum_congr rfl fun a _ => by rw [mul_comm, mat_fire]; rfl

end

variable {I J K : Type}

theorem box_gen [Fintype I] (R θ : ℝ) (g : Gen) (t : ℝ) :
    Box (portBox R) (portBox R) (genOp I R θ g t) := by
  rw [genOp]; exact box_op ..

open scoped Classical

theorem mat_gen [Fintype I] {R : ℝ} (θ : ℝ) (g : Gen) (t : ℝ)
    (j i : Port I) (hj : j ∈ portBox R) (hi : i ∈ portBox R) :
    mat (genOp I R θ g t) j i = if j.2 = i.2 then
      analyze (fun x => g t (x, qtCenter θ j.1 i.1)) (j.1-i.1) else 0 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  rw [genOp, mat_op_eq _ _ hj hi, mat_qt, xhat_entry]
  by_cases e : b = a
  · simp [e]
  · simp [e]
    exact congrFun (map_zero (analyze (n := 3))) _

private theorem analyze_const_mul (a : ℂ) (f : V 3 → ℂ) (k : Λ 3) :
    analyze (fun x => a * f x) k = a * analyze f k :=
  congrFun (map_smul analyze a f) k

/-- Sum the chain through a generator over one intermediate port.
`e` indexes the intermediate wave vector by the generator shift.
Outside the box `s` the normal factor `N` vanishes; this allows
ignoring the cap in the generator formula. -/
theorem slot_chain (p : ℝ) (l : Λ 3) {s : Set (Port I)} [Fintype s]
    (e : Λ 3 ≃ Λ 3) (i : I)
    (G N : Port I → ℂ) (f : Gen) (t : ℝ) (ξ : V 3)
    (core : Λ 3 → V 3 → ℂ)
    (hg : ∀ k j, (e k, j) ∈ s →
      G (e k,j) = if j = i then analyze (fun x => f t (x,ξ)) k else 0)
    (hn : ∀ k, N (e k,i) = smallShift p (l-k) * analyze (core k) (l-k))
    (off : ∀ a ∉ s, N a = 0) :
    ∑ a : s, G a * N a =
      ∑ k ∈ spanSet p l, analyze (fun x => tone f k t x ξ * core k x) l := by
  let entry (a : Port I) := G a * N a
  have h : HasSum entry (∑ a : s, G a * N a) :=
    (Subtype.val_injective.hasSum_iff (g := fun a : s => a.val) (f := entry) (fun a ha =>
      mul_eq_zero.mpr (.inr (off a (fun h => ha ⟨⟨a,h⟩,rfl⟩))))).mp (hasSum_fintype _)
  let w (k) := (e k, i)
  have inj : Function.Injective w := fun _ _ h => e.injective (congrArg Prod.fst h)
  have not_hit (a : Port I) (ha : a ∉ Set.range w) : entry a = 0 := by
    unfold entry
    by_cases mem : a ∈ s
    · obtain ⟨m,j⟩ := a
      obtain ⟨k,rfl⟩ := e.surjective m
      have he : j ≠ i := fun h => ha (h ▸ (show w k ∈ Set.range w from ⟨_,rfl⟩))
      rw [hg _ _ mem, ite_eq_right he, zero_mul]
    · rw [off a mem, mul_zero]
  refine ((inj.hasSum_iff not_hit).mpr h).unique ?_
  have hit (k : Λ 3) (hk : k ∈ spanSet p l) :
      (entry ∘ w) k = analyze (fun x => tone f k t x ξ * core k x) l := by
    have n : N (e k,i) = analyze (core k) (l-k) := by
      rw [hn, smallShift, ite_eq_left (mem_span.mp hk), one_mul]
    simp only [tone,mul_assoc]
    rw [analyze_osc_mul, analyze_const_mul, ← n]
    unfold Function.comp entry w
    by_cases m : (e k,i) ∈ s
    · rw [hg _ _ m, ite_eq_left rfl]
    · rw [off _ m, mul_zero, mul_zero]
  rw [← Finset.sum_congr rfl hit]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  unfold Function.comp entry w
  rw [hn, smallShift, ite_eq_right (mt mem_span.mpr hk), zero_mul, mul_zero]

/-- Discrepancy off the convolution plane. -/
def jump (i : Port I) (j : Port J) (k : Port K) := k.1 - i.1 - j.1

theorem jump_freq (i : Port I) (j : Port J) (k : Port K) :
    freq k.1 - freq j.1 - freq (jump i j k) = freq i.1 := by
  rw [jump, freq_sub, freq_sub]
  abel

def read (i : Port I) (j : Port J) (k : Port K) :
    (V 3 → TriMatrix I J K) →ₗ[ℂ] ℂ where
  toFun f := analyze (fun x => f x k.2 (i.2,j.2)) (jump i j k)
  map_add' _ _ := congrFun (map_add analyze _ _) _
  map_smul' _ _ := congrFun (map_smul analyze _ _) _

theorem read_eq (i : Port I) (j : Port J) (k : Port K) (f) :
    read i j k f = analyze (fun x => f x k.2 (i.2,j.2)) (jump i j k) := rfl

abbrev FamilySym (I J K : Type) := Λ 3 → Symbol (TriMatrix I J K)

/-- Entry at ports supplied by a family of symbols. -/
def edge (s : FamilySym I J K) (t : ℝ) (i : Port I) (j : Port J) (k : Port K) :=
  read i j k (fun x => s (jump i j k) t x (freq j.1) (freq k.1))

abbrev Capped (R : ℝ) (T : FVertex I J K) :=
  Box (portBox R ×ˢ portBox R) (portBox R) T

section
variable (d : Triad I J K) (t : ℝ) (i : Port I) (j : Port J) (k : Port K)
    {R : ℝ} (bn : Capped R (d.normal t))

theorem vertex_edge : mat (d.vertex t) k (i,j) = edge (actual d) t i j k := by
  simp only [Triad.mat_vertex, edge, actual, jump_freq, read_eq]; rfl

theorem normal_edge : mat (d.normal t) k (i,j) = edge (normalSym d) t i j k := by
  simp only [Triad.mat_normal, edge, normalSym, read_eq, Matrix.smul_apply,
    smul_eq_mul, analyze_const_mul]; rfl

include bn

theorem path_f [Fintype I] (hi : i ∈ portBox R) :
    mat (d.normal t ∘ₗ onFst _ (genOp I R 0 d.f t)) k (i,j) =
      ∑ l ∈ spanSet d.p (jump i j k),
        read i j k (fun x => actF d (jump i j k) l t x (freq j.1) (freq k.1)) := by
  let := (portBox_finite R (I := I) (n := 3)).fintype
  rw [mat_pre_left _ (box_gen ..).out]
  simp only [read_eq,actF,jump_freq,Matrix.smul_apply,smul_eq_mul]
  refine slot_chain (s := portBox R) _ _ (Equiv.addRight i.1) i.2
    (fun a => mat _ a i) (fun a => mat _ k (a,j)) _ _ _ _ ?_ ?_ ?_
  · intro l a ha
    rw [mat_gen _ _ _ _ _ ha hi, qtCenter_zero]
    simp
  · intro l
    have e : k.1 - (l+i.1) - j.1 = jump i j k - l := by unfold jump; abel
    simp [Triad.mat_normal,e]
  · exact fun a ha => bn.inp.mat_eq_zero k (fun m => ha m.1)

theorem path_g [Fintype J] (hj : j ∈ portBox R) :
    mat (d.normal t ∘ₗ onSnd _ (genOp J R 0 d.g t)) k (i,j) =
      ∑ l ∈ spanSet d.p (jump i j k),
        read i j k (fun x => actG d l t x (freq j.1) (freq k.1)) := by
  let := (portBox_finite R (I := J) (n := 3)).fintype
  rw [mat_pre_right _ (box_gen ..).out]
  simp only [read_eq,actG,Matrix.smul_apply,smul_eq_mul]
  refine slot_chain (s := portBox R) _ _ (Equiv.addLeft j.1) j.2
    (fun a => mat _ a j) (fun a => mat _ k (i,a)) _ _ _ _ ?_ ?_ ?_
  · intro l a ha
    rw [mat_gen _ _ _ _ _ ha hj, qtCenter_zero]
    simp
  · intro l
    have e : k.1 - i.1 - (j.1+l) = jump i j k - l := by unfold jump; abel
    simp [Triad.mat_normal,e,freq_add]
  · exact fun a ha => bn.inp.mat_eq_zero k (fun m => ha m.2)

theorem path_h [Fintype K] (hk : k ∈ portBox R) :
    mat (genOp K R 1 d.h t ∘ₗ d.normal t) k (i,j) =
      ∑ l ∈ spanSet d.p (jump i j k),
        read i j k (fun x => actH d l t x (freq j.1) (freq k.1)) := by
  let := (portBox_finite R (I := K) (n := 3)).fintype
  rw [mat_comp_sum (.inr bn.out)]
  simp only [read_eq,actH,Matrix.smul_apply,smul_eq_mul]
  refine slot_chain (s := portBox R) _ _ (Equiv.subLeft k.1) k.2
    (fun a => mat _ k a) (fun a => mat _ a (i,j)) _ _ _ _ ?_ ?_ ?_
  · intro l a ha
    rw [mat_gen _ _ _ _ _ hk ha, qtCenter_one]
    simp [eq_comm]
  · intro l
    have e : k.1-l - i.1 - j.1 = jump i j k - l := by unfold jump; abel
    simp [Triad.mat_normal,e,freq_sub]
  · exact fun a ha => bn.out.mat_eq_zero ha _

end

private theorem dot_analyze (f g : ℝ → V 3 → X)
    (cf : ContDiff ℝ 1 (Function.uncurry f))
    (cg : ContDiff ℝ 1 (Function.uncurry g))
    (hg : ∀ t z, deriv (fun s => f s z) t = g t z)
    (L : X →L[ℝ] ℂ) (t : ℝ) (k : Λ 3) :
    HasDerivAt (fun s => analyze (fun z => L (f s z)) k)
      (analyze (fun z => L (g t z)) k) t := by
  refine hasDerivAt_analyze (f := fun s z => L (f s z)) (g := fun z => L (g t z))
    (fun _ _ => (L.contDiff.comp cf).contDiffAt)
    (((L.contDiff.comp cg).comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn)
    (fun z _ => ?_) _
  rw [← hg]
  have h : ContDiff ℝ 1 (fun s => f s z) := cf.comp (contDiff_id.prodMk contDiff_const)
  exact L.hasFDerivAt.comp_hasDerivAt t (h.differentiable one_ne_zero t).hasDerivAt

variable [Fintype I] [Fintype J] [Fintype K]

def cell (u : K) (v : I × J) : TriMatrix I J K →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap

structure SmoothCore (d : Triad I J K) : Prop where
  c (u v : V 3) : ContDiff ℝ 1 (fun y : ℝ × V 3 => d.core y.1 y.2 u v)
  d' (u v : V 3) : ContDiff ℝ 1 (fun y : ℝ × V 3 => dotCore d y.1 y.2 u v)

section
variable {d : Triad I J K} (sm : SmoothCore d)
    (t : ℝ) (i : Port I) (j : Port J) (k : Port K)
include sm

theorem correction_edge :
    mat (dop d.normal t) k (i,j) = edge (correction d) t i j k := by
  have hd : HasDerivAt (fun s => mat (d.normal s) k (i,j)) (edge (correction d) t i j k) t := by
    simp only [Triad.mat_normal, edge, correction, read_eq, Matrix.smul_apply,
      smul_eq_mul, analyze_const_mul]
    exact (dot_analyze (fun s z => d.core s z (freq j.1) (freq k.1))
      (fun s z => dotCore d s z (freq j.1) (freq k.1))
      (sm.c ..) (sm.d' ..) (by intros; rw [dotCore]) (cell k.2 (i.2,j.2))
      t (jump i j k)).const_mul _
  rw [mat_dop, tdiff_eq hd.differentiableAt, hd.deriv]

omit sm in
private theorem combine {Z : Type} [AddCommGroup Z] [Module ℂ Z] {ι L : Type}
    (R : (L → Z) →ₗ[ℂ] ℂ) (s : Finset ι) (a b : L → Z) (f g h : ι → L → Z) :
    R a - (R b + ∑ k ∈ s, R (f k) + ∑ k ∈ s, R (g k) - ∑ k ∈ s, R (h k)) =
      R (fun x => a x - b x - ∑ k ∈ s, (f k x + g k x - h k x)) := by
  rw [show (fun x => a x - b x - ∑ k ∈ s, (f k x + g k x - h k x)) =
    a - b - ∑ k ∈ s, (f k + g k - h k) from funext fun _ => by simp]
  simp only [map_sub, map_sum, map_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

theorem error_edge_capped {R : ℝ} (bn : Capped R (d.normal t))
    (hi : i ∈ portBox R) (hj : j ∈ portBox R) (hk : k ∈ portBox R) :
    mat (d.error R t) k (i,j) = edge (errSym d) t i j k := by
  rw [Triad.error, comm, mat_sub, mat_sub, mat_add, mat_add, vertex_edge, correction_edge sm,
    path_f _ _ _ _ _ bn hi, path_g _ _ _ _ _ bn hj, path_h _ _ _ _ _ bn hk]
  unfold edge errSym
  exact combine ..

end

theorem error_capped (d : Triad I J K) (t : ℝ) {R : ℝ}
    (bv : Capped R (d.vertex t)) (bn : ∀ s, Capped R (d.normal s)) :
    Capped R (d.error R t) := by
  rw [Triad.error,comm]
  exact bv.sub ((((box_dop bn t).add (box_pre_fst (bn t) (box_gen ..).inp)).add
    (box_pre_snd (bn t) (box_gen ..).inp)).sub ((box_gen ..).comp (bn t)))

/-! ## Symbolic representatives -/

abbrev Symbolizes (s : FamilySym I J K) (T : ℝ → FVertex I J K) :=
  ∀ (t : ℝ) (i : Port I) (j : Port J) (k : Port K), mat (T t) k (i,j) = edge s t i j k

variable [Freq]

/-- Angular symbolic estimate and quantization together. -/
structure Record (b : Budget) (τ ω : Bool) (p q r A : Hy ℝ)
    (s : Hy (FamilySym I J K)) (T : Hy (ℝ → FVertex I J K)) : Prop where
  scales : Scales b p q r
  hot (l : Hy (Λ 3)) : WarmShift b τ ω p q r A l (s l)
  exact_repr : Ev (Symbolizes s T)
  boxed : Ev (∀ t, Boxed (T t))

variable {τ ω : Bool} {s : Hy (FamilySym I J K)} {T : Hy (ℝ → FVertex I J K)}

def Safe (R : ℝ) (s : FamilySym I J K) :=
  ∀ t i j k, edge s t i j k ≠ 0 → i ∈ portBox R ∧ j ∈ portBox R ∧ k ∈ portBox R

omit [Freq] in
theorem edge_supp {t : Hy ℝ} {i : Hy (Port I)} {j : Hy (Port J)} {k : Hy (Port K)}
    (h : WarmShift b τ ω p q r A (jump i j k) (s (jump i j k)))
    (hn : Ev (edge s t i j k ≠ 0)) :
    ‖freq i.1‖ ≐[b] p ∧ ‖freq j.1‖ ≐[b] q ∧ ‖freq k.1‖ ≐[b] r := by
  have e : Ev (∃ x, s (jump i j k) t x (freq j.1) (freq k.1) ≠ 0) := by
    refine hn.mono fun hn => ?_
    by_contra! off
    have eq : (fun x => s (jump i j k) t x (freq j.1) (freq k.1)) = 0 := funext off
    exact hn (by rw [edge, eq, map_zero])
  obtain ⟨x,hx⟩ := ev_exists.mp e
  simpa only [jump_freq] using h.supp hx

private theorem port_ok {I : Type} {i : Hy (Port I)} (hb : b ≤ subpow) (hp : Scale p)
    (h : ‖freq i.1‖ ≲[b] p) : Ev (i ∈ portBox capFreq) := by
  have h' : ‖freq i.1‖ ≺ₛ capFreq := by ugrow [hb, hp.cap, h]
  filter_upwards [h'.strict.lt,capFreq_pos] with _ h c
  change ‖freq i.1‖ ≤ capFreq
  simpa only [abs_norm, abs_of_pos c] using h.le

theorem safe (sc : Scales b p q r)
    (h : ∀ l : Hy (Λ 3), WarmShift b τ ω p q r A l (s l)) :
    Ev (Safe capFreq s) := by
  unfold Safe
  refine ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_forall.mpr fun _ => ev_imp.mpr fun hn => ?_
  obtain ⟨hi,hj,hk⟩ := edge_supp (h _) hn
  exact (port_ok sc.budget sc.hp.scale hi.1).and
    ((port_ok sc.budget sc.hq.scale hj.1).and (port_ok sc.budget sc.hr hk.1))

section
omit [Freq] [Fintype I] [Fintype J] [Fintype K]

private theorem capped_emit (m : TriSym I J K) (mask : Λ 3 → ℂ)
    {s : FamilySym I J K} {R : ℝ} (hs : Safe R s)
    (h : Symbolizes s (emit m mask)) (t : ℝ) : Capped R (emit m mask t) := by
  have h' := h t
  unfold emit at h' ⊢
  simp only [mat_liftK] at h'
  refine ⟨inSupp_by_lift ?_, outSupp_by_lift ?_⟩
  · rintro k ⟨i,j⟩ hij
    refine (h' i j k).trans ?_
    refine of_not_not fun hn => ?_
    obtain ⟨hi,hj,_⟩ := hs t i j k hn
    exact hij ⟨hi,hj⟩
  · rintro k hk ⟨i,j⟩
    refine (h' i j k).trans ?_
    exact of_not_not fun hn => hk (hs t i j k hn).2.2

end

omit [Freq] in
theorem error_repr {d : Triad I J K} (sm : SmoothCore d) {R : ℝ}
    (bv : ∀ t, Capped R (d.vertex t)) (bn : ∀ t, Capped R (d.normal t))
    (hs : Safe R (errSym d)) : Symbolizes (errSym d) (d.error R) := by
  intro t i j k
  have c := error_capped d t (bv t) bn
  by_cases hij : (i,j) ∈ (portBox R ×ˢ portBox R)
  · by_cases hk : k ∈ portBox R
    · exact error_edge_capped sm t i j k (bn t) hij.1 hij.2 hk
    · rw [c.out.mat_eq_zero hk]
      exact (of_not_not fun hn => hk (hs t i j k hn).2.2).symm
  · rw [c.inp.mat_eq_zero k hij]
    symm
    refine of_not_not fun hn => ?_
    obtain ⟨hi,hj,_⟩ := hs t i j k hn
    exact hij ⟨hi,hj⟩

omit [Freq] in
theorem window_const (x : Hy (ℝ × V 3)) (u v : Hy (V 3)) :
    Window b τ ω q r Prod.fst Prod.snd (fun _ => u) (fun _ => v) x :=
  .micro (B := 0) .fst .snd .const .const (by ugrow []) (by ugrow [])

private theorem to_box (h : Ev (∀ t, Capped capFreq (T t))) : Ev (∀ t, Boxed (T t)) :=
  h.mono fun h t =>
    (h t).boxed ((portBox_finite _).prod (portBox_finite _)) (portBox_finite _)

section
variable {d : Hy (Triad I J K)} {a c : Mode}
    (h : Triad.Good b a c ω d A)
include h

theorem smooth_core : Ev (SmoothCore d) := by
  have both : Ev (∀ u v,
      ContDiff ℝ 1 (fun y : ℝ × V 3 => d.core y.1 y.2 u v) ∧
      ContDiff ℝ 1 (fun y : ℝ × V 3 => dotCore d y.1 y.2 u v)) :=
    ev_forall.mpr fun u => ev_forall.mpr fun v =>
      (global_cd (fun x => ((window_const x u v).core_res h).1) 1).and
        (global_cd (fun x => dot_jet h (window_const x u v)) 1)
  exact both.mono fun g => ⟨fun u v => (g u v).1, fun u v => (g u v).2⟩

theorem capped_vertex : Ev (∀ t, Capped capFreq (d.vertex t)) := by
  refine (safe (scales h) (actual_shift h)).mono fun s => ?_
  have e : Symbolizes (actual d) d.vertex := vertex_edge d
  unfold Triad.vertex at e ⊢
  exact capped_emit _ _ s e

theorem vertex_record :
    Record b c.orient ω d.p d.q d.r A (actual d) d.vertex :=
  ⟨scales h, actual_shift h, .of_forall (vertex_edge d), to_box (capped_vertex h)⟩

theorem capped_normal : Ev (∀ t, Capped capFreq (d.normal t)) := by
  refine (safe (scales h) (normal_shift h)).mono fun s => ?_
  have e : Symbolizes (normalSym d) d.normal := normal_edge d
  unfold Triad.normal at e ⊢
  exact capped_emit _ _ s e

theorem normal_record :
    Record b c.orient ω d.p d.q d.r (A/d.s) (normalSym d) d.normal :=
  ⟨scales h, normal_shift h, .of_forall (normal_edge d), to_box (capped_normal h)⟩

theorem error_record :
    Record b c.orient ω d.p d.q d.r (A/d.s) (errSym d) (d.error capFreq) := by
  have hot := error_shift (kit h)
  refine ⟨scales h, hot, ?_, to_box ?_⟩
  · filter_upwards [smooth_core h, capped_vertex h, capped_normal h,
      safe (scales h) hot] with _ sm bv bn se
    exact error_repr sm bv bn se
  · filter_upwards [capped_vertex h, capped_normal h] with _ bv bn t
    exact error_capped d t (bv t) bn

end

/-! ## Bounds -/

omit [Freq] in
theorem WarmShift.map {l : Hy (Λ 3)} {c : Hy (Symbol X)}
    (h : WarmShift b τ ω p q r A l c) (L : X →L[ℝ] Y) :
    WarmShift b τ ω p q r A l (fun t z u v => L (c t z u v)) where
  per := h.per.mono fun h t u v => (h t u v).map L
  supp := by
    intro t z u v hn
    exact h.supp (t := t) (z := z) (hn.mono fun hn e => hn (by rw [e, map_zero]))
  good := fun w dep => (h.good w dep).map L

omit [Freq] in
theorem WarmShift.entry {l : Hy (Λ 3)} {c : Hy (Symbol (TriMatrix I J K))}
    (h : WarmShift b τ ω p q r A l c) (i : K) (j : I × J) :
    WarmShift b τ ω p q r A l (fun t z u v => c t z u v i j) :=
  h.map (cell i j)

omit [Freq] in
theorem WarmShift.decay {l : Hy (Λ 3)} {c : Hy (Symbol ℂ)}
    (h : WarmShift b τ ω p q r A l c) (u v : Hy (V 3)) (t : Hy ℝ) (n : ℕ) :
    AllJetAt b (A / size l^n) (fun s => analyze (fun z => c s z u v) l) t :=
  (harmonic (F := fun s z => c s z u v) (h.per.mono fun hp t => hp t u v)
    (fun x => h.good (window_const x u v) Steps.const) l (n+2) t).mono
      (by simp only [pow_add]; ugrow [])

theorem Record.decay (h : Record b τ ω p q r A s T)
    (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)) (t : Hy ℝ) (n : ℕ) :
    AllJetAt b (A / size (jump i j k)^n) (fun t => mat (T t) k (i,j)) t := by
  obtain ⟨a,ha⟩ := ev_eq_const_finite k.2
  obtain ⟨z,hz⟩ := ev_eq_const_finite (i.2,j.2)
  refine (((h.hot (jump i j k)).entry a z).decay (freq j.1) (freq k.1) t n).congr ?_
  filter_upwards [h.exact_repr,ha,hz] with _ h ha hz
  refine Eventually.of_forall fun t => ?_
  beta_reduce
  rw [h, edge, read_eq, ha, hz]

theorem Record.nice (h : Record b τ ω p q r A s T) :
    EntryNice b A T := fun i k t => by simpa using h.decay i.1 i.2 k t 0

omit [Freq] in
theorem brk_ok {i : Hy (Λ 3)} (hp : 1 ≲[b] p) (h : ‖freq i‖ ≐[b] p) :
    brk (freq i) ≲[b] p := by
  rw [show (fun [UIdx] => brk (freq i)) = (fun [UIdx] => size i) by simp only [size]]
  ugrow [size_same i, hp, h]

theorem Record.mask [VertexAPI] (h : Record b τ ω p q r A s T) (t : Hy ℝ) :
    MaskPrice b p q r (T t) A := by
  have sc := h.scales
  refine mask_of_mat (sc.hp.pos.mono fun h => h.le) (sc.hq.pos.mono fun h => h.le)
    (sc.hr.pos.mono fun h => h.le) (h.boxed.mono fun h => h _) fun i j k hn => ?_
  have hn' : Ev (edge s t i j k ≠ 0) := by
    filter_upwards [h.exact_repr,hn] with _ e hn
    rwa [← e]
  obtain ⟨hi,hj,hk⟩ := edge_supp (h.hot _) hn'
  refine ⟨brk_ok (by ugrow [sc.hp.large,sc.budget]) hi,
    brk_ok (by ugrow [sc.hq.large,sc.budget]) hj, brk_ok (by ugrow [sc.large]) hk, ?_⟩
  simpa only [size,jump] using (h.decay i j k t 4).val

/-- Completing division, given deterministic control from an angular representation. -/
theorem conclude [VertexAPI]
    (peak : ∀ {s' : Hy (FamilySym I J K)} {T' : Hy (ℝ → FVertex I J K)}
      {p' q' r' B : Hy ℝ} {τ' : Bool},
      Record b τ' ω p' q' r' B s' T' → ∀ t : Hy ℝ, PeakPrice subpow (T' t) B)
    {a c : Mode} {d : Hy (Triad I J K)}
    (h : Triad.Good b a c ω d A) :
    Triad.Estimates b c.orient ω d A := by
  have n := normal_record h
  have e := error_record h
  refine ⟨heat h, (vertex_record h).nice, n.nice, ⟨A, h.tame, ?_⟩,
    fun t => ⟨n.mask t, peak n t⟩, fun t => ⟨e.mask t, peak e t⟩⟩
  have le : A / d.s ≲[b] A := by unfold Triad.s; ugrow [(scales h).big]
  exact fun i k t => ((e.nice i k t).mono le).mono_budget h.budget

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal
