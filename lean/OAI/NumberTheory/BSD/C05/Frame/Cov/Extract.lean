module
public import OAI.NumberTheory.BSD.C05.Frame.Output
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Spin
import OAI.NumberTheory.BSD.C05.Frame.Saturation
import OAI.NumberTheory.BSD.C05.Frame.Cov.Image
import OAI.NumberTheory.BSD.C05.Frame.Cov.Sample

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace OAI.NumberTheory.BSD.GFrame
namespace Cov.Select
open Filter Topology
open scoped RealInnerProductSpace Studio.Fast

/-! ## Finite error list -/

variable {m : ℕ}

abbrev Grid (m) := Bool × QGrid.Index (Param m)

abbrev Index (m : ℕ) :=
  Grid m ⊕ (Grid m × Grid m) ⊕ (Grid m × Grid m) ⊕ (Bool × NullIndex m)

local notation "pt" => QGrid.point (Param m)

section
variable (B : Bench) (s : B.State) (α : ℝ)

/-- Pairing discrepancy along a deterministic frame. -/
def offset (F : Frame B.ι m) (b b' : Bool) (x y : Param m) :=
  B.echo s b b' (run F x) (run F y) - gram α x y

lemma offset_symm (F : Frame B.ι m) (b b') (x y) :
    offset B s α F b b' x y = offset B s α F b' b y x := by
  unfold offset
  rw [B.echo_symm, gram_comm]

lemma quad_offset (F : Frame B.ι m) (b b') (x) :
    Quad (offset B s α F b b' x) :=
  ((B.echo_quad ..).comp (run F)).sub (gram_quad ..)

/-- Nonnegative errors, sampled only finitely many times:
* RMS input error for r (we sample the norm, not the square)
* Euler
* pairing (on projected grids to ensure allowedness)
* optimizer residual (on null grids).
-/
def err (F : Frame B.ι m) : Index m → ℝ
  | .inl (b,i) => wnorm B.w (B.errR b (run F (pt i)))
  | .inr (.inl ((b,i),(b',j))) => |B.errE b b' (run F (pt i)) (run F (pt j))|
  | .inr (.inr (.inl ((b,i),(b',j)))) =>
    |offset B s α F b b' (proj b (pt i)) (proj b' (pt j))|
  | .inr (.inr (.inr (b,i))) => s.res (s.G (B.test b (run F (nullPoint b i))))

lemma err_nonneg (F) (i : Index m) : 0 ≤ err B s α F i := by
  rcases i with _ | (_ | (_ | _))
  · exact wnorm_nonneg ..
  · exact abs_nonneg _
  · exact abs_nonneg _
  · exact s.res_nonneg _

lemma err_onFrame (A : Setup B.ι) (F) (i : Index m) :
    err B s α (A.change.onFrame F) i = err (B.pull A.change) s α F i := by
  rcases i with _ | (_ | (_ | _)) <;>
    simp only [err, offset, Change.run_onFrame] <;> rfl

lemma slow_err [Palette] (i : Index m) : Slow (fun F => err B s α F i) := by
  rcases i with _ | (_ | (_ | _)) <;>
    simp only [err, offset] <;> fun_prop

end

variable (B : ℕ → Bench) (s : ∀ n, (B n).State) (α : ℝ)

def pulled (A : ∀ n, Setup (B n).ι) (n : ℕ) :=
  (B n).pull (A n).change

section
variable [Palette]

lemma tendsto_err (h : Mirror B s α) (hm : 2 ≤ m) (i : Index m) :
    Tendsto (fun n => av (cols _ m) (fun F => err (B n) (s n) α F i)) atTop (𝓝 0) := by
  apply viaTail
  intro u
  have t : (scope (fun n => (B n).ι) m u).Tiny (fun n F => err (B n) (s n) α F i) := by
    rcases i with _ | (_ | (_ | _))
    · exact (h.tiny_errR ..).lower
    · exact h.tiny_errE ..
    · exact (h.sharp u hm (proj_allowed ..) (proj_allowed ..)).abs
    · exact h.tiny_res u _ (nullPoint_null ..)
  exact t.tendsto_zero fun _ => (slow_err ..).integrable

lemma sample_error (A : ∀ n, Setup (B n).ι)
    (h : Mirror (pulled B A) s α) (hm : 2 ≤ m) (i : Index m) :
    Sample.Error A (fun n F => err (B n) (s n) α F i) where
  nonneg _ _ := err_nonneg ..
  cont _ := by
    rcases i with _ | (_ | (_ | _)) <;>
      simp only [err, offset, Bench.echo, Bench.gv] <;> fun_prop
  int n := by
    simp only [err_onFrame]
    exact (slow_err ((B n).pull (A n).change) (s n) α i).integrable
  small := by
    simp only [err_onFrame]
    exact tendsto_err _ _ _ h hm i

end

/-! ## Moment estimates -/

section
variable (D : Bench)

def moment (k : ℕ) (z : Pair D.ι) := ∑ l, D.w l * D.c z l ^ (2*k)

lemma moment_nonneg (k z) : 0 ≤ moment D k z :=
  Finset.sum_nonneg fun l _ => mul_nonneg (D.w_nonneg l) ((even_two_mul _).pow_nonneg _)

lemma cont_moment (k) : Continuous (moment D k) := by
  unfold moment; fun_prop

lemma slow_moment (k) : Slow (moment D k) := by
  unfold moment; fun_prop

lemma norm_bound (F : Frame D.ι m) {C R : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, moment D 1 ((F i).1, (F j).2) ≤ C ^ 2)
    (x : Param m) (hx : ‖x‖ ≤ R) :
    wnorm D.w (D.c (run F x)) ≤ m * (R * (m * (R * C))) := by
  rw [← norm_wEuclidean D.w_nonneg]
  refine Sample.bound_bilin (D.cxy.compr₂ (wEuclidean D.w)) F (fun i j => ?_) hx
  change ‖wEuclidean D.w (D.c ((F i).1, (F j).2))‖ ≤ C
  refine le_of_sq_le_sq ?_ hC
  rw [norm_wEuclidean D.w_nonneg, wnorm_sq_eq_sum D.w_nonneg]
  exact h i j

lemma lower_moment (j : ℕ) (z) {C : ℝ} (hC : 0 ≤ C)
    (h : moment D j z ≤ C^(2*j)) :
    ∑ l, D.w l * |D.c z l|^j ≤ C^j := by
  refine le_of_sq_le_sq ?_ (pow_nonneg hC _)
  have hj := even_two.convexOn_pow.map_sum_le
    (fun l _ => D.w_nonneg l) D.w_sum
    (p := fun l => |D.c z l|^j) (fun _ _ => trivial)
  simp only [smul_eq_mul, ← pow_mul, mul_comm j 2, (even_two_mul j).pow_abs] at hj ⊢
  exact hj.trans h

end

lemma sample_moments (A : ∀ n, Setup (B n).ι)
    (h : Mirror (pulled B A) s α) :
    ∃ C > 0, Sample.Moments A C (fun n => moment (B n)) := by
  obtain ⟨C,hC,mom⟩ := h.moment
  exact ⟨C,hC, {
    nonneg := fun _ => moment_nonneg _
    cont := fun _ => cont_moment _
    int := fun n k => (slow_moment (pulled B A n) k).integrable (μ := base (pulled B A n).ι)
    bound := mom }⟩

/-! ## Interpolation -/

variable (C : ℝ) (F : ∀ n, Frame (B n).ι m)

structure Selected : Prop where
  pos : 0 < C
  err_small (i : Index m) : Tendsto (fun n => err (B n) (s n) α (F n) i) atTop (𝓝 0)
  moments (k : ℕ) : 1 ≤ k → ∀ᶠ n in atTop, ∀ i j,
    moment (B n) k ((F n i).1, (F n j).2) ≤ (C * k : ℝ) ^ (2*k)

namespace Selected
variable {B s α C F} (h : Selected B s α C F)
include h

lemma bound (R : ℝ) : ∃ M, ∀ᶠ n in atTop, ∀ x : Param m, ‖x‖ ≤ R →
    wnorm (B n).w ((B n).c (run (F n) x)) ≤ M := by
  refine ⟨m * (R * (m * (R * C))), ?_⟩
  filter_upwards [h.moments 1 le_rfl] with n hn
  exact norm_bound (B n) _ h.pos.le (by simpa only [Nat.cast_one, mul_one] using hn)

lemma eClose (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b b' x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      |(B n).errE b b' (run (F n) x) (run (F n) y)| ≤ ε :=
  eventually_all.mpr fun b => eventually_all.mpr fun b' =>
    Sample.uniform₂
      (fun n y => ((B n).quad_errE_left b b' (run (F n) y)).comp (run (F n)))
      (fun n _ => ((B n).quad_errE_right ..).comp _)
      (fun i j => h.err_small (.inr (.inl ((b,i),(b',j))))) R ε hε

lemma rClose (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b x, ‖x‖ ≤ R →
      wnorm (B n).w ((B n).errR b (run (F n) x)) ≤ ε := by
  refine eventually_all.mpr fun b => ?_
  simp_rw [fun n v => (norm_wEuclidean (B n).w_nonneg v).symm]
  refine Sample.uniform
    (fun n => (((B n).quad_errR b).comp (run (F n))).map _) (fun i => ?_) R ε hε
  exact (h.err_small (.inl (b,i))).congr fun n => (norm_wEuclidean (B n).w_nonneg _).symm

lemma pairing (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b b' x y, Allowed b x → Allowed b' y → ‖x‖ ≤ R → ‖y‖ ≤ R →
      |offset (B n) (s n) α (F n) b b' x y| ≤ ε := by
  refine eventually_all.mpr fun b => eventually_all.mpr fun b' => ?_
  let q n x y := offset (B n) (s n) α (F n) b b' (proj b x) (proj b' y)
  have l (n y) : Quad (fun x => q n x y) :=
    ((quad_offset _ _ _ _ b' b (proj b' y)).comp (proj b)).congr fun _ => offset_symm ..
  have e := Sample.uniform₂ (q := q) l
    (fun _ x => (quad_offset ..).comp _)
    (fun i j => h.err_small (.inr (.inr (.inl ((b,i),(b',j)))))) R ε hε
  exact e.mono fun _ hn x y hx hy h1 h2 => by simpa only [q, proj_fix hx, proj_fix hy] using! hn x y h1 h2

local notation:max "Q_" n:arg b:arg x:arg => Bench.test (B n) b (run (F n) x)

lemma centered (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b x y, Allowed b x → Allowed b y → ‖x‖ ≤ R → ‖y‖ ≤ R →
      |(s n).b (Q_ n b x) (Q_ n b y) - ⟪(s n).g (Q_ n b x), (s n).g (Q_ n b y)⟫| ≤ ε := by
  have he : 0 < ε/3 := by positivity
  filter_upwards [h.eClose R _ he, h.pairing (2*R) _ he] with n hn hp b x y hx hy h1 h2
  refine ((B n).centered_bound (s n) (F n) R _ α he.le b (hp b b) x y hx hy h1 h2).trans ?_
  linarith only [hn b b x y h1 h2]

lemma residual [Palette] (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b x, Allowed b x → ‖x‖ ≤ R →
      (s n).res ((s n).G (Q_ n b x)) ≤ ε := by
  obtain ⟨R',δ,hd,H⟩ := residual_uniform m R ε hε
  have e : ∀ᶠ n in atTop, ∀ i, err (B n) (s n) α (F n) i ≤ δ :=
    eventually_all.mpr fun i => (h.err_small i).eventually (ge_mem_nhds hd)
  filter_upwards [h.centered R' δ hd, e] with n hc he b
  exact H (s n) (((B n).quad_test b).comp (run (F n))) (fun _ => (B n).test_nonneg _ _)
    (fun i => he (.inr (.inr (.inr (b,i))))) (hc b)

lemma output [Palette] : Output (B := B) s F α C where
  bound := h.bound
  rClose := h.rClose
  eClose := h.eClose
  pairing := h.pairing
  residual := h.residual
  centered := h.centered
  moments j hj := by
    have hc := h.pos
    filter_upwards [h.moments j (by omega)] with n hn i k
    exact lower_moment _ _ _ (by positivity) (hn i k)

end Selected

lemma extract [Palette] [ZeroResidual] [Refinery]
    (hsat : ∀ D t, Steady D t → Sat D t) : Extraction where
  extract B h := by
    obtain ⟨α,hα,φ,hφ,A,s,hs⟩ := obtain_mirror hsat h
    let B₀ := fun n => B (φ n)
    obtain ⟨C,hC,mom⟩ := sample_moments B₀ s α A hs
    have hp : 0 < 16 * (C+1) := by positivity
    refine ⟨α,_,hα,hp, fun m hm D hd => ?_⟩
    obtain ⟨ψ,hψ,F,hF,he,hmom⟩ := Sample.select _
      (sample_error B₀ s α A hs hm) hC mom (fun n => hd (φ n))
    exact ⟨φ ∘ ψ, hφ.comp hψ, fun n => s (ψ n), F, hF, Selected.output ⟨hp,he,hmom⟩⟩

end Cov.Select

public theorem extraction [Palette] [ZeroResidual] [Refinery] [Studio.State.Spin] :
    Extraction :=
  Cov.Select.extract fun _ _ h => ⟨h.size_trace, h.saturation⟩

end OAI.NumberTheory.BSD.GFrame
