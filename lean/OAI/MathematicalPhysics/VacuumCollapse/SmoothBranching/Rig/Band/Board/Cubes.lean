module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board.Product
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeFaces
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# High boost estimates

To finish the weak hinge theorem, we work with scaled differences, using
cubes and filling their top vertex. First prove a weighted stability
estimate with *exact* inverse square decay. In that estimate the longitudinal
recurrence residual must have yet faster (summable relative) decay.
For the filling argument that's true thanks to better smoothness of
the scalar Leg than of its gradient.

Product estimates already gave us first differences and their limits;
hence a priori bounds in higher cubes suffice to conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

open Hb _root_.Filter _root_.Set Recur Real Ultra Metric
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {p : Board} {r : Roll} {s : End} {x : Q}

theorem W_one (n) : W n ≤ 1 := W_zero ▸ W_anti (Nat.zero_le n)

theorem W_add (n d) : W n * W d ≤ W (n+d) := by
  rw [W,W,W,←mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (weight_pos _).le (weight_pos _).le) ?_ _
  rw [weight,weight,weight,←mul_inv,←one_div,←one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast
  rarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg d)]

theorem W_band (p : Board) :
    ∃ C > 0, ∀ n m i, i ≤ m+1 → W m ≤ C*W n*p.band n i := by
  obtain ⟨C,c,f⟩ := p.exists_cloth
  have ho : 1 ≤ C := by simpa [fade] using f 0
  refine ⟨4*C,by positivity,?_⟩
  intro n m i hi
  suffices g : W i ≤ C*W n*p.band n i by rarith [W_succ m,W_anti hi,g]
  rcases le_total n i with hn|hn
  · exact (W_anti hn).trans ((le_mul_of_one_le_left (W_pos n).le ho).trans
      (le_mul_of_one_le_right (mul_nonneg c.le (W_pos n).le) (p.band_one ..)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : p.fade d * p.band (i+d) i = 1 := by
    rw [fade,band,Nat.cast_add,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _),←exp_add]
    ring_nf
    exact exp_zero
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (W_add i d) c.le) (p.band_pos ..).le)
  rw [mul_left_comm C, mul_assoc]
  exact le_mul_of_one_le_right (W_pos i).le (e ▸ mul_le_mul_of_nonneg_right (f d) (p.band_pos ..).le)

/-! ## Sharp stability -/

namespace Zone

theorem green (b : Zone p) :
    ∃ D > 0, ∀ {r x}, b.Run r x → ∀ {a : ℕ → ℝ} {B : ℝ},
      a 0 ≤ B → 0 ≤ B →
      (∀ n, a (n+1) ≤ p.mulN r b.s n x * a n + B*W n^2) →
      ∀ n, a n ≤ D*B*W n := by
  obtain ⟨C,c,f⟩ := b.product
  have s : 0 ≤ ∑' n, W n := tsum_nonneg fun n => (W_pos n).le
  refine ⟨(1 + 4*C*∑' n, W n)*C,by positivity,?_⟩
  intro r x h a B ha hb hi
  let gain n := B + 4*C*B*∑ i ∈ Finset.range n, W i
  suffices g : ∀ n, a n ≤ gain n * p.M r b.s n x by
    intro n
    refine (g n).trans ?_
    rw [mul_right_comm _ C B,mul_assoc _ C]
    refine mul_le_mul ?_ (f h n).1 (h.M_pos n).le (by positivity)
    unfold gain
    rarith [(show 0 ≤ 4*C*B by positivity) *
      sum_W.sum_le_tsum (Finset.range n) (fun i _ => (W_pos i).le)]
  intro n; induction n with
  | zero => simpa [gain] using ha
  | succ n ih =>
    have k := mul_le_mul_of_nonneg_left ih (h.mul_pos n).le
    rw [mul_comm _ (gain n * _),mul_assoc,←p.M_succ] at k
    have e : gain (n+1) = gain n + 4*C*B*W n := by simp [gain,Finset.sum_range_succ,mul_add,add_assoc]
    rw [e]
    rarith [hi n,k,(mul_nonneg hb (W_pos n).le) * W_succ n,
      (mul_nonneg hb (W_pos n).le) * (f h (n+1)).2]

structure Approx (b : Zone p) (r : Roll) (x : Q) (v : ℕ → Q) (B : ℝ) : Prop
    extends b.Run r x where
  small : ∀ n, ‖v n‖ ≤ p.ρ/2
  start : ‖v 0 - x‖ ≤ B
  loss : ∀ n, |defect r b.s (v n) (v (n+1))| ≤ B*W n^2
  error : ∀ n, ‖slip r b.s (v n) (v (n+1)) (v (n+2))‖ ≤ B*W n

variable {b : Zone p} {v : ℕ → Q} {B : ℝ}

theorem Approx.mono (h : b.Approx r x v B) {C} (hc : B ≤ C) : b.Approx r x v C :=
  ⟨h.toRun,h.small,h.start.trans hc,fun n => (h.loss n).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),fun n =>
    (h.error n).trans (mul_le_mul_of_nonneg_right hc (W_pos n).le)⟩

theorem preliminary (b : Zone p) :
    ∃ D > 0, ∀ {r x v B}, b.Approx r x v B →
      (∀ n, ‖v n - p.posn r b.s n x‖^2 ≤ B*W n^2) →
      ∀ n, ‖v n - p.posn r b.s n x‖ ≤ D*B*W n := by
  obtain ⟨D,d,f⟩ := b.green
  obtain ⟨C,c,w⟩ := W_band p
  have := p.K0
  let A := max C (D*(2+2*p.K))
  have a : 0 < A := c.trans_le (le_max_left ..)
  refine ⟨2*p.S.C*A,by have := p.S.C1; positivity,?_⟩
  intro r x v B h hs n
  have hb := (norm_nonneg _).trans h.start
  have bd m i (hi : i ≤ m+1) : B*W m ≤ A*B*W n*p.band n i := by
    refine (mul_le_mul_of_nonneg_left (w n m i hi) hb).trans ?_
    rw [mul_comm A, mul_assoc B, mul_assoc B]
    gcongr
    · exact (p.band_pos ..).le
    · exact (W_pos _).le
    · exact le_max_left ..
  refine (h.stable (n := n) h.small (B := A*B*W n) ?_ (h.start.trans
    (by simpa using bd 0 0 (by omega))) (fun m i _ hi => (h.loss m).trans
      ((mul_le_mul_of_nonneg_left (by
        rw [sq]; exact mul_le_of_le_one_right (W_pos m).le (W_one _)) hb).trans (bd m i hi)))
    (fun m => (h.error m).trans (bd _ _ le_rfl)) n).trans
    (by rw [band_self]; exact le_of_eq (by ring))
  let j m := α (p.dir r b.s m x) (v m - p.posn r b.s m x)
  refine (f h.toRun (a := fun m => |j m|) (B := (2+2*p.K)*B) ?_ (by positivity) ?_ n).trans ?_
  · apply (h.α_bound ..).trans
    rw [h.posn_zero]
    rarith [h.start,p.K0*hb]
  · intro i
    have hv : p.Local (join b.s (v i) (v (i+1))) :=
      ((join_bd ..).trans (max_le (h.small i) (h.small _))).trans_lt (half_lt_self p.pos)
    have g := h.longitudinal (h.loc i) hv (h.clean i)
    erw [show recv _ _ _ = p.dir r b.s (i+1) x from h.orbit.next i] at g
    rw [←abs_of_pos (h.mul_pos i),←abs_mul]
    refine sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub ..).trans (g.trans ?_))
    rw [join_sub]
    have u : ‖join b.s (v i - p.posn r b.s i x)
        (v (i+1) - p.posn r b.s (i+1) x)‖^2 ≤ B * W i ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (join_bd ..) 2).trans ?_
      rcases max_choice ‖v i - p.posn r b.s i x‖ ‖v (i+1) - p.posn r b.s (i+1) x‖ with e|e
      · rw [e]; exact hs _
      · rw [e]
        exact (hs _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le
          (W_anti (by omega)) _) hb)
    rarith [h.loss i,p.K0*u]
  · rw [←mul_assoc D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hb) (W_pos n).le

/-- Stability with sharp weight (bootstrap the quadratic term). -/
theorem stability (b : Zone p) :
    ∃ a > 0, ∃ D > 0, ∀ {r x v B}, b.Approx r x v B →
      (∀ n, ‖v n - p.posn r b.s n x‖ ≤ a*W n) →
      ∀ n, ‖v n - p.posn r b.s n x‖ ≤ D*B*W n := by
  obtain ⟨D,d,f⟩ := b.preliminary
  let a := 1/(2*D)
  have apos : 0 < a := by unfold a; positivity
  refine ⟨_,apos,D,d,?_⟩
  intro r x v B h hs
  let e n := ‖v n - p.posn r b.s n x‖
  let C := ⨆ n, e n / W n
  have low n : e n ≤ C*W n :=
    (div_le_iff₀ (W_pos n)).mp (le_ciSup (f := fun n => e n / W n)
      ⟨a,by rintro _ ⟨i,rfl⟩; exact (div_le_iff₀ (W_pos i)).mpr (hs i)⟩ n)
  have top : C ≤ D * max B (a*C) := by
    apply ciSup_le
    intro n
    refine (div_le_iff₀ (W_pos n)).mpr (f (h.mono (le_max_left ..)) (fun i => ?_) _)
    rw [sq]
    refine (mul_le_mul (hs i) (low i) (norm_nonneg _) (mul_pos apos (W_pos _)).le).trans ?_
    rarith [le_max_right B (a*C) * sq_nonneg (W i)]
  intro n
  refine (low n).trans (mul_le_mul_of_nonneg_right ?_ (W_pos _).le)
  rcases max_choice B (a*C) with z|z <;> rw [z] at top
  · exact top
  · rw [←mul_assoc,show D*a = 1/2 by unfold a; field_simp] at top
    rarith [top,d*((norm_nonneg _).trans h.start)]

end Zone

/-! ## Cube estimates for composition -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℕ}

theorem scaled_osc (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : ℕ)
    {D : ℝ} (hD : 0 < D) (M : ℕ → ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {f : E → F} {S}, Convex ℝ S →
      (∀ y ∈ S, ContDiffAt ℝ J f y) →
      (∀ j, 1 ≤ j → j ≤ J → ∀ y ∈ S,
        ε^(j-1) * ‖iteratedFDeriv ℝ j f y‖ ≤ M j) →
      ∀ {b : Box}, b.dim ≤ J → ∀ {x : Cu E},
      b.At (x ∈ S) → b.osc x ≤ D*ε →
      b.osc (f x) ≤ C * b.osc x := by
  let price j := |M j| * D^(j-1)
  have nn j : 0 ≤ price j := mul_nonneg (abs_nonneg _) (pow_nonneg hD.le _)
  let C := ∑ j ∈ Finset.Icc 1 J, price j
  refine ⟨max C 1,one_pos.trans_le (le_max_right ..),?_⟩
  intro ε he f S hs hf hm b hb x hx ho
  refine (b.osc_le_of_contDiffAt (M := fun j => |M j| / ε^(j-1)) hs
    (fun x hx => (hf x hx).of_le (by exact_mod_cast hb))
    (fun j h h' y hy => (le_div_iff₀' (pow_pos he _)).mpr
      ((hm j h (h'.trans hb) y hy).trans (le_abs_self _))) hx).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (b.osc_nonneg x))
  unfold C
  rw [Finset.sum_mul]
  have := b.osc_nonneg x
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hb)
    (fun i _ _ => mul_nonneg (nn i) this))
  refine Finset.sum_le_sum fun j hj =>
    (div_le_self (by positivity) (by exact_mod_cast j.factorial_pos)).trans ?_
  rw [show b.osc x ^ j = b.osc x ^ (j-1) * b.osc x by
    rw [←pow_succ,Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1],←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ this
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos he _)]
  unfold price
  rw [mul_assoc, ←mul_pow]
  gcongr

theorem compact_osc {f : E → F} {S} (hk : IsCompact S) (hc : Convex ℝ S)
    (hf : ∀ y ∈ S, ContDiffAt ℝ J f y) {D} (hD : 0 < D) :
    ∃ C > 0, ∀ {b : Box}, b.dim ≤ J → ∀ {x : Cu E},
      b.At (x ∈ S) → b.osc x ≤ D → b.osc (f x) ≤ C * b.osc x := by
  have g (j : ℕ) : ∃ M, j ≤ J → ∀ y ∈ S, ‖iteratedFDeriv ℝ j f y‖ ≤ M := by
    by_cases hj : j ≤ J
    · have cont : ContinuousOn (iteratedFDeriv ℝ j f) S := fun y hy =>
        ((hf y hy).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt
      obtain ⟨M,g⟩ := (hk.image_of_continuousOn cont.norm).bddAbove
      exact ⟨M,fun _ y hy => g (mem_image_of_mem _ hy)⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose M hm using g
  obtain ⟨C,c,a⟩ := scaled_osc E F J hD M
  refine ⟨C,c,fun {_} hb {_} hx ho => a one_pos hc hf
    (fun j _ hj => by simpa using hm j hj) hb hx (by simpa using ho)⟩

/-- Quadratic estimate on a cube with vanishing top difference, from
oscillation bounds for the derivative. -/
theorem top_cost {S} (hc : Convex ℝ S) {f : E → F} {d : E → E →L[ℝ] F}
    (hf : ∀ y ∈ S, HasFDerivAt f (d y) y)
    {b : Box} (hb : b.axes.Nonempty) {x : Cu E} (hx : b.At (x ∈ S))
    (htop : cdif b.axes x = 0) {C}
    (h : ∀ {z : Cu E}, b.At (z ∈ S) → b.osc z ≤ b.osc x →
      b.osc (d z) ≤ C) :
    ‖cdif b.axes (f x)‖ ≤ C * b.osc x * b.step b.axes := by
  let p := vertex ∅ x
  have hp : p ∈ S := @hx ⟨∅⟩ (Finset.empty_subset _)
  let line : Cu (ℝ → E) := fun t => p + t • (x-p)
  have hl t (ht : t ∈ Icc 0 1) : b.At (line t ∈ S) :=
    fun _ hi => hc.add_smul_sub_mem hp (hx hi) ht
  have cost t (ht : t ∈ Icc 0 1) : b.N (d (line t) - d p) ≤ C := by
    have e : vertex ∅ (d (line t)) = d p := by
      change d (p + t • (p-p)) = _
      simp
    rw [←e,b.N_sub_vertex]
    apply h (hl t ht)
    unfold line
    refine (b.osc_add_le ..).trans ?_
    rw [b.osc_const,zero_add,b.osc_const_smul,b.osc_sub_const,norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (b.osc_nonneg _) ht.2
  let g : Cu (ℝ → F) := fun t => f (line t) - d p (line t)
  let v : Cu (ℝ → F) := fun t => (d (line t) - d p) (x-p)
  have e : cdif b.axes (g 1 - g 0) = cdif b.axes (f x) := by
    unfold g line
    simp only [one_smul,zero_smul,add_zero,add_sub_cancel]
    rw [cdif_sub,cdif_const hb,sub_zero,cdif_sub,←map_cdif,htop,map_zero,sub_zero]
  rw [←e]
  refine (b.cdif_le_osc (Finset.Subset.refl _) hb _).trans
    (mul_le_mul_of_nonneg_right ?_ (b.step_nonneg _))
  apply (b.osc_le_N _).trans
  refine (b.N_sub_le_of_deriv (f' := v) (B := fun t => t * (C * b.osc x))
    (B' := fun _ => C * b.osc x) zero_le_one ?_ ?_ ?_).trans (by simp)
  · intro t ht i hi
    have dl : HasDerivAt line (x-p) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (x-p)).const_add p)
    exact (((hf _ (hl t ht hi)).sub (d p).hasFDerivAt).comp_hasDerivAt t dl).hasDerivWithinAt
  · intro t ht
    simpa using ((hasDerivAt_id' t).mul_const (C * b.osc x)).hasDerivWithinAt
  · intro t ht
    refine (b.N_clm_apply_le ..).trans ?_
    rw [show b.N (x-p) = _ from b.N_sub_vertex x]
    exact mul_le_mul_of_nonneg_right (cost t ht) (b.osc_nonneg _)

end

abbrev Cov := Edge →L[ℝ] ℝ

def admissible : Set Cov := closedBall 0 10 ∩ {w | 1/2 ≤ w along}

theorem On.admissible (h : p.On r) {z} (hz : p.Local z) : r.d z ∈ admissible := by
  refine ⟨mem_closedBall_zero_iff.mpr ((r.d z).opNorm_le_bound (by norm_num) ?_),
    h.m_half hz⟩
  intro v
  rw [h.formula hz,Real.norm_eq_abs]
  have l := dot_le ((h.send_bd hz).trans p.γ1) ((norm_snd_le _).trans (norm_fst_le v))
  have m := dot_le ((h.rcv_bd hz).trans p.γ1) (norm_snd_le v)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (h.m_pos hz)]
  have n : |v.1.1| ≤ ‖v‖ := (norm_fst_le _).trans (norm_fst_le v)
  rarith [m,h.m_two hz * abs_nonneg (v.1.1 - r.send z ⬝ᵥ v.1.2),l,n,
    abs_sub v.1.1 (r.send z ⬝ᵥ v.1.2),norm_nonneg v]

def readMom (s : End) (w : Cov) : V 2 × V 2 × ℝ :=
  let a : V 2 := fun i => -w ((0,Pi.single i 1),0) / w along
  let b : V 2 := fun i => w (0,Pi.single i 1)
  (pick s a b,pick s b a,log (pick s (w along) (w along)⁻¹))

def moments (r : Roll) (s) (z) :=
  ((send r s z).2,(recv r s z).2,log (multiplier r s z))

theorem reads (r : Roll) (s) (z) : moments r s z = readMom s (r.d z) := by
  cases s <;> rfl

theorem read_osc (s) (J : ℕ) {D} (hD : 0 < D) :
    ∃ C > 0, ∀ {b : Box}, b.dim ≤ J → ∀ {w : Cu Cov},
      b.At (w ∈ admissible) → b.osc w ≤ D →
      b.osc (readMom s w) ≤ C*b.osc w := by
  let A := ContinuousLinearMap.apply ℝ ℝ along
  refine compact_osc ((isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const A.continuous))
    ((convex_closedBall ..).inter (convex_halfSpace_ge A.isLinear _)) ?_ hD
  intro w hw
  have e y : ContDiffAt ℝ J (fun z : Cov => z y) w :=
    (ContinuousLinearMap.apply ℝ ℝ y).contDiff.contDiffAt
  have ne : w along ≠ 0 := (lt_of_lt_of_le (by norm_num) hw.2).ne'
  have a : ContDiffAt ℝ J (fun z : Cov => (fun i =>
      -z ((0,Pi.single i 1),0) / z along : V 2)) w :=
    contDiffAt_pi.mpr fun i => (e _).neg.div (e _) ne
  have b : ContDiffAt ℝ J (fun z : Cov => (fun i => z (0,Pi.single i 1) : V 2)) w :=
    contDiffAt_pi.mpr fun i => e _
  cases s
  · exact a.prodMk (b.prodMk ((e _).log ne))
  · exact b.prodMk (a.prodMk (((e _).inv ne).log (inv_ne_zero ne)))

variable {ι : Type} {l : Filter ι} {R : ι → Roll} {ε : ι → ℝ} {J : ℕ}

def core (p : Board) : Set Edge := {z | ‖z‖ ≤ p.ρ/2}

theorem core_ball (p : Board) : p.core = closedBall 0 (p.ρ/2) :=
  Set.ext fun _ => mem_closedBall_zero_iff.symm

theorem core_compact (p : Board) : IsCompact p.core := by
  rw [p.core_ball]; exact isCompact_closedBall ..

theorem core_convex (p : Board) : Convex ℝ p.core := by
  rw [p.core_ball]; exact convex_closedBall ..

theorem core_local {z} (h : z ∈ p.core) : p.Local z :=
  lt_of_le_of_lt h (half_lt_self p.pos)

theorem On.deriv (h : p.On r) (z) (hz : z ∈ p.core) :
    HasFDerivAt r.u (r.d z) z :=
  (((h.cd _ (r.box_atEdge (core_local hz))).differentiableAt
    (by decide)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add r.center)).sub_const _

structure Deck (p : Board) (J : ℕ) (l : Filter ι) (ε : ι → ℝ) (R : ι → Roll)
    (r : Roll) : Prop extends p.Family l R r where
  boost : Boost J l ε p.ρ R r

namespace Deck

variable (h : p.Deck J l ε R r)
include h

theorem toAway : p.Away l R r := ⟨h.toFamily,h.boost.far⟩

theorem pnt {z} :
    Tendsto (fun t => (t.1,(R t.1).atEdge t.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (r.atEdge z)) :=
  tendsto_fst.prodMk ((h.middle.comp tendsto_fst).add tendsto_snd)

theorem cd_d : ∀ᶠ i in l, ∀ z ∈ p.core, ContDiffAt ℝ J (R i).d z := by
  refine p.core_compact.eventually_all fun z hz =>
    (h.pnt.eventually (h.boost.cd _ (r.box_atEdge (core_local hz)))).mono ?_
  intro t ht
  dsimp only at ht
  exact (ht.fderiv_right (by simp)).comp t.2 (contDiffAt_const.add contDiffAt_id)

theorem d_osc {D} (hD : 0 < D) :
    ∃ C > 0, ∀ᶠ i in l, ∀ {b : Box}, b.dim ≤ J → ∀ {z : Cu Edge},
      b.At (z ∈ p.core) → b.osc z ≤ D * ε i →
      b.osc ((R i).d z) ≤ C*b.osc z := by
  let P i j M z := ε i ^ (j-1) * ‖iteratedFDeriv ℝ j (R i).d z‖ ≤ M
  have g j : ∃ M, j ∈ Icc 1 J → ∀ᶠ i in l, ∀ z ∈ p.core, P i j M z := by
    by_cases hj : j ∈ Icc 1 J
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj.1)
      obtain ⟨M,f⟩ := p.core_compact.exists_uniform_le (l := l)
        (f := fun x => ε x.1 ^ k * ‖iteratedFDeriv ℝ (k+2) (R x.1).L
          ((R x.1).atEdge x.2)‖)
        (fun z hz => (h.boost.bound _ (r.box_atEdge (core_local hz)) _ hj.2).imp
          fun _ => h.pnt.eventually)
      refine ⟨M,fun _ => f.all_of_nhdsSet.mono fun i hi z hz => ?_⟩
      unfold P Roll.d Roll.atEdge
      rw [iteratedFDeriv_comp_add_left,norm_iteratedFDeriv_fderiv]
      exact hi z hz
    · exact ⟨0,fun h => (hj h).elim⟩
  choose M m using g
  obtain ⟨C,c,f⟩ := scaled_osc Edge Cov J hD M
  refine ⟨C,c,?_⟩
  filter_upwards [h.cd_d,h.boost.pos,(eventually_all_finite (finite_Icc ..)).mpr m]
    with i hi he hm
  exact f he p.core_convex hi (fun j j1 j2 => hm j ⟨j1,j2⟩)
theorem tiny (D : ℝ) {a} (ha : 0 < a) : ∀ᶠ i in l, D*ε i ≤ a :=
  ((h.boost.small.const_mul D).eventually (ge_mem_nhds (by simpa using ha)))

end Deck

/-- Composition estimates at position `n`. -/
def StrongLeg (p : Board) (s : End) (J : ℕ) (D C e : ℝ) (r : Roll) : Prop :=
  ∀ {b : Box}, b.dim ≤ J → ∀ {z : Cu Edge}, b.At (z ∈ p.core) →
  ∀ n, b.osc z ≤ D*e*W n →
    b.osc (moments r s z) ≤ C*e*W n ∧
    (b.axes.Nonempty → cdif b.axes z = 0 →
      ‖cdif b.axes (r.u z)‖ ≤ C*e*W n^2*b.step b.axes)

theorem Deck.leg_est (h : p.Deck J l ε R r) (s) {D} (hD : 0 < D) :
    ∃ C > 0, ∀ᶠ i in l, p.StrongLeg s J D C (ε i) (R i) := by
  obtain ⟨A,a,f⟩ := h.d_osc hD
  obtain ⟨L,d,g⟩ := read_osc s J a
  let C := max (L*(A*D)) (A*D)
  refine ⟨C,(mul_pos a hD).trans_le (le_max_right ..),?_⟩
  filter_upwards [h.ev,h.boost.pos,h.tiny D one_pos,f] with i hi he ht fi
  intro b hb z hz n ho
  have w := W_pos n
  have q : b.osc z ≤ D*ε i := ho.trans (mul_le_of_le_one_right (mul_pos hD he).le (W_one n))
  constructor
  · simp only [reads]
    refine (g hb (fun _ hj => hi.admissible (core_local (hz hj)))
      ((fi hb hz q).trans (mul_le_of_le_one_right a.le (q.trans ht)))).trans ?_
    rarith [d*fi hb hz q,(mul_pos d a)*ho,
      (show L*(A*D) ≤ C from le_max_left ..) * (mul_pos he w)]
  · intro hne e
    refine (top_cost p.core_convex hi.deriv hne hz e (C := A * b.osc z)
      (fun hy u => (fi hb hy (u.trans q)).trans
        (mul_le_mul_of_nonneg_left u a.le))).trans ?_
    apply mul_le_mul_of_nonneg_right _ (b.step_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ho a.le)
      (ho.trans (mul_le_of_le_one_left w.le ht))
      (b.osc_nonneg _) (by positivity)).trans ?_
    rarith [(show A*D ≤ C from le_max_right ..) * mul_nonneg he.le (sq_nonneg (W n))]
section
variable {b : Box} {q : Cu (ℕ → Q)} {A C e : ℝ}

theorem join_osc (s) (b : Box) (x y : Cu Q) :
    b.osc (join s x y) ≤ b.osc x + b.osc y := by
  cases s
  · exact (b.osc_prodMk_le ..).trans (add_le_add le_rfl (b.osc_snd_le y))
  · rw [add_comm]
    exact (b.osc_prodMk_le ..).trans (add_le_add le_rfl (b.osc_snd_le x))

theorem join_cdif (s) (t) (x y : Cu Q) :
    cdif t (join s x y) = join s (cdif t x) (cdif t y) := by
  cases s <;> apply Prod.ext <;> simp [join,pick,fst_cdif,snd_cdif]

structure Garland (p : Board) (b : Box) (A : ℝ) (q : Cu (ℕ → Q)) : Prop where
  small (n : ℕ) : b.At (‖q n‖ ≤ p.ρ/2)
  osc (n : ℕ) : b.osc (q n) ≤ A * W n

namespace Garland
variable (h : p.Garland b (A*e) q) (g : p.StrongLeg s J (2*A) C e r)
  (hb : b.dim ≤ J)
include h

theorem core (s n) : b.At (join s (q n) (q (n+1)) ∈ p.core) :=
  fun _ hi => (join_bd ..).trans (max_le (h.small n hi) (h.small _ hi))

theorem edge_osc (s n) : b.osc (join s (q n) (q (n+1))) ≤ 2*A*e*W n := by
  have a := (b.osc_nonneg _).trans (h.osc 0)
  rw [W_zero,mul_one] at a
  rarith [join_osc s b (q n) (q (n+1)),h.osc n,h.osc (n+1),a*W_anti (Nat.le_succ n)]

include g hb

theorem angles (n) :
    b.osc (moments r s (join s (q n) (q (n+1)))) ≤ C*e*W n :=
  (g hb (h.core _ n) _ (h.edge_osc _ n)).1

theorem slip (n) :
    b.osc (slip r s (q n) (q (n+1)) (q (n+2))) ≤ 2*C*e*W n := by
  have c := (b.osc_nonneg _).trans (h.angles g hb 0)
  rw [W_zero,mul_one] at c
  apply (b.osc_sub_le ..).trans
  refine (add_le_add
    ((b.osc_fst_le _).trans ((b.osc_snd_le _).trans (h.angles g hb n)))
    ((b.osc_fst_le _).trans (h.angles g hb (n+1)))).trans ?_
  rarith [c*W_anti (Nat.le_succ n)]

theorem loss (hne : b.axes.Nonempty) (hz : ∀ n, cdif b.axes (q n) = 0) (n) :
    ‖cdif b.axes (defect r s (q n) (q (n+1)))‖ ≤ C*e*W n^2*b.step b.axes := by
  have lo : cdif b.axes (pick s (q (n+1)) (q n)) = 0 := by cases s <;> exact hz _
  unfold defect
  rw [cdif_sub,←fst_cdif,lo,Prod.fst_zero,zero_sub,norm_neg]
  exact (g hb (h.core _ n) _ (h.edge_osc _ n)).2 hne (by rw [join_cdif,hz,hz,join_zero])

end Garland
end

/-! ## Filling and induction on cube dimension -/

structure Patch (Z : Zone p) (r : Roll) (B : ℝ) (b : Box) (y : Cu Q) : Prop where
  good : p.Good r
  mem : b.At (y ∈ Z.box)
  osc : b.osc y ≤ B

def seq (p : Board) (r s x) (n) := p.posn r s n x

def Estimate (Z : Zone p) (r : Roll) (B D : ℝ) (m : ℕ) : Prop :=
  ∀ {b : Box}, b.dim ≤ m → b.axes.Nonempty →
  ∀ {y : Cu Q}, Patch Z r B b y → ∀ n,
    ‖cdif b.axes (p.seq r Z.s y n)‖ ≤ D * W n * b.step b.axes

variable {Z : Zone p} {b : Box} {y : Cu Q} {B D : ℝ}

theorem Patch.run (h : Patch Z r B b y) : b.At (Z.Run r y) :=
  fun _ hi => Z.run h.good (h.mem hi)

theorem Estimate.face {m} (h : Estimate Z r B D m) (g : Patch Z r B b y)
    {t} (ht : t ⊆ b.axes) (hne : t.Nonempty) (hm : t.card ≤ m) (n) :
    ‖cdif t (p.seq r Z.s y n)‖ ≤ D * W n * b.step t :=
  h (b := b.withAxes t) hm hne
    ⟨g.good,OnCube.subset g.mem ht, (b.osc_withAxes_le ht y).trans g.osc⟩ n

structure Fill (Z : Zone p) (r : Roll) (B : ℝ) (b : Box)
    (y : Cu Q) (q : Cu (ℕ → Q)) : Prop extends Patch Z r B b y where
  except : ExceptTop b.axes (p.seq r Z.s y = q)
  zero : ∀ n, cdif b.axes (q n) = 0
  ne : b.axes.Nonempty

theorem Patch.fill (h : Patch Z r B b y) (hne : b.axes.Nonempty) :
    ∃ q, Fill Z r B b y q :=
  ⟨cfill b.axes (p.seq r Z.s y), h,exceptTop_cfill ..,
    fun n => by rw [←cdif_apply,cdif_cfill]; rfl, hne⟩

namespace Fill
variable {q : Cu (ℕ → Q)}
variable (h : Fill Z r B b y q)
include h

theorem diff (n) :
    ‖vertex b.axes q n - p.posn r Z.s n (vertex b.axes y)‖ =
      ‖cdif b.axes (p.seq r Z.s y n)‖ := by
  have g : ExceptTop b.axes (p.seq r Z.s y n = q n) := fun _ hi => congrFun (h.except hi) n
  have e := g.cdif_sub
  rw [h.zero,sub_zero] at e
  rw [e,norm_sub_rev]
  rfl

theorem osc_bound {m} (hi : Estimate Z r B D m) (hd : b.dim ≤ m+1) (d : 0 ≤ D) (n) :
    b.osc (q n) ≤ 2^(m+1)*D * W n := by
  rw [mul_assoc]
  have u := mul_nonneg d (W_pos n).le
  refine (b.osc_le u ?_).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hd) u)
  intro t ht hne
  rcases eq_or_lt_of_le (show t ≤ b.axes from ht) with rfl|hs
  · rw [h.zero,norm_zero]
    exact mul_nonneg u (b.step_nonneg _)
  have e : cdif t (p.seq r Z.s y n) = cdif t (q n) :=
    cdif_congr fun _ hj => congrFun (h.except.subset hs hj) n
  rw [←e]
  exact hi.face h.toPatch ht hne (Nat.lt_succ_iff.mp ((Finset.card_lt_card hs).trans_le hd)) n

theorem top : Z.Run r (vertex b.axes y) :=
  OnCube.vertex h.toPatch.run (Finset.Subset.refl _)

theorem ref (n) : p.posn r Z.s n (vertex ∅ y) = vertex ∅ (q n) :=
  congrFun (h.except.vertex_eq (Finset.empty_ssubset.mpr h.ne)) n

theorem garland {A} (a : A ≤ p.ρ/4) (o : ∀ n, b.osc (q n) ≤ A*W n) :
    p.Garland b A q := by
  refine ⟨fun n i hi => ?_,o⟩
  have u : ‖vertex ∅ (q n)‖ ≤ p.ρ/4 := by
    rw [←h.ref]
    exact Zone.Run.toRuns (OnCube.vertex h.toPatch.run (Finset.empty_subset _)) |>.tiny _
  have v : ‖q n - vertex ∅ (q n)‖ ≤ A * W n :=
    (b.vertex_sub_le hi (q n)).trans (o n)
  rarith [norm_sub_norm_le (q n) (vertex ∅ (q n)),u,v,
    a*(W_pos n),p.pos*W_one n]

theorem approx {A C e} (g : p.Garland b (A*e) q)
    (leg : p.StrongLeg Z.s J (2*A) C e r) (hc : 0 ≤ C*e) (hd : b.dim ≤ J) :
    Z.Approx r (vertex b.axes y) (vertex b.axes q)
      ((B + 2*C*e)*b.step b.axes) := by
  have hb := (b.osc_nonneg y).trans h.osc
  have t := b.step_nonneg b.axes
  refine ⟨h.top,fun n => @g.small n ⟨b.axes⟩ (Finset.Subset.refl _),?_,?_,?_⟩
  · rw [←h.good.posn_zero Z.s (vertex b.axes y),h.diff]
    simp only [seq,h.good.posn_zero]
    exact (b.cdif_le_osc (Finset.Subset.refl _) h.ne y).trans
      (mul_le_mul_of_nonneg_right (by rarith [h.osc,hc]) t)
  · intro n
    have e := h.except.cdif_residual (f := fun v => defect r Z.s (v n) (v (n+1)))
      (fun _ hi => by dsimp only [seq]; exact (h.toPatch.run hi).clean n)
    rw [vertex_const] at e
    rw [←e]
    refine (g.loss leg hd h.ne h.zero n).trans ?_
    rw [mul_right_comm (C*_)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rarith [hb,hc]) t)
      (sq_nonneg _)
  · intro n
    have e := h.except.cdif_residual (f := fun v => slip r Z.s (v n) (v (n+1)) (v (n+2)))
      (fun _ hi => by dsimp only [seq]; exact (h.toPatch.run hi).smooth n)
    rw [vertex_const] at e
    rw [←e]
    refine (b.cdif_le_osc (Finset.Subset.refl _) h.ne _).trans ?_
    rw [mul_right_comm (B+_)]
    exact mul_le_mul_of_nonneg_right ((g.slip leg hd n).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) (W_pos n).le)) t

end Fill

namespace Deck

variable [CellAPI] [TailAPI] [EndAPI] [TransferAPI]
variable (h : p.Deck J l ε R r)
include h

theorem estimate (Z : Zone p) (hB : 0 < B) {m} (hm : m ≤ J) :
    ∃ D > 0, ∀ᶠ i in l, Estimate Z (R i) (B*ε i) (D*ε i) m := by
  induction m with
  | zero =>
    refine ⟨1,one_pos,Eventually.of_forall fun i => ?_⟩
    intro b hb hne
    exact ((Finset.card_pos.mpr hne).not_ge hb).elim
  | succ m ih =>
    obtain ⟨M,m0,g⟩ := ih (by omega)
    obtain ⟨L,l0,lip⟩ := Z.posn_lip
    obtain ⟨a,a0,S,s0,st⟩ := Z.stability
    let A := 2^(m+1)*M
    obtain ⟨C,c0,f⟩ := h.leg_est Z.s (show 0 < 2*A by unfold A; positivity)
    refine ⟨S*(B+2*C),by positivity,?_⟩
    filter_upwards [g,f,h.boost.pos,h.tiny A (show 0 < p.ρ/4 by have := p.pos; positivity),
      h.tiny (A + L*B) a0] with i gi fi he he' he2
    intro b hb hne y hy n
    obtain ⟨q,hq⟩ := hy.fill hne
    have o k : b.osc (q k) ≤ A*ε i*W k :=
      (hq.osc_bound gi hb (mul_pos m0 he).le k).trans (by rw [←mul_assoc])
    have app := hq.approx (hq.garland he' o) fi (mul_pos c0 he).le (hb.trans hm)
    rw [←hq.diff]
    refine (st app ?_ n).trans_eq (by ring)
    intro k
    refine (norm_sub_le_norm_sub_add_norm_sub _ (vertex ∅ (q k)) _).trans ?_
    rw [norm_sub_rev (vertex ∅ (q k))]
    have v := lip hy.good k (x := vertex ∅ y) (y := vertex b.axes y)
      (OnCube.vertex hy.mem (Finset.empty_subset _))
      (OnCube.vertex hy.mem (Finset.Subset.refl _))
    rw [hq.ref] at v
    refine (add_le_add ((b.vertex_sub_le (Finset.Subset.refl _) (q k)).trans (o k))
      (v.trans (mul_le_mul_of_nonneg_left
        ((b.vertex_sub_le (Finset.Subset.refl _) y).trans hy.osc)
        (mul_pos l0 (W_pos k)).le))).trans ?_
    rarith [he2*W_pos k]

end Deck
theorem Estimate.garland (g : Patch Z r B b y)
    (h : Estimate Z r B D J) (d : 0 ≤ D) (hb : b.dim ≤ J) :
    p.Garland b (2^J * D) (p.seq r Z.s y) where
  small n := fun _ hi => (g.run hi).orbit.spot_small n
  osc n := by
    have v := mul_nonneg d (W_pos n).le
    rw [mul_assoc]
    exact (b.osc_le v (fun _ ht hne => h.face g ht hne
      ((Finset.card_le_card ht).trans hb) n)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) v)

/-! ## Density and return to virtual momentum -/

def display (p : Board) (r s x) := (log (p.lamp r s x), p.dir r s 0 x)

theorem osc_pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (b : Box) (y : Cu (E × F)) :
    b.osc y ≤ b.osc y.1 + b.osc y.2 := b.osc_prodMk_le ..

namespace Patch
variable (h : Patch Z r B b y)
include h

theorem dir {C} (m : b.osc (moments r Z.s (p.edgeN r Z.s 0 y)) ≤ C) :
    b.osc (p.dir r Z.s 0 y) ≤ B + C := by
  have u : b.osc (p.dir r Z.s 0 y).1 ≤ B := by
    rw [show b.osc (p.dir r Z.s 0 y).1 = b.osc (r.z + y) from b.osc_congr fun _ hi =>
      ((h.run hi).dir_fst 0).trans (by rw [h.good.posn_zero])]
    simpa only [b.osc_const,zero_add] using (b.osc_add_le r.z y).trans (add_le_add le_rfl h.osc)
  refine (osc_pair ..).trans (add_le_add u ?_)
  have v := (b.osc_fst_le _).trans m
  dsimp only [moments] at v
  exact v

variable [CellAPI] [TailAPI] [EndAPI] [TransferAPI]

theorem display {C}
    (m : ∀ n, b.osc (moments r Z.s (p.edgeN r Z.s n y)) ≤ C * W n) :
    b.osc (p.display r Z.s y) ≤ C*(∑' n, W n) + (B+C) := by
  have v := m 0
  rw [W_zero,mul_one] at v
  unfold Board.display
  refine (b.osc_prodMk_le ..).trans (add_le_add ?_ (h.dir v))
  let x := vertex ∅ y
  let f : Cu (ℕ → ℝ) := fun n => log (p.mulN r Z.s n y) - log (p.mulN r Z.s n x)
  have u : Z.Run r x := OnCube.vertex h.run (Finset.empty_subset _)
  have t : b.At (HasSum f (log (p.lamp r Z.s y) - log (p.lamp r Z.s x))) :=
    fun _ hi => (h.run hi).series u.toRuns
  rw [←b.osc_sub_const _ (log (p.lamp r Z.s x))]
  refine le_of_tendsto_of_tendsto
    (b.tendsto_osc (x := fun n => ∑ i ∈ Finset.range n, f i)
      (fun _ hi => (t hi).tendsto_sum_nat))
    ((sum_W.hasSum.mul_left C).tendsto_sum_nat) (Eventually.of_forall fun n => ?_)
  refine (b.osc_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have q := (b.osc_snd_le _).trans ((b.osc_snd_le _).trans (m i))
  dsimp only [moments] at q
  unfold f
  rw [b.osc_sub_const]
  exact q

end Patch

variable [CellAPI] [TailAPI] [EndAPI] [TransferAPI]

namespace Deck
variable (h : p.Deck J l ε R r)
include h

theorem display (Z : Zone p) (hB : 0 < B) :
    ∃ D > 0, ∀ᶠ i in l, ∀ {b : Box}, b.dim ≤ J → ∀ {y : Cu Q},
      Patch Z (R i) (B*ε i) b y → b.osc (p.display (R i) Z.s y) ≤ D*ε i := by
  obtain ⟨M,m,g⟩ := h.estimate Z hB le_rfl
  obtain ⟨C,c,f⟩ := h.leg_est Z.s (show 0 < 2 * (2^J*M) by positivity)
  refine ⟨C*(∑' n, W n) + (B+C),add_pos_of_nonneg_of_pos (mul_nonneg c.le
    (tsum_nonneg fun i => (W_pos i).le)) (add_pos hB c),?_⟩
  filter_upwards [f,g,h.boost.pos] with i fi gi hi
  intro b hb y hy
  have a := gi.garland hy (mul_pos m hi).le hb
  rw [←mul_assoc] at a
  refine (hy.display (C := C*ε i) (fun n => ?_)).trans_eq (by ring)
  have v := a.angles fi hb n
  dsimp only [seq] at v
  unfold edgeN
  exact v

variable {Y : ι → V 3} {z : V 3}

theorem kk (hz : z ∈ p.dock.cone r s) (t : Tendsto Y l (𝓝 z))
    {H} (hH : 0 < H) :
    ∃ D > 0, ∀ᶠ i in l, ∀ {b : Box}, b.dim ≤ J → ∀ {v : Cu (V 3)},
      b.At (v ∈ closedBall 0 1) → b.osc v ≤ H →
      b.osc (p.dock.kk (R i) s (Y i + ε i • v)) ≤ D*ε i := by
  have hx : p.locate r z ∈ p.cone s := hz
  obtain ⟨Z,rfl,hZ,_⟩ := exists_zone hx hx
  let u i v := Y i + ε i • v
  let w := p.display r Z.s (p.locate r z)
  have uniform : ∀ᶠ i in l, ∀ v ∈ closedBall 0 1,
      u i v ∈ closedBall z 1 ∧ p.locate (R i) (u i v) ∈ Z.box ∧
      p.display (R i) Z.s (p.locate (R i) (u i v)) ∈ closedBall w 1 := by
    apply (isCompact_closedBall ..).eventually_all
    intro v _
    have tu : Tendsto (fun a => u a.1 a.2) (l ×ˢ 𝓝 v) (𝓝 z) := by
      simpa using (t.comp tendsto_fst).add ((h.boost.small.comp tendsto_fst).smul
        (tendsto_snd (g := 𝓝 v)))
    have g := h.reindex (tendsto_fst (g := 𝓝 v))
    have tx := g.locate tu
    have td := ((RatioStable.lamp p.ratio_stable g hx tx).log (h.good.runs hx).lamp_pos.ne').prodMk_nhds
      (g.dir hx tx 0)
    exact (tu.eventually (closedBall_mem_nhds _ one_pos)).and
      ((tx.eventually (Z.op.mem_nhds hZ)).and (td.eventually (closedBall_mem_nhds _ one_pos)))
  obtain ⟨A,a,co⟩ := compact_osc (isCompact_closedBall z 1) (convex_closedBall ..)
    (fun _ _ => (p.good.coord.of_le (WithTop.coe_le_coe.mpr (le_top (a := (J : ℕ∞))))).contDiffAt)
    one_pos
  obtain ⟨M,m,dis⟩ := h.display Z (mul_pos a hH)
  obtain ⟨L,l0,sh⟩ := compact_osc (isCompact_closedBall w 1) (convex_closedBall ..)
    (fun _ _ => (p.cd_shoot.of_le (WithTop.coe_le_coe.mpr (le_top (a := (J : ℕ∞))))).contDiffAt)
    one_pos
  refine ⟨L*M,mul_pos l0 m,?_⟩
  filter_upwards [uniform,dis,h.ev,h.tiny H one_pos,h.tiny M one_pos,h.boost.pos]
    with i hu hd hi he he' ep
  intro b hb v hv ho
  have q : b.osc (u i v) ≤ H*ε i := by
    unfold u
    refine (b.osc_add_le ..).trans ?_
    rw [b.osc_const,zero_add,b.osc_const_smul,norm_of_nonneg ep.le,mul_comm]
    exact mul_le_mul_of_nonneg_right ho ep.le
  have patch : Patch Z (R i) (A*H*ε i) b (p.locate (R i) (u i v)) := by
    refine ⟨hi,fun _ hj => (hu _ (hv hj)).2.1,?_⟩
    unfold locate
    rw [b.osc_sub_const,mul_assoc]
    exact (co hb (fun _ hj => (hu _ (hv hj)).1) (q.trans he)).trans
      (mul_le_mul_of_nonneg_left q a.le)
  have o := hd hb patch
  have k := sh hb (fun _ hj => (hu _ (hv hj)).2.2) (o.trans he')
  rw [mul_assoc]
  refine le_trans ?_ (k.trans (mul_le_mul_of_nonneg_left o l0.le))
  exact le_of_eq (b.osc_congr fun _ hj => (patch.run hj).shoot_eq.symm)

end Deck

omit [CellAPI] [TailAPI] [EndAPI] [TransferAPI] in
theorem ball_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} (hj : 1 ≤ J) (hz : f 0 = 0)
    (h : ∀ {b : Box}, b.dim ≤ J → ∀ {x : Cu E}, b.Aff 1 x →
      b.At (x ∈ closedBall 0 1) → b.osc (f x) ≤ B) :
    AxBound J (ball 0 1) 1 1 (fun _ => B) f := by
  have w (x : E) (hx : x ∈ ball 0 1) : ‖f x‖ ≤ B := by
    let b := Box.unit {0}
    let v : Cu E := affCu 0 (fun _ => x)
    have a : b.Aff 1 v := ⟨_,_,fun _ _ => by simpa [b,Box.unit] using
      (mem_ball_zero_iff.mp hx).le,fun _ _ => rfl⟩
    have i : b.At (v ∈ closedBall 0 1) := by
      rintro ⟨u⟩ hu
      rcases Finset.subset_singleton_iff.mp hu with rfl|rfl
      · simp [v,affCu]
      · simpa [v,affCu] using ball_subset_closedBall hx
    simpa [b,Box.unit,vertex,v,affCu,hz] using
      (b.vertex_sub_le (Finset.Subset.refl _) (f v)).trans (h (by simpa [b,Box.unit,Box.dim]) a i)
  intro b hb _ v hv i
  rcases b.axes.eq_empty_or_nonempty with e|e
  · simpa [e,vertex] using w _ (i.vertex (Finset.empty_subset _))
  · exact (b.cdif_le_osc (Finset.Subset.refl _) e _).trans
      (mul_le_mul_of_nonneg_right (h hb hv (fun _ hi => ball_subset_closedBall (i hi)))
        (b.step_nonneg _))

theorem Deck.boosted (h : p.Deck J l ε R r) [l.NeBot] (hj : 1 ≤ J)
    {z Y} (hz : z ∈ p.dock.cone r s) (t : Tendsto Y l (𝓝 z)) :
    TendsCAt (J-1 : ℕ) l
      (fun i v => (ε i)⁻¹ •
        (p.dock.kk (R i) s (Y i + ε i • v) - p.dock.kk (R i) s (Y i)))
      (fun v => fderiv ℝ (p.dock.kk r s) z v) 0 := by
  obtain ⟨D,_,d⟩ := h.kk hz t (H := J) (by exact_mod_cast hj)
  refine tendsCOn_of_axBound (M := fun _ => D) one_pos one_pos isOpen_ball ?_
    (fun _ _ => h.toAway.slope h.boost.small h.boost.pos hz t tendsto_const_nhds)
    (show J-1 < J by omega) _ (mem_ball_self one_pos)
  filter_upwards [d,h.boost.pos] with i di hi
  refine ball_bound hj (by simp) ?_
  intro b hb v hv i'
  rw [b.osc_const_smul,b.osc_sub_const,norm_of_nonneg (inv_pos.mpr hi).le,inv_mul_le_iff₀ hi,
    mul_comm (ε i)]
  exact di hb i' (hv.osc_le.trans (by rw [mul_one]; exact_mod_cast hb))

/-! ## Conclusion -/

theorem works (g : ∀ r, p.On r → p.Good r) : Works p.dock p.c p.K p.δ p.ρ := by
  have ok {r} (h : OK p.K p.δ p.ρ p.c r) := g r ⟨h⟩
  have f {ι : Type} {l : Filter ι} {R : ι → Roll} {r}
      (h : OK p.K p.δ p.ρ p.c r) (hi : ∀ᶠ i in l, OK p.K p.δ p.ρ p.c (R i))
      (t : Tends l p.ρ p.c R r) : p.Family l R r :=
    family (ok h) (hi.mono fun _ => ok) t
  exact {
    sound h := (ok h).sound
    capture h hi t := (f h hi t).capture
    converges {ι l R r} h hi t {s Y y} hy ty := RatioStable.converges p.ratio_stable (f h hi t) hy ty
    boost {R r} h hi t {J ε} hj b {s Y y} hy ty := Deck.boosted ⟨f h hi t,b⟩ (by omega) hy ty
    localBridge h hi t := (f h hi t).localBridge }

public theorem makeAPI : Band.API where
  port hK := by
    obtain ⟨δ,d,g⟩ := available hK
    refine ⟨δ,d,fun ρ hρ c hc => ?_⟩
    obtain ⟨p,rfl,rfl,rfl,rfl,h⟩ := g ρ hρ c hc
    exact ⟨_,works h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Band.Board.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.Board
