module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RoutingAPI
public import OAI.NumberTheory.Langlands.Tensor.SoftBasic
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Short-scale four-site pricing of three-leg tensors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing

open Real Filter Tensor
open scoped Classical Topology

variable {D C F : Type} [Field F] {p : Price ℂ F}

def fmt (x y : ℂ) : Format ℂ (D × D × D × C) :=
  (Format.single x).prod ((Format.single y).prod ((Format.single Complex.I).prod (.single 0)))

def sites (x y : ℂ) : Finset ℂ := {x,y,Complex.I,0}

theorem on (x y : ℂ) : (fmt (D := D) (C := C) x y).On (sites x y) := by
  simp +contextual [fmt,sites,Format.On]

def arr (X : Tri F (D × D) D C) (i : D × D × D × C) : F :=
  X.mat ((i.2.1,i.1),i.2.2.1) i.2.2.2

def scor (X : Tri F (D × D) D C) (i : D × D × D × C) : ℝ :=
  X.score i.2.2.2

omit [Field F] in
theorem loc (X : Tri F (D × D) D C) (x y : ℂ) : (fmt x y).LocalSum (scor X) :=
  .site 0 fun _ _ h => congrArg X.score (h.2.2.2 (Finset.mem_singleton_self _))

def turn (X : Tri F (D × D) D C) : Tri F (D × D) D C where
  score := X.score
  mat := Matrix.of fun i => X.mat (i.1.swap,i.2)

def N (D : Type) [Fintype D] := log (Fintype.card D)

variable [Fintype D] [Fintype C]

def route (p : Price ℂ F) (x y : ℂ) (X : Tri F (D × D) D C) : WithBot ℝ :=
  p.score (fmt x y) (arr X) (scor X)

variable [ScoreAPI] (hp : p.MetricLaw .trivial)
include hp

theorem turn_route (x y : ℂ) (X : Tri F (D × D) D C) :
    route p x y X = route p y x (turn X) := by
  apply hp.score.pad (fun i => (i.2.1,i.1,i.2.2)) _ (loc ..) (loc ..) (fun _ _ => rfl)
  refine ⟨?_, fun _ => rfl, fun j h => (h ⟨(j.2.1,j.1,j.2.2), rfl⟩).elim⟩
  simp only [fmt,Format.prod_eqAt]
  exact fun _ _ _ => and_left_comm

theorem route_fmt (J : ℝ) (X : Tri F (D × D) D C) :
    route p J J X = p.score (Tri.fmt J) X.entries X.scores := by
  apply hp.score.pad (fun i => ((i.2.1,i.1),i.2.2)) _ (loc ..) (X.scores_local _) (fun _ _ => rfl)
  refine ⟨?_, fun _ => rfl, fun j h => (h ⟨(j.1.2,j.1.1,j.2), rfl⟩).elim⟩
  intro z i j
  simp [fmt,Tri.fmt,and_left_comm,imp_and,and_assoc]

theorem move₁ (x x' y : ℂ) (X : Tri F (D × D) D C) :
    route p x' y X ≤ route p x y X + ↑(dist x x' * N D) := by
  rw [← hp.gap_eq]
  simpa [route,fmt,N,Nat.card_eq_fintype_card] using hp.score.move x x' _ (arr X) (loc X x y)

theorem move (x x' y y' : ℂ) (X : Tri F (D × D) D C) :
    route p x' y' X ≤ route p x y X + ↑((dist x x' + dist y y') * N D) := by
  rw [add_comm (dist _ _), add_mul, WithBot.coe_add, ← add_assoc]
  refine (move₁ hp x x' y' X).trans (add_le_add_left ?_ _)
  rw [turn_route hp x y', turn_route hp x y]
  exact move₁ hp ..

theorem route_cat {C' : Type} [Fintype C'] {x y : ℂ} {w : ℝ} (hw : 0 < w)
    (h : p.width .trivial (sites x y) ≤ w)
    (X : Tri F (D × D) D C) (Y : Tri F (D × D) D C') :
    mass w (route p x y (X.cat Y)) ≤
      mass w (route p x y X) + mass w (route p x y Y) := by
  let t (b : Bool) (i : D × D × D × (C ⊕ C')) :=
    if i.2.2.2.isLeft = b then arr (X.cat Y) i else 0
  let v b := p.score (fmt x y) (t b) (scor (X.cat Y))
  have hle : route p x y (X.cat Y) ≤ soft w v := by
    unfold route
    rw [show arr (X.cat Y) = (fun i => ∑ᶠ b, t b i) by
      funext i
      rw [finsum_eq_sum_of_fintype]
      simp [t]]
    refine (hp.score.sum_le _ ?_ (on x y) t (loc _ x y)).trans (soft_parameter ?_ v)
    · simp [sites]
    · simpa using h
  refine ((strictMono_mass hw).monotone hle).trans ?_
  rw [mass_soft hw,finsum_eq_sum_of_fintype,Fintype.sum_bool]
  have hX : route p x y X = v true := by
    apply hp.score.pad (fun i => (i.1,i.2.1,i.2.2.1,Sum.inl i.2.2.2)) _ (loc ..) (loc ..)
      (fun _ _ => rfl)
    refine ⟨by simp [fmt], fun _ => rfl, ?_⟩
    rintro ⟨i,j,k,a|b⟩ hn
    · exact (hn ⟨(i,j,k,a),rfl⟩).elim
    · rfl
  have hY : route p x y Y = v false := by
    apply hp.score.pad (fun i => (i.1,i.2.1,i.2.2.1,Sum.inr i.2.2.2)) _ (loc ..) (loc ..)
      (fun _ _ => rfl)
    refine ⟨by simp [fmt], fun _ => rfl, ?_⟩
    rintro ⟨i,j,k,a|b⟩ hn
    · rfl
    · exact (hn ⟨(i,j,k,b),rfl⟩).elim
  rw [hX,hY]

theorem route_shift (x y : ℂ) (X : Tri F (D × D) D C) (s : ℝ) :
    route p x y (X.shift s) ≤ route p x y X + ↑s := by
  exact hp.score.mono (loc ..) _ (fun _ _ => le_rfl)

theorem route_zero (x y : ℂ) (X : Tri F (D × D) D C) (h : ∀ c, X.score c = 0) :
    route p x y X = p.eval (fmt x y) (arr X) := by
  unfold route
  rw [show scor X = fun _ => 0 from funext fun _ => h _, hp.score.const]
  simp

omit hp [ScoreAPI]

theorem N_nonneg [Nonempty D] : 0 ≤ N D :=
  log_nonneg (by exact_mod_cast Fintype.card_pos (α := D))

def upper (l : ℝ) : ℂ := l + Complex.I
def hyp (l : ℝ) := √(l^2 + 1)

theorem dist_upper (l h : ℝ) : dist (upper l) h = hyp (h - l) := by
  simp [dist_eq_norm, upper, hyp, Complex.norm_def, Complex.normSq_apply]
  ring_nf

theorem dist_I (l : ℝ) : dist (l : ℂ) Complex.I = hyp l := by
  simpa [upper] using ((dist_comm _ _).trans (dist_upper 0 l))

theorem dist_zero (l : ℝ) : dist (upper l) 0 = hyp l := by
  simpa [hyp] using dist_upper l 0

theorem dist_upper_I (l : ℝ) : dist (upper l) Complex.I = |l| := by simp [upper]

theorem hyp_le {l : ℝ} (hl : 0 < l) : hyp l ≤ l + 1 / l / 2 := by
  rw [hyp, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  field_simp
  nlinarith

theorem tendsto_hyp : Tendsto (fun l => hyp l - l) atTop (𝓝 0) := by
  have lim : Tendsto (fun l : ℝ => 1 / l / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_id).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun l => sub_nonneg.mpr ?_) ?_
  · exact le_sqrt_of_sq_le (by linarith)
  · filter_upwards [eventually_gt_atTop 0] with l hl
    linarith [hyp_le hl]

include hp in
theorem width {l : ℝ} (hl : 1 ≤ l) :
    p.width .trivial (sites (upper l) l) ≤ 3*l := by
  have ins (s : Finset ℂ) (z y : ℂ) (hz : z ∈ s) :
      p.width .trivial (insert y s) ≤ p.width .trivial s + dist y z := by
    simpa [hz, hp.gap_eq, dist_comm] using hp.width_insert_le s z y
  calc
    _ ≤ _ := ins {(l : ℂ),Complex.I,0} Complex.I (upper l) (by simp)
    _ ≤ _ := add_le_add_left (ins {Complex.I,0} 0 l (by simp)) _
    _ ≤ _ := by
      rw [← Price.gap_def,hp.gap_eq,dist_upper_I]
      simp [abs_of_nonneg (show 0 ≤ l by linarith)]
      linarith

theorem cost_three {w : ℝ} (hw : 0 < w) {u : WithBot ℝ} {base a b : ℝ}
    (h : mass w u ≤ mass w ↑base + (mass w ↑(base + a) + mass w ↑(base + b))) :
    u ≤ ↑(base + w * (exp (a/w) + exp (b/w))) := by
  have m (x : ℝ) : mass w ↑x = exp (x/w) := by
    rw [mass, ← WithBot.coe_mul, wexp_coe]
    congr 1
    ring
  apply (strictMono_mass hw).le_iff_le.mp (h.trans ?_)
  simp only [m,add_div,exp_add,mul_div_cancel_left₀ _ hw.ne']
  rw [← mul_add, ← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by rw [add_comm, ← exp_add]; exact add_one_le_exp _) (exp_pos _).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing
