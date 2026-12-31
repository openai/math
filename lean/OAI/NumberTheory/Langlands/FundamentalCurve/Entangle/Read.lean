module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Thread

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


/-- Read one of three natural forms. -/
inductive Channel where | G | H | B

namespace Channel

variable {n m : ℕ} (f : Channel)

def read (s : SS (Fin n)) : Form (ST (Fin n)) :=
  match f with
  | G => s.g
  | H => s.h
  | B => s.b

lemma read_project (C : Matrix (Fin n) (Fin m) ℝ) (s : SS (Fin n)) :
    f.read (project C s) = (f.read s).pull (turn C) := by cases f <;> rfl

lemma continuous_read : Continuous (f.read (n:=n)) := by
  cases f
  · exact State.g_cont
  · exact State.h_cont
  · exact State.b_cont

def same (w : Thread) (a b : Route) : ℝ :=
  f.read (w 1) (a.atV (spike 0)) (b.atV (spike 0))

def apart (w : Thread) (a b : Route) : ℝ :=
  f.read (w 2) (a.atV (spike 0)) (b.atV (spike 1))

end Channel

variable {n m : ℕ} {s : SS (Fin n)} {B : Bank} {w : Thread}

lemma Tight.round (h : Tight B w) (n) : Round (w n) := fun _ => h.proj

lemma one_col {x : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) :
    ∃ C : Matrix (Fin n) (Fin 1) ℝ, Frame C ∧ C *ᵥ spike 0 = x := by
  refine ⟨of fun i _ => x i,?_,?_⟩
  · rw [frame_iff]; ext i j; fin_cases i; fin_cases j; exact hx
  · funext; simp [mulVec]

lemma two_col {x y : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (ho : x ⬝ᵥ y = 0) :
    ∃ C : Matrix (Fin n) (Fin 2) ℝ, Frame C ∧ C *ᵥ spike 0 = x ∧ C *ᵥ spike 1 = y := by
  refine ⟨of fun i j => if j = 0 then x i else y i,?_,?_,?_⟩
  · rw [frame_iff]
    ext i j
    fin_cases i <;> fin_cases j
    · exact hx
    · exact ho
    · exact (dotProduct_comm y x).trans ho
    · exact hy
  · funext; simp [mulVec]
  · funext; simp [mulVec]

variable (f : Channel) (a b : Route)
variable {x y : Fin n → ℝ}

lemma Tight.same (h : Tight B w) (hx : x ⬝ᵥ x = 1) :
    f.read (w n) (a.atV x) (b.atV x) = f.same w a b := by
  obtain ⟨C,hC,rfl⟩ := one_col hx
  rw [Channel.same,←h.proj hC,f.read_project,Form.pull_app,
    Route.turn_atV,Route.turn_atV]

lemma Tight.apart (h : Tight B w) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (ho : x ⬝ᵥ y = 0) :
    f.read (w n) (a.atV x) (b.atV y) = f.apart w a b := by
  obtain ⟨C,hC,rfl,rfl⟩ := two_col hx hy ho
  rw [Channel.apart,←h.proj hC,f.read_project,Form.pull_app,
    Route.turn_atV,Route.turn_atV]

lemma Tight.kernel (h : Tight B w) :
    Kernel (f.read (w n)) a b (f.same w a b) (f.apart w a b) := by
  constructor
  intro i j
  by_cases e : i = j
  · subst j; rw [h.same f _ _ (by simp), ite_eq_left rfl]; ring
  · rw [h.apart f _ _ (by simp) (by simp) (by simp [Ne.symm e]), ite_eq_right e,add_zero]

lemma Tight.mixed (h : Tight B w) (ho : x ⬝ᵥ y = 0) :
    f.read (w n) (a.atV x) (b.both x y) = 0 := by
  obtain ⟨C,hC,hy,hx⟩ := frame_send y (-y) (by simp)
  have he := hx x (by simp [dotProduct_comm y x,ho])
  have hb : b.both x (-y) = -b.both x y := by simp [Route.both]
  let r := f.read (w n) (a.atV x) (b.both x y)
  have : r = -r := by
    unfold r
    conv_lhs => rw [←h.proj hC,f.read_project,Form.pull_app,Route.turn_atV,
      Route.turn_both,he,hy,hb,Form.neg2]
  exact eq_zero_of_neg_eq this.symm

lemma Tight.eval_of_apart_zero (h : Tight B w) (hz : f.apart w a b = 0) (x y : Fin n → ℝ) :
    f.read (w n) (a.atV x) (b.atV y) = f.same w a b * (x ⬝ᵥ y)^2 := by
  by_cases e : x=0
  · simp [e]
  obtain ⟨t,u,rfl,hu⟩ := dot_unit_smul_exists e
  let v := y - (u ⬝ᵥ y) • u
  have ho : u ⬝ᵥ v = 0 := by simp [v,hu]
  have f0 : f.read (w n) (a.atV u) (b.atV v) = 0 := by
    by_cases hv : v=0
    · simp [hv]
    obtain ⟨p,z,ev,hz'⟩ := dot_unit_smul_exists hv
    have pn : p ≠ 0 := fun hp => hv (by rw [ev,hp,zero_smul])
    rw [ev,dotProduct_smul,smul_eq_mul] at ho
    rw [ev,b.atV_smul,Form.smul2,h.apart f _ _ hu hz' ((mul_eq_zero.mp ho).resolve_left pn),
      hz,mul_zero]
  conv_lhs => rw [show y = (u ⬝ᵥ y) • u + v by simp [v]]
  rw [a.atV_smul,b.atV_add,b.atV_smul,b.both_smul1,Form.smul1,Form.add2,Form.add2,
      Form.smul2,h.same f _ _ hu,f0,Form.smul2,Form.smul2,h.mixed f _ _ ho,
      smul_dotProduct,smul_eq_mul]
  ring

lemma Tight.avg_limit (h : Tight B w) :
    Tendsto (fun n => f.read (w n) (a.avg _) (b.avg _)) atTop (𝓝 (f.apart w a b)) := by
  have t := (tendsto_const_nhds (x:=f.same w a b - f.apart w a b)).div_atTop
    tendsto_natCast_atTop_atTop
  rw [← add_zero (f.apart w a b)]
  refine (t.const_add _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [(h.kernel f a b).avg,Fintype.card_fin]

lemma Round.prefix_kernel (h : Round s) (hn : 2 ≤ n) :
    Kernel (f.read s) a b
      (f.read (project (prefixFrame n 1) s) (a.atV (spike 0)) (b.atV (spike 0)))
      (f.read (project (prefixFrame n 2) s) (a.atV (spike 0)) (b.atV (spike 1))) := by
  constructor
  intro i j
  by_cases e : i = j
  · subst j
    obtain ⟨C,hC,he⟩ := one_col (x:=spike i) (by simp)
    rw [ite_eq_left rfl,add_sub_cancel, h.proj_eq (frame_prefix (by omega : 1 ≤ n)) hC,
      f.read_project,Form.pull_app,Route.turn_atV,Route.turn_atV,he]
  · obtain ⟨C,hC,h1,h2⟩ := two_col (x:=spike i) (y:=spike j)
      (by simp) (by simp) (by simp [Ne.symm e])
    rw [ite_eq_right e,add_zero,h.proj_eq (frame_prefix hn) hC,f.read_project,
      Form.pull_app,Route.turn_atV,Route.turn_atV,h1,h2]

lemma Cool.avg_limit {I : Type*} {u : Ultrafilter I} {n : I → ℕ} {B : I → Bank}
    {v : ∀ i, SS (Fin (n i))} {κ : Fin 2 → ℝ} {δ L : ℝ}
    (h : Cool κ δ L u B v) (hc : Converges u v w) :
    Tendsto (fun i => f.read (v i) (a.avg _) (b.avg _)) ↑u (𝓝 (f.apart w a b)) := by
  have each (m) (x y : ST (Fin m)) :
      Tendsto (fun i => f.read (project (prefixFrame (n i) m) (v i)) x y) ↑u
        (𝓝 (f.read (w m) x y)) :=
    ((Form.cont x y).tendsto _).comp ((f.continuous_read.tendsto _).comp (hc m))
  have tp := each 1 (a.atV (spike 0)) (b.atV (spike 0))
  have tq := each 2 (a.atV (spike 0)) (b.atV (spike 1))
  rw [Channel.apart,←add_zero (f.read _ _ _)]
  refine (tq.add ((tp.sub tq).div_atTop (tendsto_natCast_atTop_atTop.comp h.grows))).congr' ?_
  filter_upwards [h.round,h.grows.eventually (eventually_ge_atTop 2)] with i hi (hn : 2 ≤ n i)
  have : Nonempty (Fin (n i)) := ⟨⟨0, by omega⟩⟩
  rw [(hi.prefix_kernel f a b hn).avg,Fintype.card_fin]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
