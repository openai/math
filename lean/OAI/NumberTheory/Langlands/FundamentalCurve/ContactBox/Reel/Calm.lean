module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Uniform estimates for nearby readings related by scaling
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

open Combinatorics.Langlands

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

open Filter _root_.Topology

variable {α : Type} {U : R} {d D : ℝ} {p : ℝ → WinRead S}

/-- Length of evaluation on a window, normalized per unit wire mass (not time). -/
def elapsed (r : WinRead S) (a : α → KeyIn S U) (x : LatExpr α) :=
  rk (x.eval (watch r ∘ a)) / S.mass U

lemma elapsed_bounds (hd : 0 < d) (pos : 0 < S.mass U) {r : WinRead S}
    (g : r.Good d) (a : α → KeyIn S U) (x) :
    elapsed r a x ∈ Set.Icc 0 d := by
  unfold elapsed
  refine ⟨div_nonneg ?_ pos.le,(div_le_iff₀ pos).mpr ?_⟩
  · rw [← r.rk_bot (X := U)]; exact rk_mono bot_le
  · rw [← tint_read_size g hd]; exact rk_mono le_top

/-- Score of inputs on a window. -/
def traceView (r : WinRead S) (a : α → KeyIn S U) (x : LatExpr α) :=
  rk (rev (x.eval (watch r ∘ a)))

lemma traceView_eq (hd : 0 < d) (pos : 0 < S.mass U)
    {r : WinRead S} (g : r.Good d) (a : α → KeyIn S U) (x) :
    traceView r a x = 1 - elapsed r a x / d := by
  unfold traceView elapsed
  rw [rk_rev,tint_read_size g hd]
  field_simp

lemma expr_cost {L : Type} [Lattice L] [Ranked L] {m : ℝ} (pos : 0 < m)
    (x : LatExpr α) (a b : α → L) (c : α → ℝ)
    (h : ∀ i, rdist (a i) (b i) / m ≤ c i) :
    |rk (x.eval a) / m - rk (x.eval b) / m| ≤ x.cost c := by
  rw [← sub_div, abs_div,abs_of_pos pos]
  apply (div_le_div_of_nonneg_right (abs_rk_sub_le_rdist ..) pos.le).trans
  refine x.le_cost add_le_add (fun u v => rdist u v / m) ?_ ?_ h
  · intro p q u v
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (rdist_nonneg ..)).trans
      (rdist_sup_add_rdist_inf ..)) pos.le
  · intro p q u v
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left (rdist_nonneg ..)).trans
      (rdist_sup_add_rdist_inf ..)) pos.le

lemma elapsed_seam (hd : 0 < d) (hle : d ≤ D) (pos : 0 < S.mass U)
    (h : WinRead.Lines p) (a : α → KeyIn S U) (x) :
    |elapsed (p d) a x - elapsed (p D) a x| ≤ x.cost (fun _ => D-d) := by
  obtain ⟨s⟩ : Nonempty (WinRead.Seam (p D) (p d) (D-d)) := by
    simpa using h.seam (sub_nonneg.mpr hle) (sub_le_self D hd.le)
  unfold elapsed
  rw [← s.rank]
  have e (b : LatExpr α) : s.up (b.eval (watch (p d) ∘ a)) =
      b.eval (s.up ∘ watch (p d) ∘ a) := by
    induction b <;> simp [s.sup, s.inf, *]
  rw [e]
  refine expr_cost pos x _ _ _ (fun i => ?_)
  simp only [Function.comp_apply]
  rw [div_le_iff₀ pos]
  have dp : 0 ≤ D := hd.le.trans hle
  cases a i with
  | inl b =>
    have le : s.up ((p d).sp b) ≤ (p D).sp b := by rw [s.sp]; exact inf_le_left
    rw [watch,watch,rdist_of_le le,s.rank,(h.good d).rk_sp,(h.good D).rk_sp,
      max_eq_left dp,max_eq_left hd.le,← sub_mul]
    exact mul_le_mul_of_nonneg_left (S.rk_le_mass _) (sub_nonneg.mpr hle)
  | inr t =>
    have le : s.up ((p d).mark t U) ≤ (p D).mark t U := by
      rw [s.mark]
      exact inf_le_left.trans ((h.good D).anti (show t ≤ D-d+t by linarith) _)
    rw [watch,watch,rdist_of_le le,s.rank,(h.good d).rk_mark,(h.good D).rk_mark,
      max_eq_left dp, max_eq_left hd.le,← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (d - max t 0) (0:ℝ)])
      (add_nonneg (by linarith) (le_max_right ..))

lemma elapsed_duration (hd : 0 < d) (hD : 0 < D) (pos : 0 < S.mass U)
    (h : WinRead.Lines p) (a : α → KeyIn S U) (x) :
    |elapsed (p d) a x - elapsed (p D) a x| ≤ x.cost (fun _ => |D-d|) := by
  rcases le_total d D with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact elapsed_seam hd l pos h a x
  · rw [abs_sub_comm,abs_sub_comm D,abs_of_nonneg (sub_nonneg.mpr l)]
    exact elapsed_seam hD l pos h a x

/-- Error cost per leaf when changing reading via a warp. -/
def noise (d s : ℝ) (f : S.Emb S) : KeyIn S U → ℝ
  | .inl x => d * (rdist x (f x) / S.mass U)
  | .inr t => |t - s*t|

lemma elapsed_adjust (hd : 0 < d) (pos : 0 < S.mass U) (s) (f : S.Emb S)
    {r : WinRead S} (g : r.Good d) (a : α → KeyIn S U) (x) :
    |elapsed r a x - elapsed r (adjust s (fun x => f x) ∘ a) x| ≤
      x.cost (noise d s f ∘ a) := by
  refine expr_cost pos x _ _ _ (fun i => ?_)
  simp only [Function.comp_apply]
  cases a i with
  | inl y =>
    have l := g.dist_sp y (f y)
    rw [max_eq_left hd.le] at l
    rw [noise, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right l pos.le
  | inr t =>
    rw [noise, div_le_iff₀ pos]
    exact g.dist_mark ..

lemma trace_bound {q : ℝ → WinRead S}
    {f : S.Emb S} {s : ℝ} (w : WinRead.Warp q p (fun x => f x) s)
    (h : WinRead.Lines p) (hd : 0 < d) (pos : 0 < S.mass U)
    (a : α → KeyIn S U) (x) :
    |traceView (p d) a x - traceView (q d) a x| ≤
      (x.cost (noise d s f ∘ a) + x.cost (fun _ => |s*d-d|) + |s*d-d|) / d := by
  let b := adjust s (fun x => f x) ∘ a
  have warp : traceView (q d) a x = traceView (p (s*d)) b x := watch_warp w d x a
  let D := s*d
  have hD : 0 < D := mul_pos w.pos hd
  have e := elapsed_bounds hD pos (h.good D) b x
  have unit : |elapsed (p D) b x / D| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg e.1 hD.le)]
    exact (div_le_one hD).mpr e.2
  rw [warp,traceView_eq hd pos (h.good d),traceView_eq hD pos (h.good D)]
  have eq (u v : ℝ) : 1-u/d-(1-v/D) = -((u-v) + (D-d)*(v/D))/d := by
    field_simp; ring
  rw [eq,abs_div,abs_neg,abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add ?_ ?_)) hd.le
  · exact (abs_sub_le _ _ _).trans (add_le_add (elapsed_adjust hd pos s f (h.good d) a x)
      (elapsed_duration hd hD pos h b x))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

lemma cost_zero (x : LatExpr α) (f : ℕ → α → ℝ)
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0)) :
    Tendsto (fun n => x.cost (f n)) atTop (𝓝 0) := by
  induction x with
  | leaf => exact h _
  | sup _ _ i j | inf _ _ i j =>
    have h' := i.add j
    rw [add_zero] at h'
    exact h'

lemma tendsto_trace {q : ℕ → ℝ → WinRead S} {W : ℕ → R}
    {f : ℕ → S.Emb S} {s : ℕ → ℝ}
    (w : ∀ n, WinRead.Warp (q n) p (fun x => (f n) x) (s n))
    (hs : Tendsto s atTop (𝓝 1))
    (h : WinRead.Lines p) (hd : 0 < d) (pos : ∀ n, 0 < S.mass (W n))
    (a : ∀ n, α → KeyIn S (W n))
    (ha : ∀ i, Tendsto (fun n => noise d (s n) (f n) (a n i)) atTop (𝓝 0))
    (x : LatExpr α) :
    Tendsto (fun n => traceView (p d) (a n) x - traceView (q n d) (a n) x) atTop (𝓝 0) := by
  have hs' : Tendsto (fun n => |s n*d-d|) atTop (𝓝 0) := by
    simpa using ((hs.mul_const d).sub_const d).abs
  have b := cost_zero x (fun n => noise d (s n) (f n) ∘ a n) ha
  have c := cost_zero x (fun n _ => |s n*d-d|) (fun _ => hs')
  have k := ((b.add c).add hs').div_const d
  rw [add_zero,add_zero,zero_div] at k
  exact squeeze_zero_norm (fun n => trace_bound (w n) h hd (pos n) (a n) x) k

lemma rdist_per (x y : S.pred U) :
    rdist x y / S.mass U = rk (rev (x ⊓ y)) - rk (rev (x ⊔ y)) := by
  rw [rk_rev,rk_rev,S.rk_top,rdist_eq,← sub_div]
  ring

lemma noise_put (s) (f : S.Emb S)
    {W : Cartridge → R} {X Y : Ctx Cartridge} (e : X.Emb Y) (pos : 0 < S.mass (Y.eval W)) (x) :
    noise d s f (.inl (put W S.ten e x)) = noise d s f (.inl x) := by
  rw [noise,noise,emb_put,rdist_per,rdist_per,← InfHomClass.map_inf,
    ← SupHomClass.map_sup,tint_wire _ _ pos,tint_wire _ _ pos]

lemma noise_width {s} (f : S.Emb S) {t} :
    noise d s f (U := U) (.inr t) = |t-s*t| := rfl

lemma noise_fixed {s} (f : S.Emb S) {x : S.pred U} (h : f x = x) :
    noise d s f (.inl x) = 0 := by
  simp [noise,h]

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
