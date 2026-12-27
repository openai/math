module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.OnCloud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix

/-!
Phase cost estimates on readings. We use the explicit controls of D2,
giving shift taps for quantum ghosts: up to hot for controlled gates
determined by the reading, and up to cold for any gates. We also use
cooling of just the relevant statistic on the ghost (via `shade`):
this gives a dimension-independent cost estimate for diagonal phases.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

open Info _root_.Filter Filter

variable {S : World} {X G A : Type}
variable [Finite X] [Nonempty X] [Finite G] [Nonempty G]

variable {l u t : ℝ}

theorem fee_read_cold (f : X → A) (h : l ≤ u) (ht : t ≤ l) (p : Pulse X G)
    {c : ℝ} (hc : ∀ m i, avg (fun a => (p m i a).charge) ≤ c) :
    (S.read f l u).fee t p ≤ S.μ * √c := by
  refine fee_le_matched id _ t _ (S.space_read f h) ?_ (fun _ _ _ _ => congrArg _) hc
  filter_upwards [S.eventually_above t] with m hm
  have b := mul_le_mul_of_nonneg_left ht S.k_pos.le
  exact ((S.a.listen_taps (hm.trans b) (mul_le_mul_of_nonneg_left h S.k_pos.le) f).sub hm le_rfl
    b).matched (S.rated_fullReg G) _

open scoped Topology

private theorem tendsto_fee (x : S.Sky X) (a) (hx : x.space = S.bare a)
    (t : ℝ) (p : Pulse X G) :
    Tendsto (fun m =>
      let z := a m ⊗ₛ S.a.q (S.fullReg G) (S.k * t)
      S.μ * dist (z.act (p.gate S.e m)) z) deep (𝓝 (x.fee t p)) := by
  rw [fee, dist_comm, Neb.dist_def]
  have hn : edist ((x.fog G t).pulse p).val (x.fog G t).val ≠ ⊤ := by
    rw [Neb.edist_val]
    exact edist_ne_top _ _
  rw [Neb.val_pulse, val_fog_bare _ _ _ hx, act_bare] at hn ⊢
  exact ((ENNReal.tendsto_toReal hn).comp (S.edist_bare ..)).congr
    (fun _ => ENNReal.toReal_ofReal (mul_nonneg S.μ_pos.le dist_nonneg))

theorem fee_read_control {f : X → A} (h : l ≤ u) (t : ℝ) (p : Pulse X G)
    (hp : ∀ m i, Determines f (p m i)) :
    (S.read f l u).fee t p = (S.beacon X u).fee t p := by
  refine tendsto_nhds_unique (tendsto_fee _ _ (S.space_read f h) ..) ?_
  refine (tendsto_fee (S.beacon X u) _ (S.mast_eq (S.fullReg X) u) t p).congr
    (fun m => ?_)
  dsimp only
  refine congrArg (S.μ * ·) (S.a.listen_disp f _ _ _ _ (p.gate S.e m) ?_ ?_).symm
  · intro i x y hxy
    rw [(p.pattern ..).entry]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [MatU.center, hj]
  · intro i x y z w e
    have he j : p m i (x j) = p m i (y j) := hp m i (congrFun e j)
    simp [(p.pattern ..).entry, MatU.center, he]

theorem fee_read_hot {f : X → A} (h : l ≤ u) (ht : t ≤ u) (p : Pulse X G)
    (hp : ∀ m i, Determines f (p m i))
    {c : ℝ} (hc : ∀ m i, avg (fun a => (p m i a).charge) ≤ c) :
    (S.read f l u).fee t p ≤ S.μ * √c := by
  rw [fee_read_control h t p hp]
  exact fee_beacon t p ht hc

theorem cost_read_cold (f : X → A) (h : l ≤ u) (ht : t ≤ l) (g : X → MatU G) :
    (S.read f l u).cost t g ≤ S.μ * √(avg (fun a => (g a).charge)) :=
  fee_read_cold f h ht (.const g) (fun _ _ => le_rfl)

theorem cost_read_hot {f : X → A} (h : l ≤ u) (ht : t ≤ u)
    {g : X → MatU G} (hg : Determines f g) :
    (S.read f l u).cost t g ≤ S.μ * √(avg (fun a => (g a).charge)) :=
  fee_read_hot h ht (.const g) (fun _ _ => hg) (fun _ _ => le_rfl)

theorem cost_read_scalar (f : X → A) (h : l ≤ u) (t : ℝ) (d : X → ℂˣ) :
    (S.read f l u).cost t (fun a => MatU.scalar G (d a)) ≤
      S.μ * √(avg (fun a => Real.log ‖(d a : ℂ)‖ ^ 2)) := by
  rw [cost_scalar _ t l]
  exact (cost_read_cold f h le_rfl _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (avg_mono fun _ => MatU.charge_scalar_le _)) S.μ_pos.le)


theorem Pays.read_scalar (f : X → A) (h : l ≤ u) (t : ℝ) {d : ℕ → ℕ → X → ℂˣ} {a : ℝ}
    (hd : ∀ m i y, |Real.log ‖(d m i y : ℂ)‖| ≤ a) :
    (S.read f l u).Pays t (fun m i y => MatU.scalar G (d m i y)) (S.μ * a) := by
  have hb m i y : (MatU.scalar G (d m i y)).Bound a := MatU.Bound.diag (fun _ => hd m i y)
  have ha := (hb 0 0 Classical.ofNonempty).nonneg
  refine ⟨⟨_,a,hb⟩,rfl,?_⟩
  rw [fee_scalar _ t _ l d (fun _ _ _ => rfl)]
  apply (fee_read_cold f h le_rfl _
    (fun m i => avg_le fun y => (hb m i y).charge_le)).trans
  rw [Real.sqrt_sq ha]

variable {B : Type}

/-- For displacement under diagonal phases depending on the ghost
through a statistic, changing ghost temperature costs according to
the statistic entropy. Trade the residual as in `shade_disp'`.

Statement here on readings, all we need. -/
theorem cost_read_shade (f : X → A) (h : l ≤ u) (s t : ℝ)
    {d : X → G → ℂˣ} {r : G → B} (hd : ∀ a, Determines r (d a)) :
    (S.read f l u).cost t (fun a => MatU.diag (d a)) ≤
      (S.read f l u).cost s (fun a => MatU.diag (d a)) +
      2 * (|s - t| * √(2 * shannon r)) := by
  classical
  let p := Pulse.const (fun a => MatU.diag (d a))
  have hfee := fun v => tendsto_fee _ _ (S.space_read f h) v p
  refine le_of_tendsto_of_tendsto' (hfee t) ((hfee s).add_const _) fun m => ?_
  let y := S.scan f l u m
  let z := y ⊗ₛ S.a.q (S.fullReg G) (S.k*t)
  let z' := y ⊗ₛ S.a.shade r (S.k*s) (S.k*t)
  have hd' : S.μ * dist z' z = |s-t| * √(2 * shannon r) := by
    refine (sq_eq_sq₀ (mul_nonneg S.μ_pos.le dist_nonneg) (by positivity)).mp ?_
    dsimp [z,z']
    rw [mul_pow, Core.dist_ten_left, S.a.dist_shade,
      mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (by norm_num) (shannon_nonneg _)),
      μ, div_pow, Real.sq_sqrt (by norm_num)]
    have := S.k_pos
    field_simp
  have ep i : p m i = fun a => MatU.diag (d a) := rfl
  let g := p.gate S.e m
  dsimp only
  rw [← S.a.shade_disp' r (S.k*s) (S.k*t) _ g, ← hd']
  · change S.μ * dist (z.act g) z ≤ S.μ * dist (z'.act g) z' + _
    refine (mul_le_mul_of_nonneg_left (dist_triangle4 _ (z'.act g) z' _) S.μ_pos.le).trans ?_
    rw [Core.dist_act, dist_comm z z']
    linarith
  · intro i x y hxy
    rw [(p.pattern ..).entry]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [MatU.center, ep, MatU.block_apply, hj]
  · intro i a b x y e
    have hb v j : d v (a j) = d v (b j) := hd v (congrFun e j)
    simp [g,(p.pattern ..).entry,MatU.center, ep, MatU.block_apply,
      hb]

/-- Refine a reading to pay the missing signal entropy. -/
theorem cost_read_given (f : X → A) (h : l ≤ u) (ht : t ≤ u)
    {r : X → B} {g : X → MatU G} (hg : Determines r g) :
    (S.read f l u).cost t g ≤
      S.μ * √(avg (fun a => (g a).charge)) + 2*(u-l)*√(given r f) := by
  rw [mul_assoc (2:ℝ)]
  refine ((S.read f l u).cost_le _ _ (S.read (both r f) l u)).trans
    (add_le_add (cost_read_hot h ht (Determines.left.trans hg))
      (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)))
  have hu := sub_nonneg.mpr h
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_comm, S.dist_read_determines h Determines.right, mul_pow,
    Real.sq_sqrt (given_nonneg ..), given, mul_comm]

theorem phase_read_shade (f : X → A) {e : X → G → ℂ}
    {r : G → B} (he : ∀ a, Determines r (e a)) :
    (S.read f 0 1).phase e ≤
      √2 * √(avg (fun a => avg (fun b => ‖e a b‖ ^ 2))) + 2*√(2 * shannon r) := by
  refine (cost_read_shade f zero_le_one 0 1 (r:=r)
    (d:=fun a b => expU (S.k * e a b)) (fun a _ _ h => by simp only [he a h])).trans
      (add_le_add ((cost_read_cold f zero_le_one le_rfl (S.tone e)).trans (avg_tone e)) ?_)
  simp

theorem phase_read_given (f : X → A) {e : X → G → ℂ}
    {r : X → B} (he : Determines r e) :
    (S.read f 0 1).phase e ≤
      √2 * √(avg (fun a => avg (fun b => ‖e a b‖ ^ 2))) + 2*√(given r f) := by
  have h : Determines r (S.tone e) :=
    fun _ _ h => by simp only [tone, he h]
  exact (cost_read_given f zero_le_one le_rfl h).trans
    (add_le_add (avg_tone e) (by simp))

theorem test_read_given (f : X → A) {q : X → ℂ}
    {r : X → B} (hq : Determines r q) :
    (S.read f 0 1).test q ≤
      √2 * √(avg (fun a => ‖q a‖ ^ 2)) + 2*√(given r f) := by
  refine test_le_of fun P _ _ w hw =>
    (phase_read_given f (r:=r) (e:=modulate q w) ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (avg_modulate q hw)) (Real.sqrt_nonneg _)) le_rfl)
  intro a b h
  funext
  simp [modulate,hq h]

theorem test_read (f : X → A) (q : X → ℂ) :
    (S.read f 0 1).test q ≤
      √2 * √(avg (fun a => ‖q a‖ ^ 2)) + 2*√(given q f) :=
  test_read_given f (.refl q)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
