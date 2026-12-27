module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Sail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.CuspArc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.API

/-!
# Three uses of Post

Given a middle representation, Post comparison, and the analytic
geometry of a cusp, we supply the scores in each of the three
arithmetic lemmas.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter Rank VHS
open scoped Matrix.Norms.Operator Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]

/-- The setting for the arithmetic applications at fixed group. -/
public structure Grove (t : Split ι) (b : Rotor ι)
    (ρ : G →* Matrix t.V t.V ℤ_[2]) where
  w : ι → ℤ
  B : Matrix ι ι ℂ
  M : Matrix ι ι ℂ
  F : ℂ → Fil ι
  g : ℂ → Matrix ι ι ℂ
  P : Post
  symmetric : Bᵀ = B
  cusp : Cusp w B M F
  still : t.Still (b.spin ℂ M)
  frame : ∀ᶠ z in high, Ortho w B (F z) (g z)
  opposed : ∀ᶠ z in high, Opposed w B (F z)
  post : P.For t w (fun z => b.read ℂ * g z) ρ

variable {t : Split ι} {b : Rotor ι} {ρ : G →* Matrix t.V t.V ℤ_[2]}

namespace Grove

variable (c : Grove t b ρ) {s : Schedule} {h : s.Shift} {v : Window} {z : ℕ → ℂ}

def f (z : ℕ → ℂ) (n : ℕ) := b.read ℂ * c.g (z n)

def H : ℕ := (Schedule.metric_cusp b c.cusp c.frame).choose

lemma fit (hz : s.Climbs v z) : s.Bifit (c.f z) (c.H * v.β) :=
  (Schedule.metric_cusp b c.cusp c.frame).choose_spec hz

lemma coarse (hz : s.Climbs v z) : s.Bifit (c.f z) c.H :=
  (c.fit hz).mono (mul_le_of_le_one_right (by positivity) v.le)

lemma unit (hz : s.Climbs v z) : ∀ᶠ n in s.u, IsUnit (c.f z n) :=
  (hz.high.eventually c.frame).mono fun _ hg => (b.isUnit_read ℂ).mul hg.isUnit

lemma compare (s : Schedule) (h : s.Shift) (v : Window) {ℓ r : ℕ}
    (hl : c.H + c.P.J ≤ ℓ) (hr : c.H + c.P.J ≤ r)
    {p : Score t.V → Prop}
    (hp : ∀ R z, s.Climbs v z → c.P.Bounds t c.w s h ℓ r (c.f z) R → p R) :
    Compare ρ s (ℓ+r) p :=
  (c.post s h v _ ℓ r (fun _ => c.coarse) hl hr).mono (by
    rintro R _ ⟨z,hz,hb⟩; exact hp R z hz hb)

lemma sees (hz : s.Climbs v z)
    {σ A i} {x : ℕ → t.V → ℤ}
    (hf : h.Flew c.P.C σ b (c.F ∘ z) A (t.target ∘ x) i) :
    h.Sees c.P.C (c.f z) σ A (t.target ∘ x) i c.w :=
  hf.sees (hz.high.eventually c.frame) (hz.high.eventually c.opposed) (c.coarse hz)

/-! ## Crude scores: rationality -/

include c in
public theorem rational (e : t.V → ℤ) (x : t.V → ℚ_[2]) (hx : Dead ρ e x) :
    x ∈ Submodule.span ℚ_[2] {y | Dead ρ e y ∧
      ∃ z : t.V → ℚ, y = fun i => (z i : ℚ_[2])} := by
  let ℓ := c.H + c.P.J + 1
  refine rationality ρ e (ℓ + (c.P.J+c.H)) (fun u s => ?_) x hx
  let r := ℓ + u
  obtain ⟨h,-⟩ := s.shift_marker
  let v : Window := ⟨1,1,zero_lt_one,le_rfl,zero_lt_one⟩
  refine ⟨ℓ+r,by omega,c.compare s h v (by omega) (by omega) ?_⟩
  intro R z hz hb
  constructor
  · rw [show 1 = ℓ-(c.P.J+c.H) by omega]
    exact hb.crude_upper (fun _ => e) _ (by omega) ((c.coarse hz).meter_const ..)
  · intro x hx
    rw [add_assoc ℓ (c.P.J+c.H),add_assoc c.P.J c.H u]
    refine hb.crude_lower x (c.H+u) (by omega) ?_
    rw [Nat.cast_add]
    refine (c.coarse hz).meter _ _ (.of_le' ?_)
    filter_upwards [hx] with n hn
    rw [pi_norm_le_iff_of_nonneg (s.p_pos ..).le,s.p_nat]
    intro i
    rw [Function.comp_apply,Split.target,Split.embed_apply]
    split
    · rw [Complex.norm_intCast]
      exact_mod_cast hn _
    · rw [norm_zero]; positivity

/-! ## Small loss scores: nonspanning -/

lemma deep (hz : s.Climbs v z) (hh : h.Deep v.β)
    {σ A i} (ha : t.Slots σ A) {x : t.V → ℤ}
    (hp : ∀ᶠ z in high, σ.Pass b (c.F z) A (t.target x) i) :
    h.Sees c.P.C (c.f z) σ A (t.target ∘ fun _ => x) i c.w :=
  c.sees hz (Schedule.Shift.flew_deep c.cusp c.still hz ha hh
    (Schedule.Grade.const _) (hz.high.eventually hp))

open scoped Topology in
lemma small (a n u : ℝ) :
    ∃ β : ℝ, 0 < β ∧ 2*β < 1 ∧ a * (n * (2*β) + u * β) < 1 := by
  let f β := a * (n * (2*β) + u * β)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have h : ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β ∧ 2*β < 1 ∧ f β < 1 := by
    have h₁ : ∀ᶠ β in 𝓝 (0:ℝ), β < 1/2 := gt_mem_nhds (by norm_num)
    have h₂ : ∀ᶠ β in 𝓝 (0:ℝ), f β < 1 := hf.eventually (gt_mem_nhds (by simp [f]))
    filter_upwards [self_mem_nhdsWithin,(h₁.and h₂).filter_mono nhdsWithin_le_nhds] with β h hp
    exact ⟨h,by linarith [hp.1],hp.2⟩
  exact h.exists

public theorem calyx (e : t.V → ℤ) (j : t.V)
    (hrow : ∀ᶠ z in high, Side.upper.Pass b (c.F z) t.Lᶜ (t.target e) 0)
    (hcol : ∀ x, ∀ᶠ z in high, Side.lower.Pass b (c.F z) t.K (t.target x) 0)
    (hex : ∀ᶠ z in high,
      Side.lower.Pass b (c.F z) (t.extras j) (t.target (Pi.single j 1)) 1) :
    ∃ x ≠ 0, Dead ρ e x := by
  obtain ⟨β,hβ,hβ',hδ⟩ := small (2 * Fintype.card t.V) c.P.N c.H
  let s : Schedule := Classical.ofNonempty
  let v : Window := ⟨β,1,hβ,by linarith,zero_lt_one⟩
  obtain ⟨h,hb,hh⟩ := s.shift_calyx hβ hβ'
  let q : ℝ := c.H * β
  have hq : 0 ≤ q := by unfold q; positivity
  let ℓ := c.H + c.P.J + 1
  refine no_spanning ρ e j s (ℓ+ℓ) ℓ (by omega) (by omega)
    (c.P.N * h.b + q) (by rw [hb]; exact hδ)
    (c.compare s h v (by omega) (by omega) ?_)
  intro R z hz hr
  constructor
  · have := hr.upper (fun _ => e) 0 q (Nat.zero_le _) (by simpa)
      ((c.fit hz).meter_const ..) (c.deep hz hh (t.slots _) hrow)
    simpa only [Nat.sub_zero,Nat.cast_zero,sub_zero] using this
  · intro i
    have he (i : t.V) : (fun j => ((Pi.single i 1 : t.V → ℤ) j : ℤ_[2])) = Pi.single i 1 := by
      ext; simp [Pi.single_apply]
    have ht : Hot _ _ _ _ _ _ :=
      hr.lower (fun _ => Pi.single i 1) 0 q (Nat.zero_le _) (by simpa)
        ((c.fit hz).meter_const ..) (c.deep hz hh (t.slots _) (hcol _))
    rw [← he i]
    rw [add_zero,Nat.cast_zero,sub_zero] at ht
    exact @ht
  · rw [Nat.cast_add, add_sub_cancel_right]
    exact hr.extra j q hq ((c.fit hz).meter_const ..) (c.deep hz hh (t.slots_extra j) hex)

/-! ## Exact scores: a fixed vector -/

lemma tall (hz : s.Climbs v z) (hh : h.Foggy)
    {a} (he : UnipTurn c.M a) (hv : v.β = 1) (hC : c.P.C ≤ (π/a)*v.c)
    {σ : Side} {x : ℕ → t.V → ℤ} {q}
    (hp : ∀ x, σ.Pass b (limitFil c.w c.M c.F) (σ.free t) (t.target x) 0)
    (hm : s.Meter (c.f z) σ (σ.free t) (t.target ∘ x) q) :
    h.Sees c.P.C (c.f z) σ (σ.free t) (t.target ∘ x) 0 c.w :=
  c.sees hz (Schedule.Shift.flew_tall c.cusp c.still hz (t.slots σ) hh he hv hC
    (hm.grade_target (c.coarse hz) (c.unit hz)) (Eventually.of_forall fun _ => hp _))

lemma move (hz : s.Climbs v z) {σ A x q}
    (hm : s.Meter (c.f (s.center v)) σ A x q) :
    s.Meter (c.f z) σ A x q :=
  hm.move (c.unit (s.climbs_center v))
    (Schedule.distortion_cusp _ c.cusp c.frame (s.climbs_center v) hz)

lemma mirror_frame {g B : Matrix ι ι ℂ} {w F} (hs : Bᵀ = B)
    (ho : Opposed w B F) (hg : Ortho w B F g) :
    Mirror g := by
  intro i
  let y := g.col i
  have py := hg.col_mem_pure i
  have eq : star (star y) ⬝ᵥ B *ᵥ star y = star y ⬝ᵥ B *ᵥ y := by
    rw [star_star,dotProduct_mulVec,← mulVec_transpose,hs,dotProduct_comm]
  have sign : (-1 : ℂ)^(-w i) = (-1 : ℂ)^(w i) := by
    rw [zpow_neg,← inv_zpow]; simp
  rw [hg.polar.B_on_pure (ho.star_pure py),hg.polar.B_on_pure py,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,sign,
    mul_right_inj' (zpow_ne_zero _ (by simp : (-1 : ℂ) ≠ 0)),
    hg.metric_dot_self, hg.metric_dot, coords_col hg.isUnit] at eq
  have sum : ∑ j, ‖(g⁻¹ *ᵥ star y) j‖ ^ 2 = 1 := by
    simp at eq
    exact_mod_cast eq
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [one_pow, ← sum]
  exact Finset.single_le_sum
    (f := fun j => ‖(g⁻¹ *ᵥ star y) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma mirrors (hz : s.Climbs v z) :
    ∀ᶠ n in s.u, Mirror (c.f z n) := by
  filter_upwards [hz.high.eventually (c.opposed.and c.frame)] with n hn i
  have eq : star ((c.f z n).col i) = b.read ℂ *ᵥ star ((c.g (z n)).col i) := by
    ext
    simp [f,mulVec,dotProduct,mul_apply,Rotor.read_apply]
  rw [eq,f,Matrix.mul_inv_rev,← mulVec_mulVec,
    mat_inv_mulVec (b.isUnit_read ℂ)]
  exact mirror_frame c.symmetric hn.1 hn.2 i

lemma pairScores (hz : s.Climbs v z) (hh : h.Foggy) (hb : h.b = 0)
    {a} (he : UnipTurn c.M a) (hv : v.β = 1) (hC : c.P.C ≤ (π/a)*v.c)
    (hp : ∀ (σ : Side) x, σ.Pass b (limitFil c.w c.M c.F) (σ.free t) (t.target x) 0)
    {j : t.V} {F : ℕ → Fan t.V} {B ℓ : ℕ}
    (hrow : ∀ i, s.Meter (c.f (s.center v)) .upper t.Lᶜ
      (t.target ∘ fun r => (F r).echo j i) B)
    (hcol : s.Meter (c.f (s.center v)) .lower t.K
      (t.target ∘ fun r => (F r).probe j) B)
    (hB : B ≤ ℓ)
    {R} (hr : c.P.Bounds t c.w s h ℓ ℓ (c.f z) R) :
    PairScores s (ℓ+ℓ) (ℓ-B) (ℓ+B) j F R := by
  constructor
  · intro i
    have hm := c.move hz (hrow i)
    have ht := hr.upper _ _ _ hB le_rfl hm (c.tall hz hh he hv hC (hp _) hm)
    simpa only [hb,mul_zero,sub_self,add_zero] using ht
  · have hm := c.move hz hcol
    have ht : Hot _ _ _ _ _ _ :=
      hr.lower _ _ _ hB le_rfl hm (c.tall hz hh he hv hC (hp _) hm)
    simp only [hb,mul_zero,sub_self,add_zero] at ht
    exact @ht

public theorem marker (u v : t.V) (hne : u ≠ v)
    (hd : ∀ g i,
      ρ g v i = (1 : Matrix t.V t.V ℤ_[2]) v i ∧ ρ g i v = (1 : Matrix t.V t.V ℤ_[2]) i v)
    (hl : ∀ᶠ z in high, Isolated v.val (b.read ℂ * c.g z))
    (hp : ∀ (σ : Side) x, σ.Pass b (limitFil c.w c.M c.F) (σ.free t) (t.target x) 0)
    (hg : ∀ g i j, 4 ∣ (ρ g - 1) i j) :
    ∃ x : L t.V, x ≠ 0 ∧ x v = 0 ∧ ∀ g, ρ g *ᵥ x = x := by
  obtain ⟨a,he⟩ := c.cusp.quasi
  have ha : 0 < π/a := by have := he.1; positivity
  let w : Window := ⟨1,max (c.P.C / (π/a)) 1,zero_lt_one,le_rfl,by positivity⟩
  have hC : c.P.C ≤ (π/a)*w.c := (div_le_iff₀' ha).mp (le_max_left ..)
  let s : Schedule := Classical.ofNonempty
  obtain ⟨h,hb,hh⟩ := s.shift_marker
  let B := c.H + 1
  have hB : (c.H : ℝ) < B := by exact_mod_cast Nat.lt_succ_self _
  have h0 := s.climbs_center w
  obtain ⟨F,hs,hrow,hcol⟩ := Schedule.balance hne
    (c.coarse h0) (c.unit h0) (h0.high.eventually hl) (c.mirrors h0) hB
  let ℓ := B + 1 + c.P.J
  refine shadow ρ v hd hg s (ℓ+ℓ) (ℓ-B) (ℓ+B)
    (by omega) (by omega) (by omega) F ?_
    (c.compare s h w (by omega) (by omega) ?_)
  · rw [show ℓ+B-(ℓ-B) = B+B by omega]
    simpa only [add_mul] using hs
  · intro R z hz
    exact c.pairScores hz hh hb he rfl hC hp hrow hcol (by omega)

end Grove
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
