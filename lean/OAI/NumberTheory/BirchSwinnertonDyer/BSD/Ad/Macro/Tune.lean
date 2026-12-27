module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Frac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Deep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Api
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates

/-!
Passing phase tests at macroscopic scale (F.8).
This is upward closed by shear. Consequences: residue and deep detection.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
open _root_.Filter Filter Topology Labels World Sky
variable {I α : Type} {e : Macro I}
variable [Fintype α] [DecidableEq α]

/-- Negligible compared to √r. -/
@[expose] def Soft (e : Macro I) (f : I → ℝ) : Prop :=
  Tendsto (fun i => f i / √(e.s i).r) e.filter (𝓝 0)

namespace Roll

variable (x : e.Roll .unit α)

/-- Canonical view on the expanding symmetric band. -/
@[expose] def shot (j : I × ℕ) : (e.full.s j).Sky ((film I α).L j) :=
  x.views (film I α) j

/-- Passing the phase test on q of fractional parts. -/
@[expose] def Tuned (q : (α → ℝ) → ℂ) : Prop :=
  e.full.Soft fun j => (x.shot j).test (fun a => q (frac _ a))

end Roll


namespace Soft

variable {f g : I → ℝ}

theorem const (e : Macro I) (c : ℝ) : e.Soft (fun _ => c) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp e.tendsto_r)

theorem add (hf : e.Soft f) (hg : e.Soft g) : e.Soft (fun i => f i + g i) := by
  unfold Soft
  simpa [add_div] using Tendsto.add hf hg

theorem scale (c : ℝ) (hf : e.Soft f) : e.Soft (fun i => c * f i) := by
  unfold Soft
  simpa [mul_div_assoc] using Tendsto.const_mul c hf

theorem of_le (hg : e.Soft g) (hn : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in e.filter, f i ≤ g i) : e.Soft f :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (.of_forall fun i => div_nonneg (hn i) (Real.sqrt_nonneg _))
    (h.mono fun _ hi => div_le_div_of_nonneg_right hi (Real.sqrt_nonneg _))

omit [DecidableEq α] in
theorem sum {F : α → I → ℝ} (hf : ∀ a, e.Soft (F a)) : e.Soft (fun i => ∑ a, F a i) := by
  unfold Soft
  simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ (fun a _ => hf a)

theorem sqrt (hf : e.scale f = 0) : e.Soft (fun i => √(f i)) := by
  have := (e.scale_eq_zero.mp hf).sqrt
  simpa [Soft, Real.sqrt_div' _ (World.r_pos _).le] using this

end Soft

private theorem r_eq (e : Macro I) : ∀ᶠ i in e.filter, Real.log (e.s i).k = (e.s i).r := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp e.large)).eventually
    (eventually_ge_atTop 1)] with i hi using (max_eq_right hi).symm

namespace Roll

variable {x y : e.Roll .unit α} {q r : (α → ℝ) → ℂ}

theorem Tuned.add (hx : x.Tuned q) (hr : x.Tuned r) : x.Tuned (fun a => q a + r a) :=
  Soft.of_le (Soft.add hx hr) (fun _ => test_nonneg ..)
    (.of_forall fun _ => test_add_le ..)

theorem Tuned.scale (hx : x.Tuned q) (c : ℂ) : x.Tuned (fun a => c * q a) :=
  Soft.of_le (Soft.scale (‖c‖+1) hx) (fun _ => test_nonneg ..)
    (.of_forall fun _ => test_scale' ..)

theorem caps_shot (j) : (x.shot j).Caps 0 1 := (x.p j.1).caps_view _

private theorem soft_disp (h : x.full ≤ y.full) :
    e.full.Soft (fun j => (y.shot j).disp id (x.shot j)) := by
  have d := Obj.D_eq_zero.mpr h
  rw [Obj.D,y.rep_full.defect x.rep_full] at d
  have d' : e.full.scale (fun j => 2 * (y.shot j).defect id (x.shot j)) = 0 := by
    rw [scale_smul]
    exact smul_eq_zero_of_right _ d
  refine Soft.of_le (Soft.sqrt d') (fun _ => disp_nonneg ..) (.of_forall fun j => ?_)
  apply Real.le_sqrt_of_sq_le
  simpa using (caps_shot (x:=y) j).shear (caps_shot (x:=x) j) id

open Info

private theorem shear_test {S : World} {X : Type} [Finite X] [AddCommGroup X]
    (x y : S.Sky X) (q : X → ℂ) (rem : X × X → ℂ)
    (eq : ∀ a, q a.1 = q a.2 + -(q (a.2 - a.1)) + rem a) :
    y.test q ≤ 2 * x.test q + 2 * y.disp id x + (y ⊗ₛ x).test rem := by
  let snd (a : X × X) := q a.2
  let g : Equiv.Perm (X × X) := shear id
  rw [← y.test_ten_fst x, show (fun a : X × X => q a.1) = snd + -(snd ∘ g) + rem from
    funext eq]
  refine (test_add_le ..).trans (add_le_add ((test_add_le ..).trans ?_) le_rfl)
  rw [test_neg, show (y ⊗ₛ x).test (snd ∘ g) = (g ◂ₛ (y ⊗ₛ x)).test snd from
    (test_perm ..).symm]
  refine (add_le_add le_rfl (test_le _ snd (y ⊗ₛ x))).trans ?_
  unfold snd
  rw [test_ten_snd, dist_comm]
  exact le_of_eq (by rw [show dist _ _ = y.disp id x from rfl]; ring)


omit [DecidableEq α] in
private theorem carry_estimate (q : (α → ℝ) → ℂ)
    (hq : ∀ a b, q (a+b) = q a + q b) :
    ∃ C : ℝ, ∀ (S : World) (n : ℕ) (x y : S.Sky (Labels (window α n))),
      x.Lower 0 → y.Lower 0 →
      y.test (q ∘ frac _) ≤ 2*x.test (q ∘ frac _) + 2*y.disp id x + C := by
  let P := ({0,1} : Set ℝ)
  have : Finite P := (Set.toFinite _)
  let v (b : α → P) := q (fun i => b i)
  obtain ⟨D,hD⟩ := (Set.finite_range (fun b => ‖v b‖)).bddAbove
  refine ⟨9 * max 1 D + 2 * √(bits (α → P)), fun S n x y hx hy => ?_⟩
  obtain ⟨f,eq,h⟩ := carry (b:=window α n) (fun i => by simp [window])
  let r (a : Labels (window α n) × Labels (window α n)) (i) : P :=
    ⟨f (a.2 - a.1) a.1 i, h _ _ _⟩
  refine (shear_test x y _ (v ∘ r) ?_).trans (add_le_add le_rfl ?_)
  · intro a
    have e := (sub_eq_iff_eq_add.mp (eq (a.2 - a.1) a.1).symm)
    rw [sub_add_cancel] at e
    have h := congrArg q e
    rw [hq,hq] at h
    exact by dsimp [v, r]; linear_combination h
  · refine ((lower_ten.mpr ⟨hy,hx⟩).test (q:=v ∘ r) (f:=r) (fun _ _ => congrArg v) (le_max_left 1 D) ?_).trans ?_
    · exact fun a => (hD (Set.mem_range_self _)).trans (le_max_right ..)
    · gcongr
      exact shannon_le_bits _

theorem Tuned.mono (hx : x.Tuned q) (hq : ∀ a b, q (a+b) = q a + q b)
    (h : x.full ≤ y.full) : y.Tuned q := by
  obtain ⟨C,hc⟩ := carry_estimate q hq
  refine Soft.of_le (((Soft.scale 2 hx).add ((soft_disp h).scale 2)).add (.const _ C))
    (fun _ => test_nonneg ..) (.of_forall fun _ => hc _ _ _ _
      (caps_shot _).lower (caps_shot _).lower)

@[expose] def Heard (x : e.Roll .unit α) : Prop :=
  ∀ a : α, x.Tuned (fun v => v a)

theorem Heard.mono (hx : x.Heard) (h : x.full ≤ y.full) : y.Heard :=
  fun a => (hx a).mono (by simp) h


private theorem scale_restrict (x : e.Roll .unit α) (A : Strip I α) :
    (x.restrict A).len =
      e.full.scale fun j => ((x.shot j).restrict (A j.1)).len := by
  rw [(x.rep_restrict A).len]
  symm
  refine e.full_scale_eq_dense (g:=fun i => ((x.p i).view (A i)).len)
    (.of_forall fun i => ?_)
  have h := (Sky.continuous_len.tendsto _).comp ((x.p i).val.window_conv.restrict_lim (A i))
  exact h

theorem Heard.residue (hx : x.Heard) (p : I → ℕ) (h : ∀ᶠ i in e.filter, (e.s i).k = 2^(p i)) :
    (↑(Nat.card α) : Dim e.full.u) ≤ (x.restrict (fun i _ => Band.bottom (p i))).len := by
  let err (j) := √(Nat.card α) * (16 * ∑ a, ((x.shot j).test (fun z => frac _ z a) + 9))
  have s : e.full.Soft err :=
    Soft.scale _ (Soft.scale _ (Soft.sum fun a => Soft.add (hx a) (.const ..)))
  have z : e.full.scale (fun j => √(e.full.s j).r * err j) = 0 := by
    refine scale_eq_zero .. |>.mpr (s.congr' (.of_forall fun j => ?_))
    have p := (e.full.s j).r_pos
    field_simp
    rw [Real.sq_sqrt p.le]
  rw [scale_restrict, ← sub_zero (↑(Nat.card α) : Dim _), ← z,
    ← Dim.ofReal_natCast]
  dscale
  apply e.eventually_full
  filter_upwards [h,r_eq e] with i hi hr
  filter_upwards [eventually_ge_atTop (p i)] with n hn
  have k := (caps_shot (x:=x) (i,n)).lower.residue hi hn
  rw [hr, mul_comm (Nat.card α:ℝ), Real.sqrt_mul (e.s i).r_pos.le, mul_assoc] at k
  rw [mul_comm (Nat.card α:ℝ)]
  exact k

private theorem scale_add_soft_sq {f g : I → ℝ} {c : ℝ}
    (hn : ∀ i, 0 ≤ f i) (hf : e.scale (fun i => (f i)^2) = ↑c)
    (hg : e.Soft g) :
    e.scale (fun i => (f i + g i)^2) = ↑c := by
  have hc : 0 ≤ c := by
    rw [← Dim.ofReal_nonneg (u:=e.u), ← hf]
    exact e.scale_nonneg (.of_forall fun _ => sq_nonneg _)
  rw [scale_eq_ofReal] at hf ⊢
  have h := ((hf.sqrt.add hg).pow 2)
  rw [add_zero, Real.sq_sqrt hc] at h
  simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hn _), ← add_div, div_pow,
    Real.sq_sqrt (World.r_pos _).le] using h

theorem Heard.boost (hx : x.Heard) (d : I → ℕ) (b : ℝ)
    (hb : e.dense (fun i => Real.log (d i + 1)) = ↑b)
    (hy : e.full.Soft fun j => dist (y.shot j) ((e.full.s j).stepBand .unit _ (-d j.1))) :
    (↑(Nat.card α * (1-b)) : Dim e.full.u) ≤ x.full.d2 y.full := by
  by_contra! h
  have nn := x.full.d2_nonneg y.full
  let t := (x.full.d2 y.full).real
  have eq : x.full.d2 y.full = ↑t :=
    ((Dim.small_ofReal _).of_nonneg_le nn h.le).ofReal_real.symm
  rw [eq,Dim.ofReal_lt] at h
  have tend : Tendsto (fun N : ℕ => Nat.card α * (N / ((N:ℝ)+1) * (1-b)))
      atTop (𝓝 (Nat.card α * (1-b))) := by
    simpa using ((tendsto_natCast_div_add_atTop (𝕜:=ℝ) 1).mul_const (1-b)).const_mul (Nat.card α : ℝ)
  obtain ⟨N,hN⟩ := (tend.eventually (lt_mem_nhds h)).exists
  let g (j : I × ℕ) := dist (y.shot j) ((e.full.s j).stepBand .unit _ (-d j.1)) +
    2 * (N * ∑ a, ((x.shot j).test (fun z => frac _ z a) + 9 + 24))
  have hg : e.full.Soft g := hy.add
    (Soft.scale _ (Soft.scale _ (Soft.sum fun a => (Soft.add (hx a) (.const ..)).add (.const ..))))
  rw [x.rep_full.d2 y.rep_full] at eq
  apply not_le_of_gt hN
  rw [← Dim.ofReal_le (u:=e.full.u), ← scale_add_soft_sq (fun _ => dist_nonneg) eq hg,
    Dim.ofReal_mul, Dim.ofReal_mul,Dim.ofReal_sub,Dim.ofReal_one, ← hb]
  refine le_trans ?_ (le_of_eq (add_eq_left.mpr (e.full.scale_const (Nat.card α * (N * Real.log 2)))))
  dscale
  apply e.eventually_full
  filter_upwards [r_eq e] with i hr
  filter_upwards [Sky.boost (e.s i) α (d i) N] with n hn
  have a := hn (x.shot (i,n)) (caps_shot _).lower
  rw [hr] at a
  refine a.trans (add_le_add (pow_le_pow_left₀ ?_ ?_ 2) le_rfl)
  · refine add_nonneg dist_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => ?_))))
    exact add_nonneg (add_nonneg (test_nonneg ..) (by norm_num)) (by norm_num)
  · exact (add_le_add (dist_triangle _ (y.shot (i,n)) _) le_rfl).trans_eq (add_assoc ..)

theorem Heard.detect (hx : x.Heard) (d : I → ℕ) (b : ℝ)
    (hb : e.dense (fun i => Real.log (d i + 1)) = ↑b)
    (hy : e.full.Soft fun j => dist (y.shot j) ((e.full.s j).stepBand .unit _ (-d j.1))) :
    (↑(Nat.card α * (1-b)) : Dim e.full.u) ≤ x.full.D y.full := by
  have h : (x.high y).Heard := hx.mono (by rw [full_high]; exact le_sup_left)
  refine (h.boost d b hb hy).trans ?_
  rw [Obj.d2_comm, full_high, Obj.D_len_sup]
  have := Obj.d2_bound_ord le_sup_right (y.caps_full.gap (x.caps_full.sup y.caps_full))
  simpa [Span.unit] using this

end Roll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
