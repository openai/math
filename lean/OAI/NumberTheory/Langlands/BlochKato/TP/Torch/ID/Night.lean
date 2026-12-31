module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Ray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-! Solar darkness rank bound -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup Filter
open scoped Ac Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

variable {p d : Pin}

private lemma cap [B.Regular] {A : B.R.Bundle} (u : Lens A) {X : A.Cut}
    {m : ℝ} (hm : 0 < m) (slope : ∀ X ≤ u.K, A.d X ≤ ((-m * rk X : ℝ) : EReal))
    (hp : 0 ≤ p) (hx : A.Clear X) (s : PinShade p A X u.K)
    (low : ∀ (Y : B.R.C) (g : Mor u.S.obj Y), g.Epic → Pin.width p * B.R.rk Y ≤ B.R.deg Y) :
    m * (rk X - u.S.rank) ≤ u.S.deg - Pin.width p * u.S.rank := by
  apply le_trans (b := m * rk (X ⊓ u.K))
  · apply mul_le_mul_of_nonneg_left _ hm.le
    rw [sub_le_comm]
    change gap X u.K ≤ _
    rw [←u.rk_A]; exact (len B.R.G).sb_le _
  apply (u.deg_hit slope hx).trans
  obtain ⟨F,hf⟩ := p.eventually_through.exists
  rw [shade_iff hp hf] at s
  have e := extent_sum_lower (Base.Regular.coprime F) (p.down F).support
    (d := p.down F) (fun _ _ => hp _) (u.hit X) (r := Pin.width p)
    (by simp only [Base.Regular.weight,Pin.width_sum hf])
    (e := 0) (by simp only [sub_zero]; exact low _)
  rw [Finset.sum_eq_zero,add_zero,add_zero,← Bundle.rank_eq_rk] at e
  · exact e
  · intro v h
    change rk (u.beam (B.place F v) _ X) = 0
    unfold Lens.beam Lens.hit Lens.π
    rw [s v h,Mor.range_zero,rk_sb_bot]


/-- A dark candidate as tested just on the positive-side focusing filter. -/
structure Night (l : t.Label q.G) (w : ℝ) (p : Pin) (X : (t.T w).Cut) : Prop where
  clear : (t.T w).Clear X
  shade (a : ℝ) : 0 < a → a < 1 →
    ∀ᶠ f in solar l, PinShade (a • p) (t.T w) X (l.kernel w f)

/-- A fully dark candidate of desired rank (or higher, necessarily exact). -/
structure Black (l : t.Label q.G) (w : ℝ) (p : Pin) (X : (t.T w).Cut) : Prop where
  clear : (t.T w).Clear X
  dark : PinDark q l w p X
  lower : t.mult * max (w - Pin.width p) 0 ≤ rk X

variable (hl : (Level.lie q).IsTape l) {X Y : (t.T w).Cut}
include hl

lemma Night.sup (hw : 0 ≤ w) (hp : 0 ≤ p) (h : Night l w p X) (k : Night l w p Y) :
    Night l w p (X ⊔ Y) := by
  have n := hl.tape.neutral hw
  refine ⟨(clear_sup n h.clear k.clear).1, fun a b c => ?_⟩
  filter_upwards [h.shade a b c,k.shade a b c] with _ u v
  exact shade_sup (smul_nonneg b.le hp) n h.clear k.clear u v

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [B.R.Ambient] [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI]


private lemma upper (hw : 0 < w) (hp : 0 ≤ p) (hx : (t.T w).Clear X)
    (small : Pin.width p < w)
    (h : ∀ᶠ f in solar l, PinShade p (t.T w) X (l.kernel w f)) :
    rk X ≤ t.mult * (w - Pin.width p) := by
  have := solar_neBot hl
  have lim : Tendsto (fun a => a + t.mult * (w+a - Pin.width p)) (𝓝[>] 0)
      (𝓝 (t.mult * (w - Pin.width p))) := by
    let g (a : ℝ) := a + t.mult * (w+a - Pin.width p)
    have : Continuous g := by unfold g; fun_prop
    simpa [g, ContinuousWithinAt] using this.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  refine Eventually.exists (f := solar l) (p := fun _ => rk X ≤ _) ?_ |>.choose_spec
  filter_upwards [h,ray_slope hl hw,ray_K_one hl hw,ray_low hl hw small,
    ray_cheap hl hw 1 (w+a) (by simpa using ha), ray_rank hl hw 1,ray_small hl hw 1 ha,
    (solar_aims_one l).mass_pos] with f s slope k low cheap r e m
  rw [←k] at s
  have z := (cap _ (m := f.mass) m slope hp hx s low).trans
    (sub_le_sub cheap le_rfl)
  rw [r] at z e
  have z' : rk X - t.mult*f.mass ≤ t.mult * (w+a - Pin.width p) := by
    apply le_of_mul_le_mul_right _ (show 0 < f.mass from m)
    linarith only [z]
  linarith only [z',e]


lemma Night.upper_bound (hw : 0 ≤ w) (hp : 0 ≤ p) (h : Night l w p X) :
    rk X ≤ t.mult * max (w - Pin.width p) 0 := by
  by_cases pos : 0 < w ∧ 0 < Pin.width p
  · let b := min w (Pin.width p)
    have lim : Tendsto (fun a => t.mult * (w-a)) (𝓝[<] b)
        (𝓝 (t.mult * max (w - Pin.width p) 0)) := by
      have e : w-b = max (w-Pin.width p) 0 := by unfold b; cases le_total w (Pin.width p) with
        | inl le => rw [min_eq_left le,max_eq_right (sub_nonpos.mpr le),sub_self]
        | inr le => rw [min_eq_right le,max_eq_left (sub_nonneg.mpr le)]
      rw [←e]; exact (show Continuous (fun a => t.mult * (w-a)) by fun_prop).continuousWithinAt
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT (lt_min pos.1 pos.2)] with a ha
    have hp' := pos.2
    have r := div_pos ha.1 hp'
    have e : Pin.width ((a / Pin.width p) • p) = a := by
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hp'.ne']
    simpa only [e] using upper hl pos.1 (smul_nonneg r.le hp) h.clear
      (by rw [e]; exact (lt_min_iff.mp ha.2).1)
      (h.shade _ r ((div_lt_one hp').mpr (lt_min_iff.mp ha.2).2))
  · refine (rk_mono (show X ≤ ⊤ from le_top)).trans ?_
    rw [hl.tape.rk_T hw]
    apply mul_le_mul_of_nonneg_left _ hl.tape.mult_pos.le
    by_cases ww : 0 < w
    · have : Pin.width p ≤ 0 := le_of_not_gt (fun v => pos ⟨ww,v⟩)
      exact le_max_of_le_left (by linarith)
    · exact (le_of_not_gt ww).trans (le_max_right ..)

variable (hw : 0 ≤ w) (hp : 0 ≤ p)
include hw

omit [KernelAPI] [FocusSlopeAPI] in
lemma night (hx : (t.T w).Clear X) (h : PinDark q l w p X) : Night l w p X := by
  refine ⟨hx,fun a b c => ?_⟩
  filter_upwards [(h a b c).filter_mono (solar_thin l),solar_rat hl hw] with f s r
  exact s r

namespace Black

omit [KernelAPI] [FocusSlopeAPI] in
lemma toNight (h : Black l w p X) : Night l w p X := night hl hw h.clear h.dark

include hp

lemma rank (h : Black l w p X) :
    rk X = t.mult * max (w - Pin.width p) 0 :=
  le_antisymm ((h.toNight hl hw).upper_bound hl hw hp) h.lower

lemma detect (h : Black l w p X) (k : Night l w p Y) : Y ≤ X := by
  have le := (Night.sup hl hw hp (h.toNight hl hw) k).upper_bound hl hw hp
  exact sup_eq_left.mp (eq_of_le_of_rk_ge le_sup_left (le.trans h.lower)).symm

lemma eq (h : Black l w p X) : kPin q l w p = X := by
  have g : IsGreatest {Z | (t.T w).Clear Z ∧ PinDark q l w p Z} X :=
    ⟨⟨h.clear,h.dark⟩,fun _ k => h.detect hl hw hp (night hl hw k.1 k.2)⟩
  rw [kPin,dite_eq_left (Exists.intro X g)]
  exact g.unique (Exists.choose_spec _) |>.symm

lemma canonical (h : Black l w p X) : Black l w p (kPin q l w p) := by
  rwa [h.eq hl hw hp]

end Black

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
