module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Arithmetic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Stamp addresses

Price vocabulary for END tickets. Both hyper and ordinary forms are
used, with compatibility. Depth is counted positively; an address
at depth `d` is the *negative* of the corresponding stamp.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

abbrev archPin : Place ℚ := .infinite default

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : ℕ → Type}

abbrev stock (S : Finset (Place ℚ)) (x : ℕ) (h : HB I) : HD I K :=
  mark x (HP.stamp S h)

abbrev port (S : Finset (Place ℚ)) (x : ℕ) : HD I K := -stock S x (HB.natScale ^ 7)

abbrev tax (S : Finset (Place ℚ)) (x : ℕ) : HD I K := stock S x (HB.natScale ^ 4)

abbrev cellar (S : Finset (Place ℚ)) (x y : ℕ) : HD I K :=
  -stock S x (HB.natScale ^ 9) - stock S y (HB.natScale ^ 9)

abbrev float (S : Finset (Place ℚ)) (x : ℕ) (d e : ℝ) : HD I K :=
  -stock (S.erase archPin) x (HB.const I d) - stock (S ∩ {archPin}) x (HB.const I e)

variable (S : Finset (Place ℚ))

/-- Ordinary stamp (defeq `Pixel.stamp`). -/
def dye (d : ℝ) : Pin := ∑ v ∈ S, d • Pin.base v

/-- Stamp with separate value at infinity. -/
def ink (d e : ℝ) : Pin := dye (S.erase archPin) d + dye (S ∩ {archPin}) e

theorem dye_apply (d : ℝ) (x : PinPoint) :
    dye S d x = if x.rational ∈ S then d else 0 :=
  HP.eval_stamp ..

theorem ink_apply (d e : ℝ) (x : PinPoint) :
    ink S d e x =
      if x.rational ∈ S then (if x.rational = archPin then e else d) else 0 := by
  simp [ink, dye_apply]
  split_ifs <;> simp_all


theorem ink_mono {d d' e e' : ℝ} (h : d ≤ d') (j : e ≤ e') :
    ink S d e ≤ ink S d' e' := by
  intro x
  rw [ink_apply, ink_apply]
  split_ifs <;> simp_all

theorem ink_add (d e d' e' : ℝ) :
    ink S (d+d') (e+e') = ink S d e + ink S d' e' := by
  ext x
  simp [ink_apply]
  split_ifs <;> simp

theorem ink_self (d : ℝ) : ink S d d = dye S d := by
  ext x
  simp [ink_apply,dye_apply]

theorem dye_nonneg {d : ℝ} (h : 0 ≤ d) : 0 ≤ dye S d := by
  intro x
  rw [dye_apply]
  split_ifs
  · exact h
  · exact le_rfl


abbrev slip (x n : ℕ) : Paint K := -tack K x (dye S ((n:ℝ)^7))

abbrev toll (x n : ℕ) : Paint K := tack K x (dye S ((n:ℝ)^4))

abbrev hold (x y n : ℕ) : Paint K :=
  -tack K x (dye S ((n:ℝ)^9)) - tack K y (dye S ((n:ℝ)^9))

abbrev slipway (x : ℕ) (d e : ℝ) : Paint K := -tack K x (ink S d e)

variable (x y : ℕ)

theorem draw_stock {h : HB I} {f} (j : Draw h f) :
    Draw (stock S x h : HD I K) (fun n i => tack K x (dye S (f n i))) :=
  (j.stamp S).mark x

theorem draw_port : Draw (port S x : HD I K) (fun n _ => slip S x n) :=
  (draw_stock S x (HB.draw_natScale.pow _)).neg

theorem draw_tax : Draw (tax S x : HD I K) (fun n _ => toll S x n) :=
  draw_stock S x (HB.draw_natScale.pow _)

theorem draw_cellar : Draw (cellar S x y : HD I K) (fun n _ => hold S x y n) :=
  (draw_stock S x (HB.draw_natScale.pow _)).neg.sub (draw_stock S y (HB.draw_natScale.pow _))

theorem draw_float (d e : ℝ) :
    Draw (float S x d e : HD I K) (fun _ _ => slipway S x d e) := by
  unfold slipway ink
  simp only [map_add, neg_add, ← sub_eq_add_neg]
  exact (draw_stock _ x (HB.draw_const d)).neg.sub (draw_stock _ x (HB.draw_const e))


theorem toll_nonneg (n : ℕ) : 0 ≤ (toll S x n : Paint K) :=
  (tack_nonneg ..).mpr (dye_nonneg S (by positivity))

theorem tax_nonneg : 0 ≤ (tax S x : HD I K) :=
  mark_nonneg.mpr (HP.stamp_nonneg S (pow_nonneg HB.natScale_nonneg _))

private theorem climbs {a b : ℕ} (ha : 1 ≤ a) (h : a < b) (d : ℝ) :
    ∀ᶠ (n : ℕ) in uf.f, d + (n:ℝ)^a ≤ (n:ℝ)^b := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) uf.f atTop :=
    tendsto_natCast_atTop_atTop.mono_left uf_le
  filter_upwards [t.eventually (eventually_ge_atTop d), t.eventually (eventually_ge_atTop 2)]
    with n hn hn'
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h2 : d ≤ (n:ℝ)^a := by
    simpa using le_trans (b := (n:ℝ)^1) (by simpa) (pow_le_pow_right₀ h1 ha)
  calc
    _ ≤ 2*(n:ℝ)^a := by linarith
    _ ≤ (n:ℝ)^(a+1) := by rw [pow_succ']; gcongr
    _ ≤ _ := pow_le_pow_right₀ h1 h


theorem slipway_le {d d' e e' : ℝ} (hd : d ≤ d') (he : e ≤ e') :
    slipway S x d' e' ≤ (slipway S x d e : Paint K) :=
  neg_le_neg ((tack_mono ..) (ink_mono S hd he))

private theorem priced {u d e : ℝ} (n : ℕ) (hd : d + (n:ℝ)^4 ≤ u)
    (he : e + (n:ℝ)^4 ≤ u) :
    -tack K x (dye S u) + toll S x n ≤ slipway S x d e := by
  have h := tack_mono K x (ink_mono S hd he)
  rw [ink_add, ink_self, ink_self, map_add] at h
  unfold toll slipway
  rw [neg_add_le_iff_le_add, ← sub_eq_add_neg, le_sub_iff_add_le']
  exact h

theorem slip_toll_eventually (d e : ℝ) :
    ∀ᶠ (n : ℕ) in uf.f, slip S x n + toll S x n ≤ (slipway S x d e : Paint K) := by
  filter_upwards [climbs (show 1 ≤ 4 by decide) (show 4 < 7 by decide) d,
    climbs (show 1 ≤ 4 by decide) (show 4 < 7 by decide) e] with n hd he
  exact priced S x n hd he

theorem slip_eventually (d e : ℝ) :
    ∀ᶠ (n : ℕ) in uf.f, slip S x n ≤ (slipway S x d e : Paint K) :=
  (slip_toll_eventually S x d e).mono fun n h => (le_add_of_nonneg_right
    (toll_nonneg S x n)).trans h


theorem hold_toll_eventually :
    ∀ᶠ n in uf.f, hold S x y n + toll S x n ≤ (slip S x n : Paint K) := by
  filter_upwards [uf_le (eventually_ge_atTop 2)] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by linarith
  have h : (n:ℝ)^7 + (n:ℝ)^4 ≤ (n:ℝ)^9 := calc
    _ ≤ 2*(n:ℝ)^7 := by rw [two_mul]; gcongr; decide
    _ ≤ (n:ℝ)^8 := by rw [pow_succ' (n:ℝ) 7]; gcongr
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have k := priced (K := K) S x n h h
  unfold slipway at k
  rw [ink_self] at k
  apply le_trans _ k
  exact add_le_add_left (sub_le_self _ ((tack_nonneg ..).mpr (dye_nonneg S (by positivity)))) _

theorem hold_eventually :
    ∀ᶠ n in uf.f, hold S x y n ≤ (slip S y n : Paint K) := by
  filter_upwards [hold_toll_eventually (K := K) S y x] with n h
  have k := (le_add_of_nonneg_right (toll_nonneg S y n)).trans h
  unfold hold
  rw [sub_eq_add_neg,add_comm,← sub_eq_add_neg]
  exact k


theorem port_tax_le_float (d e : ℝ) :
    port S x + tax S x ≤ (float S x d e : HD I K) :=
  (((draw_port S x).add (draw_tax S x)).le (draw_float S x d e)).mpr
    ((slip_toll_eventually S x d e).mono fun _ h _ => h)

theorem port_le_float (d e : ℝ) :
    port S x ≤ (float S x d e : HD I K) :=
  (le_add_of_nonneg_right (tax_nonneg S x)).trans (port_tax_le_float S x d e)

theorem cellar_tax_le :
    cellar S x y + tax S x ≤ (port S x : HD I K) :=
  (((draw_cellar S x y).add (draw_tax S x)).le (draw_port S x)).mpr
    ((hold_toll_eventually S x y).mono fun _ h _ => h)

theorem cellar_le : cellar S x y ≤ (port S y : HD I K) :=
  ((draw_cellar S x y).le (draw_port S y)).mpr
    ((hold_eventually S x y).mono fun _ h _ => h)


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
