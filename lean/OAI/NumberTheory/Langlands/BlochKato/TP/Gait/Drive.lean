module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Time
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy

/-!
# Price and geometry estimates for runs
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio Filter
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K]
  {l : ℕ → Label K} {k m : ℕ → ℕ}

lemma Label.Valid.gear {l : Label K} (h : l.Valid) (k : ℕ) :
    10^8 * Real.exp l.c * (dy k : ℝ)^10 ≤ (dy (l.next k) : ℝ)^10 := by
  calc
    _ ≤ 10^8 * Real.exp (l.c+0.1) * (dy k : ℝ)^10 := by
      gcongr
      exact le_add_of_nonneg_right (by norm_num)
    _ ≤ ((dy l.lag : ℝ)/2)^10 * (dy k : ℝ)^10 :=
        mul_le_mul_of_nonneg_right h.speed (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have g : (dy k : ℝ) * dy l.lag ≤ 2 * dy (l.next k) := by
        exact_mod_cast (dy_next_bounds l k).1
      linarith

variable (I : Batch)

lemma swift.draw_pace (h : swift k) : Draw (pace I k) (fun n _ => (dy (k n) : ℝ)) :=
  hrate_draw I (POL.qp h.poly)

lemma swift.one_le_pace (h : swift k) : 1 ≤ pace I k :=
  (HB.draw_one.le (h.draw_pace I)).mpr (Eventually.of_forall fun n _ =>
    by exact_mod_cast (dy_pos (k n)))

lemma swift.pace_le (hk : swift k) (hm : swift m) (km : k ≤ᶠ[uf.f] m) :
    pace I k ≤ pace I m :=
  ((hk.draw_pace I).le (hm.draw_pace I)).mpr (km.mono fun _ h _ =>
    Nat.cast_le.mpr (dy_mono h))

lemma Drive.ae_weight (dr : Drive l k) (j : ℕ) :
    ∀ᶠ n in uf.f, (l n).e.weight j ≤ dy (k n) := by
  obtain ⟨_,C,h⟩ := dr.cheap
  filter_upwards [h,(tendsto_natCast_atTop_atTop.comp dr.tendsto_dy).eventually
      (eventually_ge_atTop ((C j)^2))]
    with n g (hne : (C j)^2 ≤ dy (k n))
  have b := Real.sqrt_le_sqrt hne
  rw [Real.sqrt_sq (g.nn j)] at b
  exact (g.weight j).trans <| (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)).trans
    (Real.mul_self_sqrt (by positivity)).le

lemma Drive.draw_path (dr : Drive l k) :
    Draw (path I l) (fun n _ => (l n).e) := by
  apply path_draw
  constructor
  · intro j
    refine ⟨_, POL.qp dr.swift.poly, ?_⟩
    filter_upwards [dr.ae_weight j] with n h i
    rw [abs_of_nonneg (Seam.weight_nonneg ..)]
    exact h
  · obtain ⟨U,_,h⟩ := dr.cheap
    exact ⟨U,h.mono fun _ g _ => g.level⟩

lemma Drive.weight (dr : Drive l k) (j : ℕ) :
    (path I l).weight j ≤ pace I k :=
  (((dr.draw_path I).weight j).le (dr.swift.draw_pace I)).mpr
    ((dr.ae_weight j).mono fun _ h _ => h)

lemma Drive.path_const {l : Label K} (dr : Drive (fun _ => l) k) :
    path I (fun _ => l) = HS.const I l.e :=
  ((dr.draw_path I).eq (HS.draw_const _)).mpr (Eventually.of_forall fun _ _ => rfl)

@[no_expose] def dialCenter (l : ℕ → Label K) : HT I :=
  if h : TimeFit (fun n (_ : I n) => (l n).c) then HT.mk _ h else 0

lemma Drive.draw_center (dr : Drive l k) :
    Draw (dialCenter I l) (fun n _ => (l n).c) := by
  obtain ⟨_,_,e⟩ := dr.cheap
  have h : TimeFit (fun n (_ : I n) => (l n).c) :=
    ⟨_, POL.qp dr.swift.poly, e.mono fun _ a _ => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact a.range⟩
  rw [dialCenter,dite_eq_left h]
  exact HT.draw_mk ..

lemma Drive.front (dr : Drive l k) : (dialCenter I l).front ≤ pace I k := by
  obtain ⟨_,_,e⟩ := dr.cheap
  exact ((dr.draw_center I).front.le (dr.swift.draw_pace I)).mpr (e.mono fun _ h _ =>
    (Real.exp_le_exp.mpr (le_abs_self _)).trans h.range)

lemma Drive.back (dr : Drive l k) : (dialCenter I l).back ≤ pace I k := by
  obtain ⟨_,_,e⟩ := dr.cheap
  exact ((dr.draw_center I).back.le (dr.swift.draw_pace I)).mpr (e.mono fun _ h _ =>
    (Real.exp_le_exp.mpr (neg_le_abs _)).trans h.range)

lemma Drive.dab_path (dr : Drive l k) :
    (path I l).Dab (dialCenter I l) 0.06 (pace I k) := by
  obtain ⟨_,_,e⟩ := dr.cheap
  filter_upwards [dr.valid, e, (dr.draw_path I).eventually,
    (dr.draw_center I).eventually, (dr.swift.draw_pace I).eventually] with n h g a b c i
  rw [a,b,c]
  exact h.sash.mono g.height

lemma Drive.speed (dr : Drive l k) :
    10^8 * (dialCenter I l).front * pace I k ^ 10 ≤ pace I (following l k) ^ 10 := by
  have h : Draw (10 : HB I) (fun _ _ => 10) := by
    simpa using HB.draw_natCast (I := I) 10
  refine (((h.pow _).mul (dr.draw_center I).front).mul
    ((dr.swift.draw_pace I).pow _)).le ((dr.following_swift.draw_pace I).pow _) |>.mpr ?_
  exact dr.valid.mono fun _ v _ => v.gear _

lemma Drive.le_pace (dr : Drive l k) (r : ℝ) : HB.const I r ≤ pace I k :=
  ((HB.draw_const _).le (dr.swift.draw_pace I)).mpr
    (((tendsto_natCast_atTop_atTop.comp dr.tendsto_dy).eventually
      (eventually_ge_atTop r)).mono fun _ e _ => e)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma Drive.envoy (dr : Drive l k) (S : Finset (Place ℚ)) {x y : ℕ} (ne : x ≠ y) :
    Envoy S x y (path I l) (fee I S x k) := by
  apply (dr.dab_path I).envoy ne
  have d := dr.swift.draw_pace I
  apply (((HB.draw_natScale.pow _).mul d).le (d.pow _)).mpr
  filter_upwards [dr.reaches,dr.tendsto_dy.eventually (eventually_ge_atTop 10)]
    with n a b i
  have e : (n : ℝ) ≤ (dy (k n) : ℝ)^2 := by
    rw [sq]
    exact_mod_cast a.trans (Nat.mul_le_mul_right _ b)
  calc
    _ ≤ ((dy (k n) : ℝ)^2)^2 * dy (k n) := by gcongr
    _ = (dy (k n) : ℝ)^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast dy_pos (k n)) (by decide)

lemma swift.stripe (h : swift k) (d : Desk K) :
    d.stripe I k = HP.stamp d.S (pace I k ^ 10) := by
  unfold Desk.stripe
  congr 1
  have g : QP' (fun n => days (k n)) := ?_
  · exact ((hrate_draw I g).eq ((h.draw_pace I).pow _)).mpr
      (Eventually.of_forall fun _ _ => rfl)
  · exact QP.pow (POL.qp h.poly) 10

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
