module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Back

/-!
# Place criteria for tape bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.NumberField
open IsDedekindDomain

variable {F : GField} {x : PinPoint} {a : F}

lemma far_of_fin (v : FinPlace F) (h : x.place F = v.toPlace) : x.rational ≠ noon := by
  rw [← x.rational_place F,h,FinPlace.toPlace,Place.restrict_finite]
  simp [noon]

lemma near_of_inf (v : InfinitePlace F) (h : x.place F = .infinite v) :
    x.rational = noon := by
  rw [← x.rational_place F,h,Place.restrict_infinite]
  exact congrArg _ (Subsingleton.elim ..)

lemma can_seal (h : ∀ x : PinPoint, x.rational ≠ noon → x.abv (F.emb a) ≤ 1) :
    ∃ b : 𝓞 F, (b : F) = a := by
  change a ∈ (algebraMap (𝓞 F) F).range
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  change FinPlace F at v
  rw [← v.abv_le_one_iff]
  obtain ⟨x,hx⟩ := PinPoint.place_surjective F v.toPlace
  change x.place F = _ at hx
  rw [← hx, PinPoint.abv_place]
  exact h x (far_of_fin _ hx)

lemma sealed (b : 𝓞 F) (h : x.rational ≠ noon) : x.abv (F.emb b) ≤ 1 := by
  obtain ⟨v,hv⟩ := finite_restrict_of_ne h F
  rw [← PinPoint.abv_place,hv]
  exact v.abv_int_le_one b

lemma pin_house (h : x.rational = noon) (a : F) : x.abv (F.emb a) ≤ house a := by
  rw [← PinPoint.abv_place]
  cases he : x.place F with
  | finite v => exact (far_of_fin _ he h).elim
  | infinite v =>
    rw [Place.abv_infinite, ← v.norm_embedding_eq]
    exact norm_embedding_le_house _ _

lemma house_pin {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : PinPoint, x.rational = noon → x.abv (F.emb a) ≤ B) : house a ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro σ
  let v := InfinitePlace.mk σ
  change (Place.infinite v).abv a ≤ B
  obtain ⟨x,hx⟩ := PinPoint.place_surjective F (.infinite v)
  change x.place F = _ at hx
  rw [← hx, PinPoint.abv_place]
  exact h x (near_of_inf v hx)

lemma uLate : U.f ≤ atTop := UFrame.omega_le_atTop

variable {g : ℕ}

lemma gauge_high {d e : ℝ} (b : Gauge (frame g) d) (he : d < e) :
    ∀ᶠ n in U.f, b n ≤ Real.exp (n.factorial * e) := by
  filter_upwards [b.tends.eventually (gt_mem_nhds he)] with n hn
  rw [mul_comm, ← Real.log_le_iff_le_exp (b.pos n)]
  exact ((div_lt_iff₀ (fac_pos n)).mp hn).le

lemma watts {m l : (frame g).Axes} {A : Mat F m l} {d : ℝ} :
    Bound A d ↔ ∀ e > d, ∀ᶠ n in U.f, ∀ i j (x : PinPoint), x.rational = noon →
      x.abv (F.emb (A n i j)) ≤ Real.exp (n.factorial * e) := by
  constructor
  · rintro ⟨b,h⟩ e he
    filter_upwards [h,gauge_high b he] with n hn hb i j x hx
    exact (pin_house hx _).trans ((hn i j).trans hb)
  · intro h
    obtain ⟨e,_,he,hlim⟩ := exists_seq_strictAnti_tendsto d
    obtain ⟨k,hk,hb⟩ := Stage.diagonal (u := U.ultra) uLate (fun i => h _ (he i))
    let b : Gauge (frame g) d := {
      val n := Real.exp (n.factorial * e (k n))
      pos _ := Real.exp_pos _
      tends := by
        refine (hlim.comp hk).congr fun n => ?_
        rw [Real.log_exp,mul_comm,mul_div_cancel_right₀ _ (fac_pos n).ne']
        rfl }
    exact ⟨b, hb.mono fun _ h i j => house_pin (Real.exp_pos _).le (h i j)⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
