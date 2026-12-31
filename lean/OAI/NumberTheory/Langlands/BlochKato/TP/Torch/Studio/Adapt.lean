module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Clamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Tare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Stoke

/-!
# Adapting the ink at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open _root_.NumberField

variable {F : GField} {p : Pin} {C : ℝ} {a : F}

lemma arch_place {x : PinPoint} (hx : x.rational = noon) (F : GField) :
    ∃ v : InfinitePlace F, x.place F = .infinite v := by
  rw [← x.rational_place F] at hx
  cases he : x.place F with
  | finite v =>
    rw [he, Place.restrict_finite] at hx
    contradiction
  | infinite v => exact ⟨_, rfl⟩

lemma spill_through (hp : p.Through F) (a : F) : (spill p a).Through F :=
  (flake_through (F.emb_mem_subfield a)).sub hp

lemma Clamped.mul (ha : Clamped p C a) {b : F} (hb : b ≠ 0)
    (h : ∀ v : FinPlace F, Real.log (v.toPlace.abv b) = 0) : Clamped p C (a*b) := by
  refine ⟨mul_ne_zero ha.1 hb,fun x hx => ?_⟩
  obtain ⟨v,hv⟩ := finite_restrict_of_ne hx F
  change x.place F = v.toPlace at hv
  rw [spill_mul ha.1 hb,hv,h,add_zero]
  exact ha.2 x hx

variable [Balance]

lemma spill_width (hp : Pin.width p = 0) (a : F) : Pin.width (spill p a) = 0 := by
  rw [spill,map_sub,width_flake,hp,sub_zero]

lemma Clamped.low (ha : Clamped p C a) (hp : Pin.width p = 0) :
    ∃ x : PinPoint, x.rational = noon ∧ spill p a x ≤ 0 := by
  by_contra! h
  have hs : 0 < spill p a := by
    refine lt_of_le_not_ge (fun x => ?_) ?_
    · by_cases hx : x.rational = noon
      · exact (h x hx).le
      · exact (ha.2 x hx).1
    · obtain ⟨x,hx⟩ := PinPoint.rational_surjective noon
      exact fun he => (h x hx).not_ge (he x)
  exact (Pin.width_pos hs).ne' (spill_width hp a)

lemma polish (F : GField) :
    ∃ D : ℝ, ∀ (p : Pin), p.Through F → Pin.width p = 0 →
      ∀ (C : ℝ), (∃ a : F, Clamped p C a) →
        ∃ a : F, Clamped p C a ∧ ∀ x : PinPoint, x.rational = noon → spill p a x ≤ D := by
  classical
  choose u hu fin arch using fun v : InfinitePlace F => drop_infinite v
  obtain ⟨D,hD⟩ := (Set.finite_range (fun v => Real.log (Place.infinite v |>.abv (u v)))).bddAbove
  refine ⟨D, fun p hp hw C ha => ?_⟩
  let Ok (n : ℕ) := ∃ a : F, Clamped p C a ∧
    ∀ x : PinPoint, x.rational = noon → spill p a x ≤ D+n
  obtain ⟨n,hn⟩ : ∃ n, Ok n := by
    obtain ⟨a,ha⟩ := ha
    obtain ⟨B,hB⟩ := (spill p a).bdd
    obtain ⟨n,hn⟩ := exists_nat_ge (B-D)
    exact ⟨n,a,ha,fun x _ => by linarith [(abs_le.mp (hB x)).2]⟩
  clear ha
  induction n with
  | zero => simpa [Ok] using hn
  | succ n ih =>
    obtain ⟨a,ha,hb⟩ := hn
    obtain ⟨y,hy,hlo⟩ := ha.low hw
    obtain ⟨v,hv⟩ := arch_place hy F
    refine ih ⟨_, ha.mul (hu v) (fin v), fun x hx => ?_⟩
    obtain ⟨w,hw'⟩ := arch_place hx F
    rw [spill_mul ha.1 (hu v), hw']
    rcases eq_or_ne w v with rfl|hne
    · rw [spill_through hp a (hw'.trans hv.symm)]
      exact (add_le_add hlo (hD ⟨w,rfl⟩)).trans (by simp)
    · have h₁ : Real.log ((Place.infinite w).abv (u v)) ≤ -1 := arch v w hne
      have h₂ := hb x hx
      rw [Nat.cast_succ] at h₂
      linarith

omit [Balance] in
lemma lower_cost (hp : p.Through F) (hw : Pin.width p = 0) (hC : 0 ≤ C)
    (h : ∀ x, p x ≤ C * speck x) (y : PinPoint) :
    -p y ≤ C * drift / (y.place F).weight := by
  have ha : Pin.width (p + (-p y) • Pin.stud F (y.place F)) ≤ C * drift := by
    apply width_le_drift hC
    intro x
    rw [Voice.add_apply, Voice.smul_apply, Pin.stud_apply]
    split
    · rename_i e
      rw [hp e,mul_one,add_neg_cancel]
      exact mul_nonneg hC (speck_pos _).le
    · rw [mul_zero,add_zero]
      exact h x
  rw [map_add,hw,zero_add,map_smul,Pin.width_stud,smul_eq_mul] at ha
  exact (le_div_iff₀ (Place.weight_pos _)).mpr ha

lemma to_inky (ha : Clamped p C a) (hp : p.Through F) (hw : Pin.width p = 0)
    (hC : 0 ≤ C) {B D E : ℝ} (hD : ∀ x : PinPoint, x.rational = noon → spill p a x ≤ D)
    (hCB : C ≤ B) (hDB : D ≤ B) (hBE : B ≤ E)
    (he : ∀ v : InfinitePlace F, B * drift / (Place.infinite v).weight ≤ E) :
    Inky p E (F.emb a) := by
  have hn := (map_ne_zero F.emb).mpr ha.1
  have eq (x : PinPoint) : Real.log (x.abv (F.emb a)) - p x = spill p a x := by
    rw [spill_eq,PinPoint.abv_place]
  refine ⟨hn,fun x => ?_, fun x hx hr => ?_, fun x hx hr => ?_⟩
  · have high (y) : spill p a y ≤ B * speck y := by
      by_cases hy : y.rational = noon
      · rw [speck_arch hy,mul_one]
        exact (hD y hy).trans hDB
      exact (ha.2 y hy).2.1.trans (mul_le_mul_of_nonneg_right hCB (speck_pos _).le)
    rw [eq,abs_le,neg_le]
    refine ⟨?_,(high x).trans (mul_le_mul_of_nonneg_right hBE (speck_pos _).le)⟩
    by_cases hx : x.rational = noon
    · obtain ⟨v,hv⟩ := arch_place hx F
      have hl := lower_cost (spill_through hp a) (spill_width hw a) (hC.trans hCB) high x
      rw [hv] at hl
      rw [speck_arch hx,mul_one]
      exact hl.trans (he v)
    · exact (neg_nonpos.mpr (ha.2 x hx).1).trans
        (mul_nonneg ((hC.trans hCB).trans hBE) (speck_pos _).le)
  · rw [← Real.log_nonpos_iff (x.abv.nonneg _)]
    linarith [eq x,(ha.2 x hx).2.2 hr]
  · rw [← Real.log_nonneg_iff (x.abv.pos hn)]
    linarith [eq x,(ha.2 x hx).1]

theorem inkAPI : InkAPI where
  ink_family F s := by
    obtain ⟨C,hC,h⟩ := clamp F s
    obtain ⟨D,g⟩ := polish F
    let B := max C D
    obtain ⟨E,hE⟩ := (Set.finite_range
      (fun v : InfinitePlace F => B * drift / (Place.infinite v).weight)).bddAbove
    obtain ⟨R,hR⟩ := exists_gt (max B E)
    have hr := (le_max_left B E).trans_lt hR
    refine ⟨R,(hC.trans (le_max_left C D)).trans_lt hr, fun p hp hw hs => ?_⟩
    obtain ⟨a,ha,hD⟩ := g p hp hw C (h p hp hs)
    exact ⟨a,to_inky ha hp hw hC hD (le_max_left ..) (le_max_right ..) hr.le
      (fun v => (hE ⟨v,rfl⟩).trans ((le_max_right B E).trans hR.le))⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
