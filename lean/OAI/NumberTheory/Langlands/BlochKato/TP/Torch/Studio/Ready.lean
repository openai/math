module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Load
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Move

/-!
# Regular multipliers with integral coefficients over F
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type}

structure Ready (F : GField) (τ : Raw μ U.ultra) : Prop where
  reg : Regular τ
  desc : τ ∈ over U.ultra F
  ints : ∀ᶠ n in U.f, ∀ x : PinPoint, x.rational ≠ noon →
    ∀ e, x.abv ((film τ n).coeff e) ≤ 1

variable {F : GField} {τ : Raw μ U.ultra}

lemma Ready.letters (h : Ready F τ) :
    ∀ᶠ n in U.f, ∀ e, ∃ b : 𝓞 F, hue F b = (film τ n).coeff e := by
  filter_upwards [h.ints, mem_over_film.mp h.desc] with n hn he e
  obtain ⟨a,ha⟩ := LField.mem_subfield.mp (he e)
  obtain ⟨b,hb⟩ := can_seal (a := a) (by rw [ha]; exact fun x hx => hn x hx _)
  exact ⟨b, (congrArg F.emb hb).trans ha⟩

lemma Ready.watts (h : Ready F τ) :
    ∃ D : ℝ, ∀ᶠ n in U.f, ∀ x : PinPoint, x.rational = noon →
      ∀ e, x.abv ((film τ n).coeff e) ≤ Real.exp (n.factorial * D) := by
  obtain ⟨p,hp⟩ := h.reg.bound
  obtain ⟨D,hD⟩ := p.bdd
  refine ⟨D+1, ?_⟩
  filter_upwards [(mem_bound_film uLate).mp hp _ zero_lt_one] with n hn x hx e
  apply (hn x e).trans
  rw [cap,speck_arch hx,one_mul]
  gcongr
  exact le_of_abs_le (hD x)

lemma sink (F : GField) (D : ℝ) (hD : 0 ≤ D) (S : Finset (Place ℚ)) :
    ∃ q : Pin, q.Through F ∧ Pin.width q = 0 ∧
      ∀ x : PinPoint, x.rational ≠ noon →
        q x ≤ 0 ∧ (x.rational ∈ S → q x ≤ -D * speck x) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0,Pin.through_zero,map_zero _,fun _ _ => ⟨le_rfl,by simp⟩⟩
  | @insert v S _ ih =>
    obtain ⟨q,hq,hw,h⟩ := ih
    let b := D * dust v
    refine ⟨q + sky b - b • Pin.base v,
      (hq.add (sky_through ..)).sub ((Pin.through_base ..).smul _), ?_, fun x hx => ?_⟩
    · simp [hw,sky_width]
    simp only [Voice.sub_apply, Voice.add_apply, Voice.smul_apply,
      sky_finite hx, add_zero, Finset.mem_insert]
    have hb : q x - b * Pin.base v x ≤ q x :=
      sub_le_self _ (mul_nonneg (mul_nonneg hD (dust_pos _).le) (Pin.base_nonneg v x))
    refine ⟨hb.trans (h x hx).1, ?_⟩
    rintro (rfl|hi)
    · simpa [b,speck,sub_eq_add_neg] using (h x hx).1
    · exact hb.trans ((h x hx).2 hi)


lemma makeReady [RegularAPI] [InkAPI] [Finite μ]
    (ht : Regular τ) (ho : τ ∈ over U.ultra F) :
    ∃ c, Ready F c ∧ Ready F (c * τ) := by
  classical
  obtain ⟨p,hp⟩ := ht.bound
  obtain ⟨D,hD,b⟩ := speck_bdd p
  obtain ⟨S,hS⟩ := ht.bright
  obtain ⟨q,hq,hw,h⟩ := sink F (D+2) (by positivity) S
  obtain ⟨α,hα⟩ := exists_stamp hq hw
  have hi : ∀ n (x : PinPoint), x.rational ≠ noon → x.abv (α n) ≤ 1 := by
    obtain ⟨_,e⟩ := hα.ink
    exact fun n x hx => (e n).small x hx (by
      rw [Voice.smul_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (fac_pos n).le (h x hx).1)
  have hm := hα.move uLate
  let c : Raw μ U.ultra := wick U.ultra α
  have hc : Ready F c := by
    refine ⟨hα.regular uLate,hm.light.over,?_⟩
    filter_upwards [Germ.coe_eq.mp ((film_ok c).trans (wick_eq ..))] with n hn x hx e
    rw [hn,MvPolynomial.coeff_C]
    split
    · exact hi n x hx
    · simp
  refine ⟨c,hc,hc.reg.mul ht,over_mul hc.desc ho,?_⟩

  have e : film (c * τ) =ᶠ[U.f] fun n => MvPolynomial.C (α n) * film τ n := by
    rw [← Germ.coe_eq, film_ok]
    exact congrArg _ (film_ok τ).symm
  filter_upwards [e,hS,(mem_bound_film uLate).mp hp _ zero_lt_one, hm.plays _ zero_lt_one]
    with n en hn hp' he x hx z
  rw [en,MvPolynomial.coeff_C_mul,map_mul]
  by_cases hs : x.rational ∈ S
  · apply (mul_le_mul (he x).2 (hp' x z) (x.abv.nonneg _) (cap_pos ..).le).trans
    rw [cap,cap,← Real.exp_add,Real.exp_le_one_iff,← mul_add]
    refine mul_nonpos_of_nonneg_of_nonpos (fac_pos _).le ?_
    linarith [(h x hx).2 hs, le_of_abs_le (b x)]
  · exact (mul_le_of_le_one_left (x.abv.nonneg _) (hi n x hx)).trans ((hn x hs).1 z)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
