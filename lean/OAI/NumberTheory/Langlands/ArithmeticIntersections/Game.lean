module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Slice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game.PricingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Slab

/-!
# Applying activated and box prices to meter patterns

`Game.play_putHeat`, `Game.play_putRead`; underlying games
`Game.heat`, `Reading.game`, `Story.Cube.game`.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory Meters
open scoped RealInnerProductSpace

namespace Game

variable {p : ℕ} [Fact p.Prime] {X D : Type} (G : Game p X D)

def heat (p : ℕ) [Fact p.Prime] (X : Type) [Finite X] (M a : ℝ) : Game p X Unit :=
  ⟨1, a, M, fun _ => (), .digit 0 0⟩

theorem valid_heat [Finite X] {a M} (ha : 0 < a) (hM : 1 < M) :
    (heat p X M a).Valid :=
  ⟨one_ne_zero, ha, hM, .heat rfl⟩

private lemma inner_one (q : Plane) : ⟪(1 : Plane),q⟫ = q.re := by
  simp [Complex.inner]

theorem μ_real (hu : G.u = 1) {a b} (ha : G.a = Real.exp (-b))
    (hb : G.M * G.a = Real.exp (-a)) : G.μ = strip a b := by
  rw [μ, shell, hu, hb, ha]
  apply Measure.restrict_congr_set
  convert slab_ae_Ico (u := (1 : Plane)) one_ne_zero using 1
  simp only [inner_one]
  rfl

variable [Finite X]

theorem Valid.integrable_peak {G} (hv : Valid (X := X) (D := D) (p := p) G) (s a b M T) :
    Integrable (peak s a b M T) G.μ := by
  have hi : Integrable (fun q => tent s a b q.re) G.μ :=
    hv.integrable_re.pos_part.mono' (by fun_prop) (ae_of_all _ fun q =>
      (Real.norm_of_nonneg (tent_nonneg ..)).trans_le (tent_le_pos ..))
  exact (hv.integrable_re.pos_part.const_mul M).add (hi.const_mul T)

variable [Finite D] [VerticalSystem] {N : Type} [Nontrivial N]
variable (c : LocalScene p N) (ap : Apt N)

theorem play_putHeat (t M) :
    G.Play c ap (putHeat c ap X t M)
      (fun q => (M*q.re)⁺ + t*q.im)
      (fun q => (M*q.re)⁺ + t*q.im)
      (fun q => (M*q.re)⁺ + t*q.im) := by
  have he : ap.atTime t M = ap.site ⟨M,t⟩ := by
    simp [Apt.atTime, Apt.site]
  have hq (q : Plane) :
      max (t*q.im) ⟪(⟨M,t⟩ : Plane), q⟫ = (M*q.re)⁺ + t*q.im := by
    rw [posPart_def, sup_add, zero_add, sup_comm _ (t*q.im)]
    congr 1
    simp [Complex.inner, mul_comm]
  rw [putHeat, he]
  exact ((G.center c ap t).record _).congr hq hq hq

theorem play_putHeat' (t) {M} (hM : 0 ≤ M) :
    G.Play c ap (putHeat c ap X t M)
      (fun q => M*q.re⁺ + t*q.im)
      (fun q => M*q.re⁺ + t*q.im)
      (fun q => M*q.re⁺ + t*q.im) := by
  simp only [posPart_def, mul_max_of_nonneg _ _ hM, mul_zero]
  exact G.play_putHeat ..

theorem play_putRead (hv : G.Valid) (hu : G.u = 1) (s : Rise) {a b} (ha : G.a ≤ a)
    (hb : b ≤ G.M*G.a) (t) {M T} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    G.Play c ap (putRead c ap G.r s a b t M T)
      (fun q => M*q.re⁺ + t*q.im)
      (fun q => peak s a b M T q + t*q.im)
      (fun q => M*q.re⁺ + t*q.im) := by
  have h : (fun q : Plane => M*q.re⁺ + t*q.im) ≤ (fun q => peak s a b M T q + t*q.im) :=
    fun q => add_le_add_left (le_add_of_nonneg_right (mul_nonneg hT (tent_nonneg ..))) _
  rw [← sup_eq_right.mpr h]
  refine (G.play_putHeat' c ap t hM).test t le_sup_left
    (fun q => le_add_of_nonneg_left (by positivity))
    (Continuous.lowerSemicontinuous (by unfold peak; fun_prop)) (hv.integrable_peak ..).pos_part ?_
  refine ae_of_all _ fun q hq => ?_
  have hq' : q.re ∉ Set.Ioo a b := by
    intro he
    apply hq
    show |⟪G.u,q⟫| ∈ Set.Ioo G.a (G.M*G.a)
    rw [hu, inner_one, abs_of_pos ((hv.ha.trans_le ha).trans he.1)]
    exact ⟨ha.trans_lt he.1, he.2.trans_le hb⟩
  rw [peak, tent_of_out _ hq', mul_zero, add_zero]

end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

open Measurements _root_.NumberField

variable {p : ℕ} [Fact p.Prime]

def Reading.game (r : Reading) (ι : r.F →+* Cp p) : Game p r.lab Unit :=
  ⟨1, r.a, 2, fun _ => (), r.radio ι⟩

def Story.Cube.game (c : Story.Cube) (ι : c.F →+* Cp p) (a : ℝ) :
    Game p c.letters Unit :=
  ⟨1, a, p, fun _ => (), c.radio ι⟩

theorem Story.Cube.valid_game (c : Story.Cube) (ι : c.F →+* Cp p) {a} (ha : 0 < a)
    (hd : p^c.q ∣ (c.N : ℕ)) : (c.game ι a).Valid := by
  refine ⟨one_ne_zero, ha, show 1 < (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt,
    .box rfl _ (RingOfIntegers.basis c.F) c.q (fun _ => c.N)
    (fun _ => hd) OKMod.rep ?_ OKMod.rep_injective ?_ rfl⟩
  · intro j
    refine ⟨-(↑(c.N : ℕ):ℤ) / 2 + 1, fun i => ?_⟩
    have h := OKMod.rep_bound i j
    rw [OKMod.coord, Module.Basis.equivFun_apply, Set.mem_Ioc] at h
    rw [Set.mem_Ico]
    omega
  · rw [OKMod.card, finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, OKMod.card_index]

private theorem exists_place {F : Type} [Field F] [NumberField F] (ι : F →+* Cp p) :
    ∃ v : FinPlace F, ∀ x : 𝓞 F, x ∉ v.asIdeal → ‖ι x‖ = 1 := by
  let f := ι.comp (algebraMap (𝓞 F) F)
  let I : Ideal (𝓞 F) :=
    { carrier := {x | ‖f x‖ < 1}
      add_mem' := fun hx hy => by
        simp only [Set.mem_ofPred_eq, map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_integer_le_one ι c)).trans_lt hx }
  refine ⟨⟨I, Ideal.isPrime_iff.mpr ⟨?_, ?_⟩, ?_⟩, fun x hx =>
    (norm_integer_le_one ι x).antisymm (not_lt.mp hx)⟩
  · intro h
    have : 1 ∈ I := h ▸ Submodule.mem_top
    change ‖f 1‖ < 1 at this
    simp at this
  · intro x y
    change ‖f (x*y)‖ < 1 → ‖f x‖ < 1 ∨ ‖f y‖ < 1
    rw [map_mul, norm_mul]
    contrapose!
    exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2
  · intro h
    have : (p : 𝓞 F) ∈ I := by
      change ‖f p‖ < 1
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
      exact Padic.norm_p_lt_one
    simp [h, (Fact.out : p.Prime).ne_zero] at this

private theorem pair_factor {X : Type} [Finite X] {f : X → X}
    (hf : Function.Involutive f) (hne : ∀ x, x ≠ f x) :
    ∃ (B : Type) (_ : Finite B) (e : X ≃ (B × Unit) × Bool),
      ∀ x y, (e x).1 = (e y).1 → x ≠ y → y = f x := by
  let : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel
  let B := {x // x < f x}
  let e : X ≃ (B × Unit) × Bool :=
    { toFun := fun x => if h : x < f x then ((⟨x,h⟩,()), false)
        else ((⟨f x, by rw [hf]; exact (not_lt.mp h).lt_of_ne' (hne x)⟩,()), true)
      invFun := fun z => if z.2 then f z.1.1 else z.1.1.val
      left_inv := by
        intro x
        by_cases h : x < f x <;> simp [h, hf x]
      right_inv := by
        rintro ⟨⟨⟨x,hx⟩,_⟩,_|_⟩
        · simp [hx]
        simp [hf x, hx.not_gt] }
  refine ⟨B, inferInstance, e, ?_⟩
  intro x y
  obtain ⟨⟨b,i⟩,rfl⟩ := e.symm.surjective x
  obtain ⟨⟨c,j⟩,rfl⟩ := e.symm.surjective y
  simp only [Equiv.apply_symm_apply]
  rintro rfl
  cases i <;> cases j
  · simp
  · exact fun _ => rfl
  · exact fun _ => (hf _).symm
  · simp

theorem Reading.active_pair (r : Reading) (ι : r.F →+* Cp p) :
    ∃ (B : Type) (_ : Finite B) (e : r.lab ≃ (B × Unit) × Bool), ∀ i j,
      (e i).1 = (e j).1 → i ≠ j →
      ‖(integerMap ι (r.y i) : Cp p) - integerMap ι (r.y j)‖ = 1 := by
  obtain ⟨v,hv⟩ := exists_place ι
  obtain ⟨f,hf,hne⟩ := r.active v
  obtain ⟨B,_,e,he⟩ := pair_factor hf fun i hi => hne i (by rw [← hi, sub_self]; exact zero_mem _)
  refine ⟨B,inferInstance,e,?_⟩
  intro i j h h'
  rw [he i j h h']
  simpa only [integerMap_apply, map_sub] using hv _ (hne i)

theorem Reading.valid_game (r : Reading) (ι : r.F →+* Cp p) : (r.game ι).Valid := by
  obtain ⟨_,_,e,h⟩ := r.active_pair ι
  exact ⟨one_ne_zero, r.a_pos, one_lt_two,
    .active e (fun _ => rfl) (by simp [game]) _ h rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
