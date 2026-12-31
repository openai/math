module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Samples

/-! # Finite requests sampled on a two-scale clock -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands.ArithmeticIntersections Filter _root_.Topology
open scoped NumberTheory.Langlands.Ac
open Measurements Slot
open scoped NNRat

namespace Sampling

open NumberTheory.Langlands

abbrev Index := ℕ × ℕ

def basic : Clock ℕ where
  U := UFrame.omega
  n := Nat.factorial
  pos := Nat.factorial_pos
  top := tendsto_atTop.2 fun k =>
    ((eventually_ge_atTop k).mono fun m hm =>
      hm.trans (Nat.self_le_factorial m)).filter_mono UFrame.omega_le_atTop
  dvd k hk := ((eventually_ge_atTop k).mono fun _ h =>
    Nat.dvd_factorial hk h).filter_mono UFrame.omega_le_atTop

def clock : Clock Index where
  U := basic.U.prod UFrame.omega
  n i := basic.n i.1 * 2^i.2
  pos i := Nat.mul_pos (basic.pos _) (pow_pos (by decide) _)
  top := tendsto_atTop.2 fun k => by
    apply basic.U.eventually_prod.mpr
    filter_upwards [basic.top.eventually (eventually_ge_atTop k)] with m hm
    exact .of_forall fun _ => hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  dvd k hk := by
    apply basic.U.eventually_prod.mpr
    filter_upwards [basic.dvd k hk] with m hm
    exact .of_forall fun _ => dvd_mul_of_dvd_left hm _

def len (i : Index) := 4^i.2
def n (t : ℚ≥0) (m : ℕ) := basic.bits t m
def scale (m : ℕ) := √(Real.log 2) / basic.n m

def layout : Layout clock where
  len := len
  n t i := n t i.1
  scale i := scale i.1
  pos i := div_pos (Real.sqrt_pos.2 (Real.log_pos (by norm_num))) (by exact_mod_cast basic.pos _)
  Ok t i := n t i.1 * len i = clock.bits t i ∧
    (n t i.1 : ℝ) = (t : ℝ) * (basic.n i.1 : ℝ) ^ 2
  lab h := (Equiv.curry ..).symm.trans (Equiv.arrowCongr
    (finProdFinEquiv.trans (finCongr h.1)) (.refl Bool))
  cal {t i} h := by
    rw [h.2, scale, div_pow, Real.sq_sqrt (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
    have : (basic.n i.1 : ℝ) ≠ 0 := by exact_mod_cast (basic.pos _).ne'
    field_simp
  ae t := by
    have hh : Tendsto (fun i => i.1) clock.U.f basic.U.f :=
      (basic.U.prodFst _).tendsto
    filter_upwards [hh.eventually (basic.eventually_bits t), clock.eventually_bits t] with i h g
    refine ⟨?_, h⟩
    apply (Nat.cast_injective (R := ℝ))
    change (basic.bits t i.1 : ℝ) = _ at h
    rw [n, Nat.cast_mul, h, g]
    change _ = _ * ((basic.n i.1 * 2^i.2 : ℕ) : ℝ)^2
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow, pow_right_comm _ i.2 2, ← mul_assoc, len]
    norm_num

abbrev Gate := (t : ℚ≥0) × Layout.Gate clock t

/-- A request consists of accuracy, horizontal labels, strikes, time pairs and gates. -/
abbrev Job (E : Type) :=
  ℕ × Finset E × Finset ℝ × Finset (ℚ≥0 × ℚ≥0) × Finset Gate

variable {E : Type}
open scoped Classical

def ε (p : Job E) : ℝ := 1 / (p.1+1)

def Y [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Job E) (m : ℕ) : Finset E :=
  p.2.1.image (scale m • ·)

def bound (p : Job E) (m : ℕ) : ℕ :=
  p.2.2.2.1.sup (fun tu => n tu.1 m + n tu.2 m)

def request (i : Index) (k : ℕ) (g : Gate) :
    MatIso (Bits (layout.len i) k) (Bits (layout.len i) k) :=
  if h : layout.Ok g.1 i then
    if e : layout.n g.1 i = k then
      e ▸ layout.gate h g.2
    else .refl _
  else .refl _

def gates (p : Job E) (i : Index) : Gates (layout.len i) :=
  fun k => p.2.2.2.2.image (request i k)

lemma mem (p : Job E) {t} (g : Layout.Gate clock t) (hp : ⟨t,g⟩ ∈ p.2.2.2.2)
    {i} (hi : layout.Ok t i) : layout.gate hi g ∈ gates p i _ := by
  refine Finset.mem_image.mpr ⟨_, hp, ?_⟩
  simp [request, hi]

abbrev Stage (E : Type) := Job E × Index

def outer (E : Type) : UFrame (Job E) := ⟨Ultrafilter.of atTop⟩
def tests (E : Type) : UFrame (Stage E) := (outer E).prod clock.U

lemma more (p : Job E) : ∀ᶠ j in (tests E).f, p ≤ j.1 :=
  ((outer E).prodFst clock.U).tendsto.eventually
    ((eventually_ge_atTop p).filter_mono (Ultrafilter.of_le _))

variable {D : Ac.{0}} [Tensor D] [Rows D] [QLinear D] (S : LMS D)
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def Success (p : Job E) (i : Index) : Prop :=
  ∃ z : Cloud S E (layout.len i), z.Good (Y p i.1) p.2.2.1 (bound p i.1) (ε p) (gates p i)

lemma ae_success (h : Supply S E) (p : Job E) : ∀ᶠ i in clock.U.f, Success S p i := by
  refine basic.U.eventually_prod.mpr (.of_forall fun m => ?_)
  apply Filter.Eventually.filter_mono UFrame.omega_le_atTop
  have pos : 0 < ε p := by unfold ε; positivity
  filter_upwards [h (Y p m) p.2.2.1 (bound p m) (ε p) pos p.2.2.2.2.card] with r hr
  exact hr (gates p (m,r)) fun _ => Finset.card_image_le

lemma select (h : Supply S E) :
    ∃ σ : Stage E → Index, Tendsto σ (tests E).f clock.U.f ∧ ∀ j, Success S j.1 (σ j) := by
  choose good hg using (fun p => (ae_success S h p).exists)
  refine ⟨fun j => if Success S j.1 j.2 then j.2 else good j.1, ?_, ?_⟩
  · refine ((outer E).prodSnd clock.U).tendsto.congr' ?_
    exact (outer E).eventually_prod.mpr (.of_forall fun p =>
      (ae_success S h p).mono fun _ hi => (ite_eq_left hi).symm)
  · intro j
    dsimp only
    split
    · assumption
    · exact hg _

theorem sample (h : Supply S E) : ∃ σ, Nonempty (Samples S E layout (tests E) σ) := by
  obtain ⟨σ,r,hs⟩ := select S h
  choose z hz using hs
  refine ⟨σ, ⟨{
    refines := r
    z := z
    Y := fun j => Y j.1 (σ j).1
    strikes := fun j => j.1.2.2.1
    bound := fun j => bound j.1 (σ j).1
    ε := fun j => ε j.1
    gates := fun j => gates j.1 (σ j)
    good := hz
    labels := fun y => (more (0,{y},∅,∅,∅)).mono fun _ hj =>
      Finset.mem_image_of_mem _ (hj.2.1 (Finset.mem_singleton_self _))
    calls := fun k => (more (0,∅,{k},∅,∅)).mono fun _ hj =>
      hj.2.2.1 (Finset.mem_singleton_self _)
    slots := ?_
    lim := ?_
    admits := fun t g => (more (0,∅,∅,∅,{⟨t,g⟩})).mono fun _ hj =>
      mem _ _ (hj.2.2.2.2 (Finset.mem_singleton_self _))
  }⟩⟩
  · intro t u
    refine (more (0,∅,∅,{(t,u)},∅)).mono fun j hj => ?_
    exact Finset.le_sup (f := fun tu => n tu.1 (σ j).1 + n tu.2 (σ j).1)
      (hj.2.2.2.1 (Finset.mem_singleton_self _))
  · have a : Tendsto (fun j => j.1.1) (tests E).f atTop :=
      tendsto_atTop.2 fun b => (more (b,∅,∅,∅,∅)).mono fun _ hj => hj.1
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp a

end Sampling
end OAI.ArithmeticGeometry.Langlands.LAND.Local
