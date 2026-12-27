module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SouleDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Warp

/-!
Branch moments as Euler systems and their specializations.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Patch Brand Split Finset Filter Topology
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} (d : Bool)

private lemma signed {R : Type} [CommRing R] (η : Γ →* R) (g : Γ) :
    withSign d η g = η g * χ d g := by rfl

private lemma admit {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {η : Γ →* R} {m : Finset Primes}
    (c : Continuous η)
    (h : ∀ g g', cyc ℚ p g = cyc ℚ p g' →
      (∀ q ∈ m, cycMod ℚ q.val g = cycMod ℚ q.val g') → η g = η g') :
    Admits p d m (withSign d η) where
  continuous := by
    have cc : Continuous (χ d) := by
      cases d
      · exact continuous_const
      · exact Units.continuous_val.comp gaussChar_continuous
    exact c.mul ((continuous_of_discreteTopology : Continuous ((↑) : ℤ → R)).comp cc)
  factors g g' cp cm aux := by rw [signed, signed, h _ _ cp aux, χ_eq cm]

section Universal

local instance (m : Finset Primes) : Tight (A p m) := Tight.of_finite (Λ p) _

variable (i : Branch p) (m : Finset Primes)

private lemma admits_gust : Admits p d m (withSign d (gust i m)) := by
  refine admit d (continuous_gust i) (fun g h cp aux => ?_)
  have tip : tips p m g = tips p m h := by
    funext q
    rw [tips_apply, tips_apply, tip_apply, tip_apply, aux q.val q.prop]
  simp only [gust_apply, val_galAux, tip, gal_apply, cp]

private def e (g : Γ) : A p m :=
  moment (algebraMap ℤ_[p] _) (withSign d (gust i m)) d m g

private lemma relative :
    Relative (S p d ∪ m) (crew (rep p d) i m) (fun g _ => e d i m g) where
  law g g' := by
    funext j
    rw [Pi.add_apply, act, bill, Fintype.sum_unique, crew_apply, Matrix.smul_apply, Matrix.map_apply,
      rep_entry, map_mul, map_intCast]
    dsimp only [e, smul_eq_mul]
    rw [moment_mul _ (admits_gust d i m), signed,
      mul_right_comm _ (χ d g : A p m), mul_assoc _ _ (χ d g : A p m)]
    rfl
  continuous := continuous_pi fun _ => continuous_moment _ (admits_gust d i m)
  quiet q hq g hg := by
    rw [mem_union, not_or] at hq
    exact funext fun _ => moment_unram _ (admits_gust d i m) q hq.1 hq.2 g hg
  arch := funext fun _ => moment_conj _ (admits_gust d i m)

public lemma system : Nonempty (Euler (S p d) (rep p d) i (Z d i)) :=
  ⟨{ avoid := ∅
     entry m g _ := e d i m g
     init g _ := by
       apply moment_map _ _ (trim_algebraMap p ∅)
       intro g
       rw [signed, signed, map_mul, trim_gust, map_intCast]
     rel _ := relative d i _
     norm {m n} h u g _ := by
       have he x : aug p h (withSign d (gust i m) x) = withSign d (gust i n) x := by
         rw [signed, signed, map_mul, aug_gust, map_intCast]
       simp only [e, moment_map _ (aug p h) (aug_algebraMap p h) he, wheel_rep]
       exact moment_norm _ (admits_gust d i n) h (fun q hq => (u q hq).1) g }⟩

end Universal

/-! ## Specializations -/

private lemma factors_constant (hp : p.val ≠ 2) (i : Branch p) :
    Factors (N p (tint i)) (θ i) := by
  intro g h e
  have posN := zero_lt_one.trans (N_gt p (tint i))
  rw [θ_apply, θ_apply, ← deltaP_cyc hp, ← deltaP_cyc hp,
    (agree_iff _ g h).mp (agree_dvd (dvd_mul_right ..) posN e),
    χ_eq ((agree_iff _ g h).mp (agree_dvd (dvd_mul_left ..) posN e))]

public lemma constant (hp : p.val ≠ 2) (i : Branch p) (g : Γ) :
    PowerSeries.constantCoeff (Z (tint i) i g ()) = z i g := by
  have c (h : Γ) : PowerSeries.constantCoeff (withSign (tint i) (wind i) h) = θ i h := by
    rw [signed, map_mul, wind_apply, gal_apply, char_constant, map_intCast, θ_apply, mul_comm]
  rw [Z, moment_map (algebraMap ℤ_[p] (Λ p)) PowerSeries.constantCoeff
      (j := .id _) (fun x => PowerSeries.constantCoeff_C x) c,
    moment_eq _ Nat.one_pos, height_empty, tower_one]
  · rfl
  · rw [height_empty, tower_one]
    exact factors_constant hp i

private lemma admits_wind (i : Branch p) : Admits p d ∅ (withSign d (wind i)) := by
  refine admit d (continuous_wind i) (fun g h cp _ => ?_)
  simp only [wind_apply, gal_apply, cp]

public lemma tendsto_w (t : ℕ) (g : Γ) :
    Tendsto (fun n =>
      ∑ ζ ∈ level (tower p d n),
        let h := label (tower p d n) ζ
        χ d h * (cyc ℚ p h ^ (-(t:ℤ))).val * kum p g ζ)
      atTop (𝓝 (w p d t g)) := by
  have c := Tight.continuous (weight p (-t))
  refine ((c.tendsto (Z d (-t) g ())).comp (tendsto_moment _ (admits_wind d (-t)) g)).congr
    fun n => ?_
  rw [Function.comp_apply, packet, height_empty, map_sum]
  refine sum_congr rfl fun ζ _ => ?_
  let h := label (tower p d n) ζ
  have e : weight p (-t) (wind (p := p) (-t) h) = (cyc ℚ p h ^ (-(t:ℤ))).val := by
    rw [wind_apply]
    simpa using weight_gal p (-t) h
  rw [map_mul, signed, map_mul, e, map_intCast, mul_comm _ (χ d h : ℤ_[p])]
  exact congrArg (_ * ·) (weight_C ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
