module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Drill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Hue
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The branch representation and its specializations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


open Brand PowerSeries WithPiTopology

variable (b : Branch p)

/-- Free Iwasawa parameter on Γ and fixed exponent on torsion. -/
def traceChar : Gp p →* Λ p :=
  (Units.coeHom _).comp ((Brand.char b).comp (cyc ℚ_[p] p))

lemma continuous_traceChar : Continuous (traceChar b) :=
  Units.continuous_val.comp ((continuous_char b).comp (cyc_continuous ..))

private lemma trace_g : traceChar b (gamma p) = 1 + X := by
  have e : cyc ℚ_[p] p (gamma p) = γ p := by
    refine Units.ext (PadicInt.ext ?_)
    change chiQp p _ = _
    rw [chi_gamma,val_γ]; push_cast
    unfold q Brand.rad
    split
    · rename_i h; norm_num [show (p : ℚ_[p]) = 2 by exact_mod_cast h]
    · simp
  exact (congrArg (fun x => (Brand.char b x).val) e).trans (char_γ b)

private lemma trace_tame {g : Gp p} (h : g ∈ H' p) :
    traceChar b g = C (turn b (reduce p (cyc ℚ_[p] p g))).val := by
  have e : cyc ℚ_[p] p g ^ tame p = 1 := by
    refine Units.ext (PadicInt.ext ?_)
    rw [Units.val_pow_eq_pow_val,PadicInt.coe_pow]
    exact h
  have k : Brand.index p (cyc ℚ_[p] p g) = 1 :=
    pow_left_injective (tame_pos p).ne' (by dsimp only; rw [← map_pow,e,map_one,one_pow])
  exact (val_char b _).trans (by rw [k,map_one,Units.val_one,mul_one])

private lemma dense {P : Gp p → Prop} (c : IsClosed {g | P g})
    (mul : ∀ g h, P g → P h → P (g*h))
    (g : P (gamma p)) (t : ∀ h ∈ H' p, P h) (x) : P x := by
  refine closure_minimal ?_ c (cyc_dense p x)
  rintro _ ⟨n,h,s,rfl⟩
  refine mul _ _ ?_ (t h s)
  induction n with
  | zero => rw [pow_zero]; exact t _ (H' p).one_mem
  | succ n ih => rw [pow_succ]; exact mul _ _ ih g

variable {b} {n : ℤ}

lemma ev_trace (hn : On b n) (g) :
    ev p n (traceChar b g) = chiQp p g ^ n := by
  rw [← hn,ev,RingHom.comp_apply,traceChar,chiQp_apply]
  change algebraMap ℤ_[p] ℚ_[p] (weight p n (Brand.char _ _).val) = _
  rw [weight_char]
  let f := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  change (f (_ ^ n)).val = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl

lemma tune_trace {R : Type} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℚ_[p] R]
    (hn : On b n) {w : R} (h : ‖w‖ < 1) (g) :
    tune p n h (traceChar b g) =
      tw p w g * algebraMap ℚ_[p] R (chiQp p g ^ n) := by
  rw [← ev_trace hn]
  induction g using dense
  · exact isClosed_eq ((continuous_tune p n h).comp (continuous_traceChar b))
      ((continuous_tw p h).mul ((continuous_algebraMap ℚ_[p] R).comp
        ((continuous_ev p n).comp (continuous_traceChar b))))
  · rename_i _ _ i j
    rw [map_mul,map_mul,i,j,map_mul,map_mul,tw_mul p h,mul_mul_mul_comm]
  · rw [trace_g,map_add,map_one,tune_X,one_shift,Algebra.smul_def,mul_comm,tw_gamma,
      map_add (ev ..),map_one,ev_X,add_sub_cancel]
  · rename_i x s; rw [tw_H' _ _ s,trace_tame _ s,tune_C,ev_C,one_mul]

section
variable (p)

abbrev ash : Λ p →+* ZMod p := PadicInt.toZMod.comp constantCoeff

lemma continuous_ash : Continuous (ash p) :=
  EB.continuous_rz.comp (continuous_constantCoeff _)

lemma ash_reverse (x) : ash p (reverse p x) = ash p x :=
  congrArg PadicInt.toZMod (const_reverse p x)

lemma ash_local (x) (h : IsUnit (ash p x)) : IsUnit x := by
  rw [isUnit_iff_constantCoeff]
  by_contra e
  exact h.ne_zero (by
    change PadicInt.toZMod _ = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact e)

lemma cut_X : Cut (constantCoeff (R := ℤ_[p])) X where
  van := HasEval.X
  inj := X_mul_injective
  ker _ := X_dvd_iff.symm
  lift := ⟨C,continuous_C,by simp⟩

lemma cut_p : Cut (PadicInt.toZMod (p := p)) (p : ℤ_[p]) where
  van := small p (by simp only [map_natCast]; exact (CharP.cast_eq_zero_iff _ (p.1 ^ 1) _).mpr (by simp))
  inj := mul_right_injective₀ (by exact_mod_cast p.prop.ne_zero)
  ker x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  lift := ⟨fun x => x.val, continuous_of_discreteTopology, by simp⟩

lemma weight_ash (n x) : PadicInt.toZMod (weight p n x) = ash p x := by
  refine power_ext (f := PadicInt.toZMod.comp _) (EB.continuous_rz.comp (continuous_weight ..))
    (continuous_ash p) ?_ x
  simp only [ash,RingHom.comp_apply,constantCoeff_X,map_zero]
  rw [EB.rz_zero]
  apply lt_of_le_of_lt _ (tiny_lt p)
  change ‖ev p n X‖ ≤ _
  rw [ev_X]
  exact norm_sub_G ..


end

structure Counter (p : Nat.Primes) where
  V : Hue p
  int : V.c.Integral

namespace Counter

variable (d : Counter p)

lemma int_n (n : ℤ) : (d.V.atT n).c.Integral := by
  intro g i j
  have hz : ‖chiQp p g‖ = 1 := PadicInt.isUnit_iff.mp (cyc ℚ_[p] p g).isUnit
  rw [Hue.atT_ρ, norm_mul,norm_zpow,hz,one_zpow,one_mul]
  exact d.int ..

def matrix (b : Branch p) : Gp p →* Matrix (Fin 2) (Fin 2) (Λ p) where
  toFun g := traceChar b g • C.mapMatrix (EB.act d.int g)
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul,map_mul,map_mul,mul_smul,smul_mul_assoc,mul_smul_comm]

lemma continuous_matrix (i j) :
    Continuous (fun g => d.matrix b g i j) :=
  (continuous_traceChar b).mul (continuous_C.comp
    ((d.V.c.continuous_ρ i j).subtype_mk (fun g => d.int g i j)))

lemma weight_matrix (hn : On b n) (g i j) :
    weight p n (d.matrix b g i j) = EB.act (d.int_n n) g i j := by
  apply PadicInt.ext
  change ev p n (traceChar b g * C _) = (d.V.atT n).c.ρ g i j
  rw [map_mul, ev_trace hn, ev_C, Hue.atT_ρ]
  rfl


section
variable {R S : Type} [CommRing R] [TopologicalSpace R]
  [CommRing S] [TopologicalSpace S] {φ : Λ p →+* R} {ψ : Λ p →+* S}

def Plays (b : Branch p) (A : Seat p R) (φ : Λ p →+* R) : Prop :=
  ∀ (g) (x : Staff R) (i), A.act g x i = ∑ j, φ (d.matrix b g i j) * x j

variable [IsTopologicalRing R]

def model (b : Branch p) (h : Continuous φ) : Seat p R where
  act := {
    toFun := fun g => (φ.mapMatrix (d.matrix b g)).mulVecLin
    map_one' := by rw [map_one,map_one,Matrix.mulVecLin_one]; rfl
    map_mul' := by intros; rw [map_mul,map_mul,Matrix.mulVecLin_mul]; rfl
  }
  cont := continuous_pi fun i => by
    change Continuous (fun x : Gp p × Staff R => ∑ j, φ (d.matrix b x.1 i j) * x.2 j)
    exact continuous_finsetSum _ fun j _ =>
      ((h.comp (d.continuous_matrix i j)).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd)

lemma plays (b : Branch p) (h : Continuous φ) : d.Plays b (d.model b h) φ :=
  fun _ _ _ => rfl

omit [IsTopologicalRing R] in
lemma Plays.stem {d : Counter p} {A : Seat p R} {B : Seat p S}
    (a : d.Plays b A φ) (t : d.Plays b B ψ)
    {σ : R →+* S} (hc : Continuous σ) (h : ∀ x, σ (φ x) = ψ x) :
    Stem A B σ where
  cont := hc
  comm g x := by
    ext i; rw [t,a,map_sum]
    simp only [map_mul,h]

end


lemma Plays.eq {R : Type} [CommRing R] [TopologicalSpace R] {d : Counter p}
    {A B : Seat p R} {φ : Λ p →+* R}
    (a : d.Plays b A φ) (t : d.Plays b B φ) :
    A = B :=
  Seat.ext (MonoidHom.ext fun _ => LinearMap.ext fun _ =>
    funext fun _ => (a ..).trans (t ..).symm)

abbrev residue (n : ℤ) : Seat p (ZMod p) :=
  ⟨(EB.res (d.int_n n)).ρ,(EB.res (d.int_n n)).cont⟩

lemma plays_residue (hn : On b n) :
    d.Plays b (d.residue n) (ash p) := by
  intro g x i
  simp_rw [← weight_ash p n, d.weight_matrix hn]; rfl

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] {w : R}

abbrev et (n : ℤ) (h : ‖w‖ < 1) : Seat p R :=
  ⟨((d.V.atT n).c.et w h).ρ,((d.V.atT n).c.et w h).cont⟩

lemma plays_et [NormOneClass R] (hn : On b n) (h : ‖w‖ < 1) :
    d.Plays b (d.et n h) (tune p n h) := by
  intro g x i
  change tw p w g * (d.V.atT n).c.etAct g x i = _
  rw [Coord.etAct_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = tune p n h (traceChar b g * C _) * _
  rw [map_mul,tune_trace hn,tune_C,Hue.atT_ρ]

  rw [Algebra.smul_def,map_mul]; simp only [mul_assoc]; rfl

lemma plays_ev (hn : On b n) :
    d.Plays b (d.et n (w := (0 : ℚ_[p])) (by simp)) (ev p n) :=
  (RingHom.ext (tune_ev p n)) ▸ d.plays_et hn (by simp)

end Counter

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
