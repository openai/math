module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Foil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Pennant.Billow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Espy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Disk

/-!
# Approximation by split factors on the Tate annulus
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common _root_.CategoryTheory CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

variable {E : EC ℚ} {q : Nat.Primes} {C : E.Capstan q}

variable {p : Nat.Primes}

theorem finish (T : Torch E p q) (C : E.Capstan q) (θ : C.Theta) (e : T.t=C.t) :
    T.Able := by
  intro f
  let g : (Deck E q).ffˣ := load (algebraMap ℚ (Pool q)) f
  obtain ⟨w⟩ := pennant_exists C
  obtain ⟨n,c,hc,r⟩ := w.theta θ g
  let D := toWeil (principal g)
  obtain ⟨K,sm,s⟩ := w.split D n hc
  refine ⟨K,sm, fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨lt,hδ'⟩ := lt_min_iff.mp h
  obtain ⟨N,matchN⟩ := (w.matches_trunc D n c hδ hδ').exists
  obtain ⟨b,hb,run⟩ := s N
  refine ⟨b,hb,_,norm_nonneg _,C.small,?_⟩
  intro u l h i e'
  have hu := norm_pos_iff.mp ((norm_nonneg _).trans_lt l)
  have ni := (map_ne_zero i).mpr f.ne_zero
  have rx : Reads g (C.t u) (i f) := by
    rw [←e]
    exact reads_load _ _ i (Subsingleton.elim ..) e' f
  have k := matchN u l.le h
  have m : Match δ (i f) (b.run u) := by
    rw [run _ hu,rx.uniq (r u hu (rx.dry.mpr ni))]
    exact k
  exact (Match.error hδ' m).trans_lt (mul_lt_mul_of_pos_right lt (norm_pos_iff.mpr ni))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
