module
public import OAI.NumberTheory.HeckeWeil.G.UBlocks
public import OAI.NumberTheory.HeckeWeil.G.Beam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Bare stage of an ultralimit -/

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open OAI.NumberTheory.HeckeWeil.AR Filter

namespace Ultra

variable {P : Type} {ν : P → ℝ} {ι : Type 1}

namespace Aux

variable (U : Ultrafilter ι) (S : ι → Bare ν)

abbrev F := frame U (fun i => (S i).F)
abbrev X := web U (fun i => (S i).X)
abbrev Y (v : P) := web U (fun i => (S i).Y v)

variable {U S} {A : F U S}

def ray (v : P) : X U S A → Y U S v A :=
  UL.map 0 (fun i => (S i).R v)

lemma lr (v : P) {x : ∀ i, (S i).X (A i)} {a : X U S A} (hx : Lim x a) :
    Lim (fun i => (S i).R v (x i)) (ray v a) :=
  hx.map_one _ ⟨0, Eventually.of_forall fun _ => (dist_eq_zero.mpr (Bare.R_zero ..)).le⟩
    (Eventually.of_forall fun i => ((S i).solar v).dist_le)

end Aux

open Aux

variable (U : Ultrafilter ι) [Free U] (S : ι → Bare ν)

/-- The solar operations on the *full* webs. -/
def beam : Beam (X U S) (Y U S) where
  R := ray
  solar v := {
    size a := unique_real (lr v a.lim_rep).size a.lim_rep.size fun _ => Bare.size_R ..
    dist_le a b := le_of_tendsto_of_tendsto'
      ((lr v a.lim_rep).dist (lr v b.lim_rep)) (a.lim_rep.dist b.lim_rep)
      fun i => ((S i).solar v).dist_le ..
    shift a s := (lr v (a.lim_rep.shiftConst s)).eq ((lr v a.lim_rep).shiftConst s)
      fun _ => Bare.R_shift ..
  }
  R_act v g a := by
    cases g using gate_cases
    rename_i p g
    refine (lr v (a.lim_rep.gmove p g)).eq_of_ae ((lr v a.lim_rep).gmove p g) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, Bare.R_act]
  R_ten v a b := (lr v (a.lim_rep.gten b.lim_rep)).eq ((lr v a.lim_rep).gten (lr v b.lim_rep))
    fun _ => Bare.R_ten ..
  R_stack v I a := (lr v (st I a)).eq (lim_stack I fun j => lr v (a j).lim_rep)
    fun _ => Bare.R_stack ..
  R_mix v I g a := (lr v (a.lim_rep.gmix I g)).eq ((lr v a.lim_rep).gmix I g)
    fun _ => Bare.R_mix ..

lemma lim_beam {A : F U S} (v : P) {x : ∀ i, (S i).X (A i)} {a : X U S A} (hx : Lim x a) :
    Lim (fun i => (S i).R v (x i)) ((beam U S).R v a) :=
  lr v hx

/-- Ultralimit of bare stages: generic space restricted to tight,
local spaces left full. -/
@[implicit_reducible] def bare : Bare ν where
  F := F U S
  pos := by
    obtain ⟨i, -⟩ := (eventually_true (f := (U : Filter ι))).exists
    exact (S i).pos
  X := (X U S).tight
  Y := Y U S
  R v a := (beam U S).R v a.val
  solar v := {
    size a := ((beam U S).solar v).size a.val
    dist_le a b := ((beam U S).solar v).dist_le a.val b.val
    shift a := ((beam U S).solar v).shift a.val
  }
  R_act v g a := (beam U S).R_act v g a.val
  R_ten v a b := (beam U S).R_ten v a.val b.val
  R_stack v I a := (beam U S).R_stack v I (fun j => (a j).val)
  R_mix v I g a := (beam U S).R_mix v I g a.val

variable {U S} {A : (bare U S).F} {x : ∀ i, (S i).X (A i)} {a : (bare U S).X A}

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.gR
    (hx : Lim x a.val) (v : P) :
    Lim (fun i => (S i).R v (x i)) ((bare U S).R v a) :=
  lim_beam U S v hx

lemma lim_R_dil (hx : Lim x a.val) (v : P) (t : ℝ) :
    Lim (fun i => (S i).R v (dil t (x i))) ((bare U S).R v (dil t a)) :=
  lim_beam U S v (hx.dilConst t)

end OAI.NumberTheory.HeckeWeil.G.Ultra
