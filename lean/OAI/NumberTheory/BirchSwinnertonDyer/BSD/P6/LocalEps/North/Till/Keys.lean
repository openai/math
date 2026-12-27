module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Counter

/-!
# Integrate with coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


open Brand PowerSeries WithPiTopology

structure Key (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R] where
  z : ℤ_[p] →+* R
  cont : Continuous z
  χ : Gp p →ₜ* R
  eq (g) : χ g = z (cyc ℚ_[p] p g)

variable {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]

namespace Key

abbrev T (k : Key p R) : CRep R (Gp p) := .line k.χ

def of {f : ℤ_[p] →+* R} (c : Continuous f) : Key p R where
  z := f
  cont := c
  χ := {
    toFun := fun g => f (cyc ℚ_[p] p g)
    map_mul' := by simp
    map_one' := by simp
    continuous_toFun := c.comp (Units.continuous_val.comp (cyc_continuous ..))
  }
  eq _ := rfl

variable (p)

def red : Key p (ZMod p) := of EB.continuous_rz
def whole : Key p (Λ p) := of continuous_C
def rat : Key p ℚ_[p] :=
  ⟨_, continuous_algebraMap ..,tateChar _ p _ 1,tateChar_one _ p _⟩
def int : Key p ℤ_[p] :=
  ⟨_, continuous_algebraMap ..,tateChar _ p _ 1,tateChar_one _ p _⟩

variable {p} (k : Key p R) (l : Key p S) [T2Space S]
   {σ : R →+* S} (c : Continuous σ)

include c

omit [IsTopologicalRing R] [IsTopologicalRing S] in
lemma cast (x) : σ (k.z x) = l.z x :=
  PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq (c.comp k.cont) l.cont) (by simp)

omit [IsTopologicalRing R] [IsTopologicalRing S] in
lemma cast_χ (g) : σ (k.χ g) = l.χ g := by rw [k.eq,l.eq, k.cast l c]

def map (c : Continuous σ) : CRep.SHom σ k.T l.T where
  hom := σ.toSemilinearMap
  cont := c
  comm g x := (map_mul σ (k.χ g) x).trans (by rw [k.cast_χ l c]; rfl)

omit c
def Good (t : Meter p R) : Prop :=
  ∀ x, t (k.T.cochains.d 1 2 x) = 0

include c in
lemma push {t : Meter p R} {s : Meter p S} (h : Cal t) (g : Cal s) (x) :
    σ (t (k.T.cochains.d 1 2 x)) =
     s (l.T.cochains.d 1 2 ((k.map l c).C _ x)) := by
  rw [CRep.SHom.d_C]
  exact h.map g c _ _ (fun _ => rfl)

end Key

lemma Cal.int_good {t : Meter p ℤ_[p]} (h : Cal t) : (Key.int p).Good t :=
  fun x => (h.integer _ ((zilC p).d_d_apply 1 _ _ x)).trans (by rw [CochainComplex.cls_d,map_zero])

lemma Cal.rat_good {t : Meter p ℚ_[p]} (h : Cal t) : (Key.rat p).Good t :=
  fun x => (h.rational _ ((qilC p).d_d_apply 1 _ _ x)).trans (by rw [CochainComplex.cls_d,map_zero])

lemma Cal.whole_good {t : Meter p (Λ p)} (h : Cal t) : (Key.whole p).Good t := by
  obtain ⟨_,k⟩ := rational_cal p
  intro x
  refine ev_dense 0 (fun n _ _ => ?_)
  rw [(Key.whole p).push (Key.rat p) (continuous_ev ..) h k,k.rat_good,map_zero]

lemma Cal.red_good {t : Meter p (ZMod p)} (h : Cal t) : (Key.red p).Good t := by
  obtain ⟨_,k⟩ := compact_cal p ℤ_[p]
  intro x
  let e := (Key.int p).map (Key.red p) EB.continuous_rz
  obtain ⟨y,rfl⟩ : x ∈ Set.range (e.C 1) := by
    let c : ZMod p → ℤ_[p] := fun i => i.val
    refine ⟨(⟨c ∘ x, (continuous_of_discreteTopology (f := c)).comp x.continuous⟩ :
      C(Fin 1 → Gp p,ℤ_[p])), ContinuousMap.ext fun g => ?_⟩
    change PadicInt.toZMod ↑(x g).val = _
    rw [map_natCast,ZMod.natCast_zmod_val]
  rw [← (Key.int p).push (Key.red p) EB.continuous_rz k h,k.int_good,map_zero]


structure Bell (p : Nat.Primes) (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] extends Key p R where
  t : Meter p R
  cal : Cal t
  good : toKey.Good t

namespace Bell

variable (k : Bell p R)

lemma exists_trace :
    ∃ f : k.T.H 2 →ₗ[R] R, ∀ x c, f (k.T.cochains.cls 2 x c) = k.t x := by
  let A := k.T.cochains.clsMap 2
  let B : _ →ₗ[R] R := k.t.comp
    (LinearMap.ker (k.T.cochains.d 2 (2+1)).hom).subtype
  have h : LinearMap.ker A ≤ LinearMap.ker B := by
    rintro ⟨x,c⟩ e
    obtain ⟨y,rfl⟩ := (k.T.cochains.cls_eq_zero_iff' 2 1 rfl x c).mp
      ((k.T.cochains.clsMap_apply 2 ⟨x,c⟩).symm.trans e)
    exact k.good y
  let w := A.quotKerEquivOfSurjective (k.T.cochains.clsMap_surjective 2)
  refine ⟨((LinearMap.ker A).liftQ B h).comp w.symm.toLinearMap, fun x c => ?_⟩
  have e : k.T.cochains.cls 2 x c = w ((LinearMap.ker A).mkQ ⟨x,c⟩) :=
    (k.T.cochains.clsMap_apply 2 ⟨x,c⟩).symm
  rw [e,LinearMap.comp_apply,LinearEquiv.coe_coe,w.symm_apply_apply]
  rfl


def trace : k.T.H 2 →ₗ[R] R := k.exists_trace.choose

lemma reads (x c) : k.trace (k.T.cochains.cls 2 x c) = k.t x :=
  k.exists_trace.choose_spec ..

lemma onto [T2Space R] : Surjective k.trace := by
  obtain ⟨s,hs⟩ := compact_cal p ℤ_[p]
  obtain ⟨x,c,e⟩ := (zilC p).exists_cls 2 ((tateZ.inv p (ear p)).symm 1)
  let f := (Key.int p).map k.toKey k.cont
  let y := f.H 2 ((Key.int p).T.cochains.cls 2 x c)
  have a : s x = 1 := (hs.integer x c).trans (by rw [e,LinearEquiv.apply_symm_apply])
  have b : k.trace y = 1 := by
    dsimp only [y]; rw [f.H_cls,k.reads]
    exact (hs.map k.cal k.cont x _ (fun _ => rfl)).symm.trans (by rw [a,map_one])
  exact fun r => ⟨r • y, by rw [map_smul,b,smul_eq_mul,mul_one]⟩

def red (p : Nat.Primes) : Bell p (ZMod p) :=
  let h := (compact_cal p (ZMod p)).choose_spec
  ⟨Key.red p,_,h,h.red_good⟩

def whole (p : Nat.Primes) : Bell p (Λ p) :=
  letI := Brand.compact p
  let h := (compact_cal p (Λ p)).choose_spec
  ⟨Key.whole p,_,h,h.whole_good⟩

def int (p : Nat.Primes) : Bell p ℤ_[p] :=
  let h := (compact_cal p ℤ_[p]).choose_spec
  ⟨Key.int p,_,h,h.int_good⟩

def rat (p : Nat.Primes) : Bell p ℚ_[p] :=
  let h := (rational_cal p).choose_spec
  ⟨Key.rat p,_,h,h.rat_good⟩


lemma trace_rat (x) : (rat p).trace x = tateQ.inv p (ear p) x := by
  obtain ⟨y,c,rfl⟩ := (rat p).T.cochains.exists_cls 2 x
  exact ((rat p).reads y c).trans ((rat p).cal.rational y c)

lemma trace_int (x) : (int p).trace x = tateZ.inv p (ear p) x := by
  obtain ⟨y,c,rfl⟩ := (int p).T.cochains.exists_cls 2 x
  exact ((int p).reads y c).trans ((int p).cal.integer y c)

end Bell

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
