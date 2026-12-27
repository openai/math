module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetPuff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Rungs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReelCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Recite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pulse

/-!
# Phase evaluation on a leg slot

A brume coefficient acts on the leg-cut slot through its rational
leg jets at phases with positive clock. The clock-zero exception
is harmless: restricting to positive clocks acts by the identity
already, by almost everywhere equality on the sensor.

Consequently:

* the binomial product for a frequency range, raised to the jet
  thickness, annihilates the slot when the range contains the leg
  frequencies on the positive-clock part;
* to compute a de Rham leg column (with denominator cleared), one
  can use a phase column matching its jets on the same part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open P3 Sense Local Pin Surf SharedCat P2 LegTwist Disk
open Common.Hodge _root_.CategoryTheory CategoryTheory _root_.MeasureTheory MeasureTheory

variable {p : Nat.Primes}

namespace Vapor

/-- Comparison needed between brume coefficients. -/
def MatchesPos (a b : ℝ) (τ : ℕ) (v w : Brume p) : Prop :=
  ∀ θ : Phase p, 0 < θ.time → ∀ i (hi : i ∈ freqs p a b θ),
    eval θ i hi (of p a b τ v) = eval θ i hi (of p a b τ w)

variable {a b : ℝ} {τ q : ℕ}

/-- Allow empty interval, regardless of its endpoints. -/
def Inside (p : Nat.Primes) (a b : ℝ) (q : ℕ) : Prop :=
  Set.Ico a b ⊆ Set.Ico 0 (Local.grid p q)

lemma Inside.freqs {θ : Phase p} (h : Inside p a b q)
    (pos : 0 < θ.time) {i} (hi : i ∈ freqs p a b θ) :
    i ∈ Finset.Ico 1 (rindex q) :=
  freqs_grid pos le_rfl le_rfl ((mem_freqs θ).mpr (h ((mem_freqs θ).mp hi)))

lemma ladder_matches (h : Inside p a b q) (τ) :
    MatchesPos a b τ (Brume.ofMist p (ladder p q ^ τ)) 0 := by
  intro θ pos i hi
  rw [eval_of,map_zero,map_zero,Brume.eval_ofMist,SimpleFunc.coe_pow,Pi.pow_apply]
  obtain ⟨c,e⟩ := xiProd_dvd_ladder p q θ
  rw [e,mul_pow,map_mul,legJ_xiProd_pow p τ (h.freqs pos hi),zero_mul]

variable {A : Primary}

def Align (A : Primary) (τ q : ℕ) (d : A.dR p) (x : A.obj.ι → AInf p) : Prop :=
  ∀ k : ℤ, 1 ≤ k → k < q + 1 →
    algebraMap (BDRPlus p) (Jet p τ) ∘ legPlus p k ∘ x =
      algebraMap (BDRPlus p) (Jet p τ) ∘
        (A.obj.localRep p).jet k ((A.obj.localRep p).frame (q+1)) d

def glint (t : AInf p) : Brume p :=
  Brume.ofMist p (SimpleFunc.const _ t)

lemma col_matches {d : A.dR p} {x u}
    (h : Inside p a b q)
    (align : Align A τ q d x)
    {D : ℕ}
    (rep : RepCol A a b τ (Local.grid p q) (D • d) u) (j) :
    MatchesPos a b τ (D • glint (x j)) (u j) := by
  intro θ pos i hi
  rw [map_nsmul, map_nsmul,eval_of,glint,Brume.eval_ofMist,rep,map_nsmul,
    Matrix.smul_apply,map_nsmul]
  apply congrArg (D • ·)
  have idx := Finset.mem_Ico.mp (h.freqs pos hi)
  have t := congrFun (align i idx.1 (by simpa [rindex] using idx.2)) j
  have e := eval_col A a b τ (Local.grid p q) d θ i hi
  rw [freq_rindex p q pos,rindex,Nat.cast_add,Nat.cast_one] at e
  exact t.trans (congrArg (fun m => m j ()) e.symm)

def sun (p : Nat.Primes) : Brume p :=
  Brume.ofMist p (SimpleFunc.piecewise {θ | 0 < θ.time}
    (measurableSet_lt measurable_const Phase.measurable_time) 1 0)

lemma sun_eval (θ : Phase p) :
    Brume.eval θ (sun p) = if 0 < θ.time then 1 else 0 := by
  simp [sun,Set.piecewise]

lemma MatchesPos.sun_mul {v w : Brume p} (h : MatchesPos a b τ v w) :
    of p a b τ (sun p * v) = of p a b τ (sun p * w) := by
  refine Vapor.ext fun θ i hi => ?_
  rw [map_mul,map_mul,map_mul,map_mul]
  by_cases pos : 0 < θ.time
  · rw [h θ pos i hi]
  · rw [eval_of,sun_eval,ite_eq_right pos,map_zero,zero_mul,zero_mul]

end Vapor

namespace Sense
open Vapor

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {x : I} (S : Sense R p I) {ps : List (Cut (STw p I))}
variable {a b : ℝ} {τ q : ℕ} {hab : a ≤ b}
variable (hk : S.Killed ps (legCut x (τ • Leg.strip hab)))

lemma brume_sun (w : Wrd I) (m : S.Moored ps x) :
    S.brume w m (sun p) = 1 := by
  rw [← map_one (S.brume w m)]
  change S.lather w m (Brume.red _ _ _) = S.lather w m (Brume.red _ _ _)
  apply lather_ae
  filter_upwards [ae_time_pos p] with θ h
  rw [Brume.red_apply,Brume.red_apply,map_one,sun_eval,ite_eq_left h]

lemma brume_match (w : Wrd I) {u v : Brume p} (h : MatchesPos a b τ u v) :
    S.brume w hk.moored_leg u = S.brume w hk.moored_leg v := by
  have t := S.brume_eq_of_vapor w hk.moored_leg (hk w) h.sun_mul
  rwa [map_mul,map_mul,brume_sun,one_mul,one_mul] at t

lemma brume_glint (w : Wrd I) (m : S.Moored ps x) (t : AInf p) :
    S.brume w m (glint t) =
      S.lather w m (SimpleFunc.const _ (WInt.map p S.n t)) := by
  refine congrArg (S.lather w m) (show Brume.red _ _ (glint t) = _ from ?_)
  exact SimpleFunc.ext (by simp [glint,Mist.red_apply])

lemma brume_ladder (w : Wrd I) (h : Inside p a b q) :
    S.brume w hk.moored_leg (Brume.ofMist p (ladder p q ^ τ)) = 0 :=
  (S.brume_match hk w (ladder_matches h τ)).trans (map_zero _)

/-- Cleared de Rham column on the leg slot equals the multiple of
the aligned white column. -/
lemma leg_glint (A : Primary) {d : A.dR p} {v u}
    (h : Inside p a b q) (align : Align A τ q d v) {D : ℕ}
    (rep : RepCol A a b τ (Local.grid p q) (D • d) u) :
    D • S.feather A (Local.grid p q) hk.moored_leg
        (fun j => SimpleFunc.const _ (WInt.map p S.n (v j))) =
      S.puff (A.printAt x (Local.grid p q)) none (by simp) hk.moored_leg u := by
  refine (S.plume A (Local.grid p q) hk.moored_leg).π_ext fun j => ?_
  rw [Preadditive.nsmul_comp,feather_π,← brume_glint]
  refine (map_nsmul (S.brume 1 hk.moored_leg) D (glint (v j))).symm.trans ?_
  exact (S.brume_match hk 1 (col_matches h align rep j)).trans
    (S.puff_π (A.printAt x (Local.grid p q)) none (by simp) hk.moored_leg u j).symm

end Sense

namespace Pin
open Landing

lemma fugue_ladder {C : Type*} [Category* C] [Preadditive C]
    {X : C} (ρ : Mist p →+* End X) (q τ : ℕ) :
    fugue p (fun k => ρ (Mist.z p ^ k)) q τ = ρ (ladder p q ^ τ) := by
  rw [fugue,map_pow]
  refine congrArg (fun z : X ⟶ X => Adic.iter z τ) ?_
  induction q with
  | zero => rw [ann,ladder,map_one]; rfl
  | succ q ih =>
    rw [ann,ladder,map_mul,ih,rung,map_sub,map_natCast,← nsmul_one]
    rfl

namespace Tape

variable {α I : Type} {R : Realization} [R.World] {bu : Log.Budget α}
variable {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I] {s : Sonde R bu B}
variable {ps : List (Cut (STw s.p I))} {t : STw s.p I}
variable {w : Wrd I} {x : I} {X : R.sat.RAb}

def radioMist (r : Tape s ((s.sense.slot w ps).obj t) X)
    (m : s.sense.Moored ps x) : Mist s.p →+* End X where
  toFun v := r.run r ((s.sense.brume w m (Brume.ofMist s.p v)).app t)
  map_zero' := by rw [map_zero,map_zero]; exact r.run_zero _
  map_one' := by rw [map_one,map_one]; exact r.run_id
  map_add' _ _ := by rw [map_add,map_add]; exact r.run_add ..
  map_mul' _ _ := by rw [map_mul,map_mul]; exact r.run_comp ..

end Tape
end Pin
end BSD.P4

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4 Pin LegTwist

variable {C : Context} (b : Cabin C) (D : Sheet C) (a : Spokes)
variable (w : Wrd Unit) (p : Nat.Primes) (L : Cut Leg)

abbrev yoke := legCut (b.dock a) L :: b.pitches p a

abbrev cleat (c : Ceiling) : Beat b.I p :=
  ⟨b.timbre a.root w, b.yoke a p L, plain (b.chord p D a c)⟩

abbrev Cuff (c : Ceiling) (Y) :=
  Album b.W () p (b.cleat D a w p L c) Y

lemma killed_yoke (n) :
    (b.radio p n).Killed (b.yoke a p L) (legCut (b.dock a) L) :=
  (b.radio p n).killed List.mem_cons_self

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
