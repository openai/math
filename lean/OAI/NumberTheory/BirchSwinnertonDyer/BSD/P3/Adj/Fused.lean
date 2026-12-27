module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Contact

/-!
# Contact interface

With stamps and cross commutation, get pressure for use with the
common estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker Common.Hodge
open scoped NNReal
attribute [-simp] End.one_def End.mul_def
-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}

variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {x y : I} (xy : Twins x y) {E : Cut Seam}

local notation "Op" => TowerEnd X (pairAxes p x y)
local notation "wire" => S.wire p xy.ne
variable {L H : WindowActions p (TowerEnd X (pairAxes p x y))}

/-- Stamp at a paired wire. -/
def Primed (k : I) (L : WindowActions p Op) : Prop :=
  ∀ {E : Cut Seam} (hE : E.val.Compact) (s : ℝ≥0) (d : T) (t : ℝ≥0),
    QSlot.Killed (QSlot X (contactCuts p x y E s)) (window p k t) →
      (L.map (wire hE s d)).Stamp 1 t

/-- Fused pair: supplies engines as well as stamps. -/
structure Fused (L H : WindowActions p Op) : Prop extends Weld S xy L H where
  kill : (p : Op) = 0
  left : Primed S xy x L
  right : Primed S xy y H

open TowerEnd

omit [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] in
private lemma primed [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} (S : Sounder X Q c) {x y : I} (xy : Twins x y)
    {k : I} {M : WindowActions p (TowerEnd X [window p k 1])}
    (hk : [(window p k 1 : Cut T)] ⊆ pairAxes p x y)
    (h : M.TowerStamp 1 Q) :
    Primed S xy k (M.map (widen hk)) := by
  intro E hE s d t kill
  exact (h.stamp _ ((S.live_contact p xy.ne hE s).subset hk) _ kill).map
    (S.sample _ (S.regular_contact p xy.ne E s) d)

lemma joint_pair
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {x y : I}
    {M : WindowActions p (TowerEnd X [window p x 1])}
    {N : WindowActions p (TowerEnd X [window p y 1])}
    (lm : M.Laws) (ln : N.Laws)
    (comm : ∀ k l, Comm (M.eval k) (N.eval l)) :
    (M.map (pairL X p x y)).Joint (N.map (pairR X p x y)) := by
  refine ⟨lm.map _,ln.map _,fun k l => ?_⟩
  rw [WindowActions.map_eval,WindowActions.map_eval]
  exact (comm_iff_append ..).mp (comm k l)

lemma fused
    {M : WindowActions p (TowerEnd X [window p x 1])}
    {N : WindowActions p (TowerEnd X [window p y 1])}
    (lm : M.Laws) (ln : N.Laws)
    (tm : M.TowerStamp 1 Q) (tn : N.TowerStamp 1 Q)
    (comm : ∀ k l, Comm (M.eval k) (N.eval l))
    (ink : ∀ o, Nonempty (InkPair (M.map (pairL X p x y)) (N.map (pairR X p x y)) o)) :
    Fused S xy (M.map (pairL X p x y)) (N.map (pairR X p x y)) where
  joint := joint_pair lm ln comm
  ink := ink
  clean := S.cleanContact p xy
  shift := S.shiftContact xy lm ln tm tn
  kill := by simpa using congrArg (pairL X p x y) tm.killed
  left := primed S xy _ tm
  right := primed S xy _ tn

lemma kill_left
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {x y : I} {E : Cut Seam}
    (s : ℝ≥0) (t : ℝ≥0) (h : s ≤ t) :
    QSlot.Killed (QSlot X (contactCuts p x y E s)) (window p x t) :=
  (QSlot.killed X (by simp [contactCuts])).mono ((window p x).monotone' h)

variable {B : ℝ}

omit [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] in
lemma kill_right [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} (S : Sounder X Q c) {x y : I} (xy : Twins x y) {E : Cut Seam} {B : ℝ}
    (s t : ℝ≥0) (hb : Bounded E.val B) {τ : ℝ}
    (hτ : ∀ u, 0 < E.val u → u.t ≤ τ)
    (h : Real.exp τ * (s+2*B) ≤ t) :
    QSlot.Killed (QSlot X (contactCuts p x y E s)) (window p y t) :=
  S.frame.killed_pair S.sheaf (rule_window p s t E (Real.exp_pos _).le hb.pos.le
    (fun u hu => Real.exp_le_exp.mpr (hτ u hu)) hb.thick h xy.ne)

def roof (hb : 1 ≤ B) (s : ℝ≥0) : ℝ≥0 :=
  ⟨cover B s, zero_le_one.trans (one_le_cover hb s)⟩

include S xy in
lemma kill_cover (s : ℝ≥0) (hb : Bounded E.val B) (k : I) :
    QSlot.Killed (QSlot X (contactCuts p x y E s)) (window p k (roof hb.one s)) := by
  rcases xy.cases k with rfl|rfl
  · exact kill_left _ _ (cover_single hb.one s)
  · exact kill_right S xy _ _ hb hb.top (cover_pair hb.one s)

variable {R : Type*} [Ring R]

lemma phi_teich (a : TiltInt p) (j : ℤ) :
    (AInf.phi^j) (AInf.teich a) = AInf.teich ((TiltInt.phi^j) a) :=
  (ringAut_intertwine _ _ _ (fun _ => (AInf.phi_teich _).symm) ..).symm

lemma wave_le (p : Nat.Primes) {t : ℝ} (h : t ≤ Phase.period p) :
    Real.exp t ≤ p.val := by
  have := Real.exp_le_exp.mpr h
  rwa [Phase.period,Real.exp_log (by exact_mod_cast p.prop.pos)] at this

variable {K : Level} {g : GQ}

lemma color_base {g' : GQ} (h : K.res g' = K.res g) {z : Qbar} (hz : Whole K z) :
    g'⁻¹ (g z) = z := by
  simp [← hz.agree h]

open TopologicalSpace

lemma reads_stamp {W : WindowActions p R} {e : R} (laws : W.Laws)
    {D : ℝ≥0} (stamp : W.Stamp 1 D) {U : Clopens (PhasePlace p)}
    (h : W.place U * e = e) (color : ∀ w ∈ U, K.res w.transport = K.res g) :
    Reads W e D K g W.t where
  kill := by simpa using stamp.killed
  depth a ha := by
    have d := stamp.depth a (Set.Ico 0 (Phase.period p)) (fun t ht => le_trans (WithTop.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (wave_le p ht.2.le) D.coe_nonneg)) ha)
    rw [laws.time_range,mul_one] at d
    rw [d,zero_mul]
  fires_sharp {z} hz a ha j := by
    intro o V _ _ I J d hi hj leap
    have eq (w) (hw : w ∈ U) : w.read (g z) = (TiltInt.sharp a).val := by
      rw [PhasePlace.read_apply,color_base (color w hw) hz,ha]; rfl
    have jmp := (stamp.jump (pInt_of_integer (hz.action g).int) eq (sharp_pFlat p)
      hi hj leap).mul e
    rw [jumpFactor_one,map_one,one_mul,mul_assoc,h,phi_teich] at jmp
    exact jmp

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
