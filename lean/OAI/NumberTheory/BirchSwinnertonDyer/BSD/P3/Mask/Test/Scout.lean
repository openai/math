module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatchOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mat

/-!
# Motion on the sensor scalar

A sensor has refined poles. We construct motion across pairs of
ordinary twists within this refined scalar system by the agreement
and reduction transactions. We apply this construction both to
the full pool and to a smaller block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Log Probe P2 P3 P4 SharedCat _root_.CategoryTheory CategoryTheory Limits

namespace P3.Mask.Test
open Timepiece.Two SliceR QSlot

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)

abbrev rays (p : Nat.Primes) (I : Type) := (atlas (RefinedPole p)).rays I Seam

abbrev ord := S.B.ord
abbrev Ready (A : Finset ℝ) (S : Sense R p I) := Lit A (ord S).k

variable (lit : Ready A S)

variable (U) in
abbrev Fr := R.gaugeOverObj U (p.val ^ S.n) S.support

abbrev ordMatch := t.TMatch (ord S).k

def RMatch (x y : SBase p I) : Prop :=
  ∃ a b, t.ordMatch S a b ∧ SBase.ofOrd p a = x ∧ SBase.ofOrd p b = y

section
omit [R.World] [LinearOrder I]

omit [Finite I] in
@[simp]
lemma rmatch_ofOrd (a b) :
    t.RMatch S (SBase.ofOrd p a) (SBase.ofOrd p b) ↔ t.ordMatch S a b := by
  simp [RMatch,(SBase.ofOrd_injective p).eq_iff]


omit [Finite I] in
lemma shape_refined : Shape t.band.slope (t.RMatch S) := by
  refine ⟨t.band.hi_le,?_⟩
  rintro _ _ ⟨a,b,h,rfl,rfl⟩ x y k
  exact ⟨a+x,b+y,h.add_inc k,map_add _ _ _,map_add _ _ _⟩

lemma rstable : StableMatch (rays p I) (t.RMatch S) :=
  fun _ _ h => (t.shape_refined S).bump h

omit [Finite I] in
lemma refines_r {s : Test R A U} (h : s.band.Refines t.band) :
    ∀ x y, t.RMatch S x y → s.RMatch S x y := by
  rintro _ _ ⟨a,b,m,rfl,rfl⟩
  exact ⟨a,b,TMatch.refine h m,rfl,rfl⟩

abbrev wcut (p : Nat.Primes) (i : I) (d : NNReal) : Cut (SBase p I) := window p i d

abbrev watch (p : Nat.Primes) (i : I) (d : NNReal) := [wcut p i d]
abbrev watchOrd (p : Nat.Primes) (i : I) (d : NNReal) :=
  [window (P := Pole) (S := Seam) p i d]

omit [Finite I] in
lemma ofOrd_window (i : I) (d) :
    SBase.ofOrd p (window p i d).val = (wcut p i d).val :=
  SBase.ofOrd_unary p i _

abbrev wcorner (i : I) (d e : NNReal) :=
  Corners (t.RMatch S) (watch p i d) (watch p i e)

omit [Finite I] in
@[simp] lemma wcorner_ofOrd (i : I) (d e) (x y) :
    t.wcorner S i d e (SBase.ofOrd p x) (SBase.ofOrd p y) ↔
      Corners (t.ordMatch S) (watchOrd p i d) (watchOrd p i e) x y := by
  rw [wcorner,watch,watch,watchOrd,watchOrd,Corners.single_iff,Corners.single_iff,
    ← ofOrd_window, ← ofOrd_window i e, ← map_sub,← map_sub,rmatch_ofOrd,rmatch_ofOrd]

end

variable (U) in
def pointIso :
    (RawOver.forget (R.palette (ord S).s) ⋙ R.gauge U 0) ⋙ modulo U (p.val^S.n) ≅
      (R.refine p).point S.B S.n ⋙ R.gaugeOver U (p.val^S.n) S.support :=
  R.gaugeOverComp U (p.val^S.n) (ord S).s


variable (U) in
abbrev pointGate := Channel.change (pointIso U S)

abbrev pointTxn := (R.refine p).pointTxn S.B S.n

abbrev RefinedMotion :=
  Across.One (Across.charts I (Fr U S)) S.mat S.mat (t.RMatch S)

section

omit [LinearOrder I] in
lemma across_refined : Function.Bijective (fun g : t.RefinedMotion S => g.Γ) :=
  let s := S.fplus.isSheaf S.B
  across_sections (t.rstable S) s s.toIsWeak

variable (f : t.OrdinaryMotion (ord S))

abbrev Calibrated (g : t.RefinedMotion S) :=
  (pointGate U S).Tracks (pointTxn S) (pointTxn S) f g.Γ

lemma calibrated : ∃ g, t.Calibrated S f g :=
  (pointGate U S).move_along (pointTxn S) f
    (fun _ _ => (SBase.ofOrd_le_ofOrd ..).mp) (fun _ _ h => h)
    (t.across_refined S).2

def derive : t.RefinedMotion S :=
  (t.calibrated S f).choose

lemma derive_tracks : t.Calibrated S f (t.derive S f) :=
  (t.calibrated S f).choose_spec

end

/-- The refined scalar motion. -/
def refined : t.RefinedMotion S :=
  t.derive S (t.anchor S.B lit)

lemma point_see (x y) (h : t.ordMatch S x y) :
    (pointGate U S).See (pointTxn S) x y
      ((t.anchor S.B lit).app x y h)
      ((t.refined S lit).Γ.app _ _ ((rmatch_ofOrd ..).mpr h)) :=
  t.derive_tracks S _ x y h _

section
variable (l : Ready (pad A) S)

/-- Motion used with all active axes present. -/
def fullMove : t.RefinedMotion S :=
  t.derive S (t.float (ord S) l)

lemma point_full (x y) (h : t.ordMatch S x y) :
    (pointGate U S).See (pointTxn S) x y
      ((t.scalar (ord S) l).app x y h)
      ((t.fullMove S l).Γ.app _ _ ((rmatch_ofOrd ..).mpr h)) :=
  t.derive_tracks S (t.float _ l) x y h _

lemma full_sum {ι : Type*} [Fintype ι] (s : ι → Test R A U)
    (e : t.op = ∑ i, (s i).op) (g : ∀ i, (s i).band.Refines t.band) :
    t.fullMove S l =
      ∑ i, ((s i).fullMove S l).restrict (t.refines_r S (g i)) := by
  apply (t.across_refined S).1
  dsimp only
  rw [Across.Γ_sum]
  apply Across.ext
  rintro _ _ ⟨a,b,h,rfl,rfl⟩
  apply (t.point_full S l a b h).unique
  rw [scalar_sum t _ l s e g,Cross.sum_app,Across.sum_app]
  exact Link.Reads.sum fun i => (s i).point_full _ _ _ _ _

lemma full_refinable : Refinable t.band.slope (t.fullMove S l) := by
  refine ⟨t.shape_refined S, fun ε hε => ?_⟩
  obtain ⟨ι,fin,s,e,g⟩ := t.refine hε
  exact ⟨ι,fin,fun i => (s i).band.slope, fun i => (s i).RMatch S,
    fun i => t.refines_r S (g i).refines, fun i => (s i).fullMove S l,
    fun i => (g i).refines.slope,fun i => (g i).short,
    fun i => (s i).shape_refined S, t.full_sum S l s e (fun i => (g i).refines)⟩

end
end P3.Mask.Test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
