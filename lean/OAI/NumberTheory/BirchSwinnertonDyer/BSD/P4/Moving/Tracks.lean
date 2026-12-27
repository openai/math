module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Chimes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatchSignal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.StripTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Zoom

/-!
# Comparing frames in completion

At each phase-axis completion the patch witness can be read
using the strip coordinates. So the movement formula for normalized
witnesses gives the exact day identity in these frames.
Here we use this for a single axis with short legs, one
letter, and a jet row.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Limits Rigid Across
open scoped SharedCat.Cut
open Bead (Spec)

universe u
variable {I : Type} [Finite I] {p : Nat.Primes}

section

variable {C : Type} [Preorder C]
  {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {P : Type*} [Category* P] [Preadditive P] {F G : T ⥤ C ⥤ Obj P}
  {N : Net I T} {i : I}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {u : Skylight N F} {v : Skylight N G}
  {B : Grid I N.P ι}
  {η : Splice u v B} (w : η.Strip i)
  (r : Obj P ⥤ AddCommGrpCat.{u})
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
  {k : I → ℕ}

def pigment (x : test G r) (a) :=
  w.π r a ((test G r).toComp (N.c i) x)

private def Evident {Z : Space C T} (E : Space.Win N Z) (i : I)
    (B : Grid I N.P ι) (k : I → ℕ) (x z : ι → Z.compAt (N.c i)) : Prop :=
  ∀ b y (m : ι → N.P.A), (∀ a, N.P.incl (m a) = N.P.incl y * (B i).val b a) →
    (E.w i).act y (x b) = (Z.compAt (N.c i)).shift (N.cost k) (∑ a, (E.w i).act (m a) (z a))

private lemma pigment_rule (hk : B.Clears k) (x : test G r) :
    Evident (u.test r) i B k
      (batch ((test F r).toComp (N.c i)).toAddMonoidHom (η.testOut k hk r x))
      (pigment w r x) := by
  intro b y m e
  refine Eq.trans ?_ (w.out_formula r k hk b y m e ((test G r).toComp (N.c i) x))
  exact congrArg (((u.test r).w i).act y)
    ((testMap (η.out k hk b) r).compAt_toComp (N.c i) x).symm

end
section

variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {P : Type*} [Category.{u} P] [Preadditive P] {F G : Sh I T (Obj P)}
  {n : ℕ} {d : I → Cut T} {i : I}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {u : Skylight ⟨phasePeriod p n,d⟩ F} {v : Skylight ⟨phasePeriod p n,d⟩ G}
  {B : Grid I (phasePeriod p n) ι}
  {η : Splice u v B} (w : η.Strip i)
  (r : Obj P ⥤ AddCommGrpCat.{u})
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
  {k : I → ℕ}

local notation "N" => Net.mk (phasePeriod p n) d
local notation "W" => u.sheenDesk i r
local notation "X" => test F r

omit [Finite I] in
private lemma jaw {Z : Space (Chart I) T} (e : Space.Win (Net.mk (phasePeriod p n) d) Z) (i : I) :
    (e.desk i).act = (e.w i).act := rfl

omit [Finite I] in
private lemma polish (a : (phasePeriod p n).A) :
    (W).act (CA.simple a) = ((u.test r).w i).act a :=
  (u.sheenDesk_simple i r a).trans (DFunLike.congr_fun (jaw (u.test r) i) a)

private lemma joins_matrix {Z : Space (Chart I) T} (E : Space.Win (N) Z)
    (D : Space.Desk (Z.compAt ((N).c i)) ((N).c i) (smooth p n))
    (ok : ∀ a, D.act (CA.simple a) = (E.w i).act a)
    (hk : B.Clears k) (x z : ι → Z.compAt ((N).c i))
    (h : Evident E i B k x z) :
    D.spindle.Joins ((B i).val.map CL.simple) x
      ((Z.compAt ((N).c i)).advance ((N).cost k) z) := by
  let y := (phasePeriod p n).z ^ (k i)
  let m := (hk i).integral
  have e (b a) : (phasePeriod p n).incl (m b a) =
      (phasePeriod p n).incl y * (B i).val b a := by
    rw [show y = _ from rfl,map_pow]
    exact (hk i b a).incl_integral
  have unit : IsUnit (CL.ι (CA.simple y)) := by
    unfold y
    rw [map_pow,map_pow]
    exact CL.z_unit.pow _
  have mon : CL.ι (CA.simple y) • (B i).val.map CL.simple =
      (m.map CA.simple).map CL.ι := by
    ext b a : 1
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,Matrix.map_apply]
    change (smooth p n).incl _ * _ = (smooth p n).incl _
    rw [← smooth_incl,← smooth_incl,e,map_mul]
  refine (D.spindle.joins_scaled unit _ mon).mpr ?_
  refine Eq.trans ?_ (Space.drive_advance D.act _ _ _)
  funext b
  change D.act (CA.simple y) (x b) =
    ((Z.compAt ((N).c i)).shift ((N).cost k)) (∑ a, D.act (CA.simple (m b a)) (z a))
  rw [ok,h b y (m b) (e b)]
  congr 1
  exact Finset.sum_congr rfl fun a _ => DFunLike.congr_fun (ok (m b a)).symm _

private lemma joins_strip (hk : B.Clears k) (x : test G r) :
    (W).spindle.Joins ((B i).val.map CL.simple)
      (batch ((X).toComp ((N).c i)).toAddMonoidHom (η.testOut k hk r x))
      (((X).compAt ((N).c i)).advance ((N).cost k) (pigment w r x)) := by
  exact joins_matrix (u.test r) _ (polish r) hk _ _ (pigment_rule w r hk x)

variable {V : Net I T} (b : (Net.mk (phasePeriod p n) d).Buffer V)

def flash (hk : B.Clears k) (x : test G r) (η : Splice u v B) (i : I) :=
  batch ((X).toComp (d i)).toAddMonoidHom (η.score b r hk x)

lemma shown_flash (hk : B.Clears k) (x : test G r)
    (R : Rotation p n ι) (e : (B i).val = R.grid.val)
    (h : ∃ k' : ℕ, V.cost k ≤ k' • d i) :
    ((W).beam h).Shown R (flash r b hk x η i)
      (tuned R (W).spindle.a (pigment w r x)) := by
  rw [Spindle.BeamShift.shown_iff,tuned_drive,flash,Splice.score_out,Space.batch_advance,← e]
  change (W).spindle.Joins _ _ (((X).compAt (d i)).advance (V.cost k) _)
  have m := (W).joins_shift (joins_strip w r hk x) (Cut.diff (b.cost k))
  rw [← Space.advance_add, Cut.diff_add] at m
  exact m

end
variable {R : Realization} [R.World] [LinearOrder I] (S : Sense R p I) (i : I)

def band (s : Spec) : Cut Leg := ⟨s.leg,s.leg_pos.le⟩

open LegTwist

abbrev cuts (p : Nat.Primes) (i : I) (s : Spec) : List (Cut (STw p I)) :=
  [legCut i (band s)]

variable (L : Letter) (c : ℝ) (s : Spec)

omit [Finite I] [LinearOrder I] in
lemma axes : (Wrd.ins L i c).axes ⊆ {i} := by simp

def facet := (S.eta (Wrd.ins L i c)).strip i (S.unary_basis _ _ (axes i L c))

abbrev waft (u : L.ι → Brume p) : S.slot (Wrd.ins L i c) (cuts p i s) ⟶ S.slot 1 (cuts p i s) :=
  S.waft _ none (axes i L c) (S.moored_leg i (band s)) u

section
variable (r : Obj S.P ⥤ AddCommGrpCat.{0})
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

def drain (x : Wrd I) := testNat (QSlot.π (S.X x) (cuts p i s)) r

abbrev tank (x : Wrd I) := (test (S.X x) r).compAt (S.net.c i)

abbrev pump (x : Wrd I) := (test (S.X x) r).toComp (S.net.c i)

abbrev pipe (x : Wrd I) := S.legπ x r i (band s)

abbrev motor : Engine (CA p S.n) (tank S i r 1) :=
  ((S.sky 1).sheenDesk i r).spindle.a

abbrev dab := pigment (facet S i L c) r
abbrev swish (x) := tuned (L.rotation p S.n c) (motor S i r) (dab S i L c r x)

local notation "w" => Wrd.ins L i c
local notation "a" => motor S i r

omit [PreservesFiniteColimits r] [r.Additive] in
lemma drain_pipe (x : Wrd I) (v) : drain S i s r x v = pipe S i s r x (pump S i r x v) :=
  (winπ_toComp ..).symm

lemma motor_simple (z) (x) :
    a (CA.simple z) x = (((S.sky 1).test r).w i).act z x :=
  DFunLike.congr_fun (polish (u := S.sky 1) (i := i) r z) x

lemma near_zero (x) :
    Near a s x 0 ↔ ∃ y, (((S.sky 1).test r).w i).act (Leg.xiA p S.n s.leg) y = x := by
  rw [Near.zero]
  change (∃ y, a (CA.simple (Leg.xiA p S.n s.leg)) y = x) ↔ _
  simp_rw [motor_simple]

lemma pipe_zero (x) : pipe S i s r 1 x = 0 ↔ Near a s x 0 :=
  (S.legπ_eq_zero_iff 1 r i (band s) x).trans (near_zero S i s r x).symm

lemma pipe_eq (x y) : pipe S i s r 1 x = pipe S i s r 1 y ↔ Near a s x y := by
  rw [← sub_eq_zero,← map_sub,pipe_zero,Near.sub]

local notation "M" => (S.moored_leg i (band s))

lemma pipe_simple (u) (x) :
    pipe S i s r 1 (a (CA.simple (Brume.red p S.n u)) x) =
      testNat (S.brume 1 M u).coeHom r (pipe S i s r 1 x) := by
  rw [motor_simple]
  exact Skylight.winπ_act (S.sky 1) r ((M).live 1) (Brume.red p S.n u) x

omit [r.Additive] in
lemma pipe_dab (j) (x) :
    pipe S i s r 1 (dab S i L c r x j) =
      testNat (((facet S i L c).parts _ ((M).live 1) ((M).live (w))).π j) r (drain S i s r (w) x) := by
  rw [drain_pipe]
  exact (facet S i L c).winπ_π r ((M).live 1) ((M).live (w)) j (pump S i r (w) x)

/-- The matrix of echoes, in normalized coordinates. In completion,
evaluated on elements coming from the top term. -/
def struck (key : L.ι → Common.Hodge.AInf p) (x) :=
  ∑ j, a (echo S.n s (key j)) (swish S i L c r x j)

lemma drain_waft {u : L.ι → Brume p} {key}
    (hu : Chimes s (L.rotation p S.n c) key (wisps S.n u)) (x) :
    testNat (waft S i L c s u) r (drain S i s r (w) x) =
      pipe S i s r 1 (struck S i L c s r key x) := by
  refine Eq.trans ?_ ((pipe_eq S i s r _ _).mpr (hu.near _ (dab S i L c r x)))
  let row (j : L.ι) := ((facet S i L c).parts _ ((M).live 1) ((M).live (w))).π j
  have e : waft S i L c s u = ∑ j, row j ≫ (S.brume 1 M (u j)).coeHom :=
    S.waft_apply _ none (axes ..) M u
  rw [e,testNat_sum,Space.Map.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [testNat_comp,Space.Map.comp_apply,wisps,pipe_simple,pipe_dab]

end

variable {s S i L c}
open Mask.Test

variable {A : Finset ℝ} {U : R.sat.C} {t : Mask.Test R A U}
  (lit : Ready A S) {d : ℝ}
  (m : t.WMatch (Wrd.ins L i c) (Wrd.ins L i d))
  (r : Obj (Probe.SliceR U) ⥤ AddCommGrpCat.{0})
  [PreservesFiniteLimits (Fr U S ⋙ r)]
  [PreservesFiniteColimits (Fr U S ⋙ r)] [(Fr U S ⋙ r).Additive]
  (j : Chart I) {x y : STw p I} (h : t.OMatch S x y)
  {s' : Spec} (fits : Fits t.band.slope s s')

local notation "filt" => Fr U S ⋙ r
local notation "src" => Wrd.ins L i c
local notation "tgt" => Wrd.ins L i d
local notation "up" => peak r (signal t S lit m) j h
local notation "top" => summit r (sun t S lit) j h (Sunrise.tall (sunrise t S lit) i)
local notation "wheel" => motor S i (filt)

omit [(Fr U S ⋙ r).Additive] in
lemma flash_peak {k} (hk : (S.basis src).Clears k) (hk' : (S.basis tgt).Clears k) (z) :
    flash (filt) (canopy_buffer S) hk' (up z) (S.eta tgt) i =
      batch (summit r (sun t S lit) j ((t.canopy_shift S).cost h k)
        ((t.sunrise S lit).tall i))
        (flash (filt) (canopy_buffer S) hk z (S.eta src) i) := by
  rw [flash,flash,← (t.sunrise S lit).toComp_batch]
  apply congrArg
  funext a
  exact (peak_testMap r (signal t S lit m) j h (sun t S lit)
    ((t.canopy_shift S).cost h k)
    ((S.eta src).etch (canopy_buffer S) hk a)
    ((S.eta tgt).etch (canopy_buffer S) hk' a)
    rfl rfl (t.signal_etches S lit m k hk hk' a h
      ((t.canopy_shift S).cost h k) le_rfl le_rfl).symm z).symm

omit [Finite I] [R.World] [LinearOrder I] in
private lemma rot (c : ℝ) :
    (S.basis (Wrd.ins L i c) i).val = (L.rotation p S.n c).grid.val := by
  rw [basis_val,WW.rotation_ins]

variable [Subsingleton I] (hs : After s c) (ht : After s' d)

include fits hs ht

lemma swish_peak (z k) {D : Day p} (ok : Clear D s') (ok' : D.Clear d)
    (rr : D.Ringing s'.lo s'.hi) :
    D.panel wheel (swish S i L d (filt) (up z) k) =
    D.panel wheel (top (swish S i L c (filt) z k)) := by
  obtain ⟨f,u⟩ := (S.basis src).clear
  obtain ⟨g,v⟩ := (S.basis tgt).clear
  have bnd : ∃ n : ℕ, (canopy S).cost (f ⊔ g) ≤ n • S.net.c i := by
    let := Fintype.ofFinite I
    rw [Net.cost_eq, show Finset.univ = {i} by ext; simp [Subsingleton.elim _ i],
      Net.subcost_singleton]
    exact (canopy_buffer S).bounded_mul ..
  have us := u.mono (le_sup_left (b := g))
  have vt := v.mono (le_sup_right (a := f))
  refine fits.witness (L := L) (f := top) (z := swish S i L c (filt) z)
    (z' := swish S i L d (filt) (up z)) hs ht
    ((t.sunrise S lit).paired r i j h ((t.canopy_shift S).cost h _) bnd rfl rfl)
    (shown_flash (facet S i L c) (filt) (canopy_buffer S) us z _ (rot c) bnd)
    ?_ ok ok' rr k
  erw [← flash_peak lit m r j h us vt z]
  exact shown_flash (facet S i L d) (filt) (canopy_buffer S) vt (up z) _ (rot d) bnd

/-- Exact day identity after applying the matrix. -/
lemma struck_peak (z key) {D : Day p} (ok : Clear D s') (ok' : D.Clear d)
    (rr : D.Ringing s'.lo s'.hi) :
    D.panel wheel (top (struck S i L c s (filt) key z)) =
    D.panel wheel (struck S i L d s' (filt) key (up z)) := by
  have l : Rigid.Lit wheel top t.band.slope := (t.sunrise S lit).summit_lit ..
  rw [struck,struck,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fits.echo_move l ok rr,Day.panel_comm,Day.panel_comm,
    swish_peak lit m r j h fits hs ht z k ok ok' rr]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
