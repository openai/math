module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal NNReal

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [LengthInf A]

/-- The object has finite measured length. -/
def Gauge (Q : C ⥤ A) (X : C) : Prop :=
  elen (Q.obj X) ≠ ⊤

namespace Gauge

variable {Q : C ⥤ A} {X Y Z : C}
variable (hx : Gauge Q X) (hy : Gauge Q Y) (hz : Gauge Q Z)

/-- Measurement, valued in the finite part. -/
def read : LengthInf.Fin A := ⟨Q.obj X, hx⟩

lemma len_read : len hx.read = (elen (Q.obj X)).toReal := rfl

/-- Arrow in the finite part. -/
def map (f : X ⟶ Y) : hx.read ⟶ hy.read :=
  ObjectProperty.homMk (Q.map f)

@[simp] lemma hom_map (f : X ⟶ Y) : (hx.map hy f).hom = Q.map f := rfl

@[simp] lemma map_id : hx.map hx (𝟙 X) = 𝟙 hx.read :=
  ObjectProperty.hom_ext _ (Q.map_id _)

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    hx.map hz (f ≫ g) = hx.map hy f ≫ hy.map hz g :=
  ObjectProperty.hom_ext _ (Q.map_comp ..)

/-- Prefer this simp direction, as the other introduces free hypotheses. -/
@[reassoc (attr := simp)]
lemma map_comp_map (f : X ⟶ Y) (g : Y ⟶ Z) :
    hx.map hy f ≫ hy.map hz g = hx.map hz (f ≫ g) :=
  (map_comp ..).symm

instance isIso_map (f : X ⟶ Y) [IsIso f] : IsIso (hx.map hy f) :=
  ⟨hy.map hx (inv f), by simp, by simp⟩

variable [Abelian C]

section Additive
variable [Q.Additive]

@[simp] lemma map_zero : hx.map hy 0 = 0 :=
  ObjectProperty.hom_ext _ (Q.map_zero ..)

lemma map_add (f g : X ⟶ Y) : hx.map hy (f + g) = hx.map hy f + hx.map hy g :=
  ObjectProperty.hom_ext _ (Q.map_add ..)

def endRing : End X →+* End hx.read where
  toFun := hx.map hx
  map_add' := hx.map_add hx
  map_zero' := hx.map_zero hx
  map_one' := hx.map_id
  map_mul' _ _ := hx.map_comp hx hx _ _

lemma coeHom_endRing (a : End X) :
    (hx.endRing a).coeHom = hx.map hx a.coeHom := rfl

end Additive

instance mono_map [PreservesFiniteLimits Q] (f : X ⟶ Y) [Mono f] :
    Mono (hx.map hy f) := by
  apply (LengthInf.finite A).ι.mono_of_mono_map
  change Mono (Q.map f)
  infer_instance

instance epi_map [PreservesFiniteColimits Q] (f : X ⟶ Y) [Epi f] :
    Epi (hx.map hy f) := by
  apply (LengthInf.finite A).ι.epi_of_epi_map
  change Epi (Q.map f)
  infer_instance

variable [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

lemma exactPair {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) :
    ExactPair (hx.map hy f) (hy.map hz g) :=
  (exactPair_map_iff (LengthInf.finite A).ι).mp (h.map Q)

lemma isSES {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES (hx.map hy f) (hy.map hz g) :=
  (isSES_map_iff (LengthInf.finite A).ι).mp (h.map Q)

end Gauge

end BSD.SharedCat

namespace BSD.P3

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

/-- Exactly two axes. -/
structure Twins {ι : Type*} (i j : ι) : Prop where
  ne : i ≠ j
  cases (k : ι) : k = i ∨ k = j

lemma Twins.symm {ι : Type*} {i j : ι} (h : Twins i j) : Twins j i :=
  ⟨h.ne.symm, fun k => (h.cases k).symm⟩

def windowPole (P : Type*) [AddCommGroup P] [PartialOrder P] [HasOrdinary P]
    (p : Nat.Primes) (s : ℝ≥0) : Cut P :=
  ⟨ordinary P (Pole.window p s),
    by simpa using OrderHomClass.monotone (ordinary P) (OrderHomClass.monotone (Pole.window p) s.coe_nonneg)⟩

lemma window_eq_unary (p : Nat.Primes) (i : I) (s : ℝ≥0) :
    (window p i s : Cut T) = unaryCut i (windowPole P p s) := rfl

abbrev pairAxes (p : Nat.Primes) (i j : I) : List (Cut T) :=
  [window p i 1, window p j 1]

abbrev contactCuts (p : Nat.Primes) (i j : I) (E : Cut Seam) (s : ℝ≥0) : List (Cut T) :=
  [seamCut i j E, window p i s]

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


/-- Hypotheses needed for two-axis contact measurements.
The probe should be exact (additional instance assumptions). -/
structure Sounder (X : Sh I T C) (Q : C ⥤ A) (c : ℝ) : Prop where
  sheaf : ((atlas P).rays I Seam).IsSheaf X
  frame : IsFrame 0 0 FrameRule (RΓ X)
  gauge (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T) :
    Gauge Q ((Γ (QSlot X ps)).obj d)
  cost_window (p : Nat.Primes) {i j : I} (hij : Twins i j)
      (s : ℝ≥0) (d : T) (h : Concentrated (QSlot X [window p i s]) d) :
    (elen (Q.obj ((Γ (QSlot X [window p i s])).obj d))).toReal =
      c * (s * Real.log p.val) * d.width j
  cost_contact (p : Nat.Primes) {i j : I} (hij : Twins i j)
      {E : Cut Seam} (hE : E.val.Compact)
      (s : ℝ≥0) (d : T) (h : Concentrated (QSlot X (contactCuts p i j E s)) d) :
    (elen (Q.obj ((Γ (QSlot X (contactCuts p i j E s))).obj d))).toReal =
      c * (s * Real.log p.val) * mass (rev E.val)

namespace Sounder
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
variable {i j : I}

section
include S

lemma regular (u : Cut T) : QSlot.Regular X [u] :=
  S.frame.regular_single S.sheaf _

lemma regular_contact (p : Nat.Primes) (hij : i ≠ j) (E : Cut Seam) (s : ℝ≥0) :
    QSlot.Regular X (contactCuts (P := P) p i j E s) :=
  S.frame.regular_contact S.sheaf (.seam hij _ (windowPole P p s))

end

abbrev read (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T) : LengthInf.Fin A :=
  (S.gauge ps h d).read

variable [Q.Additive]

attribute [local instance] TowerEnd.add_sections in
def sample (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T) :
    End (QSlot X ps) →+* End (S.read ps h d) :=
  (S.gauge ps h d).endRing.comp <|
    (((evaluation _ _).obj d) ⋙ sections I C).mapEndRingHom _

def listen (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T)
    (ds : List (Cut T)) (hl : QSlot.Live X ds ps) :
    TowerEnd X ds →+* End (S.read ps h d) :=
  (S.sample ps h d).comp (TowerEnd.slot ps hl)

section listen
omit [HasExactColimitsOfShape (Cut ℝ) C]

lemma sample_coeHom
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
    [Q.Additive] (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T)
    (f : End (QSlot X ps)) :
    (S.sample ps h d f).coeHom = (S.gauge ps h d).map _ ((Γmap f.coeHom).app d) := rfl

lemma listen_coeHom
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
    [Q.Additive] (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T) (ds : List (Cut T))
    (hl : QSlot.Live X ds ps)
    (a : TowerEnd X ds) :
    (S.listen ps h d ds hl a).coeHom = (S.gauge ps h d).map _ (TowerEnd.gamma ps hl d a).coeHom := rfl

lemma hom_listen
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
    [Q.Additive] (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T) (ds : List (Cut T))
    (hl : QSlot.Live X ds ps)
    (a : TowerEnd X ds) :
    (S.listen ps h d ds hl a).coeHom.hom = (TowerEnd.probe Q ps hl d a).coeHom := rfl

lemma natural_listen
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
    [Q.Additive] (ps : List (Cut T)) (h : QSlot.Regular X ps) (d : T) (ds : List (Cut T))
    (hl : QSlot.Live X ds ps)
    {d' : T} (f : d ⟶ d') (a : TowerEnd X ds) :
    (S.listen ps h d ds hl a).coeHom ≫
        (S.gauge ps h d).map (S.gauge ps h d') ((Γ (QSlot X ps)).map f) =
      (S.gauge ps h d).map _ ((Γ (QSlot X ps)).map f) ≫ (S.listen ps h d' ds hl a).coeHom := by
  simp only [listen_coeHom, TowerEnd.gamma_coeHom, Gauge.map_comp_map, NatTrans.naturality]

end listen

abbrev contact (p : Nat.Primes) (hij : i ≠ j) (E : Cut Seam) (s : ℝ≥0) (d : T) :=
  S.read (contactCuts p i j E s) (S.regular_contact p hij E s) d

omit [Q.Additive] in
include S in
lemma live_contact (p : Nat.Primes) (hij : i ≠ j) {E : Cut Seam}
    (hE : E.val.Compact) (s : ℝ≥0) :
    QSlot.Live X (pairAxes p i j) (contactCuts p i j E s) := by
  obtain ⟨t, ht⟩ := exists_rule_window (P := P) p s hE hij
  let D := QSlot X (contactCuts p i j E s)
  have G (k : I) (u : ℝ≥0) (hu : QSlot.Killed D (window p k u)) :
      QSlot.Nil D (window p k 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt u
    refine ⟨n, hu.mono ?_⟩
    simpa only [← map_nsmul, nsmul_eq_mul, mul_one] using
      OrderHomClass.monotone (window (P := P) (S := Seam) p k) hn.le
  intro v hv
  simp only [pairAxes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact G i s (QSlot.killed _ (by simp [contactCuts]))
  · exact G j t (S.frame.killed_pair S.sheaf ht)

def wire (p : Nat.Primes) (hij : i ≠ j) {E : Cut Seam}
    (hE : E.val.Compact) (s : ℝ≥0) (d : T) :
    TowerEnd X (pairAxes p i j) →+* End (S.contact p hij E s d) :=
  S.listen _ _ d _ (S.live_contact p hij hE s)

def rank (p : Nat.Primes) (hij : i ≠ j) {E : Cut Seam}
    (hE : E.val.Compact) (s : ℝ≥0) (d : T) (a : TowerEnd X (pairAxes p i j)) : ℝ :=
  rk (S.wire p hij hE s d a).coeHom

def rowRank (p : Nat.Primes) (hij : i ≠ j) {E : Cut Seam}
    (hE : E.val.Compact) (s : ℝ≥0) (d : T)
    {κ : Type*} [Finite κ] (a : κ → TowerEnd X (pairAxes p i j)) : ℝ :=
  rk (Pi.lift fun k => (S.wire p hij hE s d (a k)).coeHom)

end Sounder

abbrev pairL (X : Sh I T C) (p : Nat.Primes) (i j : I) :
    TowerEnd X [window p i 1] →+* TowerEnd X (pairAxes p i j) :=
  TowerEnd.widen (by simp [pairAxes])

abbrev pairR (X : Sh I T C) (p : Nat.Primes) (i j : I) :
    TowerEnd X [window p j 1] →+* TowerEnd X (pairAxes p i j) :=
  TowerEnd.widen (by simp [pairAxes])

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
