module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerCocycle
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale

/-!
# μ_n and G_m on the small étale site

We use the concrete stalks + regularity description of abelian sheaves in
OAI.NumberTheory.Transcendence. Here G_m is the units of the étale structure sheaf (so units
of strict henselizations on geometric stalks). We use additive notation.
The roots-of-unity sheaf is the kernel of [n] on G_m.

Pullbacks are defined on all schemes (commuting strictly with composition,
using the full families of geometric points). `Good` means n invertible on X.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function
open KummerRoot

variable {X Y Z : Scheme.{0}} {n m : ℕ}

/-- G_m. -/
abbrev units (X : Scheme.{0}) := UnitsSh X

abbrev unitsMap (f : X ⟶ Y) : (units Y).Arrow (units X) := unitsArrow f

abbrev times (n : ℕ) (X : Scheme.{0}) : (units X).Hom (units X) := powSh X n

lemma unitsMap_id : unitsMap (𝟙 X) = .id _ := by
  refine PeriodRelations.Picard.arrow_ext EtSite.map_id fun t => ?_
  funext p
  apply Additive.toMul.injective
  apply Units.ext
  exact DFunLike.congr_fun p.mapO_id ((t p : Additive _).toMul.val)

lemma unitsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitsMap (f ≫ g) = (unitsMap f).comp (unitsMap g) :=
  unitsArrow_comp ..

lemma times_app (n : ℕ) (x : X.GeomPt) (u : (units X).stalk x) :
    (times n X).app x u = n • u := rfl

lemma times_unitsMap (n : ℕ) (f : X ⟶ Y) :
    (times n X).arrow.comp (unitsMap f) = (unitsMap f).comp (times n Y).arrow :=
  powSh_pull ..

lemma times_mul (m n : ℕ) (X : Scheme.{0}) :
    times (m*n) X = (times m X).comp (times n X) := by
  ext x a
  exact mul_smul m n a

lemma times_one (X : Scheme.{0}) : times 1 X = .id _ := one_nsmul _

/-- The roots-of-unity sheaf μ_n. -/
@[implicit_reducible]
def mu (n : ℕ) (X : Scheme.{0}) : AbSh (EtSite X) :=
  (times n X).kernel

/-- Inclusion μ_n → G_m. -/
def incl (n : ℕ) (X : Scheme.{0}) : (mu n X).Hom (units X) :=
  (times n X).kernelι

lemma incl_injective (n : ℕ) (x : X.GeomPt) : Injective ((incl n X).app x) :=
  (times n X).kernelι_injective _

lemma exact_incl (n : ℕ) (x : X.GeomPt) :
    Exact ((incl n X).app x) ((times n X).app x) :=
  (times n X).kernelι_exact _

lemma killed (n : ℕ) (X : Scheme.{0}) : n • AbSh.Hom.id (mu n X) = 0 := by
  ext x a
  apply incl_injective
  simp
  exact a.2

lemma incl_ext {A : AbSh (EtSite X)} {a b : A.Hom (mu n X)}
    (h : (incl n X).comp a = (incl n X).comp b) : a = b := by
  ext x u
  exact incl_injective _ _ (congrArg (fun v => v.app x u) h)

lemma incl_arrow_ext {S : Site} {A : AbSh S} {a b : A.Arrow (mu n X)}
    (h : (incl n X).arrow.comp a = (incl n X).arrow.comp b) : a = b := by
  have e : a.base = b.base :=
    (Geom.comp_id _).symm.trans ((congrArg AbSh.Arrow.base h).trans (Geom.comp_id _))
  refine PeriodRelations.Picard.arrow_ext e (fun t => funext fun x => incl_injective _ _ ?_)
  exact congrArg (fun v => v.d0 t x) h

@[implicit_reducible]
def muMap (n : ℕ) (f : X ⟶ Y) : (mu n Y).Arrow (mu n X) :=
  let a := (unitsMap f).restrict ((times n Y).kernel_open) ((times n X).kernel_open) (by
    intro x u hu
    change n • (unitsMap f).app x u = 0
    change n • u = 0 at hu
    rw [← map_nsmul, hu, map_zero])
  { a with base := EtSite.map f }

lemma incl_muMap (n : ℕ) (f : X ⟶ Y) :
    (incl n X).arrow.comp (muMap n f) = (unitsMap f).comp (incl n Y).arrow :=
  AbSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

lemma muMap_id (n : ℕ) : muMap n (𝟙 X) = .id _ := by
  apply incl_arrow_ext
  rw [incl_muMap, unitsMap_id, AbSh.Arrow.id_comp, AbSh.Arrow.comp_id]

lemma muMap_comp (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    muMap n (f ≫ g) = (muMap n f).comp (muMap n g) := by
  apply incl_arrow_ext
  rw [incl_muMap, unitsMap_comp, AbSh.Arrow.comp_assoc,
    ← AbSh.Arrow.comp_assoc (incl n X).arrow, incl_muMap, AbSh.Arrow.comp_assoc, incl_muMap]

lemma unitsMap_base (f : X ⟶ Y) : (unitsMap f).base = EtSite.map f := rfl
lemma muMap_base (n : ℕ) (f : X ⟶ Y) : (muMap n f).base = EtSite.map f := rfl

/-- n invertible on X. -/
def Good (n : ℕ) (X : Scheme.{0}) : Prop := IsUnit (n : Γ(X, ⊤))

lemma Good.unit (h : Good n X) : IsUnit (n : Γ(X, ⊤)) := h

lemma Good.of_root (z : On n X) : Good n X := z.invertible

lemma Good.pull (h : Good n Y) (f : X ⟶ Y) : Good n X :=
  by simpa only [Good, map_natCast] using h.unit.map f.appTop.hom

lemma Good.pow (h : Good n X) (a : ℕ) : Good (n^a) X :=
  by simpa only [Good, Nat.cast_pow] using h.unit.pow a

lemma Good.of_base {R : Type} [CommRing R] (f : X ⟶ Sp R) (h : IsUnit (n : R)) :
    Good n X := by
  suffices Good n (Sp R) from this.pull f
  simpa only [Good, map_natCast] using h.map Sp.global

lemma Good.of_field {k : Type} [Field k] (f : X ⟶ Sp k) (h : (n : k) ≠ 0) :
    Good n X := .of_base f (isUnit_iff_ne_zero.mpr h)

lemma Good.stalk (h : Good n X) (x : X.GeomPt) : IsUnit (n : x.O) := by
  simpa only [map_natCast] using h.unit.map x.germ

lemma times_surjective (h : Good n X) (x : X.GeomPt) :
    Surjective ((times n X).app x) :=
  fun u => pow_surjective (h.stalk x) (Additive.toMul u)

lemma Good.shortExact (h : Good n X) : AbSh.ShortExact (incl n X) (times n X) :=
  (times n X).shortExact_kernelι (times_surjective h)

def rootAt {x : X.GeomPt} (z : KummerRoot n x.O) (a : ZMod n) :
    (mu n X).stalk x :=
  ⟨Additive.ofMul (z.exp a), congrArg Additive.ofMul (z.exp_pow a)⟩

lemma bijective_rootAt {x : X.GeomPt} (z : KummerRoot n x.O) :
    Bijective (rootAt z) := by
  constructor
  · intro a b h
    exact z.exp_injective (congrArg (fun v => Additive.toMul v.1) h)
  · intro u
    obtain ⟨a, ha⟩ := z.exists_exp (Additive.toMul u.1) (congrArg Additive.toMul u.2)
    exact ⟨a, Subtype.ext (congrArg Additive.ofMul ha)⟩

lemma muMap_rootAt (f : X ⟶ Y) (x : X.GeomPt) (z : KummerRoot n (x.push f).O)
    (a : ZMod n) :
    (muMap n f).app x (rootAt z a) = rootAt (z.map (x.mapO f)) a :=
  Subtype.ext (congrArg Additive.ofMul (z.exp_map (x.mapO f) a).symm)

lemma muMap_bijective (h : Good n Y) (f : X ⟶ Y) (x : X.GeomPt) :
    Bijective ((muMap n f).app x) := by
  obtain ⟨z⟩ := nonempty_of_strict (h.stalk (x.push f))
  apply (Bijective.of_comp_iff _ (bijective_rootAt z)).mp
  have e : _ ∘ _ = rootAt (z.map (x.mapO f)) := funext (muMap_rootAt f x z)
  rw [e]
  exact bijective_rootAt _

lemma Good.of_dvd (h : Good n X) (d : m ∣ n) : Good m X := by
  obtain ⟨k, rfl⟩ := d
  rw [Good, Nat.cast_mul, IsUnit.mul_iff] at h
  exact h.1

/-- Transition μ_n → μ_m given by raising to n/m. -/
def lowerMu (h : m ∣ n) (X : Scheme.{0}) :
    (mu n X).Hom (mu m X) :=
  (times (n/m) X).restrict ((times n X).kernel_open) ((times m X).kernel_open) (by
    intro x u hu
    change m • (n/m) • u = 0
    rw [← mul_smul, Nat.mul_div_cancel' h]
    exact hu)

lemma incl_lowerMu (h : m ∣ n) (X : Scheme.{0}) :
    (incl m X).comp (lowerMu h X) = (times (n/m) X).comp (incl n X) := rfl

lemma lowerMu_self (hn : 0 < n) (X : Scheme.{0}) :
    lowerMu (dvd_refl n) X = .id _ := by
  apply incl_ext
  rw [incl_lowerMu, Nat.div_self hn, times_one]
  rfl

lemma lowerMu_comp {l : ℕ} (e : l ∣ m) (h : m ∣ n) (X : Scheme.{0}) :
    (lowerMu e X).comp (lowerMu h X) = lowerMu (e.trans h) X := by
  have t : m / l * (n / m) = n / l := by
    rw [mul_comm, ← Nat.mul_div_assoc _ e, Nat.div_mul_cancel h]
  apply incl_ext
  rw [incl_lowerMu, ← AbSh.Hom.comp_assoc, incl_lowerMu, AbSh.Hom.comp_assoc, incl_lowerMu,
    ← AbSh.Hom.comp_assoc, ← times_mul, t]

lemma lowerMu_muMap (h : m ∣ n) (f : X ⟶ Y) :
    (lowerMu h X).arrow.comp (muMap n f) = (muMap m f).comp (lowerMu h Y).arrow := by
  refine AbSh.Arrow.ext_apply ((Geom.comp_id _).trans (Geom.id_comp _).symm) ?_
  intro x _ u
  apply incl_injective
  exact (map_nsmul ((unitsMap f).app x) (n / m) u.1).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
