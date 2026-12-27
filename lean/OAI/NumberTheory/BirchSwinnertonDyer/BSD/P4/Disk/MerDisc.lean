module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regularity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Saturation

/-!
# Meromorphic functions on a disk

Invert the cutoff denominator. We test regularity at all legs.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.Common.Hodge AInf Function

/-! ## Localization wrapper -/

variable {R S : Type} [CommRing R] [CommRing S] (s : R)

private structure LocSpec where
  L : Type
  [ring : CommRing L]
  [alg : Algebra R L]
  [loc : IsLocalization.Away s L]

private opaque locSpec : LocSpec s := { L := Localization.Away s }

/-- Localization away from s. -/
def Loc := (locSpec s).L

namespace Loc
@[no_expose] instance : CommRing (Loc s) := (locSpec s).ring
@[no_expose] instance : Algebra R (Loc s) := (locSpec s).alg
instance : IsLocalization.Away s (Loc s) := (locSpec s).loc

@[expose] def of : R →+* Loc s := algebraMap _ _

lemma unit : IsUnit (of s s) := IsLocalization.Away.algebraMap_isUnit _

lemma inj (hs : IsRegular s) : Injective (of s) := Away.injective _ _ hs

lemma clear (x : Loc s) : ∃ (n : ℕ) (a : R), of s s ^ n * x = of s a := by
  simpa only [of, mul_comm _ x] using IsLocalization.Away.surj s x

lemma ext {f g : Loc s →+* S} (e : ∀ a, f (of s a) = g (of s a)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext e)

lemma injective {f : Loc s →+* S} (hf : Injective (f.comp (of s))) : Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, a, e⟩ := clear s x
  have ha : a = 0 := hf (by rw [map_zero, RingHom.comp_apply, ← e, map_mul, hx, mul_zero])
  exact ((unit s).pow n).mul_left_cancel (by rw [e, ha, map_zero, mul_zero])

def lift (f : R →+* S) (h : IsUnit (f s)) : Loc s →+* S := IsLocalization.Away.lift s h

lemma lift_of (f : R →+* S) (h : IsUnit (f s)) (a) : lift s f h (of s a) = f a :=
  IsLocalization.Away.lift_eq s h a

end Loc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Nat.Primes}

/-! ## Meromorphic functions on a disk -/

namespace Cut
variable (c : Cut p)

abbrev M := Loc (c.of (d p c.j))
abbrev inc : c.D →+* c.M := Loc.of _

lemma inj : Injective c.inc := Loc.inj _ c.visible_d.reg

def mer : Mer p →+* c.M :=
  Mer.lift (c.inc.comp c.of) (fun i =>
    isUnit_of_dvd_unit (map_dvd c.inc (c.d_dvd i)) (Loc.unit _))

lemma mer_of (a) : c.mer (Mer.of p a) = c.inc (c.of a) := Mer.lift_of ..

section
variable {i : ℤ} (hi : i < c.j)

/-- Meromorphic evaluation. -/
def eval : c.M →+* BDR p :=
  Loc.lift _ ((algebraMap _ _).comp (c.leg hi)) (by
    rw [RingHom.comp_apply, c.leg_of, isUnit_iff_ne_zero, Ne,
      map_eq_zero_iff _ (BDRPlus.inj p), map_eq_zero_iff _ (legPlus_injective p i)]
    exact d_ne_zero p _)

lemma eval_inc (b) : c.eval hi (c.inc b) = algebraMap _ _ (c.leg hi b) := Loc.lift_of ..

lemma eval_mer : (c.eval hi).comp c.mer = Mer.eval p i :=
  Mer.ringHom_ext (fun a => by rw [RingHom.comp_apply, mer_of, eval_inc, leg_of, Mer.eval_of])

end

lemma legsDetect :
    LegsDetect (c.of (d p c.j)) c.j (fun _ h => c.leg h) :=
  (legsDetect_d p c.j).extend c.visible_d.thick _ (fun _ => c.leg_of)

lemma regular (x : c.M) (h : ∀ i (hi : i < c.j), c.eval hi x ∈ BDR.plus p) :
    x ∈ Set.range c.inc := by
  obtain ⟨n, a, e⟩ := Loc.clear _ x
  exact c.legsDetect.regular c.inc (Loc.unit _) (fun _ h => c.eval h) (fun _ => c.eval_inc)
    x h n ⟨a, e.symm⟩

lemma descends {α β : Type*} (M : Matrix α β c.M)
    (h : ∀ i (hi : i < c.j),
      (M.map (c.eval hi)).Descends (algebraMap (BDRPlus p) (BDR p))) :
    M.Descends c.inc :=
  .of_entry fun a b => c.regular _ (fun i hi => (h i hi).entry a b)

lemma descends_iso {κ : Type} [Fintype κ] [DecidableEq κ] (M : MIso ι κ c.M)
    (h : ∀ i (hi : i < c.j),
      (M.map (c.eval hi)).Descends (algebraMap (BDRPlus p) (BDR p))) :
    M.Descends c.inc :=
  .of_injective c.inj (c.descends _ (fun i hi => (h i hi).val))
    (c.descends _ (fun i hi => (h i hi).inv))

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
