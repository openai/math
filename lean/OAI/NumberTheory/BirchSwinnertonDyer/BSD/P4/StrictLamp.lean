module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Amp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Power

/-!
# The unit column for finite-place comparisons

`lamp p W` is the inverse limit of the precision evaluations of the unit.
This is the source of a single mark column or probe column. Use
`lampAmp` to identify it with the amplification of ℤp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory Limits Opposite SharedCat Common P3

variable (p : Nat.Primes) {A : Type*} [Category* A] [HasCountableLimits A]
  (W : ModuleCat.{0} ℤ ⥤ A)

abbrev lamp : A := limit (powerTower p ⋙ W)

def lamp.π (n : ℕ) : lamp p W ⟶ W.obj (CoeffMod.cyc (p.val ^ n)) :=
  limit.π (powerTower p ⋙ W) (op n)

lemma lamp.hom_ext {X : A} {f g : X ⟶ lamp p W}
    (h : ∀ n, f ≫ π p W n = g ≫ π p W n) : f = g :=
  limit.hom_ext (F := powerTower p ⋙ W) fun j => h j.unop

@[reassoc]
lemma lamp.transition {n m : ℕ} (u : op n ⟶ op m) :
    π p W n ≫ W.map (CoeffMod.cast (pow_dvd_pow p.val (leOfHom u.unop))) = π p W m :=
  limit.w (powerTower p ⋙ W) u

namespace amp

abbrev rootUnit : ModuleCat ℤ_[p] := ModuleCat.of _ ℤ_[p]

abbrev rootTower : ℕᵒᵖ ⥤ ModuleCat ℤ :=
  (modPowTower p).obj (rootUnit p) ⋙ forgetAb _

abbrev peg (n : ℕ) := (forgetAb _).obj (((modPowTower p).obj (rootUnit p)).obj (op n))

abbrev rootOne (n : ℕ) : peg p n :=
  modPowTower.π (rootUnit p) n 1

def rootMap (n : ℕ) : peg p n ⟶ CoeffMod.cyc (p.val ^ n) :=
  ModuleCat.ofHom
    (ModPow.lift p n (PadicInt.toZModPow n).toAddMonoidHom
      (by intro; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])).toIntLinearMap

lemma rootMap_π (n : ℕ) (x : ℤ_[p]) :
    rootMap p n (modPowTower.π (rootUnit p) n x) = PadicInt.toZModPow n x := rfl

lemma rootMap_one (n : ℕ) :
    rootMap p n (rootOne p n) = (1 : ZMod (p.val ^ n)) := map_one (PadicInt.toZModPow (p := p) n)

instance (n : ℕ) : IsIso (rootMap p n) := by
  have : Epi (rootMap p n) := by
    rw [ModuleCat.epi_iff_surjective]
    intro a
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective
      (PadicInt.toZModPow (p := p) n) a
    exact ⟨_, (rootMap_π p n x).trans hx⟩
  have : Mono (rootMap p n) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (modPowTower.π (rootUnit p) n)).mp
      (by infer_instance) x
    intro h
    have : (y : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := h
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    obtain ⟨z, hz⟩ := this
    exact (modPowTower.π_zero _).mpr ⟨z, by rw [nsmul_eq_mul, Nat.cast_pow]; exact hz.symm⟩
  exact isIso_of_mono_of_epi _

lemma rootOne_map {n m : ℕ} (u : op n ⟶ op m) :
    (rootTower p).map u (rootOne p n) = rootOne p m :=
  ConcreteCategory.congr_hom (modPowTower.π_transition (M := rootUnit p) u) 1

lemma exists_zsmul_rootOne (n : ℕ) (x : peg p n) :
    ∃ z : ℤ, z • rootOne p n = x := by
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (Int.castRingHom _) (rootMap p n x)
  use z
  apply (ModuleCat.mono_iff_injective (rootMap p n)).mp (by infer_instance)
  rw [map_zsmul, rootMap_one]
  simpa using hz

lemma root_ext {n : ℕ} {X : ModuleCat.{0} ℤ} {f g : peg p n ⟶ X}
    (h : f (rootOne p n) = g (rootOne p n)) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext ?_)
  intro x
  obtain ⟨z, rfl⟩ := exists_zsmul_rootOne p n x
  rw [map_zsmul, map_zsmul]
  exact congrArg (_ • ·) h

attribute [local instance_reducible] powerTower
/-- Canonical identification of towers, sending one to one. -/
def root : rootTower p ≅ powerTower p :=
  NatIso.ofComponents (fun n => asIso (rootMap p n.unop)) (by
    rintro ⟨n⟩ ⟨m⟩ u
    apply root_ext
    rw [asIso_hom, asIso_hom, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    calc
      _ = (1 : ZMod (p.val ^ m)) :=
        (congrArg (rootMap p m) (rootOne_map p u)).trans (rootMap_one p m)
      _ = _ :=
        ((congrArg ((powerTower p).map u) (rootMap_one p n)).trans
          (map_one (ZMod.castHom (pow_dvd_pow p.val (leOfHom u.unop)) (ZMod (p.val ^ m))))).symm)

def cap (n : ℕ) : peg p n ≅ CoeffMod.cyc (p.val ^ n) := (root p).app (op n)

lemma cap_hom_one (n : ℕ) :
    (cap p n).hom (rootOne p n) = (1 : ZMod (p.val ^ n)) :=
  rootMap_one p n

lemma cap_inv_one (n : ℕ) :
    (cap p n).inv (1 : ZMod (p.val ^ n)) = rootOne p n := by
  rw [← cap_hom_one, ← ConcreteCategory.comp_apply, Iso.hom_inv_id]
  rfl

/-- Test projection out of the amplified unit. -/
def rootProj (n : ℕ) : (amp p W).obj (rootUnit p) ⟶ W.obj (CoeffMod.cyc (p.val ^ n)) :=
  π W (rootUnit p) n ≫ W.map (cap p n).hom

@[reassoc]
lemma rootProj_inv (n : ℕ) :
    rootProj p W n ≫ W.map (cap p n).inv = π W (rootUnit p) n := by
  rw [rootProj, Category.assoc, ← W.map_comp, Iso.hom_inv_id, W.map_id, Category.comp_id]

end amp

open amp

/-- The lamp is the amplification of ℤp. -/
def lampAmp : lamp p W ≅ (amp p W).obj (rootUnit p) :=
  (lim.mapIso (Functor.isoWhiskerRight (root p) W)).symm

@[reassoc]
lemma lampAmp_inv_π (n : ℕ) :
    (lampAmp p W).inv ≫ lamp.π p W n = rootProj p W n :=
  limMap_π (Functor.isoWhiskerRight (root p) W).hom (op n)

@[reassoc]
lemma lampAmp_hom_rootProj (n : ℕ) :
    (lampAmp p W).hom ≫ rootProj p W n = lamp.π p W n := by
  rw [← lampAmp_inv_π, Iso.hom_inv_id_assoc]

@[reassoc]
lemma lampAmp_hom_π (n : ℕ) :
    (lampAmp p W).hom ≫ amp.π W (rootUnit p) n =
    lamp.π p W n ≫ W.map (cap p n).inv :=
  limMap_π (Functor.isoWhiskerRight (root p) W).inv (op n)

instance [W.PreservesEpimorphisms] (n : ℕ) : Epi (rootProj p W n) := by
  unfold rootProj
  infer_instance

instance [W.PreservesEpimorphisms] (n : ℕ) : Epi (lamp.π p W n) := by
  rw [← lampAmp_hom_rootProj]; infer_instance

namespace amp

/-- Computing a column at finite precision by its value at 1. -/
lemma root_test (n : ℕ) {X : ModuleCat ℤ}
    (f : peg p n ⟶ X)
    (g : CoeffMod.cyc (p.val ^ n) ⟶ X)
    (h : f (rootOne p n) = g (1 : ZMod (p.val ^ n))) :
    π W (rootUnit p) n ≫ W.map f = rootProj p W n ≫ W.map g := by
  have e : f = (cap p n).hom ≫ g := root_ext p (by
    rw [ConcreteCategory.comp_apply, cap_hom_one]
    exact h)
  rw [e, W.map_comp, rootProj, Category.assoc]

end amp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
