module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Coefficient reduction

For an exact scalar object with abelian group coefficients
(`F : ModuleCat ℤ ⥤ C`) we can restrict morphisms between its values
on cyclic groups. Endomorphisms are not assumed to lift to ℤ.
-/

namespace BSD.P3.CoeffMod

abbrev cyc (n : ℕ) : ModuleCat ℤ := .of ℤ (ZMod n)

variable {k m n : ℕ}

/-- Natural quotient. -/
def cast (h : m ∣ n) : cyc n ⟶ cyc m :=
  ModuleCat.ofHom (ZMod.castHom h (ZMod m)).toAddMonoidHom.toIntLinearMap

lemma cast_int (h : m ∣ n) (i : ℤ) :
    cast h (i : ZMod n) = (i : ZMod m) :=
  map_intCast (ZMod.castHom h _) _

instance (h : m ∣ n) : Epi (cast h) := (ModuleCat.epi_iff_surjective _).mpr
  (ZMod.castHom_surjective h)

lemma cast_rfl (m : ℕ) : cast (dvd_refl m) = 𝟙 _ := by
  ext x
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  exact cast_int _ _

@[reassoc]
lemma cast_cast (h : m ∣ n) (h' : k ∣ m) : cast h ≫ cast h' = cast (h'.trans h) := by
  ext x
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [ModuleCat.comp_apply,cast_int,cast_int,cast_int]

lemma nsmul_apply (m k : ℕ) (x : ZMod m) :
    (k • 𝟙 (cyc m)) x = (k : ZMod m) * x := by
  rw [← nsmul_eq_mul]; rfl

lemma char (m : ℕ) : m • 𝟙 (cyc m) = 0 := by
  ext
  rw [nsmul_apply,ZMod.natCast_self,zero_mul]; rfl

open Preadditive

@[instance_reducible]
def seq (h : m ∣ n) : ShortComplex (ModuleCat ℤ) :=
  .mk (m • 𝟙 _) (cast h) (by
    rw [nsmul_comp, Category.id_comp, ← Category.comp_id (cast h), ← comp_nsmul,
      char, comp_zero])

lemma seq_exact (h : m ∣ n) : (seq h).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  change cast h _ = _ at hx
  rw [cast_int,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  obtain ⟨j,rfl⟩ := hx
  refine ⟨(j : ZMod n),?_⟩
  change (m • 𝟙 (cyc n)) _ = _
  rw [nsmul_apply, Int.cast_mul, Int.cast_natCast]

lemma annih (k m : ℕ) :
    (seq (dvd_mul_left m k)).f ≫ (k • 𝟙 _) = 0 := by
  change (m • 𝟙 (cyc (k*m))) ≫ (k • 𝟙 (cyc (k*m))) = _
  rw [comp_nsmul, Category.comp_id, ← mul_smul, char]

instance (h : m ∣ n) : Epi (seq h).g := show Epi (cast h) from inferInstance

/-- Multiplication by k from ℤ/m into ℤ/(km). -/
def times (k m : ℕ) : cyc m ⟶ cyc (k*m) :=
  (seq_exact _).desc _ (annih k m)

lemma cast_times (k m : ℕ) : cast (dvd_mul_left m k) ≫ times k m = k • 𝟙 _ :=
  (seq_exact _).g_desc _ (annih k m)

lemma times_int (k m : ℕ) (i : ℤ) :
    times k m (i : ZMod m) = ((k*i : ℤ) : ZMod (k*m)) := by
  rw [← cast_int (dvd_mul_left m k) i, ← ModuleCat.comp_apply, cast_times, nsmul_apply,
    Int.cast_mul, Int.cast_natCast]

lemma mono_times (hk : k ≠ 0) (m : ℕ) : Mono (times k m) := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [times_int,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,
      mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hk)] at hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx

@[instance_reducible]
def block (k m : ℕ) : ShortComplex (ModuleCat ℤ) :=
  .mk (times k m) (cast (dvd_mul_right k m)) (by
    rw [← cancel_epi (cast (dvd_mul_left m k)), ← Category.assoc, cast_times, comp_zero]
    exact (seq (dvd_mul_right k m)).zero)

lemma block_exact (k m : ℕ) : (block k m).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (seq_exact (dvd_mul_right k m)) x hx
  refine ⟨cast (dvd_mul_left m k) y,?_⟩
  change times k m _ = _
  rw [← ModuleCat.comp_apply, cast_times]
  exact hy

variable {C : Type*} [Category C] [Abelian C] (F G H : ModuleCat.{0} ℤ ⥤ C)

lemma map_char [F.Additive] (m : ℕ) : m • 𝟙 (F.obj (cyc m)) = 0 := by
  rw [← F.map_id, ← F.map_nsmul, char, F.map_zero]

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive]

lemma exists_red (h : m ∣ n) (f : F.obj (cyc n) ⟶ G.obj (cyc n)) :
    ∃ g, F.map (cast h) ≫ g = f ≫ G.map (cast h) := by
  have e := (seq_exact h).map F
  have hz : ((seq h).map F).f ≫ f ≫ G.map (cast h) = 0 := by
    change F.map (m • 𝟙 (cyc n)) ≫ f ≫ G.map (cast h) = 0
    rw [F.map_nsmul, F.map_id, nsmul_comp, Category.id_comp,
        ← Category.comp_id (f ≫ G.map (cast h)), ← comp_nsmul, map_char, comp_zero]
  have : Epi ((seq h).map F).g := show Epi (F.map (cast h)) from inferInstance
  exact ⟨_,e.g_desc _ hz⟩

/-- Reduction to a divisor. -/
def redMap (h : m ∣ n) (f : F.obj (cyc n) ⟶ G.obj (cyc n)) :
    F.obj (cyc m) ⟶ G.obj (cyc m) := (exists_red F G h f).choose

@[reassoc]
lemma cast_red (h : m ∣ n) (f : F.obj (cyc n) ⟶ G.obj (cyc n)) :
    F.map (cast h) ≫ redMap F G h f = f ≫ G.map (cast h) :=
  (exists_red F G h f).choose_spec

lemma red_iff (h : m ∣ n) (f : F.obj (cyc n) ⟶ G.obj (cyc n)) (g) :
    redMap F G h f = g ↔ f ≫ G.map (cast h) = F.map (cast h) ≫ g := by
  rw [← cast_red, cancel_epi]

lemma red_add (h : m ∣ n) (f g : F.obj (cyc n) ⟶ G.obj (cyc n)) :
    redMap F G h (f+g) = redMap F G h f + redMap F G h g := by
  rw [red_iff,add_comp,comp_add,cast_red,cast_red]

lemma red_id (h : m ∣ n) : redMap F F h (𝟙 _) = 𝟙 _ := by
  rw [red_iff, Category.id_comp, Category.comp_id]

lemma red_nat (h : m ∣ n) (α : F ⟶ G) : redMap F G h (α.app _) = α.app _ := by
  rw [red_iff, α.naturality]

lemma red_rfl (f : F.obj (cyc n) ⟶ G.obj (cyc n)) : redMap F G (dvd_refl n) f = f := by
  rw [red_iff,cast_rfl,G.map_id,F.map_id,Category.id_comp,Category.comp_id]

lemma red_red (h : m ∣ n) (h' : k ∣ m) (f : F.obj (cyc n) ⟶ G.obj (cyc n)) :
    redMap F G h' (redMap F G h f) = redMap F G (h'.trans h) f := by
  symm
  rw [red_iff, ← cast_cast h h', F.map_comp, Category.assoc, cast_red,
      cast_red_assoc, G.map_comp]

@[reassoc]
lemma red_times (f : F.obj (cyc (k*m)) ⟶ G.obj (cyc (k*m))) :
    redMap F G (dvd_mul_left m k) f ≫ G.map (times k m) = F.map (times k m) ≫ f := by
  rw [← cancel_epi (F.map (cast (dvd_mul_left m k))), cast_red_assoc, ← G.map_comp,
      ← F.map_comp_assoc, cast_times, G.map_nsmul, G.map_id, comp_nsmul, Category.comp_id,
      F.map_nsmul, F.map_id, nsmul_comp, Category.id_comp]

lemma red_zero_iff [PreservesFiniteLimits G] (hk : k ≠ 0)
    (f : F.obj (cyc (k*m)) ⟶ G.obj (cyc (k*m))) :
    redMap F G (dvd_mul_left m k) f = 0 ↔ k • f = 0 := by
  have := mono_times hk m
  rw [red_iff, comp_zero, ← cancel_mono (G.map (times k m)), Category.assoc,
      ← G.map_comp, cast_times, G.map_nsmul, G.map_id, comp_nsmul, Category.comp_id, zero_comp]

lemma red_comp [PreservesFiniteLimits G] [PreservesFiniteColimits G] [H.Additive]
    (h : m ∣ n) (f : F.obj (cyc n) ⟶ G.obj (cyc n)) (g : G.obj (cyc n) ⟶ H.obj (cyc n)) :
    redMap F H h (f ≫ g) = redMap F G h f ≫ redMap G H h g := by
  rw [red_iff,cast_red_assoc,cast_red,Category.assoc]

def red (h : m ∣ n) : End (F.obj (cyc n)) →+* End (F.obj (cyc m)) where
  __ := AddMonoidHom.mk' (redMap F F h) (red_add F F h)
  map_one' := red_id F h
  map_mul' f g := red_comp F F F h g f

lemma red_apply (h : m ∣ n) (f : End (F.obj (cyc n))) :
    red F h f = redMap F F h f := rfl

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

lemma ker_factor (hk : k ≠ 0)
    (f : F.obj (cyc (k*m)) ⟶ G.obj (cyc (k*m)))
    (hf : redMap F G (dvd_mul_right k m) f = 0) :
    ∃ a, a ≫ G.map (times k m) = f := by
  have := mono_times hk m
  have : Mono ((block k m).map G).f := show Mono (G.map (times k m)) from inferInstance
  rw [red_iff, comp_zero] at hf
  exact ⟨_, ((block_exact k m).map G).lift_f f hf⟩

lemma ker_mul [H.Additive] (hk : k ≠ 0)
    (f : F.obj (cyc (k*m)) ⟶ G.obj (cyc (k*m)))
    (g : G.obj (cyc (k*m)) ⟶ H.obj (cyc (k*m)))
    (hf : redMap F G (dvd_mul_right k m) f = 0)
    (hg : redMap G H (dvd_mul_left m k) g = 0) :
    f ≫ g = 0 := by
  obtain ⟨_,rfl⟩ := ker_factor F G hk _ hf
  rw [Category.assoc, ← red_times, hg, zero_comp, comp_zero]

omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
lemma desc (h : m ∣ n) (a : F.obj (cyc n) ⟶ G.obj (cyc m)) :
    ∃ b, F.map (cast h) ≫ b = a := by
  have z : F.map (m • 𝟙 (cyc n)) ≫ a = 0 := by
    rw [F.map_nsmul, F.map_id, nsmul_comp, Category.id_comp,
      ← Category.comp_id a, ← comp_nsmul, map_char, comp_zero]
  have : Epi ((seq h).map F).g := show Epi (F.map (cast h)) from inferInstance
  exact ⟨_, ((seq_exact h).map F).g_desc a z⟩

lemma ker (hk : k ≠ 0)
    (f : F.obj (cyc (k*m)) ⟶ G.obj (cyc (k*m))) :
    redMap F G (dvd_mul_right k m) f = 0 ↔
    ∃ a, F.map (cast (dvd_mul_left m k)) ≫ a ≫ G.map (times k m) = f := by
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := ker_factor F G hk _ h
    obtain ⟨a,rfl⟩ := desc F G (dvd_mul_left m k) b
    exact ⟨a,(Category.assoc ..).symm⟩
  · rintro ⟨a,rfl⟩
    have z : times k m ≫ cast (dvd_mul_right k m) = 0 := (block k m).zero
    rw [red_iff, comp_zero, Category.assoc, Category.assoc, ← G.map_comp,
      z, G.map_zero, comp_zero, comp_zero]


lemma times_cast (k m : ℕ) : times k m ≫ cast (dvd_mul_left m k) = k • 𝟙 _ := by
  rw [← cancel_epi (cast (dvd_mul_left m k)), ← Category.assoc, cast_times,
    nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]

lemma divide (hk : k ≠ 0)
    (f : F.obj (cyc (k*m)) ⟶ G.obj (cyc (k*m)))
    (hf : redMap F G (dvd_mul_right k m) f = 0) :
    ∃ a, k • a = redMap F G (dvd_mul_left m k) f := by
  obtain ⟨a,rfl⟩ := (ker F G hk f).mp hf
  refine ⟨a, ((red_iff ..).mpr ?_).symm⟩
  rw [Category.assoc, Category.assoc, ← G.map_comp, times_cast,
    G.map_nsmul, G.map_id, comp_nsmul, Category.comp_id]

end BSD.P3.CoeffMod

end OAI.NumberTheory.BirchSwinnertonDyer
