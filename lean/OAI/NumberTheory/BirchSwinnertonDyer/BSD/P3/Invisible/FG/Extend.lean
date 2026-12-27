module
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Right exact extension on finite modules

Defined by a family of universal pairings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Invisible.FG

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable {C : Type*} [Category* C] [Abelian C]

abbrev reg (R : Type) [CommRing R] := FGModuleCat.of R R
abbrev free (R : Type) [CommRing R] (n : ℕ) := FGModuleCat.of R (Fin n → R)
abbrev lin {M N : FGModuleCat.{0} R} (f : M ⟶ N) : M →ₗ[R] N := f.hom.hom
abbrev arrow {M N : FGModuleCat.{0} R} (f : M →ₗ[R] N) : M ⟶ N := FGModuleCat.ofHom f
abbrev slot {M : FGModuleCat.{0} R} (x : M) : reg R ⟶ M := arrow (LinearMap.toSpanSingleton _ _ x)

section
variable {M N K : FGModuleCat.{0} R}

omit [IsNoetherianRing R] in
lemma ext {f g : M ⟶ N} (h : ∀ x, lin f x = lin g x) : f = g :=
  FGModuleCat.hom_ext (LinearMap.ext h)

lemma mono_iff (f : M ⟶ N) : Mono f ↔ Function.Injective (lin f) := by
  let U := forget₂ (FGModuleCat.{0} R) (ModuleCat R)
  exact (show Mono f ↔ Mono (U.map f) from
    ⟨fun _ => by infer_instance, fun h => U.mono_of_mono_map h⟩).trans
      (ModuleCat.mono_iff_injective _)

lemma epi_iff (f : M ⟶ N) : Epi f ↔ Function.Surjective (lin f) := by
  let U := forget₂ (FGModuleCat.{0} R) (ModuleCat R)
  exact (show Epi f ↔ Epi (U.map f) from
    ⟨fun _ => by infer_instance, fun h => U.epi_of_epi_map h⟩).trans
      (ModuleCat.epi_iff_surjective _)

lemma ex_iff (f : M ⟶ N) (g : N ⟶ K) :
    ExactPair f g ↔ Function.Exact (lin f) (lin g) := by
  let U := forget₂ (FGModuleCat.{0} R) (ModuleCat R)
  rw [← exactPair_map_iff U]
  refine ⟨fun h => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact, ?_⟩
  intro h
  have w : f ≫ g = 0 := ext fun x => (h (lin f x)).2 ⟨x, rfl⟩
  exact ⟨by rw [← U.map_comp, w, U.map_zero],
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr h⟩

lemma cover (M : FGModuleCat.{0} R) : ∃ n, ∃ f : free R n ⟶ M, Epi f := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  exact ⟨n, arrow f, (epi_iff _).mpr hf⟩

end

end BSD.P3.Invisible.FG

open Preadditive

namespace BSD.P3.Invisible.FG

variable {R : Type} [CommRing R]
variable {C : Type*} [Category* C] [Abelian C]
  {W Y Z : C} {a : R →+* End W} {M N K : FGModuleCat.{0} R}

structure Pairing {W : C} (a : R →+* End W) (M : FGModuleCat.{0} R) (Y : C) where
  send : M →+ (W ⟶ Y)
  bal (r : R) (x : M) : send (r • x) = a r ≫ send x

def Pairing.pre (p : Pairing a N Y) (f : M ⟶ N) : Pairing a M Y where
  send := p.send.comp (lin f).toAddMonoidHom
  bal r x := by change p.send (lin f (r • x)) = _; rw [map_smul, p.bal]; rfl

def Pairing.post (p : Pairing a M Y) (g : Y ⟶ Z) : Pairing a M Z where
  send := (rightComp _ g).comp p.send
  bal r x := by change p.send (r • x) ≫ _ = _; rw [p.bal, Category.assoc]; rfl

structure Represents {W : C} (a : R →+* End W) (M : FGModuleCat.{0} R) where
  obj : C
  pair : Pairing a M obj
  lifting {Y : C} (p : Pairing a M Y) : ∃ g : obj ⟶ Y, ∀ x, pair.send x ≫ g = p.send x
  ext {Y : C} {g g' : obj ⟶ Y} :
    (∀ x, pair.send x ≫ g = pair.send x ≫ g') → g = g'

namespace Represents

def map (r : Represents a M) (s : Represents a N) (f : M ⟶ N) : r.obj ⟶ s.obj :=
  (r.lifting (s.pair.pre f)).choose

@[reassoc] lemma map_send (r : Represents a M) (s : Represents a N) (f : M ⟶ N) (x : M) :
    r.pair.send x ≫ r.map s f = s.pair.send (lin f x) :=
  (r.lifting _).choose_spec x

section
variable [IsNoetherianRing R] {f : M ⟶ N} {g : N ⟶ K} [Epi g]

lemma pass (r : Represents a M) (s : Represents a N)
    (ex : ExactPair f g) (π : s.obj ⟶ Y) (hπ : r.map s f ≫ π = 0) :
    ∃ p : Pairing a K Y, ∀ x, s.pair.send x ≫ π = p.send (lin g x) := by
  have onto := (epi_iff g).mp inferInstance
  let q := s.pair.post π
  have kills : (lin g).toAddMonoidHom.ker ≤ q.send.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := ((ex_iff _ _).mp ex x).mp hx
    change _ ≫ π = 0
    rw [← r.map_send, Category.assoc, hπ, comp_zero]
  let S := (lin g).toAddMonoidHom.liftOfSurjective onto ⟨q.send, kills⟩
  have h (x) : S (lin g x) = q.send x :=
    (lin g).toAddMonoidHom.liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv onto) ⟨q.send, kills⟩ x
  refine ⟨⟨S, fun i x => ?_⟩, fun x => (h x).symm⟩
  obtain ⟨x, rfl⟩ := onto x
  rw [← map_smul, h, h, q.bal]

lemma of_cokernel (r : Represents a M) (s : Represents a N)
    (ex : ExactPair f g) : Nonempty (Represents a K) := by
  let i := r.map s f
  obtain ⟨p, hp⟩ := r.pass s ex (cokernel.π i) (cokernel.condition i)
  refine ⟨⟨_, p, ?_, ?_⟩⟩
  · intro Z q
    obtain ⟨t, ht⟩ := s.lifting (q.pre g)
    change ∀ x, _ = q.send (lin g x) at ht
    have z : i ≫ t = 0 := r.ext fun x => by
      rw [map_send_assoc, ht, ((ex_iff _ _).mp ex _).mpr ⟨_, rfl⟩, map_zero, comp_zero]
    refine ⟨cokernel.desc i t z, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (epi_iff g).mp inferInstance x
    rw [← hp, Category.assoc, cokernel.π_desc, ht]
  · intro Z u v h
    rw [← cancel_epi (cokernel.π i)]
    exact s.ext fun x => by rw [← Category.assoc, hp, h, ← hp, Category.assoc]

end

attribute [local instance] Abelian.hasFiniteBiproducts in
lemma on_free (a : R →+* End W) (n : ℕ) : Nonempty (Represents a (free R n)) := by
  classical
  let B : Fin n → C := fun _ => W
  let eps : Fin n → (Fin n → R) := fun i => Pi.single i 1
  let s : (Fin n → R) →+ (W ⟶ ⨁ B) :=
    { toFun := fun x => ∑ i, a (x i) ≫ biproduct.ι B i
      map_zero' := by simp
      map_add' := by
        intros
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add]; exact add_comp .. }
  have se (i) : s (eps i) = biproduct.ι B i := by
    dsimp [s]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [eps]
    · intro j _ h
      simp [eps, h]
  refine ⟨⟨_, ⟨s, ?_⟩, ?_, ?_⟩⟩
  · intro r x
    change ∑ i, a (r * (show Fin n → R from x) i) ≫ biproduct.ι B i =
      a r ≫ ∑ i, a ((show Fin n → R from x) i) ≫ biproduct.ι B i
    rw [comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, map_mul, End.mul_def, Category.assoc]
  · intro Z p
    refine ⟨biproduct.desc (fun i => p.send (eps i)), ?_⟩
    intro x
    change (∑ i, a ((show Fin n → R from x) i) ≫ biproduct.ι B i) ≫ _ = _
    rw [sum_comp]
    simp_rw [Category.assoc, biproduct.ι_desc, ← p.bal, ← map_sum]
    congr 1
    ext
    simp [eps, Pi.single_apply]
  · intro Z u v h
    exact biproduct.hom_ext' _ _ (fun i => by rw [← se]; exact h (eps i))

lemma available [IsNoetherianRing R] (a : R →+* End W) (M : FGModuleCat.{0} R) :
    Nonempty (Represents a M) := by
  obtain ⟨m, g, hg⟩ := cover M
  obtain ⟨n, p, hp⟩ := cover (kernel g)
  obtain ⟨r⟩ := on_free a n
  obtain ⟨s⟩ := on_free a m
  exact r.of_cokernel s ((exactPair_epi_comp_iff p).mpr (.kernel g))

end Represents

/-- Tensor convention: the representing objects, on all finite modules. -/
abbrev Extension {W : C} (a : R →+* End W) :=
  ∀ M : FGModuleCat.{0} R, Represents a M

theorem extends_action [IsNoetherianRing R] (a : R →+* End W) :
    Nonempty (Extension a) :=
  ⟨fun M => (Represents.available a M).some⟩

namespace Extension

open Represents

variable (r : Extension a)

def E : FGModuleCat.{0} R ⥤ C where
  obj M := (r M).obj
  map := (r _).map (r _)
  map_id _ := (r _).ext fun x => by rw [map_send, Category.comp_id]; rfl
  map_comp _ _ := (r _).ext fun x => by rw [map_send, map_send_assoc, map_send]; rfl

def send : M →+ (W ⟶ r.E.obj M) := (r M).pair.send

@[reassoc] lemma send_natural (x : M) (u : M ⟶ N) :
    r.send x ≫ r.E.map u = r.send (lin u x) :=
  map_send (r M) (r N) u x

@[reassoc] lemma act_send (x : M) (i : R) :
    a i ≫ r.send x = r.send (i • x) :=
  ((r M).pair.bal i x).symm

lemma send_ext {u v : r.E.obj M ⟶ Y}
    (h : ∀ x, r.send x ≫ u = r.send x ≫ v) : u = v :=
  (r M).ext h

lemma lift (p : Pairing a M Y) :
    ∃ g : r.E.obj M ⟶ Y, ∀ x, r.send x ≫ g = p.send x :=
  (r M).lifting p

instance : (E r).Additive where
  map_add {M N} f g := r.send_ext fun x => by
    rw [send_natural, comp_add, send_natural, send_natural, ← map_add]
    rfl

instance [IsNoetherianRing R] : PreservesFiniteColimits (E r) := by
  apply ((Functor.preservesFiniteColimits_tfae (E r)).out 1 4).mp
  rintro @⟨M, N, K, f, g, z⟩ h
  have : Epi g := h.epi_g
  refine (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).mpr ⟨?_⟩
  change IsColimit (CokernelCofork.ofπ ((r N).map (r K) g)
    (f := (r M).map (r N) f) _)
  have epi : Epi ((r N).map (r K) g) := ⟨fun _ _ huv =>
    (r K).ext fun x => by
      obtain ⟨x, rfl⟩ := (epi_iff g).mp inferInstance x
      rw [← (r N).map_send, Category.assoc, Category.assoc, huv]⟩
  apply CokernelCofork.IsColimit.ofπ'
  intro A k hk
  apply Classical.choice
  have ex : ExactPair f g := h.exact.pair
  obtain ⟨p, hp⟩ := (r M).pass (r N) ex k hk
  obtain ⟨t, ht⟩ := (r K).lifting p
  exact ⟨t, (r N).ext fun x => by rw [map_send_assoc, ht, hp]⟩

instance : IsIso (r.send (M := reg R) (1 : R)) := by
  let b : Pairing a (reg R) W :=
    ⟨a.toAddMonoidHom, fun i x => by
      change a (i * x) = _
      rw [mul_comm, map_mul]
      rfl⟩
  obtain ⟨v, hv⟩ := r.lift b
  change ∀ i : R, _ = a i at hv
  refine ⟨v, (hv 1).trans (map_one a), r.send_ext fun x => ?_⟩
  rw [← Category.assoc, hv, act_send, Category.comp_id]
  exact congrArg _ (mul_one (x : R))

def basis : W ≅ r.E.obj (reg R) := asIso (r.send (1 : R))

@[reassoc] lemma via (f : reg R ⟶ M) :
    r.basis.hom ≫ r.E.map f = r.send (lin f (1 : R)) :=
  r.send_natural _ f

@[reassoc] lemma act_basis (i : R) :
    a i ≫ r.basis.hom = r.send (M := reg R) i :=
  (r.act_send _ i).trans (congrArg _ (mul_one i))

end Extension

end BSD.P3.Invisible.FG

end OAI.NumberTheory.BirchSwinnertonDyer
