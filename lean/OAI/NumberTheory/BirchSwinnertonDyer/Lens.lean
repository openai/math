module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Pocket: representing FM recordings

On an FM-module of representatives, suppose we have successive readings:
on input with prior readings zero, a new read into an object Q takes values
exactly a given piece K in Q (`Ribbon.Ready`). Then the whole image is
itself representable. For the step (`Lens.add_test`), descend an arrow
from the previous-stage object to Q/K by fullness, and take the pullback
with Q. This will give row and state towers (in particular *the actual
pieces*, not just a bound).

* `Lens`: single represented quotient.
* `Screen`: diagram of represented quotients.
* `Ready.lens`: representing the whole image.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C]
  {W W' : Type*} [AddCommGroup W] [Module (R C) W]
  [AddCommGroup W'] [Module (R C) W']

variable {X Y Z : C}

section

lemma descend_el {π : W →ₗ[R C] El X} (hπ : Function.Surjective π)
    (f : W →ₗ[R C] El Y) (hf : ∀ x, π x = 0 → f x = 0) :
    ∃ g : X ⟶ Y, ∀ x, ap g (π x) = f x := by
  let l := ((LinearMap.ker π).liftQ f (fun x => hf x)).comp
    (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  refine ⟨ofEl l, fun x => ?_⟩
  rw [ap_ofEl]
  simp [l]

lemma lift_el {ι : El X →ₗ[R C] W'} (hι : Function.Injective ι)
    (f : W →ₗ[R C] W') (hf : ∀ x, ∃ y, ι y = f x) :
    ∃ g : W →ₗ[R C] El X, ∀ x, ι (g x) = f x :=
  ⟨(LinearEquiv.ofInjective _ hι).symm.toLinearMap.comp
      (f.codRestrict ι.range hf),
    fun x => LinearEquiv.ofInjective_symm_apply ι (h := hι) ((f.codRestrict ι.range hf) x)⟩

variable {P : C} {t : P ⟶ X} {l : P ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}

lemma ap_eq_zero (f : X ⟶ Y) [Mono f] x : ap f x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (injective_ap f)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair.el {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactPair f g) (y) : ap g y = 0 ↔ ∃ x, ap f x = y :=
  (exact_iff_function_exact _).mp h.exact y

private lemma pb_lift (h : IsPullback t l r b)
    (f : W →ₗ[R C] El X) (g : W →ₗ[R C] El Y)
    (e : ∀ x, ap r (f x) = ap b (g x)) :
    ∃ k : W →ₗ[R C] El P, (∀ x, ap t (k x) = f x) ∧ (∀ x, ap l (k x) = g x) := by
  have inj : Function.Injective ((ap t).prod (ap l)) := fun _ _ hx =>
    h.el_ext (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  obtain ⟨k,hk⟩ := lift_el inj (f.prod g) fun x => by
    obtain ⟨y,ht,hl⟩ := h.ex_el _ _ (e x)
    exact ⟨y,Prod.ext ht hl⟩
  exact ⟨k, fun x => congrArg Prod.fst (hk x), fun x => congrArg Prod.snd (hk x)⟩

end

variable (C W) in
/-- An object representing a quotient of `W`. -/
structure Lens where
  obj : C
  read : W →ₗ[R C] El obj
  onto : Function.Surjective read

namespace Lens
variable (L : Lens C W)

lemma ext {f g : L.obj ⟶ X} (h : ∀ x, ap f (L.read x) = ap g (L.read x)) : f = g :=
  ap_ext (L.onto.forall.mpr h)

/-- Descend a linear map to a morphism from the representing object. -/
def desc (f : W →ₗ[R C] El X) (hf : ∀ x, L.read x = 0 → f x = 0) : L.obj ⟶ X :=
  (descend_el L.onto f hf).choose

lemma ap_desc (f : W →ₗ[R C] El X) hf x :
    ap (L.desc f hf) (L.read x) = f x :=
  (descend_el L.onto f hf).choose_spec x

open scoped ZeroObject in
def zero : Lens C W where
  obj := 0
  read := 0
  onto y := ⟨0, ((FM.isZero_iff _).mp (isZero_zero C) y).symm⟩

lemma add_test {t : Tooth C W} {ok : W → Prop} (he : ∀ x, L.read x = 0 ↔ ok x)
    (h : t.Hits ok) :
    ∃ J : Lens C W, ∀ x, J.read x = 0 ↔ ok x ∧ t.peek x = 0 := by
  let q := cokernel.π t.ι
  have eq : ExactPair t.ι q := ExactPair.cokernel t.ι
  obtain ⟨g,hg⟩ : ∃ g : L.obj ⟶ cokernel t.ι,
      ∀ x, ap g (L.read x) = ap q (t.peek x) :=
    descend_el L.onto ((ap q).comp t.peek) fun x hx =>
      (eq.el _).mpr (h.in_piece x ((he x).mp hx))
  have pb := IsPullback.of_hasPullback g q
  obtain ⟨k,h₁,h₂⟩ := pb_lift pb L.read t.peek hg
  have onto : Function.Surjective k := by
    intro z
    obtain ⟨x,hx⟩ := L.onto (ap (pullback.fst g q) z)
    have : ap q (ap (pullback.snd g q) z - t.peek x) = 0 := by
      rw [map_sub, ← hg, hx, ← ap_comp, ← pb.w, ap_comp, sub_self]
    obtain ⟨y,hy⟩ := (eq.el _).mp this
    obtain ⟨x',hx',h'⟩ := h.onto y
    refine ⟨x' + x,pb.el_ext ?_ ?_⟩
    · rw [h₁, map_add, (he _).mpr hx', hx, zero_add]
    · rw [h₂, map_add, h', hy, sub_add_cancel]
  refine ⟨⟨_,k,onto⟩, fun x => ?_⟩
  change k x = 0 ↔ _
  rw [← he, ← h₁, ← h₂]
  exact ⟨fun hx => by simp [hx],
    fun ⟨hx,hy⟩ => pb.el_ext (by rw [hx,map_zero]) (by rw [hy,map_zero])⟩

end Lens

namespace Ribbon

variable {κ : Type*} [LinearOrder κ] {r : Ribbon C W κ} {s : Finset κ} {a : κ}

lemma blank_insert {x} :
    r.Blank (insert a s) x ↔ r.Blank s x ∧
      ((r.tooth a).live → (r.tooth a).peek x = 0) := by
  simp [Blank, and_comm]

lemma prior_insert {b : κ} (h : b < a) :
    r.Prior (insert a s) b = r.Prior s b := by
  ext x; simp [Prior,h.not_gt]

lemma prior_last (h : ∀ b ∈ s, b < a) : r.Prior (insert a s) a = r.Blank s := by
  ext x
  simp [Prior,Blank]
  exact ⟨fun hx b hb => hx b hb (h b hb), fun hx b hb _ => hx b hb⟩

lemma Ready.init (hr : r.Ready (insert a s)) (h : ∀ b ∈ s, b < a) : r.Ready s := by
  intro b hb
  rw [← prior_insert (h b hb)]
  exact hr b (Finset.mem_insert_of_mem hb)

lemma Ready.last (hr : r.Ready (insert a s)) (h : ∀ b ∈ s, b < a) :
    (r.tooth a).live → (r.tooth a).Hits (r.Blank s) := by
  rw [← prior_last h]
  exact hr a (Finset.mem_insert_self ..)

/-- The quotient detected by the tests is representable in the base category.
No assumption that `W` itself is representable, or even pro-representable. -/
lemma Ready.lens (hr : r.Ready s) :
    ∃ L : Lens C W, ∀ x, L.read x = 0 ↔ r.Blank s x := by
  induction s using Finset.induction_on_max with
  | empty =>
    exact ⟨.zero, fun _ => iff_of_true rfl (by simp [Blank])⟩
  | insert a s h ih =>
    obtain ⟨L,hL⟩ := ih (hr.init h)
    by_cases ha : (r.tooth a).live
    · simpa [blank_insert,ha] using L.add_test hL (hr.last h ha)
    · exact ⟨L, by simp [blank_insert,ha,hL]⟩

namespace Rises

variable {r' : Ribbon C W' κ} {f : W → W'}
  {g : ∀ a, (r.tooth a).K ⟶ (r'.tooth a).K}

lemma init (hf : r.Rises (insert a s) r' f g) (h : ∀ b ∈ s, b < a) :
    r.Rises s r' f g := by
  intro b hb
  rw [← prior_insert (h b hb)]
  exact hf b (Finset.mem_insert_of_mem hb)

lemma last (hf : r.Rises (insert a s) r' f g) (h : ∀ b ∈ s, b < a) :
    (r'.tooth a).live →
      (r.tooth a).Shifts (r.Blank s) (r'.tooth a) f (g a) := by
  rw [← prior_last h]
  exact hf a (Finset.mem_insert_self ..)

lemma blank (hf : r.Rises s r' f g) {x} (hx : r.Blank s x) :
    r'.Blank s (f x) := by
  intro a ha he
  have h := hf a ha he
  have p : r.Prior s a x := fun b hb _ => hx b hb
  by_cases l : (r.tooth a).live
  · rw [← h.act l x p 0 (by rw [map_zero,hx a ha l]),map_zero,map_zero]
  · exact h.skip l x p

end Rises
end Ribbon
end BSD.P3.Pocket

/-!
## Pocket: diagram descent
-/

namespace BSD.P3.Pocket

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat SharedCat.FM

/-- A diagram presented by FM modules. -/
structure Screen (C : Type*) [Category* C] [Abelian C] {I : Type*} [Category* I]
    (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module (R C) (W i)] where
  D : I ⥤ C
  read : ∀ i, W i →ₗ[R C] El (D.obj i)
  onto : ∀ i, Function.Surjective (read i)

variable {C : Type*} [Category* C] [Abelian C] {I : Type*} [Category* I]
  {W W' : I → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (R C) (W i)]
  [∀ i, AddCommGroup (W' i)] [∀ i, Module (R C) (W' i)]

namespace Screen

/-- Action on representatives. -/
def Acts (S : Screen C W) (lift : ∀ {i j}, (i ⟶ j) → W i → W j) : Prop :=
  ∀ {i j} (f : i ⟶ j) x, ap (S.D.map f) (S.read i x) = S.read j (lift f x)

/-- Descend a diagram through the quotient readings. -/
lemma descend (ok : ∀ i, W i → Prop)
    (rep : ∀ i, ∃ L : Lens C (W i), ∀ x, L.read x = 0 ↔ ok i x)
    (lift : ∀ {i j}, (i ⟶ j) → W i →ₗ[R C] W j)
    (kill : ∀ {i j} (f : i ⟶ j) x, ok i x → ok j (lift f x))
    (one : ∀ i x, ok i (lift (𝟙 i) x - x))
    (comp : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) x, lift (f ≫ g) x = lift g (lift f x)) :
    ∃ S : Screen C W, (∀ i x, S.read i x = 0 ↔ ok i x) ∧ S.Acts (fun f => lift f) := by
  choose L hL using rep
  let map {i j} (f : i ⟶ j) := (L i).desc ((L j).read.comp (lift f)) fun x hx =>
    (hL j _).mpr (kill f _ ((hL i _).mp hx))
  have eq {i j} (f : i ⟶ j) x : ap (map f) ((L i).read x) = (L j).read (lift f x) :=
    Lens.ap_desc ..
  let D : I ⥤ C := {
    obj i := (L i).obj
    map := map
    map_id i := (L i).ext fun x => by
      rw [eq, ap_id, ← sub_eq_zero, ← map_sub, hL]
      exact one i x
    map_comp {i j k} _ _ := (L i).ext fun _ => by rw [ap_comp, eq, eq, eq, comp]
  }
  exact ⟨⟨D,fun i => (L i).read, fun i => (L i).onto⟩,hL,@eq⟩

lemma ext (S : Screen C W) {D : I ⥤ C} {f g : S.D ⟶ D}
    (h : ∀ i x, ap (f.app i) (S.read i x) = ap (g.app i) (S.read i x)) : f = g := by
  ext i
  exact ap_ext ((S.onto i).forall.mpr (h i))

lemma Acts.compare {S : Screen C W} {T : Screen C W'}
    {u : ∀ {i j}, (i ⟶ j) → W i → W j} {v : ∀ {i j}, (i ⟶ j) → W' i → W' j}
    (h : S.Acts u) (h' : T.Acts v)
    (lift : ∀ i, W i →ₗ[R C] W' i)
    (kill : ∀ i x, S.read i x = 0 → T.read i (lift i x) = 0)
    (comm : ∀ {i j} (f : i ⟶ j) x, lift j (u f x) = v f (lift i x)) :
    ∃ g : S.D ⟶ T.D, ∀ i x, ap (g.app i) (S.read i x) = T.read i (lift i x) := by
  choose g hg using fun i => descend_el (S.onto i) ((T.read i).comp (lift i)) (kill i)
  change ∀ i x, ap (g i) (S.read i x) = T.read i (lift i x) at hg
  refine ⟨⟨g,?_⟩,hg⟩
  intro i j f
  apply ap_ext
  refine (S.onto i).forall.mpr ?_
  intro x
  rw [ap_comp,ap_comp,h f,hg,hg,h' f,comm]

lemma Acts.quot {S T : Screen C W} {u : ∀ {i j}, (i ⟶ j) → W i → W j}
    (h : S.Acts u) (h' : T.Acts u) (kill : ∀ i x, S.read i x = 0 → T.read i x = 0) :
    ∃ g : S.D ⟶ T.D, Epi g ∧ ∀ i x, ap (g.app i) (S.read i x) = T.read i x := by
  obtain ⟨g,hg⟩ := h.compare h' (fun _ => .id) kill (fun _ _ => rfl)
  refine ⟨g,(NatTrans.epi_iff_epi_app g).mpr fun i => ?_,hg⟩
  rw [FM.epi_iff_surjective]
  intro y
  obtain ⟨x,rfl⟩ := T.onto i y
  exact ⟨_,hg i x⟩

end Screen
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
