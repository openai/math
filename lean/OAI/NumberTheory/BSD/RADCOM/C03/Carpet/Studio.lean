module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Standard

/-!
# Studio wires

Calculations with transports, isomorphisms and biproducts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Studio

open Builder

variable (S : Studio) {A B C D : S.Obj}

@[simp] lemma transport_refl (h : A = A) : S.transport h = S.id A := rfl

@[simp] lemma comp_transport_transport (h : A = B) (h' : B = C) :
    S.comp (S.transport h') (S.transport h) =
      S.transport (h.trans h') := by
  subst h h'
  simp

lemma comp_transport_transport_assoc (h : B = C) (h' : C = D) (f : S.Hom A B) :
    S.comp (S.transport h') (S.comp (S.transport h) f) =
      S.comp (S.transport (h.trans h')) f := by
  rw [← S.comp_assoc, comp_transport_transport]

lemma tensor_transport_transport (h : A = B) (h' : C = D) :
    S.tensor (S.transport h) (S.transport h') =
      S.transport (congrArg₂ (· * ·) h h') := by
  subst h h'
  simp only [transport_refl, tensor_id]

lemma id_comp_tensor (f : S.Hom A B) (g : S.Hom C D) :
    S.comp (S.tensor (S.id B) g) (S.tensor f (S.id C)) = S.tensor f g := by
  rw [← S.tensor_comp, S.id_comp, S.comp_id]

lemma tensor_comp_id (f : S.Hom A B) (g : S.Hom C D) :
    S.comp (S.tensor f (S.id D)) (S.tensor (S.id A) g) = S.tensor f g := by
  rw [← S.tensor_comp, S.id_comp, S.comp_id]

@[simp] lemma whisker_id (H A) : S.whisker H (S.id A) = S.id (H * A) :=
  S.tensor_id H A

lemma whisker_comp (H) (g : S.Hom B C) (f : S.Hom A B) :
    S.whisker H (S.comp g f) = S.comp (S.whisker H g) (S.whisker H f) := by
  simp only [whisker, ← S.tensor_comp, S.id_comp]

lemma whisker_transport (H) (h : A = B) :
    S.whisker H (S.transport h) = S.transport (congrArg (H * ·) h) :=
  S.tensor_transport_transport rfl h

lemma whisker_one (f : S.Hom A B) :
    S.comp (S.transport (one_mul B)) (S.whisker 1 f) =
      S.comp f (S.transport (one_mul A)) :=
  S.one_tensor f

lemma whisker_assoc (H K) (f : S.Hom A B) :
    S.comp (S.transport (mul_assoc H K B)) (S.whisker (H * K) f) =
      S.comp (S.whisker H (S.whisker K f)) (S.transport (mul_assoc H K A)) := by
  simpa only [whisker, S.tensor_id] using S.tensor_assoc (S.id H) (S.id K) f

lemma id_iso (A) : S.IsIso (S.id A) := ⟨_, S.id_comp _, S.id_comp _⟩
lemma transport_iso (h : A = B) : S.IsIso (S.transport h) := by
  subst h
  exact S.id_iso _
lemma braid_iso (A B) : S.IsIso (S.braid A B) :=
  ⟨_, S.braid_braid A B, S.braid_braid B A⟩

namespace IsIso
variable {S} {f : S.Hom A B}

def inv (h : S.IsIso f) := Exists.choose h

@[simp] lemma inv_comp (h : S.IsIso f) :
    S.comp h.inv f = S.id A := (Exists.choose_spec h).1
@[simp] lemma comp_inv (h : S.IsIso f) :
    S.comp f h.inv = S.id B := (Exists.choose_spec h).2

lemma inv_iso (h : S.IsIso f) : S.IsIso h.inv := ⟨_, h.comp_inv, h.inv_comp⟩

lemma cancel_left (h : S.IsIso f) {x y : S.Hom C A}
    (e : S.comp f x = S.comp f y) : x = y := by
  simpa only [← S.comp_assoc, h.inv_comp, S.id_comp] using congrArg (S.comp h.inv) e

lemma cancel_right (h : S.IsIso f) {x y : S.Hom B C}
    (e : S.comp x f = S.comp y f) : x = y := by
  simpa only [S.comp_assoc, h.comp_inv, S.comp_id] using congrArg (S.comp · h.inv) e

lemma comp {g : S.Hom B C} (hg : S.IsIso g) (hf : S.IsIso f) :
    S.IsIso (S.comp g f) :=
  ⟨S.comp hf.inv hg.inv, by
    rw [S.comp_assoc, ← S.comp_assoc _ g, hg.inv_comp, S.id_comp, hf.inv_comp], by
    rw [S.comp_assoc, ← S.comp_assoc _ hf.inv, hf.comp_inv, S.id_comp, hg.comp_inv]⟩

lemma tensor {g : S.Hom C D} (hf : S.IsIso f) (hg : S.IsIso g) :
    S.IsIso (S.tensor f g) :=
  ⟨S.tensor hf.inv hg.inv, by rw [← S.tensor_comp, hf.inv_comp, hg.inv_comp, S.tensor_id],
    by rw [← S.tensor_comp, hf.comp_inv, hg.comp_inv, S.tensor_id]⟩

lemma whisker (H) (hf : S.IsIso f) : S.IsIso (S.whisker H f) :=
  (S.id_iso H).tensor hf

end IsIso

lemma add_tensor (f g : S.Hom A B) (h : S.Hom C D) :
    S.tensor (f + g) h = S.tensor f h + S.tensor g h := by
  apply (S.braid_iso B D).cancel_left
  rw [S.braid_nat, S.tensor_add, S.add_comp, S.comp_add, S.braid_nat, S.braid_nat]

def tensorHom (f : S.Hom A B) : S.Hom C D →+ S.Hom (A * C) (B * D) :=
  AddMonoidHom.mk' _ (S.tensor_add f)

@[simp] lemma tensor_zero (f : S.Hom A B) (C D) :
    S.tensor f (0 : S.Hom C D) = 0 := map_zero (S.tensorHom f)
lemma tensor_sub (f : S.Hom A B) (g h : S.Hom C D) :
    S.tensor f (g - h) = S.tensor f g - S.tensor f h := map_sub (S.tensorHom f) g h
@[simp] lemma zero_tensor (A B) (g : S.Hom C D) :
    S.tensor (0 : S.Hom A B) g = 0 := by
  apply (S.braid_iso B D).cancel_left
  rw [S.braid_nat, S.tensor_zero, S.zero_comp, S.comp_zero]

lemma whisker_add (H) (f g : S.Hom A B) :
    S.whisker H (f + g) = S.whisker H f + S.whisker H g := S.tensor_add _ _ _
lemma whisker_sub (H) (f g : S.Hom A B) :
    S.whisker H (f - g) = S.whisker H f - S.whisker H g := S.tensor_sub _ _ _
@[simp] lemma whisker_zero (H A B) : S.whisker H (0 : S.Hom A B) = 0 := S.tensor_zero _ _ _

lemma tensor_one_eq (f : S.Hom A B) :
    S.tensor f (S.id 1) = S.comp (S.transport (mul_one B).symm)
      (S.comp f (S.transport (mul_one A))) := by
  rw [← S.tensor_one, comp_transport_transport_assoc, transport_refl, S.id_comp]

lemma one_tensor_eq (f : S.Hom A B) :
    S.tensor (S.id 1) f = S.comp (S.transport (one_mul B).symm)
      (S.comp f (S.transport (one_mul A))) := by
  rw [← S.one_tensor, comp_transport_transport_assoc, transport_refl, S.id_comp]

lemma braid_transport (h : A = C) (h' : B = D) :
    S.braid C D = S.comp (S.transport (congrArg₂ (· * ·) h' h))
      (S.comp (S.braid A B) (S.transport (congrArg₂ (· * ·) h h').symm)) := by
  subst h h'
  simp

lemma braid_one_left (A) :
    S.braid 1 A = S.transport ((one_mul A).trans (mul_one A).symm) := by
  let h : A * 1 = 1 * A := (mul_one A).trans (one_mul A).symm
  have e : S.braid 1 A = S.comp (S.braid 1 A) (S.comp (S.transport h) (S.braid 1 A)) := by
    calc
      _ = _ := S.braid_transport (one_mul 1) (rfl : A = A)
      _ = _ := by
        rw [S.braid_mul, S.tensor_one_eq, S.one_tensor_eq]
        simp only [S.comp_assoc, comp_transport_transport_assoc, comp_transport_transport,
          transport_refl, S.comp_id, S.id_comp]
  apply (S.transport_iso h).cancel_left
  apply (S.braid_iso 1 A).cancel_left
  simpa using e.symm

lemma braid_one_right (A) :
    S.braid A 1 = S.transport ((mul_one A).trans (one_mul A).symm) := by
  apply (S.braid_iso 1 A).cancel_left
  rw [S.braid_braid, S.braid_one_left]
  simp

/-- Maps exhibiting a biproduct. -/
structure Double (i : S.Hom A C) (j : S.Hom B C)
    (p : S.Hom C A) (q : S.Hom C B) : Prop where
  pi : S.comp p i = S.id A
  pj : S.comp p j = 0
  qi : S.comp q i = 0
  qj : S.comp q j = S.id B
  sum : S.comp i p + S.comp j q = S.id C

lemma double (A B) : S.Double (S.inl A B) (S.inr A B) (S.fst A B) (S.snd A B) :=
  ⟨S.fst_inl .., S.fst_inr .., S.snd_inl .., S.snd_inr .., S.biprod ..⟩

namespace Double

variable {S}
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
variable (d : S.Double i j p q)
include d

lemma swap : S.Double j i q p :=
  ⟨d.qj, d.qi, d.pj, d.pi, (add_comm ..).trans d.sum⟩

lemma whisker (H) :
    S.Double (S.whisker H i) (S.whisker H j) (S.whisker H p) (S.whisker H q) := by
  constructor
  · rw [← S.whisker_comp, d.pi, whisker_id]
  · rw [← S.whisker_comp, d.pj, whisker_zero]
  · rw [← S.whisker_comp, d.qi, whisker_zero]
  · rw [← S.whisker_comp, d.qj, whisker_id]
  · rw [← S.whisker_comp, ← S.whisker_comp, ← S.whisker_add, d.sum, whisker_id]

lemma tensor (H) :
    S.Double (S.tensor i (S.id H)) (S.tensor j (S.id H))
      (S.tensor p (S.id H)) (S.tensor q (S.id H)) := by
  constructor
  · rw [← S.tensor_comp, S.id_comp, d.pi, tensor_id]
  · rw [← S.tensor_comp, d.pj, zero_tensor]
  · rw [← S.tensor_comp, d.qi, zero_tensor]
  · rw [← S.tensor_comp, S.id_comp, d.qj, tensor_id]
  · rw [← S.tensor_comp, ← S.tensor_comp, ← S.add_tensor, d.sum, S.id_comp, tensor_id]

lemma copair_iso : S.IsIso (S.copair i j) := by
  refine ⟨S.pair p q, ?_, ?_⟩
  · apply S.pair_ext <;> apply S.copair_ext <;>
      simp [S.comp_assoc, S.pair_comp, d.pi, d.pj, d.qi, d.qj]
  · rw [S.copair_pair, d.sum]

end Double

lemma flip_iso (A B) : S.IsIso (S.flip A B) :=
  (S.double B A).swap.copair_iso

variable {S} in
lemma IsIso.plusMap {f : S.Hom A B} {g : S.Hom C D}
    (hf : S.IsIso f) (hg : S.IsIso g) :
    S.IsIso (S.plusMap f g) :=
  ⟨S.plusMap hf.inv hg.inv, by simp [← S.plusMap_comp], by simp [← S.plusMap_comp]⟩

lemma tailFlip_iso (A B C) : S.IsIso (S.tailFlip A B C) :=
  (S.id_iso A).plusMap (S.flip_iso ..)

lemma disLeft_iso (A B C) : S.IsIso (S.disLeft A B C) :=
  ((S.double B C).whisker A).copair_iso

lemma disRight_iso (A B C) : S.IsIso (S.disRight A B C) :=
  ((S.double A B).tensor C).copair_iso

lemma plusAssoc_iso (A B C) : S.IsIso (S.plusAssoc A B C) := by
  refine ⟨S.copair (S.comp (S.inl _ _) (S.inl _ _))
    (S.copair (S.comp (S.inl _ _) (S.inr _ _)) (S.inr _ _)), ?_, ?_⟩
  · apply S.copair_ext
    · apply S.copair_ext <;> simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
    · simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
  · apply S.copair_ext
    · simp [plusAssoc, S.comp_copair, ← S.comp_assoc]
    · apply S.copair_ext <;> simp [plusAssoc, S.comp_copair, ← S.comp_assoc]

end OAI.NumberTheory.BSD.RADCOM.Studio
