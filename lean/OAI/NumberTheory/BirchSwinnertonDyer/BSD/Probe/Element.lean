module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element.ElementChoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product

/-!
# Element chases with Parts

Open `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element`. Think of objects `X` of `P.RAb` as if they were sets
(with abelian group structure). Their concrete elements are `Elt X`.
See also `OAI.NumberTheory.BirchSwinnertonDyer.ElementExact` for detecting exact sequences.

* Morphisms are evaluated by `act f x`. `act_ext` for their equality.
* Pointed subsets (`X.Part`) have membership `x ∈ S`.
  Lemmas `emem_*`, `ele` (Part inclusion), `eext`.
  Sum, image, preimage, intersection etc. work as for ordinary sets, so one can
  just do element chases.
* For `RAb.prod` write `eprod x y` for the pair.
* **Each Part is one orbit**, and all orbits are Parts. Monoid `P.Operator`,
  Part `orbitPart x`, `exists_orbitPart`.
* **NOT true**: unions (even binary) as set unions; arbitrary
  products as products. E.g. an `Elt` of a Banach space need not be bounded.
  Elements are not sections.

This works because the regular logic of pointed predicates admits a
model by elements, generic in a strong sense.
-/

@[expose] public section

noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

def Operator (P : Probe.{u}) : Type (u+1) := (Element.model P).Op
instance (P : Probe) : Monoid P.Operator := (Element.model P).monoid

namespace Element

variable {P : Probe.{u}} {X Y Z : P.RAb}

def Elt (X : P.RAb) : Type (u+1) := (model P).El X
instance : AddCommGroup (Elt X) := (model P).group X
instance : DistribMulAction P.Operator (Elt X) := (model P).action X

def act (f : X ⟶ Y) : Elt X →+ Elt Y := (model P).ap f
instance : Membership (Elt X) X.Part := ⟨(model P).holds⟩

@[simp] theorem act_id (x : Elt X) : act (𝟙 X) x = x := (model P).ap_id _
@[simp] theorem act_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Elt X) :
    act (f ≫ g) x = act g (act f x) := (model P).ap_comp ..
@[simp] theorem act_zero (x : Elt X) : act (0 : X ⟶ Y) x = 0 := (model P).ap_zero _
@[simp] theorem act_add (f g : X ⟶ Y) (x : Elt X) :
    act (f+g) x = act f x + act g x := (model P).ap_add ..
@[simp] theorem act_smul (f : X ⟶ Y) (a : P.Operator) (x : Elt X) :
    act f (a • x) = a • act f x := (model P).ap_smul ..
theorem act_congr {f g : X ⟶ Y} (h : f = g) (x : Elt X) : act f x = act g x := h ▸ rfl

def actionAt (Y : P.RAb) (x : Elt X) : (X ⟶ Y) →+ Elt Y where
  toFun f := act f x
  map_zero' := act_zero x
  map_add' f g := act_add f g x

@[simp] theorem act_neg (f : X ⟶ Y) (x : Elt X) :
    act (-f) x = -act f x := map_neg (actionAt Y x) f
@[simp] theorem act_sub (f g : X ⟶ Y) (x : Elt X) :
    act (f-g) x = act f x - act g x := map_sub (actionAt Y x) f g
@[simp] theorem act_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : Elt X) :
    act (∑ i ∈ s, f i) x = ∑ i ∈ s, act (f i) x := map_sum (actionAt Y x) f s
@[simp] theorem act_nsmul (n : ℕ) (f : X ⟶ Y) (x : Elt X) :
    act (n • f) x = n • act f x := map_nsmul (actionAt Y x) n f
@[simp] theorem act_zsmul (n : ℤ) (f : X ⟶ Y) (x : Elt X) :
    act (n • f) x = n • act f x := map_zsmul (actionAt Y x) n f

@[simp] theorem act_hom_inv (e : X ≅ Y) (x : Elt X) :
    act e.inv (act e.hom x) = x := by rw [← act_comp, e.hom_inv_id, act_id]
@[simp] theorem act_inv_hom (e : X ≅ Y) (y : Elt Y) :
    act e.hom (act e.inv y) = y := act_hom_inv e.symm y
@[simp] theorem act_self_inv (f : X ⟶ Y) [IsIso f] (x : Elt X) :
    act (inv f) (act f x) = x := act_hom_inv (asIso f) x
@[simp] theorem act_inv_self (f : X ⟶ Y) [IsIso f] (y : Elt Y) :
    act f (act (inv f) y) = y := act_inv_hom (asIso f) y

section Part
variable {S T : X.Part} {x : Elt X}

theorem ele : S ≤ T ↔ ∀ ⦃x : Elt X⦄, x ∈ S → x ∈ T := (model P).rel_iff ..
theorem emem_mono (h : S ≤ T) (hx : x ∈ S) : x ∈ T := ele.mp h hx

theorem eext (h : ∀ x : Elt X, x ∈ S ↔ x ∈ T) : S = T :=
  le_antisymm (ele.mpr fun x => (h x).mp) (ele.mpr fun x => (h x).mpr)

@[simp] theorem emem_top (x : Elt X) : x ∈ (⊤ : X.Part) := (model P).mem_top _
@[simp] theorem emem_inf : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := (model P).mem_meet ..
@[simp] theorem emem_preimage {U : Y.Part} {f : X ⟶ Y} :
    x ∈ U.preimage f ↔ act f x ∈ U := (model P).mem_pull ..
@[simp] theorem emem_image {f : X ⟶ Y} {y : Elt Y} :
    y ∈ S.image f ↔ ∃ x ∈ S, act f x = y := (model P).mem_push ..

theorem act_mem_image (f : X ⟶ Y) (hx : x ∈ S) : act f x ∈ S.image f :=
  emem_image.mpr ⟨_, hx, rfl⟩

@[simp] theorem emem_bot : x ∈ (⊥ : X.Part) ↔ x = 0 := by
  have e : (⊥ : X.Part) = (⊤ : X.Part).image (0 : X ⟶ X) :=
    le_antisymm bot_le (RAb.Part.image_le_iff_le_preimage.mpr (by intro U y _; simp))
  rw [e]
  simp [eq_comm]

@[simp] theorem emem_zero : x ∈ (0 : X.Part) ↔ x = 0 := emem_bot

@[simp] theorem zero_emem (S : X.Part) : (0 : Elt X) ∈ S :=
  ele.mp bot_le (emem_bot.mpr rfl)

private theorem generic (S : X.Part) :
    ∃ x : Elt X, ∀ y, y ∈ S ↔ ∃ a : P.Operator, a • x = y := (model P).generic_pred S

theorem op_emem (a : P.Operator) (hx : x ∈ S) : a • x ∈ S := by
  obtain ⟨y,hy⟩ := generic S
  obtain ⟨b,rfl⟩ := (hy x).mp hx
  exact (hy _).mpr ⟨a*b, mul_smul ..⟩

def orbitPart (x : Elt X) : X.Part := ((model P).pred_generic x).choose

theorem emem_orbitPart {y : Elt X} : y ∈ orbitPart x ↔ ∃ a : P.Operator, a • x = y :=
  ((model P).pred_generic x).choose_spec y

@[simp] theorem self_emem_orbitPart (x : Elt X) : x ∈ orbitPart x :=
  emem_orbitPart.mpr ⟨1, one_smul ..⟩

@[simp] theorem orbitPart_le : orbitPart x ≤ S ↔ x ∈ S := by
  constructor
  · exact fun h => ele.mp h (self_emem_orbitPart x)
  · intro h
    apply ele.mpr
    intro y hy
    obtain ⟨a,rfl⟩ := emem_orbitPart.mp hy
    exact op_emem a h

theorem exists_orbitPart (S : X.Part) : ∃ x, orbitPart x = S := by
  obtain ⟨x,hx⟩ := generic S
  exact ⟨x, eext fun y => emem_orbitPart.trans (hx y).symm⟩

theorem orbitPart_act (f : X ⟶ Y) (x : Elt X) :
    orbitPart (act f x) = (orbitPart x).image f := by
  apply le_antisymm
  · rw [orbitPart_le]
    exact act_mem_image f (self_emem_orbitPart x)
  · rw [RAb.Part.image_le_iff_le_preimage, orbitPart_le, emem_preimage]
    exact self_emem_orbitPart _

@[simp] theorem emem_sInf {s : Set X.Part} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S := by
  rw [← orbitPart_le]
  simp only [le_sInf_iff, orbitPart_le]

@[simp] theorem emem_iInf {ι : Sort*} {s : ι → X.Part} :
    x ∈ ⨅ i, s i ↔ ∀ i, x ∈ s i := by simp [iInf]

end Part

theorem act_ext {f g : X ⟶ Y} (h : ∀ x, act f x = act g x) : f = g := by
  have h₀ : (⊤ : X.Part) ≤ (⊥ : Y.Part).preimage (f - g) := by
    rw [ele]
    simp [h]
  refine RAb.hom_ext _ _ fun x => sub_eq_zero.mp ?_
  exact h₀ (RAb.Part.top_apply x)

theorem act_ext_iff {f g : X ⟶ Y} : f = g ↔ ∀ x, act f x = act g x :=
  ⟨act_congr, act_ext⟩

section Prod

open RAb

def eprod (x : Elt X) (y : Elt Y) : Elt (X.prod Y) :=
  act (pair (𝟙 X) 0) x + act (pair 0 (𝟙 Y)) y

@[simp] theorem fst_eprod (x : Elt X) (y : Elt Y) :
    act (X.fst Y) (eprod x y) = x := by simp [eprod, ← act_comp]
@[simp] theorem snd_eprod (x : Elt X) (y : Elt Y) :
    act (X.snd Y) (eprod x y) = y := by simp [eprod, ← act_comp]

@[simp] theorem eprod_eta (z : Elt (X.prod Y)) :
    eprod (act (X.fst Y) z) (act (X.snd Y) z) = z := by
  have e : X.fst Y ≫ pair (𝟙 X) 0 + X.snd Y ≫ pair 0 (𝟙 Y) = 𝟙 (X.prod Y) := by
    apply prod_ext <;> simp [Preadditive.add_comp]
  rw [eprod, ← act_comp, ← act_comp, ← act_add, e, act_id]

theorem eprod_ext {z z' : Elt (X.prod Y)}
    (h : act (X.fst Y) z = act (X.fst Y) z')
    (k : act (X.snd Y) z = act (X.snd Y) z') : z = z' := by
  rw [← eprod_eta z, h, k, eprod_eta]

theorem exists_eprod (z : Elt (X.prod Y)) : ∃ x y, z = eprod x y :=
  ⟨_, _, (eprod_eta z).symm⟩

theorem forall_eprod {P : Elt (X.prod Y) → Prop} :
    (∀ z, P z) ↔ ∀ x y, P (eprod x y) :=
  ⟨fun h _ _ => h _, fun h z => by rw [← eprod_eta z]; apply h⟩

theorem exists_eprod_iff {P : Elt (X.prod Y) → Prop} :
    (∃ z, P z) ↔ ∃ x y, P (eprod x y) := by
  contrapose!; exact forall_eprod

@[simp] theorem act_pair (f : Z ⟶ X) (g : Z ⟶ Y) (z : Elt Z) :
    act (pair f g) z = eprod (act f z) (act g z) := by
  apply eprod_ext <;> simp [← act_comp]

@[simp] theorem act_prodMap {X' Y' : P.RAb} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : Elt (X.prod Y)) :
    act (prodMap f g) z =
      eprod (act f (act (X.fst Y) z)) (act g (act (X.snd Y) z)) := by simp [prodMap]

@[simp] theorem eprod_zero : eprod (0 : Elt X) (0 : Elt Y) = 0 := by
  apply eprod_ext <;> simp

variable (x x' : Elt X) (y y' : Elt Y)

@[simp] theorem eprod_add :
    eprod x y + eprod x' y' = eprod (x+x') (y+y') := by apply eprod_ext <;> simp
@[simp] theorem eprod_neg :
    -eprod x y = eprod (-x) (-y) := by apply eprod_ext <;> simp
@[simp] theorem eprod_sub :
    eprod x y - eprod x' y' = eprod (x-x') (y-y') := by apply eprod_ext <;> simp
@[simp] theorem eprod_op (a : P.Operator) :
    a • eprod x y = eprod (a • x) (a • y) := by apply eprod_ext <;> simp
@[simp] theorem eprod_inj :
    eprod x y = eprod x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg (act (X.fst Y)) h
  · simpa using congrArg (act (X.snd Y)) h
  · rintro ⟨rfl,rfl⟩; rfl
@[simp] theorem eprod_eq_zero : eprod x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← eprod_zero, eprod_inj]

end Prod

section Part

variable {S T : X.Part} {z : Elt X}

@[simp] theorem emem_neg : z ∈ -S ↔ -z ∈ S := by
  change z ∈ S.preimage (-𝟙 X) ↔ _
  simp

@[simp] theorem emem_add : z ∈ S + T ↔ ∃ x ∈ S, ∃ y ∈ T, x+y = z := by
  have e : S + T = ((S.preimage (X.fst X)) ⊓ (T.preimage (X.snd X))).image
      (X.fst X + X.snd X) := by
    apply le_antisymm
    · refine RAb.Part.add_le_iff.mpr ?_
      intro U x y hx hy
      exact RAb.Part.mem_image (X := X.prod X) (U := U) (x := (x,y)) _ ⟨hx,hy⟩
    · refine RAb.Part.image_le_iff_le_preimage.mpr ?_
      rintro U w ⟨hx,hy⟩
      exact RAb.Part.mem_add hx hy
  rw [e, emem_image, exists_eprod_iff]
  simp only [emem_inf, emem_preimage, fst_eprod, snd_eprod, act_add, and_assoc, exists_and_left]

@[simp] theorem emem_sub : z ∈ S - T ↔ ∃ x ∈ S, ∃ y ∈ T, x-y = z := by
  change z ∈ S + -T ↔ _
  simp only [emem_add, emem_neg, sub_eq_add_neg]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x,hx,-y,hy,by simpa using h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x,hx,-y,by simpa using hy,h⟩

theorem add_emem {x y : Elt X} (hx : x ∈ S) (hy : y ∈ T) : x+y ∈ S + T :=
  emem_add.mpr ⟨x,hx,y,hy,rfl⟩
theorem sub_emem {x y : Elt X} (hx : x ∈ S) (hy : y ∈ T) : x-y ∈ S - T :=
  emem_sub.mpr ⟨x,hx,y,hy,rfl⟩

end Part

end Element
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
