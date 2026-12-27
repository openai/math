module

public import OAI.NumberTheory.BirchSwinnertonDyer.ElementExact
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject

/-!
# Elements and subobjects

For `x : Elt X` and `S : Subobject X`, write `x ∈ S.part` (we deliberately
don't install conflicting membership with `SharedCat.FM`).

`ofElt`: build a morphism from an additive map of elements commuting with the operators.
Indeed its graph itself is an orbit, hence a Part.
-/

@[expose] public section

noncomputable section
universe u v

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.Element

variable {P : Probe.{u}} {X Y : P.RAb}

section

variable {A : X.Part}

theorem isGroup_iff_emem : A.IsGroup ↔
    ∀ ⦃x y : Elt X⦄, x ∈ A → y ∈ A → x - y ∈ A := by
  constructor
  · exact fun h _ _ hx hy => h.sub_self ▸ sub_emem hx hy
  · intro h
    have hn (x : Elt X) (hx : x ∈ A) : -x ∈ A := by simpa using h (zero_emem A) hx
    refine RAb.Part.IsGroup.of_eq (le_antisymm ?_ (RAb.Part.le_add_l ..)) ?_
    · apply ele.mpr
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := emem_add.mp hz
      simpa using h hx (hn _ hy)
    · apply eext
      intro x
      rw [emem_neg]
      exact ⟨fun hx => by simpa using hn _ hx, hn x⟩

def subgroup (h : A.IsGroup) : AddSubgroup (Elt X) where
  carrier := {x | x ∈ A}
  zero_mem' := zero_emem A
  add_mem' hx hy := ele.mp h.add_self.le (add_emem hx hy)
  neg_mem' hx := ele.mp h.neg_eq.le (emem_neg.mpr (by simpa using hx))

def partGroup (S : Subobject X) := subgroup S.isGroup_part

variable {x : Elt X} {S T : Subobject X}

@[simp] theorem emem_subgroup (h : A.IsGroup) : x ∈ subgroup h ↔ x ∈ A := .rfl
@[simp] theorem emem_partGroup : x ∈ partGroup S ↔ x ∈ S.part := .rfl

theorem sub_ele : S ≤ T ↔ ∀ ⦃x : Elt X⦄, x ∈ S.part → x ∈ T.part :=
  Subobject.part_le_iff.symm.trans ele

theorem sub_eext (h : ∀ x : Elt X, x ∈ S.part ↔ x ∈ T.part) : S = T :=
  Subobject.part_injective (eext h)

theorem emem_part : x ∈ S.part ↔ ∃ y, act S.arrow y = x := by
  simp [Subobject.part]

@[simp] theorem arrow_emem (S : Subobject X) (x : Elt (S : P.RAb)) :
    act S.arrow x ∈ S.part := emem_part.mpr ⟨x,rfl⟩

theorem emem_inclusion (h : A.IsGroup) : x ∈ A ↔ ∃ y, act h.inclusion y = x := by
  have e : (⊤ : h.obj.Part).image h.inclusion = A :=
    (Subobject.part_mk _).symm.trans h.part_subobject
  exact (show x ∈ A ↔ x ∈ (⊤ : h.obj.Part).image h.inclusion by rw [e]).trans (by simp)

@[simp] theorem inclusion_emem (h : A.IsGroup) (x : Elt h.obj) :
    act h.inclusion x ∈ A := (emem_inclusion h).mpr ⟨x,rfl⟩

@[simp] theorem act_proj_zero : act S.proj x = 0 ↔ x ∈ S.part :=
  (cokernel_iff_act S.arrow x).trans emem_part.symm

theorem emem_part_mk {f : Y ⟶ X} [Mono f] :
    x ∈ (Subobject.mk f).part ↔ ∃ y, act f y = x := by simp [Subobject.part_mk]

@[simp] theorem emem_part_pull {f : X ⟶ Y} {U : Subobject Y} :
    x ∈ (U.pull f).part ↔ act f x ∈ U.part := by simp [Subobject.part_pull]

@[simp] theorem emem_part_push {f : X ⟶ Y} {y : Elt Y} :
    y ∈ (S.push f).part ↔ ∃ x ∈ S.part, act f x = y := by simp [Subobject.part_push]

@[simp] theorem emem_part_image {f : Y ⟶ X} :
    x ∈ (imageSubobject f).part ↔ ∃ y, act f y = x := by simp [Subobject.part_image]

@[simp] theorem emem_part_kernel {f : X ⟶ Y} :
    x ∈ (kernelSubobject f).part ↔ act f x = 0 := by simp [Subobject.part_kernel]

@[simp] theorem emem_part_inf :
    x ∈ (S ⊓ T).part ↔ x ∈ S.part ∧ x ∈ T.part := by simp [Subobject.part_inf]

@[simp] theorem emem_part_sup :
    x ∈ (S ⊔ T).part ↔ ∃ y ∈ S.part, ∃ z ∈ T.part, y+z = x := by simp [Subobject.part_sup]

@[simp] theorem emem_part_iInf {ι : Sort*} {S : ι → Subobject X} :
    x ∈ (⨅ i, S i).part ↔ ∀ i, x ∈ (S i).part := by simp [Subobject.part_iInf]

@[simp] theorem emem_part_neg : -x ∈ S.part ↔ x ∈ S.part := (partGroup S).neg_mem_iff

theorem factors_emem {f : Y ⟶ X} :
    S.Factors f ↔ ∀ y, act f y ∈ S.part := by
  have e : S.Factors f ↔ (⊤ : Y.Part) ≤ S.part.preimage f := by
    rw [Subobject.factors_part, RAb.Part.le_iff]
    simp
  rw [e, ele]
  simp

end

theorem exists_part_graph (f : Elt X → Elt Y) (comm : ∀ (a : P.Operator) x, f (a • x) = a • f x) :
    ∃ S : (X.prod Y).Part, ∀ z, z ∈ S ↔ f (act (X.fst Y) z) = act (X.snd Y) z := by
  obtain ⟨x,gen⟩ := exists_orbitPart (⊤ : X.Part)
  refine ⟨orbitPart (eprod x (f x)), fun z => ?_⟩
  rw [emem_orbitPart]
  constructor
  · rintro ⟨a,rfl⟩
    simp [comm]
  · intro e
    have : act (X.fst Y) z ∈ orbitPart x := gen.symm ▸ emem_top _
    obtain ⟨a,ha⟩ := emem_orbitPart.mp this
    exact ⟨a, by rw [eprod_op, ← comm, ha, e, eprod_eta]⟩

theorem exists_ofElt (f : Elt X →+ Elt Y) (comm : ∀ (a : P.Operator) x, f (a • x) = a • f x) :
    ∃ g : X ⟶ Y, act g = f := by
  obtain ⟨S,h⟩ := exists_part_graph f comm
  have grp : S.IsGroup := by
    refine isGroup_iff_emem.mpr ?_
    simp only [h, map_sub]
    intro _ _ hx hy
    rw [hx,hy]
  let p := grp.inclusion ≫ X.fst Y
  let q := grp.inclusion ≫ X.snd Y
  have e (z) : f (act p z) = act q z := by
    rw [act_comp,act_comp]
    exact (h _).mp (inclusion_emem grp z)
  have iso : IsIso p := by
    refine (isIso_iff_act p).mpr ⟨fun x y e₁ => injective_act grp.inclusion (eprod_ext ?_ ?_), ?_⟩
    · simpa [p] using e₁
    · have e₂ : act q x = act q y := by rw [← e, ← e, e₁]
      simpa [q] using e₂
    · intro x
      have h' : eprod x (f x) ∈ S := by simp [h]
      obtain ⟨z,hz⟩ := (emem_inclusion grp).mp h'
      exact ⟨z,by simp [p,hz]⟩
  refine ⟨inv p ≫ q, AddMonoidHom.ext fun x => ?_⟩
  rw [act_comp, ← e, act_inv_self]

def ofElt (f : Elt X →+ Elt Y) (comm : ∀ (a : P.Operator) x, f (a • x) = a • f x) :
    X ⟶ Y :=
  (exists_ofElt f comm).choose

@[simp] theorem act_ofElt (f : Elt X →+ Elt Y) (comm) :
    act (ofElt f comm) = f := (exists_ofElt f comm).choose_spec

-- Joint monicity even for infinite families.
theorem jointly_act_ext {ι : Sort*} {V : ι → P.RAb} (f : ∀ i, X ⟶ V i)
    (joint : ∀ (Y : P.RAb) (g h : Y ⟶ X), (∀ i, g ≫ f i = h ≫ f i) → g = h)
    {x y : Elt X} (e : ∀ i, act (f i) x = act (f i) y) : x = y := by
  let S := ⨅ i, kernelSubobject (f i)
  have he (z : Elt X) : z ∈ S.part ↔ ∀ i, act (f i) z = 0 := by simp [S]
  have h : S.arrow = 0 := joint _ _ _ fun i => act_ext fun t => by
    simpa using (he _).mp (arrow_emem S t) i
  have m : x-y ∈ S.part := by simp [he,e]
  obtain ⟨z,hz⟩ := emem_part.mp m
  rw [h,act_zero] at hz
  exact sub_eq_zero.mp hz.symm

section Pi

open RAb

variable {Q : Probe.{max u v}} {ι : Type v} {F : ι → Q.RAb}

theorem epi_elt_ext {x y : Elt (pi.{u,v} F)}
    (h : ∀ i, act (proj F i) x = act (proj F i) y) : x = y :=
  jointly_act_ext _ (fun _ _ _ => pi_ext) h

@[simp] theorem act_proj_piLift {Z : Q.RAb} (f : ∀ i, Z ⟶ F i) (i : ι) (z) :
    act (proj F i) (act (piLift.{u,v} f) z) = act (f i) z := by rw [← act_comp, piLift_proj]

@[simp] theorem act_proj_piMap {G : ι → Q.RAb} (f : ∀ i, F i ⟶ G i) (i : ι) (z) :
    act (proj G i) (act (piMap.{u,v} f) z) = act (f i) (act (proj F i) z) := by simp [piMap]

end Pi

end BSD.Probe.Element

end OAI.NumberTheory.BirchSwinnertonDyer
