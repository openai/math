module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-! # Binary product cuts -/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
open HeckeWeil.AR

variable {C : Stage} {X Y X' Y' : C.Obj}
variable {U U' : X.Cut} {V V' : Y.Cut} {W : (X ×ₒ Y).Cut}

@[gcongr] theorem prod_mono (h : U ≤ U') (h' : V ≤ V') : U.prod V ≤ U'.prod V' :=
  fun _ hx => ⟨h hx.1,h' hx.2⟩

theorem le_prod : W ≤ U.prod V ↔ (fst X Y).map W ≤ U ∧ (snd X Y).map W ≤ V := by
  rw [Hom.gc, Hom.gc, ← le_inf_iff]
  rfl

@[simp] theorem prod_le_prod : U.prod V ≤ U'.prod V' ↔ U ≤ U' ∧ V ≤ V' := by
  rw [le_prod, fst_map_prod, snd_map_prod]

@[simp] theorem prod_eq_prod : U.prod V = U'.prod V' ↔ U = U' ∧ V = V' := by
  rw [le_antisymm_iff, prod_le_prod, prod_le_prod, and_and_and_comm,
    ← le_antisymm_iff, ← le_antisymm_iff]

theorem prod_le : U.prod V ≤ W ↔ (inl X Y).map U ≤ W ∧ (inr X Y).map V ≤ W := by
  simp only [Hom.map_le]
  constructor
  · exact fun h => ⟨fun _ hx => h ⟨hx,V.zero_mem⟩, fun _ hy => h ⟨U.zero_mem,hy⟩⟩
  · rintro ⟨h,k⟩ ⟨x,y⟩ hp
    have e : inl X Y x + inr X Y y = (x,y) := Prod.ext (add_zero x) (zero_add y)
    exact e ▸ W.add_mem (h hp.1) (k hp.2)

@[simp] theorem prod_bot_bot : (⊥ : X.Cut).prod (⊥ : Y.Cut) = ⊥ :=
  le_bot_iff.mp (prod_le.mpr (by simp))

variable (U U' V V')

theorem prod_eq_inf : U.prod V = (fst X Y).comap U ⊓ (snd X Y).comap V := rfl

theorem prod_eq_sup : U.prod V = (inl X Y).map U ⊔ (inr X Y).map V :=
  eq_of_forall_ge_iff fun _ => by rw [prod_le, sup_le_iff]

theorem prod_inf :
    (U ⊓ U').prod (V ⊓ V') = U.prod V ⊓ U'.prod V' :=
  eq_of_forall_le_iff fun _ => by
    rw [le_prod, le_inf_iff, le_inf_iff, le_inf_iff, le_prod, le_prod, and_and_and_comm]

theorem prod_sup :
    (U ⊔ U').prod (V ⊔ V') = U.prod V ⊔ U'.prod V' := by
  rw [prod_eq_sup, prod_eq_sup, prod_eq_sup, Hom.map_sup, Hom.map_sup, sup_sup_sup_comm]

@[simp] theorem inl_comap_prod : (inl X Y).comap (U.prod V) = U := by
  ext; simp

@[simp] theorem inr_comap_prod : (inr X Y).comap (U.prod V) = V := by
  ext; simp

theorem inl_map (Y : C.Obj) : (inl X Y).map U = U.prod ⊥ := by simp [prod_eq_sup]
theorem inr_map (X : C.Obj) : (inr X Y).map V = (⊥ : X.Cut).prod V := by simp [prod_eq_sup]
theorem fst_comap (Y : C.Obj) : (fst X Y).comap U = U.prod ⊤ := by simp [prod_eq_inf]
theorem snd_comap (X : C.Obj) : (snd X Y).comap V = (⊤ : X.Cut).prod V := by simp [prod_eq_inf]

section
variable (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')

theorem prodMap_comap_prod (U V) :
    (f.prodMap g).comap (Cut.prod U V) = (f.comap U).prod (g.comap V) := rfl

theorem prodMap_map_prod (U V) :
    (f.prodMap g).map (Cut.prod U V) = (f.map U).prod (g.map V) := by
  ext ⟨x,y⟩
  rw [Hom.mem_map, mem_prod, Hom.mem_map, Hom.mem_map]
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨⟨_,h.1,congrArg Prod.fst e⟩, ⟨_,h.2,congrArg Prod.snd e⟩⟩
  · rintro ⟨⟨x,hx,e⟩,⟨y,hy,e'⟩⟩
    exact ⟨(x,y),⟨hx,hy⟩,Prod.ext e e'⟩

theorem prodMap_range : (f.prodMap g).range = f.range.prod g.range := by
  rw [Hom.range, ← prod_top_top, prodMap_map_prod]; rfl

theorem prodMap_ker : (f.prodMap g).ker = f.ker.prod g.ker := by
  rw [Hom.ker, ← prod_bot_bot]; rfl

end

theorem gap_prod :
    gap (U.prod V) (U'.prod V') = gap U U' + gap V V' := by
  simp only [gap_eq, ← prod_inf, len_prod]
  rw [add_sub_add_comm]

variable [C.Full]

theorem dist_prod :
    dist (U.prod V) (U'.prod V') = dist U U' + dist V V' := by
  simp only [dist_eq_d1, d1_eq, gap_prod]
  rw [add_add_add_comm]

@[fun_prop] theorem continuous_prod {A : Type*} [TopologicalSpace A]
    {f : A → X.Cut} {g : A → Y.Cut} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => (f i).prod (g i)) :=
  ((fst X Y).continuous_comap.comp hf).inf ((snd X Y).continuous_comap.comp hg)

variable {ι : Sort*} (f : ι → X.Cut) (g : ι → Y.Cut)

theorem prod_iSup :
    (⨆ i, f i).prod (⨆ i, g i) = ⨆ i, (f i).prod (g i) :=
  eq_of_forall_ge_iff fun _ => by
    simp only [iSup_le_iff, prod_le, Hom.map_iSup, forall_and]

theorem prod_iInf :
    (⨅ i, f i).prod (⨅ i, g i) = ⨅ i, (f i).prod (g i) :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_iInf_iff, le_prod, forall_and]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
