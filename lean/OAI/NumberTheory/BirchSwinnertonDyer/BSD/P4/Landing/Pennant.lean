module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Quay
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Rep

/-!
# Mark classes on integral complexes after an exact realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

open _root_.HomologicalComplex HomologicalComplex mappingFiber Preadditive

variable {D : Type*} [Category* D] [Abelian D]
  (F : C ⥤ D)
  {W : D}

section
variable {X Y L : CochainComplex C ℤ}

/-- A class represented over b. -/
def Pennant (e : X ⟶ Y) (b : W ⟶ F.obj (Y.X 0))
    (a : W ⟶ F.obj ((mappingFiber e).homology 1)) : Prop :=
  ∃ z, IsRep (mappingFiber e) F 1 z a ∧ z ≫ F.map (snd e 1 0 rfl) = b

namespace Pennant

def frame (e : X ⟶ Y) (j : ℤ) :
    SumFrame (X.X (j+1)) (Y.X j) ((mappingFiber e).X (j+1)) :=
  ⟨fst e _, snd e _ _ rfl, inl e _, inr e _ _ rfl, inl_fst .., inl_snd ..,
    inr_fst .., inr_snd .., total ..⟩

variable {F} {e : X ⟶ Y} {b : W ⟶ F.obj (Y.X 0)}
  {a : W ⟶ F.obj ((mappingFiber e).homology 1)}

omit [Abelian D] in
lemma map {X' Y'} {e' : X' ⟶ Y'} (h : Pennant F e b a)
    (u : X ⟶ X') (v : Y ⟶ Y') (w : u ≫ e' = e ≫ v) :
    Pennant F e' (b ≫ F.map (v.f 0))
      (a ≫ F.map (homologyMap (mappingFiber.map e e' u v w) 1)) := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨_, hz.map _, ?_⟩
  rw [assoc, ← F.map_comp, map_f_snd, F.map_comp, assoc]

omit [Abelian D] in
lemma project_flag (h : Pennant F e b a) (f : Y ⟶ down.obj L) (w : e ≫ f = 0) :
    IsRep L F 1 (b ≫ F.map (f.f 0)) (a ≫ F.map (homologyMap (project e f w) 1)) := by
  obtain ⟨z,hz,rfl⟩ := h
  erw [assoc, ← F.map_comp, ← project_f_one e f w]
  exact hz.map _

variable [F.Additive]

lemma component (z : W ⟶ F.obj ((mappingFiber e).X 1)) :
    z ≫ F.map ((mappingFiber e).d 1 2) ≫ F.map (snd e 2 1 rfl) =
      (z ≫ F.map (fst e 1)) ≫ F.map (e.f 1) -
        (z ≫ F.map (snd e 1 0 rfl)) ≫ F.map (Y.d 0 1) := by
  rw [← F.map_comp, d_snd e 1 2 0 rfl rfl, F.map_sub, comp_sub, F.map_comp,
    F.map_comp, assoc, assoc]

lemma component_eq (z : W ⟶ F.obj ((mappingFiber e).X 1))
    (dz : z ≫ F.map ((mappingFiber e).d 1 (1+1)) = 0) :
    (z ≫ F.map (fst e 1)) ≫ F.map (e.f 1) =
      (z ≫ F.map (snd e 1 0 rfl)) ≫ F.map (Y.d 0 1) := by
  erw [← sub_eq_zero, ← component, ← assoc, dz, zero_comp]

variable [PreservesFiniteLimits F]

lemma unique [Mono (e.f 1)] (h : Pennant F e b a) {a'} (k : Pennant F e b a') :
    a = a' := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨y,hy,hy'⟩ := k
  have : y = z := by
    refine ((frame e 0).image F).hom_ext ?_ hy'
    change y ≫ F.map (fst e 1) = z ≫ F.map (fst e 1)
    rw [← cancel_mono (F.map (e.f 1)), component_eq y (hy.closed _),
      component_eq z (hz.closed _), hy']
  subst y
  exact hz.unique hy

variable [PreservesFiniteColimits F]

lemma of_ses {Z} {f : Y ⟶ Z} (h : IsSES e f)
    (d : (b ≫ F.map (f.f 0)) ≫ F.map (Z.d 0 1) = 0) : ∃ a, Pennant F e b a := by
  have h₁ := (h.f 1).map F
  have w : (b ≫ F.map (Y.d 0 1)) ≫ F.map (f.f 1) = 0 := by
    rw [assoc, ← F.map_comp, ← f.comm, F.map_comp, ← assoc, d]
  let x := h₁.lift _ w
  let z := ((frame e 0).image F).bin.lift x b
  have fst : z ≫ F.map (fst e 1) = x := ((frame e 0).image F).lift_fst ..
  have snd : z ≫ F.map (snd e 1 0 rfl) = b := ((frame e 0).image F).lift_snd ..
  have ee : x ≫ F.map (e.f 1) = b ≫ F.map (Y.d 0 1) := h₁.lift_f ..
  have dz : z ≫ F.map ((mappingFiber e).d 1 2) = 0 := by
    apply ((frame e 1).image F).hom_ext
    · have := ((h.f 2).map F).mono
      change _ ≫ F.map (mappingFiber.fst e 2) = _
      erw [zero_comp, assoc, ← F.map_comp, d_fst, F.map_comp, ← assoc, fst,
        ← cancel_mono (F.map (e.f 2)), zero_comp, assoc, ← F.map_comp, ← e.comm,
        F.map_comp, ← assoc, ee, assoc, ← F.map_comp, d_comp_d, F.map_zero, comp_zero]
    · change _ ≫ F.map (mappingFiber.snd e 2 1 rfl) = _
      erw [assoc, component, fst, snd, ee, sub_self, zero_comp]
  obtain ⟨a,ha⟩ := exists_isRep dz
  exact ⟨a,z,ha,snd⟩

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma lift_sub (x : W ⟶ F.obj (X.X 0)) {T : C} (v : T ⟶ Y.X 0)
    (dv : v ≫ Y.d 0 (0+1) = 0) (r : W ⟶ F.obj T) :
    Pennant F e ((x ≫ F.map (e.f 0)) - (r ≫ F.map v))
      (-(r ≫ F.map (Y.clsHom 0 v dv ≫ δ' e 0 1 rfl))) := by
  rw [clsHom_δ', ← zero_sub]
  refine ⟨_, (IsRep.boundary (K := mappingFiber e) (i := 1) 0 (x ≫ F.map (inl e 0))).sub
    ((isRep_clsHom _ F _ _ _).comp r), ?_⟩
  rw [sub_comp, assoc r, ← F.map_comp, assoc v, inr_snd, comp_id]
  rw [assoc, assoc, ← F.map_comp, ← F.map_comp, ← assoc (inl ..), inl_d e 0 1 rfl,
    add_comp, assoc, assoc, inl_snd, comp_zero, inr_snd, comp_id, zero_add]

end Pennant
end

namespace Seal
variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}
  {H G B R : CochainComplex C ℤ}
  {U : ∀ i, Slot p (H.X i)}
  {c t : ℝ} (s : Seal H U R c t)
  (g : G ⟶ H) (j : G ⟶ B)

variable (b : W ⟶ F.obj (B.X 1)) (n : W ⟶ F.obj (s.MC.X 1))

def oar : W ⟶ F.obj ((down.obj B ⊞ down.obj s.MC).X 0) :=
  (b ≫ F.map (Quay.room s B 0).inl) + (n ≫ F.map (Quay.room s B 0).inr)

/-- Representing the mark class. -/
abbrev Mark (a : W ⟶ F.obj ((s.KX g j).homology 1)) :=
  Pennant F (s.entry g j) (oar F s b n) a

variable {F s g j b n} {a : W ⟶ F.obj ((s.KX g j).homology 1)}

variable [F.Additive]

lemma Mark.arch {X : CochainComplex C ℤ} {e : X ⟶ down.obj B}
    (ha : Mark F s g j b n a) (u : down.obj (s.XN g) ⟶ X)
    (w : u ≫ e = s.entry g j ≫ biprod.fst) :
    Pennant F e b (a ≫ F.map (homologyMap
      (mappingFiber.map _ _ u _ w) 1)) := by
  have e' : oar F s b n ≫ F.map (Quay.room s B 0).fst = b := by
    erw [oar, add_comp, assoc, assoc, ← F.map_comp, ← F.map_comp,
      SumFrame.inl_fst, SumFrame.inr_fst, F.map_id, F.map_zero, comp_id, comp_zero, add_zero]
  exact e' ▸ Pennant.map ha _ _ w

end Seal

namespace Quay

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}
  {H G B R : CochainComplex C ℤ}
  {U : ∀ i, Slot p (H.X i)}
  {c t : ℝ} (s : Seal H U R c t)
  (g : G ⟶ H) (j : G ⟶ B)

variable {s g j} {Y : CochainComplex C ℤ}
  (q : Quay s g j Y)

variable (b : W ⟶ F.obj (B.X 1)) (n : W ⟶ F.obj (s.MC.X 1))

def landRep : W ⟶ F.obj (q.lattice.X 1) :=
  Seal.oar F s b n ≫ F.map (q.unload.f 0)

lemma landRep_eq :
    landRep F q b n = (b ≫ F.map (q.putB.f 1)) + (n ≫ F.map (q.putM.f 1)) := by
  have l : (room s B 0).inl ≫ q.unload.f 0 = q.putB.f 1 :=
    congr_hom (biprod.inl_desc (down.map q.putB) (down.map q.putM)) 0
  have r : (room s B 0).inr ≫ q.unload.f 0 = q.putM.f 1 :=
    congr_hom (biprod.inr_desc (down.map q.putB) (down.map q.putM)) 0
  erw [landRep, Seal.oar, add_comp, assoc, assoc, ← F.map_comp, ← F.map_comp, l, r]

lemma landRep_ι :
    landRep F q b n ≫ F.map (q.stable.ι.f 1) =
      (b ≫ F.map (q.qB.f 1)) + (n ≫ F.map (q.qM.f 1)) := by
  rw [landRep_eq, add_comp, assoc, assoc, ← F.map_comp, ← F.map_comp,
    ← comp_f, ← comp_f, putB_ι, putM_ι]

variable {F b n} {a : W ⟶ F.obj ((s.KX g j).homology 1)}

lemma flag (ha : Seal.Mark F s g j b n a) :
    IsRep q.lattice F 1 (landRep F q b n) (a ≫ F.map (homologyMap q.land 1)) :=
  Pennant.project_flag ha _ q.ses.zero

variable [F.Additive] [PreservesFiniteLimits F]

lemma exists_mark [PreservesFiniteColimits F]
    (d : ((b ≫ F.map (q.qB.f 1)) + (n ≫ F.map (q.qM.f 1))) ≫ F.map (Y.d 1 2) = 0) :
    ∃ a, Seal.Mark F s g j b n a := by
  apply Pennant.of_ses q.ses
  change landRep F q b n ≫ F.map (q.lattice.d 1 2) = 0
  rw [← cancel_mono (F.map (q.stable.ι.f 2)), assoc, ← F.map_comp, ← q.stable.ι.comm,
    F.map_comp, ← assoc, landRep_ι, d, zero_comp]

include q in
lemma unique (ha : Seal.Mark F s g j b n a) {a'} (ha' : Seal.Mark F s g j b n a') :
    a = a' :=
  have := (q.ses.f 1).mono
  Pennant.unique ha ha'

end Quay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
