module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthMap

/-!
# Static and entire propagators

Embedding static propagators as entire ones, with left inverse at zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C]

namespace Mat

variable {X Y : DSeq C} {A B : DSeq (Formal C)}

/-- A matrix as a formal one. -/
def formal (F : Mat X Y) : Mat X.formal Y.formal := F.map (Formal.embed C)

/-- Coefficient zero. -/
def head (G : Mat A B) : Mat A.base B.base := G.map (Formal.head C)

@[simp] lemma formal_apply (F : Mat X Y) (i j) :
    F.formal i j = Formal.const (F i j) := rfl
@[simp] lemma head_apply (G : Mat A B) (i j) : G.head i j = G i j 0 := rfl

@[simp] lemma head_formal (F : Mat X Y) : F.formal.head = F := rfl

@[simp] lemma formal_id : (id X).formal = id X.formal :=
  map_id _
@[simp] lemma head_id : (id A).head = id A.base :=
  map_id _

@[simp] lemma formal_zero : (0 : Mat X Y).formal = 0 := map_zero _
@[simp] lemma head_zero : (0 : Mat A B).head = 0 := rfl

@[simp] lemma formal_add (F G : Mat X Y) :
    (F + G).formal = F.formal + G.formal :=
  map_add _ _ _
@[simp] lemma head_add (F G : Mat A B) : (F + G).head = F.head + G.head := rfl
@[simp] lemma formal_neg (F : Mat X Y) : (-F).formal = -F.formal :=
  map_neg _ _
@[simp] lemma head_neg (F : Mat A B) : (-F).head = -F.head := rfl

@[simp] lemma formal_smul {R : Type*} [Semiring R] [Linear R C]
    (r : R) (F : Mat X Y) : (r • F).formal = r • F.formal :=
  map_smul _ _ _
@[simp] lemma head_smul {R : Type*} [Semiring R] [Linear R C]
    (r : R) (F : Mat A B) : (r • F).head = r • F.head := rfl

end Mat

variable [CostCat C]

namespace EntCat

lemma static_preserves (C : Type*) [Category* C] [Preadditive C] [CostCat C] :
    (weightSys C).Preserves (entireSys C) (Formal.embed C) (fun _ => ()) where
  continuous _ _ := by
    apply Formal.continuous_iff.mpr
    rintro (_ | n)
    · exact continuous_id
    · exact continuous_const
  good h := of_eweight (EWeight.const h.weight)

lemma head_preserves (C : Type*) [Category* C] [Preadditive C] [CostCat C] :
    (entireSys C).Preserves (weightSys C) (Formal.head C) (fun _ => ()) where
  continuous _ _ := continuous_apply _
  good h := by
    apply of_weight
    have hh := (h.eweight 0).reindex (fun i => (i,0))
    simp only [Nat.cast_zero, Bound.ell_zero, add_zero, mul_zero, sub_zero] at hh
    exact hh.mono (Bound.Poly.refl _).abs

variable (C)

/-- Static propagators embed into entire ones. -/
abbrev static : PropCat C ⥤ EntCat C := (static_preserves C).lift

/-- Specialize at zero. -/
abbrev head : EntCat C ⥤ PropCat C := (head_preserves C).lift

@[simp] lemma static_head : static C ⋙ head C = 𝟭 _ := rfl

variable {C}
variable {X Y : PropCat C} {A B : EntCat C}

@[simp] lemma static_obj_seq (X : PropCat C) :
    ((static C).obj X).seq = X.seq.formal := rfl

@[simp] lemma static_map_mat (f : X ⟶ Y) :
    ((static C).map f).mat = f.mat.formal := rfl

@[simp] lemma head_obj_seq (A : EntCat C) :
    ((head C).obj A).seq = A.seq.base := rfl

@[simp] lemma head_map_mat (f : A ⟶ B) :
    ((head C).map f).mat = f.mat.head := rfl

instance : (static C).Faithful where
  map_injective h := congrArg (head C |>.map) h

end EntCat

namespace Mat

lemma formal_comp {X Y Z : DSeq C} {F : Mat X Y} {G : Mat Y Z}
    (h : F.Pair G) : (F.comp G).formal = F.formal.comp G.formal :=
  map_comp (Formal.embed C) (EntCat.static_preserves.{_, _, 0} C).continuous h

lemma head_comp {X Y Z : DSeq (Formal C)} {F : Mat X Y} {G : Mat Y Z}
    (h : F.Pair G) : (F.comp G).head = F.head.comp G.head :=
  map_comp (Formal.head C) (EntCat.head_preserves.{_, _, 0} C).continuous h

end Mat

variable {I : Type*} {u : I → ℝ} {l : I → Label} {w : I → ℝ}

lemma DWt.eformal {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    (h : PWt u l w F) : EWt u l w (fun i => (F i).formal) :=
  h.map (EntCat.static_preserves C)

lemma DBound.eformal {X Y : DSeq C} {F : Mat X Y} {k}
    (h : PBound k F) : EBound k F.formal :=
  DWt.eformal h

lemma DWt.ehead {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    (h : EWt u l w F) : PWt u l w (fun i => (F i).head) :=
  h.map (EntCat.head_preserves C)

lemma DBound.ehead {X Y : DSeq (Formal C)} {F : Mat X Y} {k}
    (h : EBound k F) : PBound k F.head :=
  DWt.ehead h

lemma Delayed.estatic {X Y : PropCat C} {f : X ⟶ Y} {a}
    (h : Delayed a f) : Delayed a ((EntCat.static C).map f) :=
  h.map (EntCat.static_preserves C)

lemma Delayed.ehead {X Y : EntCat C} {f : X ⟶ Y} {a}
    (h : Delayed a f) : Delayed a ((EntCat.head C).map f) :=
  h.map (EntCat.head_preserves C)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
