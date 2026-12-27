module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthStatic

/-!
# Static and polynomial moment propagators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C]

namespace PMCat

variable (C) in
lemma static_preserves :
    (weightSys C).Preserves (pmSys C) (Formal.embed C) (fun _ => 0) where
  continuous := (EntCat.static_preserves.{_, _, 0} C).continuous
  good h := of_pmweight (PMWeight.const h.weight)

variable (C) in
omit [CostLinear ℝ C] in
lemma head_preserves :
    (pmSys C).Preserves (weightSys C) (Formal.head C) (fun _ => ()) where
  continuous := (EntCat.head_preserves.{_, _, 0} C).continuous
  good h := of_weight h.pmweight.head

variable (C)

/-- Static propagators embed into moment propagators. -/
abbrev static : PropCat C ⥤ PMCat C := (static_preserves C).lift

/-- Specialize at zero. -/
abbrev head : PMCat C ⥤ PropCat C := (head_preserves C).lift

lemma static_entire : static C ⋙ entire C = EntCat.static C := rfl
lemma entire_head : entire C ⋙ EntCat.head C = head C := rfl

@[simp] lemma static_head : static C ⋙ head C = 𝟭 _ := rfl

variable {C}
variable {X Y : PropCat C} {A B : PMCat C}

@[simp] lemma static_obj_seq (X : PropCat C) :
    ((static C).obj X).seq = X.seq.formal := rfl

@[simp] lemma static_map_mat (f : X ⟶ Y) :
    ((static C).map f).mat = f.mat.formal := rfl

@[simp] lemma head_obj_seq (A : PMCat C) :
    ((head C).obj A).seq = A.seq.base := rfl

@[simp] lemma head_map_mat (f : A ⟶ B) :
    ((head C).map f).mat = f.mat.head := rfl

instance : (static C).Faithful where
  map_injective h := congrArg (head C |>.map) h

end PMCat

variable {I : Type*} {u : I → ℝ} {r : I → ℝᵒᵈ × ℝ} {l : I → Label} {w : I → ℝ}

lemma DWt.pmformal {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    (h : PWt u l w F) : PMWt u l (fun _ => 0) w (fun i => (F i).formal) :=
  h.map (PMCat.static_preserves C)

lemma DBound.pmformal {X Y : DSeq C} {F : Mat X Y} {k}
    (h : PBound k F) : PMBound k 0 F.formal :=
  DWt.pmformal h

omit [CostLinear ℝ C] in
lemma DWt.pmhead {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    (h : PMWt u l r w F) : PWt u l w (fun i => (F i).head) :=
  h.map (PMCat.head_preserves C)

omit [CostLinear ℝ C] in
lemma DBound.pmhead {X Y : DSeq (Formal C)} {F : Mat X Y} {k r}
    (h : PMBound k r F) : PBound k F.head :=
  DWt.pmhead h

lemma Delayed.pmstatic {X Y : PropCat C} {f : X ⟶ Y} {a}
    (h : Delayed a f) : Delayed a ((PMCat.static C).map f) :=
  h.map (PMCat.static_preserves C)

lemma Delayed.pmhead {X Y : PMCat C} {f : X ⟶ Y} {a}
    (h : Delayed a f) : Delayed a ((PMCat.head C).map f) :=
  h.map (PMCat.head_preserves C)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
