module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete

/-!
# Propagators with polynomial moment estimates

`PMWt`, `PMBound`, `PMCat` for a real-linear cost category.
The auxiliary label takes values in `ℝᵒᵈ × ℝ`: support intervals.

The static analogues are `PWt`, `PBound` and `PropCat`. For entire
propagators, see `EWt`, `EBound` and `EntCat`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

universe w w'

variable (C : Type*) [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]

/-- Depth category of analytic propagators with polynomial moment estimates. -/
abbrev PMCat := DCat (pmSys.{0} C)

variable {C} {I J : Type*}

/-- Propagation bound with polynomial moments. -/
abbrev PMWt {X Y : I → DSeq (Formal C)}
    (u : I → ℝ) (l : I → Label) (r : I → ℝᵒᵈ × ℝ) (w : I → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) :=
  DWt (pmSys C) u l r w F

abbrev PMBound {X Y : DSeq (Formal C)} (l : Label) (r : ℝᵒᵈ × ℝ) (F : Mat X Y) :=
  DBound (pmSys.{0} C) l r F

abbrev DSeq.pm (X : DSeq C) : PMCat C := ⟨X.formal⟩

variable {u w : I → ℝ} {l : I → Label} {r : I → ℝᵒᵈ × ℝ}

lemma WSys.Good.pmweight {X Y : I → Formal C} {f : ∀ i, X i ⟶ Y i}
    (h : (pmSys C).Good u r w f) :
    PMWeight u (fun i => (r i).1) (fun i => (r i).2) w f :=
  h

lemma of_pmweight {X Y : I → Formal C} {f : ∀ i, X i ⟶ Y i}
    (h : PMWeight u (fun i => (r i).1) (fun i => (r i).2) w f) :
    (pmSys C).Good u r w f :=
  h

instance : (pmSys.{w} C).Reindexes (pmSys.{w'} C) where
  reindex h e := h.pmweight.reindex e

variable [CostLinear ℝ C]
variable {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}

lemma DWt.pmbound (h : PMWt u l r w F) (i : I) :
    PMBound (l i) (r i) (F i) :=
  (h.toBound i).transfer (pmSys C)

omit [CostLinear ℝ C] in
lemma DWt.pmreindex (h : PMWt u l r w F) (e : J → I) :
    PMWt (fun j => u (e j)) (fun j => l (e j)) (fun j => r (e j))
      (fun j => w (e j)) (fun j => F (e j)) :=
  h.rebase (pmSys C) e

lemma DBound.pmconst {X Y : DSeq (Formal C)} {F : Mat X Y} {k r}
    (h : PMBound k r F) (u : I → ℝ) :
    PMWt u (fun _ => k) (fun _ => r) (fun _ => 0) (fun _ => F) :=
  (h.transfer (pmSys C)).const u

omit [CostLinear ℝ C] in
lemma MatSystem.Hom.pmbound {X Y : PMCat C} (f : X ⟶ Y) :
    ∃ k r, PMBound k r f.mat :=
  f.bound

/-! ## Forgetting to entire propagators -/

lemma DWt.entire (h : PMWt u l r w F)
    (ha : Poly u (fun i => (r i).1)) (hb : Poly u (fun i => (r i).2)) :
    EWt u l w F :=
  ⟨h.source, h.target, h.regular, of_eweight <|
    h.entries.pmweight.entire
      ((ha.comp Entry.i).mono (Entry.poly u))
      ((hb.comp Entry.i).mono (Entry.poly u))⟩

lemma DBound.entire {X Y : DSeq (Formal C)} {F : Mat X Y} {k r}
    (h : PMBound k r F) : EBound k F :=
  DWt.entire h (Poly.const ..) (Poly.const ..)

namespace PMCat

variable (C) in
/-- View moment propagators as entire propagators. -/
abbrev entire : PMCat C ⥤ EntCat C where
  obj X := ⟨X.seq⟩
  map f := ⟨f.mat, by
    obtain ⟨k,r,h⟩ := f.pmbound
    exact h.entire.isPropagator⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y : PMCat C}

@[simp] lemma entire_obj_seq (X : PMCat C) : ((entire C).obj X).seq = X.seq := rfl

@[simp] lemma entire_map_mat (f : X ⟶ Y) : ((entire C).map f).mat = f.mat := rfl

instance : (entire C).Faithful where
  map_injective {X Y _ _} h := by
    ext
    exact congrArg (fun f : (entire C).obj X ⟶ (entire C).obj Y => f _ _ _) h

instance : (entire C).Additive where
  map_add := rfl

instance (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    (entire C).Linear 𝕜 where
  map_smul _ _ := rfl

end PMCat

lemma Delayed.pmentire {X Y : PMCat C} {a : ℝ} {f : X ⟶ Y} (h : Delayed a f) :
    Delayed a ((PMCat.entire C).map f) := by
  obtain ⟨k,r,ha,hf⟩ := h
  exact ⟨k,(),ha,hf.entire⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
