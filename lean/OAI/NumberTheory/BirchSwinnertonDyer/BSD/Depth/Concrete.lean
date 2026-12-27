module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Operations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

universe w w' v u₀

variable (C : Type u₀) [Category.{v} C] [Preadditive C] [CostCat C]

abbrev weightSys : WSys.{w} C Unit where
  Good u _ w f := Weight u w f

abbrev entireSys : WSys.{w} (Formal C) Unit where
  Good u _ w f := EWeight u w f

/-- The depth category of static propagators. -/
abbrev PropCat := DCat (weightSys.{0} C)

/-- The depth category of analytic propagators, entire. -/
abbrev EntCat := DCat (entireSys.{0} C)

section

variable {C} {I : Type*}

/-- Static propagation bound. -/
abbrev PWt {X Y : I → DSeq C} (u : I → ℝ) (l : I → Label) (w : I → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) :=
  DWt (weightSys C) u l (fun _ => ()) w F

/-- Analytic propagation bound. -/
abbrev EWt {X Y : I → DSeq (Formal C)} (u : I → ℝ) (l : I → Label) (w : I → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) :=
  DWt (entireSys C) u l (fun _ => ()) w F

abbrev PBound {X Y : DSeq C} (l : Label) (F : Mat X Y) :=
  DBound (weightSys.{0} C) l () F

abbrev EBound {X Y : DSeq (Formal C)} (l : Label) (F : Mat X Y) :=
  DBound (entireSys.{0} C) l () F

abbrev DSeq.formal (X : DSeq C) : DSeq (Formal C) := X.map Formal.of

abbrev DSeq.base (X : DSeq (Formal C)) : DSeq C := X.map Formal.base

abbrev DSeq.prop (X : DSeq C) : PropCat C := ⟨X⟩

abbrev DSeq.ent (X : DSeq C) : EntCat C := ⟨X.formal⟩

end

section
variable {C} {I : Type*} {u w : I → ℝ}

lemma WSys.Good.weight {X Y : I → C} {f : ∀ i, X i ⟶ Y i} {r}
    (h : (weightSys C).Good u r w f) : Weight u w f :=
  h

lemma of_weight {X Y : I → C} {f : ∀ i, X i ⟶ Y i} {r}
    (h : Weight u w f) : (weightSys C).Good u r w f :=
  h

lemma of_eweight {X Y : I → Formal C} {f : ∀ i, X i ⟶ Y i} {r}
    (h : EWeight u w f) : (entireSys C).Good u r w f :=
  h

lemma WSys.Good.eweight {X Y : I → Formal C} {f : ∀ i, X i ⟶ Y i} {r}
    (h : (entireSys C).Good u r w f) : EWeight u w f :=
  h

end

instance : (weightSys.{w} C).Reindexes (weightSys.{w'} C) where
  reindex h e := ScaledWeight.reindex h e

instance : (entireSys.{w} C).Reindexes (entireSys.{w'} C) where
  reindex h e := h.eweight.reindex e

/-! ## Categories -/

instance : (weightSys.{w} C).Law where
  reindex h e := ScaledWeight.reindex h e
  mono h hu := ScaledWeight.mono h hu
  relax h _ := h
  of_le_add h _ hp hw := ScaledWeight.of_le_add h hp hw
  glue p hp hn := ScaledWeight.cases p hp hn
  zero := ScaledWeight.zero
  id := ScaledWeight.id
  add h h' := ScaledWeight.add h h'
  neg h := ScaledWeight.neg h
  comp h h' := ScaledWeight.comp h h'
  chain hn h := ScaledWeight.chain hn h
  series {_ _ _ _ _ w _ f} d fin card h :=
    ⟨Weight.summable (F := f) (w := w) ⟨d,fin,card⟩ h,
      Weight.tsum (F := f) ⟨d,fin,card⟩ h⟩

instance (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    WSys.LawLinear 𝕜 (weightSys.{w} C) where
  smul h _ _ ha := (ScaledWeight.smul h ha).of_le (fun _ => (add_comm ..).le)

instance : (entireSys.{w} C).Law where
  reindex h e := h.eweight.reindex e
  mono h hu := h.eweight.mono hu
  relax h _ := h
  of_le_add h _ hp hw := h.eweight.of_le_add hp hw
  glue {_ _ _ _ _ _ F} p hp hn := EWeight.cases (F := F) p hp.eweight hn.eweight
  zero {_ X Y} := EWeight.zero (X := fun i => (X i).base) (Y := fun i => (Y i).base)
  id {_ X} := EWeight.id (X := fun i => (X i).base)
  add h h' := h.eweight.add h'.eweight
  neg h := h.eweight.neg
  comp h h' := h.eweight.comp h'.eweight
  chain {_ _ _ X _ w F} hn h := EWeight.chain (X := X) (w := w) (F := F) hn h
  series {_ _ _ _ _ w _ f} d fin card h :=
    ⟨EWeight.summable (F := f) (w := w) ⟨d,fin,card⟩ h,
      EWeight.tsum (F := f) ⟨d,fin,card⟩ h⟩

instance (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    WSys.LawLinear 𝕜 (entireSys.{w} C) where
  smul h _ _ ha := (h.eweight.smul ha).of_le (fun _ => (add_comm ..).le)

/-! ## Convenience lemmas for concrete systems

In particular, for passing across indexing universes (`.pbound`, `.ebound`,
`.pconst`, `.econst`, `.preindex`, `.ereindex`).
-/

variable {C} {I J : Type*} {u : I → ℝ} {l : I → Label} {w : I → ℝ}

section Static

variable {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}

lemma DWt.pbound (h : PWt u l w F) (i : I) :
    PBound (l i) (F i) :=
  (h.toBound i).transfer (weightSys C)

lemma DWt.preindex (h : PWt u l w F) (e : J → I) :
    PWt (fun j => u (e j)) (fun j => l (e j)) (fun j => w (e j)) (fun j => F (e j)) :=
  h.rebase (weightSys C) e

lemma DBound.pconst {X Y : DSeq C} {F : Mat X Y} {k}
    (h : PBound k F) (u : I → ℝ) :
    PWt u (fun _ => k) (fun _ => 0) (fun _ => F) :=
  (h.transfer (weightSys C)).const u

lemma MatSystem.Hom.pbound {X Y : PropCat C} (f : X ⟶ Y) :
    ∃ k, PBound k f.mat := by
  obtain ⟨k,_,h⟩ := f.bound
  exact ⟨k,h⟩

end Static

section Analytic

variable {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}

lemma DWt.ebound (h : EWt u l w F) (i : I) :
    EBound (l i) (F i) :=
  (h.toBound i).transfer (entireSys C)

lemma DWt.ereindex (h : EWt u l w F) (e : J → I) :
    EWt (fun j => u (e j)) (fun j => l (e j)) (fun j => w (e j)) (fun j => F (e j)) :=
  h.rebase (entireSys C) e

lemma DBound.econst {X Y : DSeq (Formal C)} {F : Mat X Y} {k}
    (h : EBound k F) (u : I → ℝ) :
    EWt u (fun _ => k) (fun _ => 0) (fun _ => F) :=
  (h.transfer (entireSys C)).const u

lemma MatSystem.Hom.ebound {X Y : EntCat C} (f : X ⟶ Y) :
    ∃ k, EBound k f.mat := by
  obtain ⟨k,_,h⟩ := f.bound
  exact ⟨k,h⟩

end Analytic

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
