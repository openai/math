module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter

/-!
# Recentering and evaluation

For propagation and decay estimates on entire matrices. Includes
functors on entire propagators and compatibility with emission.

To handle composition with infinitely many intermediate coordinates,
we bound arbitrary partial sums uniformly by applying the propagation
calculus to a masked matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol Filter Topology

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C]

namespace Mat

variable {X Y : DSeq (Formal C)}

/-- Evaluate entries. -/
def eval (F : Mat X Y) (z : 𝕜) : Mat X.base Y.base :=
  of (fun y x => Formal.eval (F y x) z)

/-- Substitute `z + r * ζ` in each entry. -/
def center (F : Mat X Y) (z r : 𝕜) : Mat X Y :=
  of (fun y x => Formal.center (F y x) z r)

@[simp] lemma eval_apply (F : Mat X Y) (z : 𝕜) (y x) :
    F.eval z y x = Formal.eval (F y x) z := rfl

@[simp] lemma center_apply (F : Mat X Y) (z r : 𝕜) (y x) :
    F.center z r y x = Formal.center (F y x) z r := rfl

@[simp] lemma eval_zero (F : Mat X Y) : F.eval (0:𝕜) = F.head := by
  ext; simp

@[simp] lemma center_head (F : Mat X Y) (z r : 𝕜) : (F.center z r).head = F.eval z := by
  ext; simp

@[simp] lemma center_zero_one (F : Mat X Y) : F.center (0:𝕜) 1 = F := by
  apply Mat.ext
  intros
  exact Formal.center_zero_one _

@[simp] lemma eval_formal {A B : DSeq C} (F : Mat A B) (z : 𝕜) :
    F.formal.eval z = F := by ext; simp

@[simp] lemma center_formal {A B : DSeq C} (F : Mat A B) (z r : 𝕜) :
    F.formal.center z r = F.formal := by ext; simp

@[simp] lemma zero_eval (z : 𝕜) : (0 : Mat X Y).eval z = 0 := by
  simpa only [formal_zero] using eval_formal (0 : Mat X.base Y.base) z

@[simp] lemma zero_center (z r : 𝕜) : (0 : Mat X Y).center z r = 0 := by
  simpa only [formal_zero] using center_formal (0 : Mat X.base Y.base) z r

@[simp] lemma id_eval (z : 𝕜) : (id X).eval z = id X.base := by
  simpa only [formal_id] using eval_formal (id X.base) z

@[simp] lemma id_center (z r : 𝕜) : (id X).center z r = id X := by
  simpa only [formal_id] using center_formal (id X.base) z r

/-- Entrywise entirety. -/
def EntireEntries (F : Mat X Y) : Prop :=
  ∀ y x, IsEntire (F y x)

namespace EntireEntries

variable [CostLinear 𝕜 C] {F G : Mat X Y}

lemma center_add (h : EntireEntries F) (k : EntireEntries G) (z r : 𝕜) :
    (F + G).center z r = F.center z r + G.center z r :=
  Mat.ext (fun y x => (h y x).center_add (k y x) z r)

lemma eval_add (h : EntireEntries F) (k : EntireEntries G) (z : 𝕜) :
    (F + G).eval z = F.eval z + G.eval z :=
  Mat.ext (fun y x => (h y x).eval_add (k y x) z)

lemma center_smul (h : EntireEntries F) (a z r : 𝕜) :
    (a • F).center z r = a • F.center z r :=
  Mat.ext (fun y x => (h y x).center_smul a z r)

lemma eval_smul (h : EntireEntries F) (a z : 𝕜) :
    (a • F).eval z = a • F.eval z :=
  Mat.ext (fun y x => (h y x).eval_smul a z)

lemma center_center (h : EntireEntries F) (z r z' r' : 𝕜) :
    (F.center z r).center z' r' = F.center (z + r*z') (r*r') :=
  Mat.ext (fun y x => (h y x).center_center ..)

lemma eval_center (h : EntireEntries F) (z r z' : 𝕜) :
    (F.center z r).eval z' = F.eval (z + r*z') :=
  Mat.ext (fun y x => (h y x).eval_center ..)

lemma hasSum_center (h : EntireEntries F) (z r : 𝕜) (n : ℕ) :
    HasSum (fun m => Formal.bin z r m n • F.coeff m) ((F.center z r).coeff n) :=
  Mat.hasSum_iff.mpr (fun y x => (h y x).hasSum_center z r n)

lemma hasSum_eval (h : EntireEntries F) (z : 𝕜) :
    HasSum (fun m => z^m • F.coeff m) (F.eval z) :=
  Mat.hasSum_iff.mpr (fun y x => (h y x).hasSum_eval z)

lemma continuous_center (h : EntireEntries F) :
    Continuous (fun p : 𝕜 × 𝕜 => F.center p.1 p.2) :=
  continuous_iff_continuousAt.mpr (fun _ => Mat.tendsto_iff.mpr fun y x =>
    (h y x).continuous_center.continuousAt)

lemma continuous_eval (h : EntireEntries F) :
    Continuous (fun z : 𝕜 => F.eval z) :=
  continuous_iff_continuousAt.mpr (fun _ => Mat.tendsto_iff.mpr fun y x =>
    (h y x).continuous_eval.continuousAt)

end EntireEntries
end Mat

section
variable {I : Type*} {X Y : I → DSeq (Formal C)} {u w : I → ℝ} {l : I → Label}
    {F : ∀ i, Mat (X i) (Y i)} {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ}
    {c : I → ℝ}

lemma DWt.entireEntries (h : EWt u l w F) (i : I) :
    (F i).EntireEntries :=
  fun y x => h.entries.eweight.isEntire ⟨i,x,y⟩

lemma DecayWt.entireEntries (h : EDecay u F p q c w) (i : I) :
    (F i).EntireEntries :=
  fun y x => h.entries.eweight.isEntire ⟨i,x,y⟩

variable [CostLinear 𝕜 C] {z r : I → 𝕜} {R : ℝ}

lemma DWt.center_bounded (h : EWt u l w F)
    (hz : ∀ i, ‖z i‖ + ‖r i‖ ≤ R) :
    EWt u l w (fun i => (F i).center (z i) (r i)) :=
  ⟨h.source, h.target, h.regular, h.entries.eweight.center_bounded (fun _ => hz _)⟩

lemma DWt.eval_bounded (h : EWt u l w F)
    (hz : ∀ i, ‖z i‖ ≤ R) :
    PWt u l w (fun i => (F i).eval (z i)) :=
  ⟨h.source, h.target, h.regular, h.entries.eweight.eval_bounded (fun _ => hz _)⟩

lemma DWt.center (h : EWt u l w F) (z r : 𝕜) :
    EWt u l w (fun i => (F i).center z r) :=
  h.center_bounded (fun _ => le_rfl)

lemma DWt.eval (h : EWt u l w F) (z : 𝕜) :
    PWt u l w (fun i => (F i).eval z) :=
  h.eval_bounded (fun _ => le_rfl)

lemma DecayWt.center_bounded (h : EDecay u F p q c w)
    (hz : ∀ i, ‖z i‖ + ‖r i‖ ≤ R) :
    EDecay u (fun i => (F i).center (z i) (r i)) p q c w :=
  ⟨h.source, h.target, h.rate, h.entries.eweight.center_bounded (fun _ => hz _)⟩

lemma DecayWt.eval_bounded (h : EDecay u F p q c w)
    (hz : ∀ i, ‖z i‖ ≤ R) :
    PDecay u (fun i => (F i).eval (z i)) p q c w :=
  ⟨h.source, h.target, h.rate, h.entries.eweight.eval_bounded (fun _ => hz _)⟩

lemma DecayWt.center (h : EDecay u F p q c w) (z r : 𝕜) :
    EDecay u (fun i => (F i).center z r) p q c w :=
  h.center_bounded (fun _ => le_rfl)

lemma DecayWt.eval (h : EDecay u F p q c w) (z : 𝕜) :
    PDecay u (fun i => (F i).eval z) p q c w :=
  h.eval_bounded (fun _ => le_rfl)

end

section

variable {X Y : DSeq (Formal C)} {F : Mat X Y} {l : Label}
    {p : X.ι → ℝ} {q : Y.ι → ℝ}

lemma DBound.entireEntries (h : EBound l F) : F.EntireEntries :=
  DWt.entireEntries h ()

lemma Decays.entireEntries (h : EDecays F p q) : F.EntireEntries := by
  obtain ⟨_,_,h⟩ := h
  exact h.entireEntries ()

lemma MatSystem.Hom.entireEntries {A B : EntCat C} (f : A ⟶ B) :
    f.mat.EntireEntries := by
  obtain ⟨_,h⟩ := f.ebound
  exact h.entireEntries

variable [CostLinear 𝕜 C]

lemma DBound.center (h : EBound l F) (z r : 𝕜) : EBound l (F.center z r) :=
  DWt.center h z r

lemma DBound.eval (h : EBound l F) (z : 𝕜) : PBound l (F.eval z) :=
  DWt.eval h z

lemma Decays.center (h : EDecays F p q) (z r : 𝕜) :
    EDecays (F.center z r) p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.center z r⟩

lemma Decays.eval (h : EDecays F p q) (z : 𝕜) :
    PDecays (F.eval z) p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.eval z⟩

end

end BSD.Depth

namespace BSD.Depth

section
universe w

variable {C : Type*} [Category* C] [Preadditive C]
    [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    {S : WSys.{w} C R} [S.Law]

/-- Partial sums in a composition. -/
lemma DWt.comp_finset {I : Type w} {X Y Z : I → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    {u l m r r' w w'}
    (h : DWt S u l r w F) (k : DWt S u m r' w' G)
    (s : ∀ i, Finset (Y i).ι) :
    DWt S u (fun i => l i * m i) (fun i => r i + r' i) (fun i => w i + w' i)
      (fun i => Mat.of fun z x => ∑ y ∈ s i, F i y x ≫ G i z y) := by
  classical
  let F' (i : I) : Mat (X i) (Y i) :=
    Mat.of (fun y x => if y ∈ s i then F i y x else 0)
  have h' : DWt S u l r w F' := h.mask (by
    intro i y x
    change (if y ∈ s i then _ else _) = _ ∨ _
    by_cases hy : y ∈ s i
    · exact Or.inl (_root_.ite_eq_left hy)
    · exact Or.inr (_root_.ite_eq_right hy))
  refine (h'.comp k).congr (fun i => ?_)
  ext z x
  change (∑' y, (if y ∈ s i then F i y x else 0) ≫ G i z y) = ∑ y ∈ s i, _
  rw [tsum_eq_sum (s := s i)]
  · exact Finset.sum_congr rfl (fun y hy => by rw [_root_.ite_eq_left hy])
  · intro y hy
    rw [_root_.ite_eq_right hy, Limits.zero_comp]

end

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    {X Y Z : DSeq (Formal C)} {F : Mat X Y} {G : Mat Y Z} {l m : Label}

lemma DBound.hasComp_center (h : EBound l F) (k : EBound m G) (z r : 𝕜) :
    (F.center z r).HasComp (G.center z r) ((F.comp G).center z r) := by
  intro b x
  have hh := (h.const (fun _ : Finset Y.ι => 0)).comp_finset (k.const _) (fun s => s)
  have he := hh.entries.eweight.reindex (fun s : Finset Y.ι => ⟨s,x,b⟩)
  dsimp only [Entry.param, Entry.dx, Entry.dy] at he
  have hs := (h.pair k).hasComp b x
  exact (EWeight.center_hasSum he hs z r).congr_fun (fun i =>
    ((h.entireEntries i x).center_comp (k.entireEntries b i) z r).symm)

lemma DBound.center_comp (h : EBound l F) (k : EBound m G) (z r : 𝕜) :
    (F.comp G).center z r = (F.center z r).comp (G.center z r) :=
  (h.hasComp_center k z r).eq.symm

lemma DBound.eval_comp (h : EBound l F) (k : EBound m G) (z : 𝕜) :
    (F.comp G).eval z = (F.eval z).comp (G.eval z) := by
  have hc := h.hasComp_center k z 0
  rw [← Mat.center_head (r := 0), ← Mat.center_head (r := 0), ← Mat.center_head (r := 0),
    ← hc.eq, Mat.head_comp ((h.center z 0).pair (k.center z 0))]

namespace EntCat

/-- Substitute `z + r * ζ`. -/
@[instance_reducible]
def center (z r : 𝕜) : EntCat C ⥤ EntCat C where
  obj X := X
  map f := ⟨f.mat.center z r, by
    obtain ⟨_,h⟩ := f.ebound; exact (h.center z r).isPropagator⟩
  map_id _ := MatSystem.hom_ext (Mat.id_center z r)
  map_comp f g := by
    obtain ⟨_,h⟩ := f.ebound
    obtain ⟨_,k⟩ := g.ebound
    exact MatSystem.hom_ext (h.center_comp k z r)

instance (z r : 𝕜) : (center (C := C) z r).Additive where
  map_add {_ _ f g} := MatSystem.hom_ext (f.entireEntries.center_add g.entireEntries z r)

instance (z r : 𝕜) : (center (C := C) z r).Linear 𝕜 where
  map_smul f a := MatSystem.hom_ext (f.entireEntries.center_smul a z r)

/-- Evaluate at `z`. -/
@[instance_reducible]
def eval (z : 𝕜) : EntCat C ⥤ PropCat C where
  obj X := X.seq.base.prop
  map f := ⟨f.mat.eval z, by
    obtain ⟨_,h⟩ := f.ebound; exact (h.eval z).isPropagator⟩
  map_id _ := MatSystem.hom_ext (Mat.id_eval z)
  map_comp f g := by
    obtain ⟨_,h⟩ := f.ebound
    obtain ⟨_,k⟩ := g.ebound
    exact MatSystem.hom_ext (h.eval_comp k z)

instance (z : 𝕜) : (eval (C := C) z).Additive where
  map_add {_ _ f g} := MatSystem.hom_ext (f.entireEntries.eval_add g.entireEntries z)

instance (z : 𝕜) : (eval (C := C) z).Linear 𝕜 where
  map_smul f a := MatSystem.hom_ext (f.entireEntries.eval_smul a z)

variable {A B : EntCat C}

@[simp] lemma center_obj (z r : 𝕜) (A : EntCat C) :
    (center z r).obj A = A := rfl

@[simp] lemma center_map_mat (z r : 𝕜) (f : A ⟶ B) :
    ((center z r).map f).mat = f.mat.center z r := rfl

@[simp] lemma eval_obj (z : 𝕜) (A : EntCat C) :
    (eval z).obj A = A.seq.base.prop := rfl

@[simp] lemma eval_map_mat (z : 𝕜) (f : A ⟶ B) :
    ((eval z).map f).mat = f.mat.eval z := rfl

lemma center_zero_one (f : A ⟶ B) : (center (0:𝕜) 1).map f = f :=
  MatSystem.hom_ext (Mat.center_zero_one _)

lemma center_center (z r z' r' : 𝕜) (f : A ⟶ B) :
    (center z' r').map ((center z r).map f) = (center (z + r*z') (r*r')).map f :=
  MatSystem.hom_ext (f.entireEntries.center_center ..)

lemma eval_center (z r z' : 𝕜) (f : A ⟶ B) :
    (eval z').map ((center z r).map f) = (eval (z + r*z')).map f :=
  MatSystem.hom_ext (f.entireEntries.eval_center ..)

lemma center_head (z r : 𝕜) (f : A ⟶ B) :
    (head C).map ((center z r).map f) = (eval z).map f :=
  MatSystem.hom_ext (Mat.center_head ..)

lemma eval_static (z : 𝕜) {U V : PropCat C} (f : U ⟶ V) :
    (eval z).map ((static C).map f) = f :=
  MatSystem.hom_ext (Mat.eval_formal ..)

lemma center_static (z r : 𝕜) {U V : PropCat C} (f : U ⟶ V) :
    (center z r).map ((static C).map f) = (static C).map f :=
  MatSystem.hom_ext (Mat.center_formal ..)

end EntCat

variable {A B : EntCat C} {f : A ⟶ B} {a : ℝ}

lemma Delayed.center (h : Delayed a f) (z r : 𝕜) :
    Delayed a ((EntCat.center z r).map f) := by
  obtain ⟨_,_,ha,h⟩ := h
  exact ⟨_, _, ha, h.center z r⟩

lemma Delayed.eval (h : Delayed a f) (z : 𝕜) :
    Delayed a ((EntCat.eval z).map f) := by
  obtain ⟨_,_,ha,h⟩ := h
  exact ⟨_, _, ha, h.eval z⟩

end BSD.Depth

/-! ### Compatibility with emission -/

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [HasTower C] [Linear ℝ C]

section

variable [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C] [TowerClosed C]
    {X Y : DSeq C} {p : X.ι → ℝ} {q : Y.ι → ℝ}
    {I : Type*} {F : I → Mat X Y}
    {f : I → (X.tower ⟶ Y.tower)} {g : X.tower ⟶ Y.tower}

/-- Sum tower operators. If they are summable, the emitting matrices
are entrywise summable and their sum emits the sum operator. -/
lemma Emits.tsum_entries (h : ∀ i, Emits (F i) p q (f i)) (hs : HasSum f g) :
    (∀ y x, Summable (fun i => F i y x)) ∧
      Emits (Mat.of fun y x => ∑' i, F i y x) p q g := by
  have hh (y x) : HasSum (fun i => F i y x)
      (X.rIn p x ≫ g ≫ Y.rProj q y) :=
    ((hs.post _).pre _).congr_fun (fun i => ((h i).get y x).symm)
  exact ⟨fun y x => (hh y x).summable,
    Emits.of_normal
      (fun y => NormalRow.of_sum (fun i => (h i).normal y) (hs.post _))
      (fun y x => (hh y x).tsum_eq.symm)⟩

lemma Emits.tsum (h : ∀ i, Emits (F i) p q (f i)) (hs : HasSum f g) :
    Summable F ∧ Emits (∑' i, F i) p q g := by
  obtain ⟨he,ht⟩ := Emits.tsum_entries h hs
  have hsum : HasSum F (Mat.of fun y x => ∑' i, F i y x) :=
    Mat.hasSum_iff.mpr (fun y x => (he y x).hasSum)
  exact ⟨hsum.summable, hsum.tsum_eq.symm ▸ ht⟩

end

variable [CostCat C] [TowerCost C]
    {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    {X Y : DSeq (Formal C)} {p : X.ι → ℝ} {q : Y.ι → ℝ}
    {F : Mat X Y} {f : X.tower ⟶ Y.tower}

lemma Emits.eval (h : Emits F p q f) (hf : IsEntire f) (z : 𝕜) :
    Emits (F.eval z) p q (Formal.eval f z) :=
  (Emits.tsum_entries (fun n => (h.coeff n).smul (z^n)) (hf.hasSum_eval z)).2

lemma Emits.center (h : Emits F p q f) (hf : IsEntire f) (z r : 𝕜) :
    Emits (F.center z r) p q (Formal.center f z r) :=
  emits_series.mpr fun n =>
    (Emits.tsum_entries (fun m => (h.coeff m).smul (Formal.bin z r m n))
      (hf.hasSum_center z r n)).2

variable [CostLinear ℝ C]

lemma Decays.emit_eval (h : EDecays F p q) (z : 𝕜) :
    Formal.eval (F.emit p q) z = (F.eval z).emit p q :=
  (h.emits.eval h.isEntire_emit z).emit_eq.symm

lemma Decays.emit_center (h : EDecays F p q) (z r : 𝕜) :
    Formal.center (F.emit p q) z r = (F.center z r).emit p q :=
  (h.emits.center h.isEntire_emit z r).emit_eq.symm

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
