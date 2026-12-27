module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthStatic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff

/-!
# Coefficients and decay

Static-to-entire and coefficient estimates for decaying matrices
(and propagators). Also mapping decay estimates across functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth

universe w

variable {C : Type*} [Category* C]

section

variable {D : Type*} [Category* D]
    [∀ A B : C, TopologicalSpace (A ⟶ B)] [∀ A B : D, TopologicalSpace (A ⟶ B)]
    {R R' : Type} {S : WSys.{w} C R} {T : WSys.{w} D R'}
    {P : C ⥤ D} {ρ : R → R'}

lemma DecayWt.map {I : Type w} {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)}
    {u p q c r w} (h : DecayWt S u F p q c r w) (hp : S.Preserves T P ρ) :
    DecayWt T u (fun i => (F i).map P) p q c (fun i => ρ (r i)) w :=
  ⟨h.source, h.target, h.rate, hp.good h.entries⟩

lemma Decays.map {X Y : DSeq C} {F : Mat X Y} {p q}
    (h : Decays S F p q) (hp : S.Preserves T P ρ) :
    Decays T (F.map P) p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,h.map hp⟩

end

variable [Preadditive C]

namespace Mat

variable {A B : DSeq C} {X Y : DSeq (Formal C)}

lemma coeff_zero (F : Mat X Y) : F.coeff 0 = F.head := rfl

lemma formal_coeff (F : Mat A B) (n : ℕ) :
    F.formal.coeff n = if n = 0 then F else 0 := by
  ext
  simp only [coeff_apply, formal_apply, Formal.const_apply]
  split <;> rfl

@[simp] lemma formal_coeff_zero (F : Mat A B) : F.formal.coeff 0 = F := rfl

@[simp] lemma formal_coeff_succ (F : Mat A B) (n : ℕ) : F.formal.coeff (n+1) = 0 := rfl

@[simp] lemma zero_coeff (n : ℕ) : (0 : Mat X Y).coeff n = 0 := rfl

@[simp] lemma add_coeff (F G : Mat X Y) (n : ℕ) :
    (F + G).coeff n = F.coeff n + G.coeff n := rfl

@[simp] lemma neg_coeff (F : Mat X Y) (n : ℕ) :
    (-F).coeff n = -(F.coeff n) := rfl

@[simp] lemma sub_coeff (F G : Mat X Y) (n : ℕ) :
    (F - G).coeff n = F.coeff n - G.coeff n := rfl

@[simp] lemma smul_coeff {R : Type*} [Semiring R] [Linear R C]
    (F : Mat X Y) (a : R) (n : ℕ) :
    (a • F).coeff n = a • F.coeff n := rfl

@[simp] lemma sum_coeff {I : Type*} (F : I → Mat X Y) (s : Finset I) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by ext; simp

end Mat

variable [CostCat C]

section

variable {I : Type*} {u w : I → ℝ} {l : I → Label}

lemma DecayWt.eformal {X Y : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {p q c}
    (h : PDecay u F p q c w) :
    EDecay u (fun i => (F i).formal) p q c w :=
  h.map (EntCat.static_preserves C)

variable {X Y : I → DSeq (Formal C)} {F : ∀ i, Mat (X i) (Y i)}
    {p : ∀ i, (X i).ι → ℝ} {q : ∀ i, (Y i).ι → ℝ} {c : I → ℝ}

lemma DecayWt.ehead (h : EDecay u F p q c w) :
    PDecay u (fun i => (F i).head) p q c w :=
  h.map (EntCat.head_preserves C)

lemma DecayWt.coeff (h : EDecay u F p q c w) (b : ℝ) (n : I → ℕ) :
    PDecay u (fun i => (F i).coeff (n i)) p q c (fun i => w i - b * n i) := by
  refine ⟨h.source, h.target, h.rate, of_weight ?_⟩
  refine (h.entries.eweight.coeff b (fun e => n e.i)).of_le fun e => ?_
  exact le_of_eq (by ring)

lemma DecayWt.coeff' (h : EDecay u F p q c w) (n : I → ℕ) :
    PDecay u (fun i => (F i).coeff (n i)) p q c w := by
  simpa using h.coeff 0 n

lemma DWt.coeff (h : EWt u l w F) (b : ℝ) (n : I → ℕ) :
    PWt u l (fun i => w i - b * n i) (fun i => (F i).coeff (n i)) := by
  refine ⟨h.source, h.target, h.regular, of_weight ?_⟩
  refine (h.entries.eweight.coeff b (fun e => n e.i)).of_le fun e => ?_
  exact le_of_eq (by ring)

lemma DWt.coeff' (h : EWt u l w F) (n : I → ℕ) :
    PWt u l w (fun i => (F i).coeff (n i)) := by
  simpa using h.coeff 0 n

end

variable {A B : DSeq C} {X Y : DSeq (Formal C)}

lemma Decays.eformal {F : Mat A B} {p q} (h : PDecays F p q) :
    EDecays F.formal p q :=
  h.map (EntCat.static_preserves C)

lemma Decays.ehead {F : Mat X Y} {p q} (h : EDecays F p q) :
    PDecays F.head p q :=
  h.map (EntCat.head_preserves C)

lemma Decays.coeff {F : Mat X Y} {p q} (h : EDecays F p q) (n : ℕ) :
    PDecays (F.coeff n) p q := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_, _, h.coeff' (fun _ => n)⟩

lemma DBound.coeff {F : Mat X Y} {l} (h : EBound l F) (n : ℕ) :
    PBound l (F.coeff n) :=
  h.coeff' (fun _ => n)

variable [HasTower C] [Linear ℝ C]

lemma Emits.formal {F : Mat A B} {p q} {f} (h : Emits F p q f) :
    Emits F.formal p q (Formal.const f) := by
  rw [emits_series]
  rintro (_|n)
  · exact h
  · exact Emits.zero

lemma Emits.head {F : Mat X Y} {p q} {f} (h : Emits F p q f) :
    Emits F.head p q (f 0) :=
  h.coeff 0

variable [CostLinear ℝ C] [TowerCost C]

lemma Decays.emit_coeff {F : Mat X Y} {p q} (h : EDecays F p q) (n : ℕ) :
    F.emit p q n = (F.coeff n).emit p q :=
  (h.emits.coeff n).emit_eq.symm

lemma Decays.formal_emit {F : Mat A B} {p q} (h : PDecays F p q) :
    F.formal.emit p q = Formal.const (F.emit p q) :=
  h.emits.formal.emit_eq

end BSD.Depth

namespace BSD.Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

namespace Mat

variable {X Y Z : DSeq (Formal C)} {F : Mat X Y} {G : Mat Y Z}

lemma hasSum_comp_coeff (h : ∀ n m, (F.coeff n).Pair (G.coeff m))
    (n : ℕ) (z : Z.ι) (x : X.ι) :
    HasSum (fun y => (F y x ≫ G z y) n)
      ((∑ p ∈ Finset.antidiagonal n, (F.coeff p.1).comp (G.coeff p.2)) z x) := by
  simp only [Formal.comp_apply, Mat.sum_apply]
  exact hasSum_sum (fun _ _ => (h _ _).hasComp z x)

lemma pair_of_coeff (h : ∀ n m, (F.coeff n).Pair (G.coeff m)) : F.Pair G :=
  fun z x => Formal.summable_iff.mpr fun n => (hasSum_comp_coeff h n z x).summable

lemma coeff_comp (h : ∀ n m, (F.coeff n).Pair (G.coeff m)) (n : ℕ) :
    (F.comp G).coeff n =
      ∑ p ∈ Finset.antidiagonal n, (F.coeff p.1).comp (G.coeff p.2) := by
  ext z x
  exact (Formal.hasSum_iff.mp ((pair_of_coeff h).hasComp z x) n).unique
    (hasSum_comp_coeff h n z x)

end Mat

namespace EntCat

variable {X Y Z : EntCat C}

/-- Static coefficient. -/
def coeff (f : X ⟶ Y) (n : ℕ) : X.seq.base.prop ⟶ Y.seq.base.prop :=
  ⟨f.mat.coeff n, by
    obtain ⟨_,h⟩ := f.ebound
    exact (h.coeff n).isPropagator⟩

@[simp] lemma coeff_mat (f : X ⟶ Y) (n : ℕ) : (coeff f n).mat = f.mat.coeff n := rfl

lemma pair_coeff (f : X ⟶ Y) (g : Y ⟶ Z) (n m : ℕ) :
    (f.mat.coeff n).Pair (g.mat.coeff m) :=
  (coeff f n).pair (coeff g m)

lemma coeff_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    coeff (f ≫ g) n = ∑ p ∈ Finset.antidiagonal n, coeff f p.1 ≫ coeff g p.2 := by
  refine MatSystem.hom_ext ?_
  simpa using Mat.coeff_comp (pair_coeff f g) n

lemma coeff_static {A B : PropCat C} (f : A ⟶ B) (n : ℕ) :
    coeff ((static C).map f) n = if n = 0 then f else 0 := by
  cases n <;> rfl

variable (C)

/-- Forget convergence: a propagator yields a series of static propagators. -/
@[instance_reducible] def forget : EntCat C ⥤ Formal (PropCat C) where
  obj X := Formal.of X.seq.base.prop
  map f := coeff f
  map_id X := by
    funext n
    change coeff (𝟙 X) n = Formal.const (𝟙 X.seq.base.prop) n
    have h := coeff_static (𝟙 X.seq.base.prop) n
    rw [(static C).map_id] at h
    exact h
  map_comp f g := by funext n; rw [Formal.comp_apply, coeff_comp]

instance : (forget C).Additive where
  map_add := rfl

instance (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    (forget C).Linear 𝕜 where
  map_smul _ _ := rfl

variable {C}

@[simp] lemma forget_obj (X : EntCat C) :
    (forget C).obj X = Formal.of X.seq.base.prop := rfl

@[simp] lemma forget_map_apply (f : X ⟶ Y) (n : ℕ) :
    (forget C).map f n = coeff f n := rfl

lemma forget_static {A B : PropCat C} (f : A ⟶ B) :
    (forget C).map ((static C).map f) = Formal.const f := by
  funext n; exact coeff_static f n

lemma coeff_ext {f g : X ⟶ Y} (h : ∀ n, coeff f n = coeff g n) : f = g := by
  ext y x n
  exact congrArg (fun u : X.seq.base.prop ⟶ Y.seq.base.prop => u.mat y x) (h n)

instance : (forget C).Faithful where
  map_injective h := coeff_ext (congrFun h)

end EntCat

lemma Delayed.coeff {X Y : EntCat C} {f : X ⟶ Y} {a : ℝ} (h : Delayed a f) (n : ℕ) :
    Delayed a (EntCat.coeff f n) := by
  obtain ⟨_,_,ha,h⟩ := h
  exact ⟨_, _, ha, h.coeff n⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
