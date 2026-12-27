module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES

/-!
# The joint image from one-place tests

In abelian category language. At each choice of place, feed from
all the Laurents into principal parts such that
* they supply everything even *before* reading by test;
* at every place except the chosen one they read zero by test.

These data (`Seeded`, thought of as permitting any one pole to
compensate for simultaneous demands at other places) plus exactness
at the Laurents imply the joint image assertion (`Flood`).
The implication first happens on one star; then we pass the joint
image assertion to top cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {I : Type*} [Fintype I]

section

variable {X P Q : C} {L : I → C}

structure Flood (f : ∀ i, X ⟶ L i) (g : ∀ i, L i ⟶ Q) : Prop where
  epi : ∀ i, Epi (g i)
  balance : HoldsBalance (fun i => f i ≫ g i)

lemma Flood.post {f : ∀ i, X ⟶ L i} {g : ∀ i, L i ⟶ Q}
    (h : Flood f g) (k : Q ⟶ P) [Epi k] :
    Flood f (fun i => g i ≫ k) := by
  refine ⟨fun i => by have := h.epi i; infer_instance, ?_, ?_⟩
  · simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, h.balance.1, zero_comp]
  · intro T y z i j
    rw [← cancel_epi k]
    exact h.balance.2 (fun i => k ≫ y i) (by simpa only [Category.assoc] using z) i j

lemma Flood.bridge {f : ∀ i, X ⟶ L i} {g : ∀ i, L i ⟶ Q}
    {X' B : C} {L' S : I → C} {f' : ∀ i, X' ⟶ L' i} {g' : ∀ i, L' i ⟶ Q}
    (h : Flood f g)
    (x : B ⟶ X) (x' : B ⟶ X') (l : ∀ i, S i ⟶ L i) (l' : ∀ i, S i ⟶ L' i)
    (ex : Epi x) (ex' : Epi x') (el : ∀ i, Epi (l i))
    (ef : ∀ i, x ≫ f i ≫ g i = x' ≫ f' i ≫ g' i)
    (eg : ∀ i, l i ≫ g i = l' i ≫ g' i) :
    Flood f' g' := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have := h.epi i
    exact epi_of_epi_fac (eg i).symm
  · rw [← cancel_epi x', comp_zero, Preadditive.comp_sum]
    simp_rw [← ef]
    rw [← Preadditive.comp_sum, h.balance.1, comp_zero]
  · intro T y z
    apply h.balance.2
    rw [← cancel_epi x, comp_zero, Preadditive.comp_sum]
    simp_rw [← Category.assoc x (_ ≫ _), ef, Category.assoc x']
    rw [← Preadditive.comp_sum, z, comp_zero]

def Seeded (g : ∀ i, L i ⟶ P) (q : P ⟶ Q) : Prop :=
  ∀ j, ∃ (Z : C) (y : ∀ i, Z ⟶ L i), Epi (∑ i, y i ≫ g i) ∧
    ∀ i, i ≠ j → y i ≫ g i ≫ q = 0

lemma lift_desc {U} (p : Parts L U) (f : ∀ i, X ⟶ L i) (g : ∀ i, L i ⟶ P) :
    p.lift f ≫ p.desc g = ∑ i, f i ≫ g i := by
  rw [← Category.id_comp (p.desc g), ← p.total (s := Finset.univ) (by simp)]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
    Parts.lift_π_assoc, Parts.ι_desc]

variable {f : ∀ i, X ⟶ L i} {g : ∀ i, L i ⟶ P} {q : P ⟶ Q}

lemma Seeded.map (h : Seeded g q) (F : C ⥤ D) [F.Additive] [F.PreservesEpimorphisms] :
    Seeded (fun i => F.map (g i)) (F.map q) := by
  intro j
  obtain ⟨Z, y, e, z⟩ := h j
  refine ⟨_, fun i => F.map (y i), ?_, fun i d => ?_⟩
  · simp_rw [← F.map_comp]
    rw [← F.map_sum]; infer_instance
  · rw [← F.map_comp, ← F.map_comp, z i d, F.map_zero]

lemma Seeded.epi (h : Seeded g q) [Epi q] (j : I) :
    Epi (g j ≫ q) := by
  obtain ⟨Z, y, e, z⟩ := h j
  have v : (∑ i, y i ≫ g i) ≫ q = y j ≫ g j ≫ q := by
    simp_rw [Preadditive.sum_comp, Category.assoc]
    exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ => z i)
  exact epi_of_epi_fac v.symm

lemma Seeded.flood (h : Seeded g q) [Epi q] (r : RowSES f g) :
    Flood f (fun i => g i ≫ q) := by
  let p := Parts.pi L
  refine ⟨h.epi, ?_, ?_⟩
  · simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, ← lift_desc p, (r p).zero, zero_comp]
  · intro T u hu
    have z : p.lift f ≫ p.desc (fun i => g i ≫ q ≫ u i) = 0 := by
      simpa only [lift_desc, Category.assoc] using hu
    let d := (r p).desc _ z
    have rel (i) : g i ≫ d = g i ≫ q ≫ u i := by
      unfold d
      rw [← p.ι_desc g i, Category.assoc, (r p).g_desc, p.ι_desc, p.ι_desc]
    have same (j) : d = q ≫ u j := by
      obtain ⟨Z, y, e, kill⟩ := h j
      rw [← cancel_epi (∑ i, y i ≫ g i), Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc, Category.assoc, rel]
      rcases eq_or_ne i j with rfl | n
      · rfl
      · simp_rw [← Category.assoc (g i), ← Category.assoc (y i) (_ ≫ _), kill i n, zero_comp]
    intro i j
    rw [← cancel_epi q, ← same, ← same]

end

attribute [local instance] Abelian.hasFiniteBiproducts

variable {J : Finset ℝ} {m : Canvas J} {n : Node} {L : Set ℝ} {w : Fits m n L}

/-- From success on the top star to success on top cohomology. -/
lemma springs
    {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : n.Site L ⥤ C} {W : I → n.Site L ⥤ C}
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Y} (ses : RowSES f g)
    (a : Fold F X) (b : ∀ i, Fold F (W i)) (c : Fold F Y)
    (ea : Epi (a.proj w.sun w.full.ge))
    (eb : ∀ i, Epi ((b i).proj w.sun w.full.ge))
    (ec : Epi (c.proj w.sun w.full.ge))
    {Q : C} {q : Y.obj w.sun ⟶ Q} (t : Test w Y q) (e : Epi q)
    (h : Seeded (fun i => (g i).app w.sun) q) :
    ∃ r : rim J c.faces ⟶ F.obj Q, Epi r ∧
      Flood (fun i => rimMap J (a.map (b i) le_rfl (f i)))
        (fun i => rimMap J ((b i).map c le_rfl (g i)) ≫ r) := by
  obtain ⟨r, sq, er⟩ := t.win e c ec
  refine ⟨r, er, ?_⟩
  have fl := (h.map F).flood ((ses.map ((evaluation _ _).obj w.sun)).map F)
  apply fl.bridge (a.proj w.sun w.full.ge) (stamp _ m.ne)
    (fun i => (b i).proj w.sun w.full.ge) (fun i => stamp _ m.ne) ea (by infer_instance) eb
  · intro i
    erw [stamp_map_assoc, stamp_map_assoc, sq,
      (b i).map_proj_assoc _ _ _ _ w.sun, a.map_proj_assoc _ _ _ _ w.sun]
    rfl
  · intro i
    erw [stamp_map_assoc, sq, (b i).map_proj_assoc _ _ _ _ w.sun]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
