import OAI.CategoryTheory.StrictBar.QuotientSpan

/-!
Independent sections for marking maps give a joint lifting criterion for a finite family of
projections.
-/

/-! Joint lifting lemma for finite fans admitting independent sections. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

variable {A B C D : Cochain}

def FactorsThrough (p : A ⟶ B) (q : A ⟶ C) : Prop := ∃ r, p ≫ r = q

namespace FactorsThrough
variable {p : A ⟶ B} {q : A ⟶ C}

lemma factor (r : B ⟶ C) (e : p ≫ r = q) : StrictBar.FactorsThrough p q := ⟨r, e⟩

lemma post (h : StrictBar.FactorsThrough p q) (r : C ⟶ D) : StrictBar.FactorsThrough p (q ≫ r) := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, (assoc ..).symm⟩

lemma trans {d : A ⟶ D} (h : StrictBar.FactorsThrough p q) (k : StrictBar.FactorsThrough q d) :
    StrictBar.FactorsThrough p d := by
  obtain ⟨_, rfl⟩ := k
  exact h.post _

lemma pre (h : StrictBar.FactorsThrough p q) (r : D ⟶ A) :
    StrictBar.FactorsThrough (r ≫ p) (r ≫ q) := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, assoc ..⟩

lemma tensor {E F : Cochain} (h : StrictBar.FactorsThrough p q)
    {s : D ⟶ E} {t : D ⟶ F} (k : StrictBar.FactorsThrough s t) :
    StrictBar.FactorsThrough (p ⊗ₘ s) (q ⊗ₘ t) := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  exact ⟨_, tensorHom_comp_tensorHom ..⟩

end FactorsThrough

open Preadditive Limits

lemma lift_fan {ι : Type*} [Finite ι] [Nonempty ι]
    {Y : ι → Cochain} (p : ∀ i, C ⟶ Y i)
    (thin_p : ∀ i, trivialFib Cochain (p i))
    {f : A ⟶ B} (hf : cof Cochain f) (x : A ⟶ C)
    (y : ∀ i, B ⟶ Y i)
    (hx : ∀ i, x ≫ p i = f ≫ y i)
    (st : ∀ i, ∃ s : Y i ⟶ C, s ≫ p i = 𝟙 _ ∧
      ∀ j, ∃ (Z : Cochain) (a : Y i ⟶ Z) (b : Y j ⟶ Z),
        p i ≫ a = p j ≫ b ∧ y i ≫ a = y j ≫ b ∧ StrictBar.FactorsThrough a (s ≫ p j)) :
    ∃ z, f ≫ z = x ∧ ∀ i, z ≫ p i = y i := by
  let := Fintype.ofFinite ι
  suffices ∀ u : Finset ι, u.Nonempty → ∃ z, f ≫ z = x ∧ ∀ i ∈ u, z ≫ p i = y i from by
    simpa using this Finset.univ Finset.univ_nonempty
  intro u hu
  induction hu using Finset.Nonempty.cons_induction with
  | singleton i =>
    have sq : CommSq x f (p i) (y i) := ⟨hx i⟩
    have := hf _ (thin_p i)
    refine ⟨sq.lift, sq.fac_left, ?_⟩
    simp

  | cons i u _ _ k =>
    obtain ⟨z, l, r⟩ := k
    obtain ⟨s, e, t⟩ := st i
    refine ⟨z + ((y i - z ≫ p i) ≫ s), ?_, ?_⟩
    · rw [comp_add, l, ← assoc, comp_sub, ← assoc, l, hx, sub_self, zero_comp, add_zero]
    intro j hj
    rw [add_comp, assoc]
    rcases Finset.mem_cons.mp hj with rfl|hj
    · rw [e, comp_id, add_sub_cancel]
    · obtain ⟨_, a, b, h, k, v, w⟩ := t j
      rw [← w, ← assoc, sub_comp, k, assoc, h, ← assoc, r j hj,
        sub_self, zero_comp, add_zero]

lemma lift_of_trivialFib {p : C ⟶ D} (hp : trivialFib Cochain p) (b : B ⟶ D) :
    ∃ x, x ≫ p = b := by
  have sq : CommSq (Limits.initial.to C) (Limits.initial.to B) p b :=
    ⟨Limits.initial.hom_ext _ _⟩
  have := (Chains.cofibrant B) p hp
  exact ⟨sq.lift, sq.fac_right⟩

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

variable {A B C D : DG.DGCat}

open BigradedDG.Curved (includeLeft includeRight)

lemma Factors.on {f : A ⟶ B} {g : A ⟶ C} (h : Factors f g)
    {x y : A.Obj} {b b' : B.Obj} {c c' : C.Obj}
    (u : f.obj x = b) (u' : f.obj y = b') (v : g.obj x = c) (v' : g.obj y = c') :
    StrictBar.FactorsThrough (on f u u') (on g v v') := by
  obtain ⟨k, rfl⟩ := h
  subst b b' c c'
  exact ⟨DGCat.on k rfl rfl, rfl⟩

section
variable {X Y Z : Cochain}
  {a b c : A.Obj}

lemma prod_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, f ((product X Y).e x y) = g ((product X Y).e x y)) :
    f = g := by
  apply CochainMap.eq_of_apply_eq
  intro z
  induction z using Tensor.induction with
  | _zero => simp
  | _add => rw [CochainMap.map_add,CochainMap.map_add]; congr 1
  | _prod => exact h _ _

def tensorComp (m : X ⟶ A.homComplex b c) (n : Y ⟶ A.homComplex a b) :
    X ⊗ Y ⟶ A.homComplex a c :=
  (m ⊗ₘ n) ≫ Tensor.lift (A.comp a b c)

variable (m : X ⟶ A.homComplex b c) (n : Y ⟶ A.homComplex a b)

lemma tensorComp_map (f : A ⟶ B)
    {a' b' c' : B.Obj} (r : f.obj a = a') (s : f.obj b = b') (t : f.obj c = c') :
    tensorComp m n ≫ on f r t = tensorComp (m ≫ on f s t) (n ≫ on f r s) := by
  refine prod_ext fun x y => ?_
  exact on_mul f r s t (m x) (n y)

lemma factorsThrough_tensorComp {p : X ⟶ Z} (hm : StrictBar.FactorsThrough p m) :
    StrictBar.FactorsThrough (p ⊗ₘ 𝟙 Y) (tensorComp m n) :=
  (hm.tensor (FactorsThrough.factor n (id_comp n))).post _

lemma tensorComp_west (a b : A.Obj) (c : C.Obj) :
    tensorComp (on (includeLeft A c) (a := a) (b := b) rfl rfl) (on (includeRight a C) (a := c)
        (b := c) rfl rfl) =
      𝟙 (A.homComplex a b ⊗ C.homComplex c c) :=
  prod_ext fun x y => BigradedDG.Curved.includeLeft_includeRight x y

end

lemma tensorComp_section {f : A ⟶ D} (rf : TrivialCover f)
    (u : D ⟶ B ⊗ C) [IsIso u] (s : B ⟶ A)
    [Subsingleton C.Obj] (c : C.Obj)
    (w : s ≫ f ≫ u = includeLeft B c)
    {x y : A.Obj} {d d' : D.Obj} (i : f.obj x = d) (j : f.obj y = d') :
    ∃ lift : D.homComplex d d' ⟶ A.homComplex x y, lift ≫ on f i j = 𝟙 _ ∧
      ∀ ⦃E F G : DG.DGCat⦄ (g : D ⟶ E) (h : A ⟶ F)
        (k : B ⟶ G), Factors g (u ≫ (k ⊗ₘ 𝟙 C)) → Factors k (s ≫ h) →
      ∀ ⦃a a' b b'⦄ (m : g.obj d = a) (m' : g.obj d' = a')
        (n : h.obj x = b) (n' : h.obj y = b'),
        StrictBar.FactorsThrough (on g m m') (lift ≫ on h n n') := by
  have fu := rf.comp (TrivialCover.iso u)
  have span : Function.Surjective s.obj := by
    intro x
    refine ⟨((f ≫ u).obj x).1, fu.obj.1 ?_⟩
    exact (obj_congr w _).trans (Prod.ext rfl (Subsingleton.elim (α := C.Obj) ..))
  obtain ⟨a, rfl⟩ := span x
  obtain ⟨b, rfl⟩ := span y

  have r : (f ≫ u).obj (s.obj a) = (a, c) := obj_congr w a
  have t : (f ≫ u).obj (s.obj b) = (b, c) := obj_congr w b
  have v : u.obj d = (a, c) := i ▸ show u.obj _ = _ from r
  have v' : u.obj d' = (b, c) := j ▸ show u.obj _ = _ from t
  obtain ⟨n, e⟩ :=
    lift_of_trivialFib (fu.fiberTrivialFib r r) (on (includeRight a C) (a := c) (b := c) rfl rfl)
  refine ⟨on u v v' ≫ tensorComp (on s (a := a) (b := b) rfl rfl) n, ?_, ?_⟩
  · have z : on s rfl rfl ≫ on (f ≫ u) r t =
        on (includeLeft B c) (x := (a, c)) (y := (b, c)) rfl rfl := by
      rw [on_comp]
      exact on_congr w ..
    rw [← cancel_mono (on u v v'), _root_.CategoryTheory.Category.assoc,
        _root_.CategoryTheory.Category.assoc, on_comp, tensorComp_map _ _ _ _ r,
      z, e, tensorComp_west]
    exact (comp_id (on u v v')).trans (id_comp _).symm
  · intro E F G g h k cover pass _ _ _ _ m m' p p'
    have a1 : StrictBar.FactorsThrough (on g m m')
        (on u v v' ≫ (on k (a := a) (b := b) rfl rfl ⊗ₘ 𝟙 _)) := by
      rw [← on_id, ← on_tensor, on_comp]
      exact cover.on _ _ _ _
    apply a1.trans
    rw [_root_.CategoryTheory.Category.assoc, tensorComp_map _ _ _ _ p]
    apply FactorsThrough.pre
    apply factorsThrough_tensorComp
    rw [on_comp]
    exact pass.on _ _ _ _

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat MarkedContext

abbrev StrandMarks (p : TotalContext C) :=
  {s : Set (Slot p) // ∀ ⦃i⦄, i ∈ s → portShape p i = strand}

namespace StrandMarks

variable {p : TotalContext C}

abbrev next (x : StrandMarks p) : MarkedContext C := ⟨p, x.1, x.2⟩

variable {x y z : StrandMarks p}

abbrev step (h : x ≤ y) : next x ⟶ next y :=
  ⟨𝟙 p, fun _ _ w k => ((strict_id (x := next y)) w).mp (h k)⟩

omit [StrandGrammar.FunctorialWiring C]

lemma active (h : x ≤ y) : Active (StrandMarks.step h) := Active.id p

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)

abbrev markMap (h : x ≤ y) := P.map (active h)

lemma trivialCover (m : AdmissibleReduction P) (h : x ≤ y) : TrivialCover (markMap P h) :=
  m.trivialCover _ (inferInstanceAs (IsIso (𝟙 p)))

variable (d : MarkingSplit (next y))

lemma insertion (x : StrandMarks p) :
    ∃ s : d.y ⟶ next x, Active s ∧ s.context ≫ d.p.context = 𝟙 _ := by
  obtain ⟨a, e⟩ :=
    (StrandProjection.of_cut (cuts_context d.cut) d.fullyMarked.strandsOnly).exists_section
  exact ⟨⟨a, fun i _ _ hi => False.elim (d.unmarked.no i hi)⟩, show Active a from section_active e,
      e⟩

lemma overlap {s : d.y ⟶ next x} (hs : Active s) (e : s.context ≫ d.p.context = 𝟙 _)
    (g : x ≤ z) {t : StrandMarks p} (u : y ≤ t) (ht : t.1 ⊆ y.1 ∪ z.1) :
    ∃ (B : DG.DGCat) (k : P.obj d.y ⟶ B),
      Factors (markMap P u) (P.split d.cut ≫ (k ⊗ₘ 𝟙 _)) ∧
      Factors k (P.map hs ≫ markMap P g) := by
  let r := selected (next t) d.cut.fst.1
  let a := select (next t) d.cut.fst.1
  let b : next t ⟶ d.z := ⟨d.q.context, fun _ _ _ _ => d.fullyMarked.all _⟩
  have c : Cuts a b :=
    ⟨⟨d.cut.fst.1, select_strict _ _⟩,
     ⟨d.cut.snd.1, fun _ j w => iff_of_true (u ((d.cut.snd.2 w).mpr (d.fullyMarked.all j)))
       (d.fullyMarked.all j)⟩, d.cut.compl⟩
  let l : d.y ⟶ r := ⟨𝟙 _, fun i _ _ hi => False.elim (d.unmarked.no i hi)⟩
  have hl : Active l := Active.id d.y.context

  refine ⟨P.obj r, P.map hl, ⟨P.split c, ?_⟩, ?_⟩
  · rw [markMap, P.natural d.cut c _ hl (Active.id d.z), P.map_id]
    · exact arrow_ext ((id_comp d.p.context).trans (comp_id d.p.context).symm)
    · exact arrow_ext ((id_comp d.q.context).trans (comp_id d.q.context).symm)
  have pal : Permits r (next z) s.context := by
    intro i j w hi
    have v : slotMap d.p.context j = some i := by
      have k : slotMap (s.context ≫ d.p.context) i = some i := by rw [e,slotMap_id]
      rw [slotMap_comp, w] at k
      exact k
    rcases ht ((c.fst.2 v).mpr hi) with h|h
    · exact False.elim (d.unmarked.no i (d.p.marked v h))
    · exact h
  let f : r ⟶ next z := ⟨s.context, pal⟩
  have hf : Active f := hs
  have w : l ≫ f = s ≫ StrandMarks.step g :=
    arrow_ext ((id_comp s.context).trans (comp_id s.context).symm)
  refine ⟨P.map hf, ?_⟩
  rw [markMap, ← P.map_comp, ← P.map_comp]
  simp only [w]

lemma independent (m : AdmissibleReduction P) (h : x ≤ y)
    {a b : (P.obj (next x)).Obj} {a' b' : (P.obj (next y)).Obj}
    (i : (markMap P h).obj a = a') (j : (markMap P h).obj b = b') :
    ∃ lift, lift ≫ on (markMap P h) i j = 𝟙 _ ∧
      ∀ ⦃z t : StrandMarks p⦄ (g : x ≤ z) (u : y ≤ t) (_ : t.1 ⊆ y.1 ∪ z.1)
        ⦃A B C D⦄ (v : (markMap P g).obj a = A) (w : (markMap P g).obj b = B)
        (r : (markMap P u).obj a' = C) (s : (markMap P u).obj b' = D),
        StrictBar.FactorsThrough (on (markMap P u) r s) (lift ≫ on (markMap P g) v w) := by
  obtain ⟨d⟩ := markingSplit_exists (next y)
  obtain ⟨f, hf, e⟩ := insertion d x
  have := m.fullyMarked.split d.cut d.fullyMarked
  let := (m.strandSlots d.fullyMarked.strandsOnly).some
  have t : (f ≫ StrandMarks.step h) ≫ d.p = 𝟙 _ := arrow_ext (by
    change (f.context ≫ 𝟙 _) ≫ d.p.context = 𝟙 _
    rw [comp_id, e])
  obtain ⟨c, l⟩ := section_split P d.cut t
  have l' : P.map hf ≫ markMap P h ≫ P.split d.cut = Curved.includeLeft _ c := by
    rw [← assoc, markMap, ← P.map_comp]
    exact l

  obtain ⟨lift, l, w⟩ := tensorComp_section (trivialCover P m h) (P.split d.cut) (P.map hf) c l' i j
  refine ⟨lift, l, ?_⟩
  intro z t g u ht _ _ _ _ A B R S
  obtain ⟨_, k, k₁, k₂⟩ := overlap P d hf e g u ht
  exact w _ _ k k₁ k₂ R S A B

end StrandMarks

end

end OAI.CategoryTheory.StrictBar
