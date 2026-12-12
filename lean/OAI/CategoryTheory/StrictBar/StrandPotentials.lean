import OAI.CategoryTheory.StrictBar.MarkedQuotient

/-!
A potential on a marked actor determines a compatible potential at each marked slot of a split
diagram.
-/

/-! Calculus of maps preserving a single potential. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open BigradedDG.Curved

variable {A B C D : DG.DGCat}

lemma potential_ext {P Q : Potential A} (h : ∀ a, P.val a = Q.val a) : P = Q := by
  cases P; cases Q; cases funext h; rfl

lemma sendsZero (f : A ⟶ B) : PreservesPotential (.zero _) (.zero _) f :=
  fun _ => CochainMap.map_zero _

lemma tensorPotential_sendsZero :
    (Potential.zero A).externalTensor (.zero B) = .zero (A ⊗ B) := by
  apply potential_ext
  intro a
  change Curved.tensorSum 0 0 = _
  rw [Curved.tensorSum, CochainMap.map_zero, CochainMap.map_zero, zero_add]
  rfl

lemma tensorPotential_right (Q : Potential B) (a : A.Obj) :
    PreservesPotential Q ((Potential.zero A).externalTensor Q) (includeRight a B) := by
  intro b
  change _ = Curved.tensorSum 0 _
  rw [Curved.tensorSum, CochainMap.map_zero, zero_add]

lemma tensorPotential_map {f : A ⟶ B} {g : C ⟶ D}
    {P : Potential A} {Q : Potential B} {R : Potential C} {S : Potential D}
    (h : PreservesPotential P Q f) (k : PreservesPotential R S g) : PreservesPotential
      (P.externalTensor R) (Q.externalTensor S) (f ⊗ₘ g) :=
  fun a => (tensorSum_nat ..).trans (congrArg₂ Curved.tensorSum (h a.1) (k a.2))

lemma tensorPotential_flip (P : Potential A) (Q : Potential B) :
    PreservesPotential (P.externalTensor Q) (Q.externalTensor P) (β_ A B).hom :=
  fun _ => tensorSum_braid ..

lemma tensorPotential_assoc (P : Potential A) (Q : Potential B) (R : Potential C) :
    PreservesPotential ((P.externalTensor Q).externalTensor R)
      (P.externalTensor (Q.externalTensor R)) (α_ A B C).hom :=
  fun _ => tensorSum_assoc ..

variable {f : A ⟶ B} {g : B ⟶ C}
  {P P' : Potential A} {Q : Potential B} {R : Potential C}

lemma sends_cancel [IsIso g] (k : PreservesPotential Q R g)
    (h : PreservesPotential P R (f ≫ g)) : PreservesPotential P Q f :=
  fun a => (chain_iso_bijective (on g rfl rfl)).1 ((h a).trans (k _).symm)

/-- Cancel after precomposition, given surjectivity on objects. -/
lemma sends_right (surj : Function.Surjective f.obj) (h : PreservesPotential P Q f)
    (k : PreservesPotential P R (f ≫ g)) : PreservesPotential Q R g := by
  intro b
  obtain ⟨a, rfl⟩ := surj b
  rw [← h]
  exact k a

lemma sends_inj [IsIso f] (h : PreservesPotential P Q f) (k : PreservesPotential P' Q f) :
    P = P' :=
  potential_ext fun a => (chain_iso_bijective (on f rfl rfl)).1 ((h a).trans (k _).symm)

lemma sends_lift (f : A ⟶ B) [IsIso f] (Q : Potential B) :
    ∃ P, PreservesPotential P Q f := by
  let d (a b : A.Obj) := on f (a := a) (b := b) rfl rfl
  let v (a : A.Obj) := inv (d a a) (Q.val _)
  have h (a) : f.map a a (v a) = Q.val _ :=
    congrArg (fun e => e.map (Q.val _)) (IsIso.inv_hom_id (d a a))
  refine ⟨⟨v, ?_, ?_, ?_⟩, h⟩
  · exact fun a => (inv (d a a)).preservesDegree (Q.deg _)
  · intro a
    dsimp only [v]
    exact ((inv (d a a)).comm _).symm.trans (by rw [Q.closed]; exact map_zero _)
  · intro a b x
    apply (chain_iso_bijective (d a b)).1
    refine (f.map_comp (v b) x).trans (Eq.trans ?_ (f.map_comp x (v a)).symm)
    rw [h, h]
    exact Q.comm _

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

open BigradedDG.Curved MarkedContext

variable {P : SplitDiagram (MarkedContext C) DG.DGCat} {x y z : MarkedContext C}

structure MarkedStrand (x : MarkedContext C) : Prop where
  fullyMarked : x.FullyMarked
  one : arity x = 1

structure StrandPotentials (P : SplitDiagram (MarkedContext C) DG.DGCat) where
  potential (x : MarkedContext C) (m : MarkedStrand x) : Potential (P.obj x)
  active {x y : MarkedContext C} {f : x ⟶ y} (a : Active f) (m : MarkedStrand x) (n : MarkedStrand y) :
    PreservesPotential (potential x m) (potential y n) (P.map a)

structure MarkedReduction (P : SplitDiagram (MarkedContext C) DG.DGCat) : Prop where
  fullyMarked : MarkedGrading P
  strandSlots {x : MarkedContext C} (d : StrandsOnly x.context) : Nonempty (Unique (P.obj x).Obj)

section
omit [StrandGrammar.FunctorialWiring C]

lemma exists_markedCut {i : Slot x} (hi : i ∈ x.marked) :
    ∃ (y z : MarkedContext C) (p : x ⟶ y) (q : x ⟶ z), Cuts p q ∧ MarkedStrand z ∧ live q = {i} := by
  obtain ⟨z, q, hq, t⟩ := HasProjections.proj_exists x {i}
  obtain ⟨y, p, c⟩ := complement hq
  refine ⟨_, _, _, _, c.flip, ⟨(fullyMarked_proj hq).mpr (by rw [t]; simpa using hi), ?_⟩, t⟩
  rw [← (HasProjections.proj_inert hq).ncard_live, t, Set.ncard_singleton]

lemma markedContext_section {p : x ⟶ y} (hp : Projects p) (g : StrandProjection p.context) :
    ∃ s, s ≫ p = 𝟙 _ := by
  obtain ⟨s, e⟩ := g.exists_section
  refine ⟨⟨s, ?_⟩, MarkedContext.arrow_ext e⟩
  intro i j w
  have k : slotMap p.context j = some i := by
    have t : slotMap (s ≫ p.context) i = some i := by rw [e,slotMap_id]
    rw [slotMap_comp, w] at t
    exact t
  exact (hp.2 k).mpr

end

namespace StrandPotentials

variable (L : StrandPotentials P) (d : MarkedReduction P)

section
omit [StrandGrammar.FunctorialWiring C]

def OnSlot (i : Slot x) (v : Potential (P.obj x)) : Prop :=
  ∀ ⦃y z : MarkedContext C⦄ ⦃p : x ⟶ y⦄ ⦃q : x ⟶ z⦄ (c : Cuts p q) (m : MarkedStrand z),
    live q = {i} → PreservesPotential v ((Potential.zero _).externalTensor (L.potential z m))
      (P.split c)

include d in
lemma onSlot_exists {i : Slot x} (hi : i ∈ x.marked) :
    ∃ v, L.OnSlot i v := by
  obtain ⟨y, z, p, q, c, m, t⟩ := exists_markedCut hi
  have := d.fullyMarked.split c m.fullyMarked
  obtain ⟨v, h⟩ := sends_lift (P.split c) ((Potential.zero _).externalTensor (L.potential z m))
  refine ⟨v, ?_⟩
  intro y' z' p' q' c' m' t'
  obtain ⟨rfl, k⟩ := HasProjections.proj_unique c.snd c'.snd (t.trans t'.symm)
  rw [eqToHom_refl, comp_id] at k
  subst q'
  obtain ⟨rfl, u⟩ := HasProjections.proj_unique c.fst c'.fst (by rw [c.flip.compl, c'.flip.compl])
  rw [eqToHom_refl, comp_id] at u
  subst p'
  exact h

def slotPotential (x : MarkedContext C) (i : Slot x) (hi : i ∈ x.marked) : Potential (P.obj x) :=
  (L.onSlot_exists d hi).choose

lemma onSlot {i : Slot x} (hi : i ∈ x.marked) : L.OnSlot i (L.slotPotential d x i hi) :=
  (L.onSlot_exists d hi).choose_spec

variable {i : Slot x} {p : x ⟶ y} {q : x ⟶ z}

lemma split_right (c : Cuts p q) (hi : i ∈ x.marked)
    {j : Slot z} (hj : j ∈ z.marked) (w : slotMap q i = some j) :
    PreservesPotential (L.slotPotential d x i hi)
      ((Potential.zero _).externalTensor (L.slotPotential d z j hj)) (P.split c) := by
  obtain ⟨a, b, r, s, e, m, t⟩ := exists_markedCut hj
  have := d.fullyMarked.split e m.fullyMarked
  have k : live (q ≫ s) = {i} := by
    ext u
    constructor
    · intro h
      obtain ⟨v, f⟩ := live_comp_le q s h
      obtain rfl : v = j := Set.mem_singleton_iff.mp
        (t ▸ (mem_live_comp f s).mp h)
      exact Set.mem_singleton_iff.mpr ((HasProjections.proj_inert c.snd _).unique f w)
    · rintro rfl
      rw [mem_live_comp w, t]
      exact Set.mem_singleton _
  obtain ⟨g, l, u, v, f, two, l₁, l₂⟩ := rotate_left c e
  have bz := L.onSlot d hj e m t
  refine sends_cancel (tensorPotential_map (sendsZero (𝟙 (P.obj y))) bz) ?_
  rw [id_tensorHom, ← P.coassoc two e f c l₁ l₂ rfl, ← tensorHom_id]
  exact (L.onSlot d hi f m k).comp
    ((tensorPotential_map (by rw [tensorPotential_sendsZero]; exact sendsZero _) (PreservesPotential.id _)).comp (tensorPotential_assoc _ _ _))

lemma split_left (c : Cuts p q) (hi : i ∈ x.marked)
    {j : Slot y} (hj : j ∈ y.marked) (w : slotMap p i = some j) :
    PreservesPotential (L.slotPotential d x i hi)
      ((L.slotPotential d y j hj).externalTensor (.zero _)) (P.split c) := by
  change PreservesPotential _ _ (P.split c.flip.flip)
  rw [P.flip c.flip]
  exact (L.split_right d c.flip hi hj w).comp (tensorPotential_flip _ _)

lemma section_sends (c : Cuts p q) (m : MarkedStrand z) (t : live q = {i}) (hi : i ∈ x.marked)
    {s : z ⟶ x} (e : s ≫ q = 𝟙 _) :
    PreservesPotential (L.potential z m) (L.slotPotential d x i hi) (P.map (section_active e)) := by
  have := d.fullyMarked.split c m.fullyMarked
  refine sends_cancel (L.onSlot d hi c m t) ?_
  obtain ⟨a, h⟩ := section_split P c.flip e
  change PreservesPotential _ _ (_ ≫ P.split c.flip.flip)
  rw [P.flip c.flip, ← Category.assoc, h, braid_includeLeft]
  exact tensorPotential_right _ _

end

lemma map_to_markedStrand {i : Slot x} (hi : i ∈ x.marked)
    {f : x ⟶ y} (hf : Active f) (n : MarkedStrand y) :
    PreservesPotential (L.slotPotential d x i hi) (L.potential y n) (P.map hf) := by
  have wet := n.fullyMarked.strandsOnly.pre ((active_context f).mpr hf)
  obtain ⟨_, z, _, q, c, m, t⟩ := exists_markedCut hi
  obtain ⟨s, e⟩ := markedContext_section c.snd ⟨c.snd.1, fun i _ => wet i⟩
  let := (d.strandSlots wet).some
  let := (d.strandSlots m.fullyMarked.strandsOnly).some
  refine sends_right ?_ (L.section_sends d c m t hi e) ?_
  · exact fun _ => ⟨default, Subsingleton.elim ..⟩
  · rw [← P.map_comp]
    exact L.active _ m n

lemma map {f : x ⟶ y} (hf : Active f) {i : Slot x} {j : Slot y}
    (hi : i ∈ x.marked) (hj : j ∈ y.marked) (w : slotMap f i = some j) :
    PreservesPotential (L.slotPotential d x i hi) (L.slotPotential d y j hj) (P.map hf) := by
  obtain ⟨a, b, u, v, c, m, t⟩ := exists_markedCut hj
  have := d.fullyMarked.split c m.fullyMarked
  refine sends_cancel (L.onSlot d hj c m t) ?_
  obtain ⟨_, p, l, hp, hl, e⟩ := HasProjections.factor (f ≫ u)
  obtain ⟨z, q, r, hq, hr, k⟩ := HasProjections.factor (f ≫ v)
  have s : Cuts p q := ⟨hp, hq, by
    rw [← hl.live_comp p, e, ← hr.live_comp q, k]
    exact hf.comp_live_compl c.compl⟩
  rw [P.natural s c hf hl hr e.symm k.symm]
  have : i ∈ live q := by rw [← hr.live_comp,k,mem_live_comp w,t]; exact Set.mem_singleton _
  obtain ⟨n, t⟩ := this
  exact (L.split_right d s hi (q.marked t hi) t).comp
    (tensorPotential_map (sendsZero _) (L.map_to_markedStrand d _ hr m))

end StrandPotentials

lemma MarkedQuotient.markedReduction {R : SplitDiagram (TotalContext C) DG.DGCat}
    (b : MarkedQuotient R) (h : SiteGenerated R) :
    MarkedReduction b.P where
  fullyMarked := b.fullyMarked
  strandSlots {x} t := by
    let := (h.strands_unique t).some
    refine ⟨⟨⟨(b.π.app x).obj (default : (R.obj x.context).Obj)⟩, ?_⟩⟩
    intro a
    obtain ⟨a, rfl⟩ := (b.trivialCover x).obj.2 a
    exact congrArg (b.π.app x).obj (Subsingleton.elim (α := (R.obj x.context).Obj) ..)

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

open DG.DGCat MarkedContext BigradedDG.Curved

abbrev markedColor {i : I} (c : C i) (h : shape c = strand) : MarkedContext C :=
  ⟨singleColor c, Set.univ, fun _ _ => h⟩

variable {x : MarkedContext C} {i j : I}

section
omit [FunctorialWiring C]

lemma fullyMarked_context {c : C i} (h : shape c = strand) : (markedColor c h).FullyMarked := rfl

lemma markedStrand_context {c : C i} (h : shape c = strand) : MarkedStrand (markedColor c h) :=
  ⟨rfl, strand_arity _⟩

lemma MarkedStrand.context (m : MarkedStrand x) :
    ∃ (i : I) (c : C i) (h : shape c = strand), x = markedColor c h := by
  rcases x with ⟨⟨i, ⟨n, g⟩⟩, s, w⟩
  obtain rfl : n = 1 := (Nat.card_fin n).symm.trans m.one
  obtain rfl : s = Set.univ := m.fullyMarked
  let z := g 0
  have k : g = fun _ => z := funext fun i => congrArg g (Subsingleton.elim ..)
  revert k
  generalize z = c
  rintro rfl
  exact ⟨i, c, w (i := (0 : Fin 1)) (Set.mem_univ _), rfl⟩

end

private lemma unary_forest {a : C i} {b : C j} (ha : shape a = strand)
    (hb : shape b = strand) {f : singleColor a ⟶ singleColor b} (hf : Active f) (t) :
    forest f t = Wiring.strands [(0 : Fin 1)] := by
  have k := forest_valid f t
  have m : portShape (singleColor b) t = strand := hb
  have u (s : Fin 1) : s ∈ (forest f t).used := by
    obtain ⟨v, w⟩ := hf s
    have : v = t := Subsingleton.elim (α := Fin 1) ..
    exact (forest_slotMap ..).mpr (this ▸ w)
  refine Wiring.ext ?_ ?_ (k.pure_joinsInputs m)
  · apply Set.ext
    intro s
    exact iff_of_true (u s) (List.mem_singleton.mpr (Subsingleton.elim (α := Fin 1) ..))
  funext n
  cases n with
  | succ n => exact k.past (by rw [m]; exact Nat.not_lt.mpr (Nat.succ_pos n))
  | zero =>
    let z : InputPort (Fin 1) := ⟨0, 0⟩
    have nz : z ∈ (forest f t).root 0 :=
      (k.pure_inputPort m).mp ⟨u 0, by change 0 < (shape a).count; rw [ha]; exact Nat.zero_lt_one⟩
    have uniq (p) (h : p ∈ (forest f t).root 0) : p = z :=
      InputPort.ext (Subsingleton.elim (α := Fin 1) ..)
        (k.strand_index_zero ((forest f t).root_line 0) h ha)
    change _ = [z]
    have nd := k.nodup ((forest f t).root_line 0)
    generalize (forest f t).root 0 = l at nz uniq nd ⊢
    rcases l with _|⟨p,l⟩
    · cases nz
    obtain rfl := uniq p List.mem_cons_self
    rcases l with _|⟨p,l⟩
    · rfl
    obtain rfl := uniq p (List.mem_cons_of_mem _ List.mem_cons_self)
    exact False.elim ((List.nodup_cons.mp nd).1 List.mem_cons_self)

lemma unary_unique {a : C i} {b : C j} (ha : shape a = strand)
    (hb : shape b = strand) {f g : singleColor a ⟶ singleColor b}
    (hf : Active f) (hg : Active g) (e : f.base = g.base) : f = g := by
  have k (t) : forest f t = forest g t :=
    (unary_forest ha hb hf t).trans (unary_forest ha hb hg t).symm
  rcases f with ⟨u, f⟩
  rcases g with ⟨v, g⟩
  obtain rfl : u = v := e
  obtain rfl : f = g := TermContext.hom_ext fun t => strand_ext hb (k t)
  rfl

lemma MarkedStrand.multiplication (wx : MarkedStrand x) :
    ∃ (y : MarkedContext C) (p q f : y ⟶ x), Cuts p q ∧ Active f ∧
      (∀ (s : x ⟶ y), s ≫ p = 𝟙 _ ∨ s ≫ q = 𝟙 _ → s ≫ f = 𝟙 _) := by
  obtain ⟨i, c, h, rfl⟩ := wx.context
  let d : Fin 2 → C i := fun _ => c
  let S := StrandInsertion.unitAction d h
  let y : MarkedContext C := ⟨S.pair, Set.univ, fun _ _ => h⟩
  let L : List (Fin 2) := [0, 1]
  have v : (Wiring.strands L).Valid (fun j => shape (d j)) (shape c) := by
    rw [h]
    exact Wiring.valid_strands _ (by simp [L]) (fun _ _ => h)
  obtain ⟨t, ht, -⟩ := StrandGrammar.pure (x := StrandInsertion.pair d) h _ v
  let p : y ⟶ markedColor c h := ⟨S.toSite, fun _ _ _ _ => Set.mem_univ _⟩
  let q : y ⟶ markedColor c h := ⟨S.toStrand, fun _ _ _ _ => Set.mem_univ _⟩
  let f : y ⟶ markedColor c h :=
    ⟨(fiberIncl C i).map (StrandInsertion.asArrow t), fun _ _ _ _ => Set.mem_univ _⟩
  have af : Active f := by
    change Active f.context
    refine (Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots.active ?_
    apply (TermContext.active_iff _).mpr
    intro j
    refine ⟨(0 : Fin 1), ?_⟩
    change j ∈ SubstitutionSystem.used t
    rw [← support, ht]
    change j ∈ L
    change Fin 2 at j
    exact Fin.forall_fin_two.mpr ⟨by simp [L], by simp [L]⟩ j
  refine ⟨y, p, q, f, ⟨⟨S.cuts.fst, fun _ _ _ => Iff.rfl⟩,
    ⟨S.cuts.snd, fun _ _ _ => Iff.rfl⟩, S.cuts.compl⟩, af, ?_⟩
  rintro s (e|e) <;>
    exact MarkedContext.arrow_ext (unary_unique h h (f := (s ≫ f).context)
      (show Active (s ≫ f) from (section_active e).comp af) (Active.id _)
      (congrArg (fun g => g.context.base) e))

variable {P : SplitDiagram (MarkedContext C) DG.DGCat}

lemma MarkedReduction.multiplication (d : MarkedReduction P) (wx : MarkedStrand x)
    (a : (P.obj x).Obj) :
    ∃ f : P.obj x ⊗ P.obj x ⟶ P.obj x,
      includeLeft _ a ≫ f = 𝟙 _ ∧ includeRight a _ ≫ f = 𝟙 _ := by
  obtain ⟨y, p, q, f, c, h, j⟩ := wx.multiplication
  have := d.fullyMarked.split c wx.fullyMarked
  let := (d.strandSlots wx.fullyMarked.strandsOnly).some
  refine ⟨inv (P.split c) ≫ P.map h, ?_, ?_⟩
  · obtain ⟨s, e⟩ :=
      markedContext_section c.fst (StrandProjection.of_cut (cuts_context c)
          wx.fullyMarked.strandsOnly)
    obtain ⟨b, k⟩ := section_split P c e
    obtain rfl : a = b := Subsingleton.elim ..
    rw [← k, Category.assoc, IsIso.hom_inv_id_assoc, ← P.map_comp]
    simp only [j s (Or.inl e), P.map_id]
  · obtain ⟨s, e⟩ :=
      markedContext_section c.snd (StrandProjection.of_cut (cuts_context c.flip)
          wx.fullyMarked.strandsOnly)
    obtain ⟨b, k⟩ := section_split P c.flip e
    obtain rfl : a = b := Subsingleton.elim ..
    have t : P.map (section_active e) ≫ P.split c.flip.flip = includeRight a _ := by
      rw [P.flip c.flip, ← Category.assoc, k, braid_includeLeft]
    change _ ≫ P.split c = _ at t
    rw [← t, Category.assoc, IsIso.hom_inv_id_assoc, ← P.map_comp]
    simp only [j s (Or.inr e), P.map_id]

lemma dot_cross (p : Degree) : koszulSign (0, 2) p = 1 := by
  change koszulSign ((0, 1) + (0, 1)) p = 1
  rw [add_koszulSign, koszulSign_sq]

lemma mul_comm_dot {A : DG.DGCat} {a : A.Obj}
    (f : A ⊗ A ⟶ A) (w : includeLeft A a ≫ f = 𝟙 _) (e : includeRight a A ≫ f = 𝟙 _)
    {m : EndClass A a} (hm : Morita.Homogeneous (0, 2) m) (n : EndClass A a) :
    mulClass m n = mulClass n m := by
  induction n using (A.homComplex a a).coh.cx.toGrading.induction with
  | A _ _ h k =>
      unfold mulClass at *
      rw [map_add, map_add, LinearMap.add_apply, h, k]
  | H p n hn =>
      have v : MapsClass f (mapClass (includeLeft A a) rfl n) n :=
        (MapsClass.here _ n).right (by rw [w]; exact MapsClass.id _)
      have u : MapsClass f (mapClass (includeRight a A) rfl m) m :=
        (MapsClass.here _ m).right (by rw [e]; exact MapsClass.id _)
      exact (u.mul v).unique (by rw [← legs_commute hn hm (dot_cross p)]; exact v.mul u)

lemma MarkedReduction.comm_endClass (d : MarkedReduction P) (wx : MarkedStrand x)
    {a : (P.obj x).Obj} {m : (P.obj x).homComplex a a}
    (gm : m ∈ ((P.obj x).homComplex a a).G (0, 2))
    (z : (P.obj x).homComplex a a) :
    ((P.obj x).comp _ _ _).e m z = ((P.obj x).comp _ _ _).e z m := by
  obtain ⟨f, w, e⟩ := d.multiplication wx a
  have k := d.fullyMarked.concentratedCat x wx.fullyMarked a a
  have t := mul_comm_dot f w e (((P.obj x).homComplex a a).cl_G (k.zeroDiff _) gm)
    (((P.obj x).homComplex a a).cl z (k.zeroDiff z))
  unfold mulClass at t
  rw [Pairing.H_cl, Pairing.H_cl] at t
  exact k.ext_cl t

lemma MarkedReduction.potential (d : MarkedReduction P) (wx : MarkedStrand x)
    {a : (P.obj x).Obj} {m : EndClass _ a} (gm : Morita.Homogeneous (0, 2) m) :
    ∃ v : Potential (P.obj x), v.cls a = m := by
  let := (d.strandSlots wx.fullyMarked.strandsOnly).some
  obtain ⟨z, gz, c, rfl⟩ := ((P.obj x).homComplex a a).surj_G gm
  obtain ⟨v, e⟩ : ∃ v : ∀ b, (P.obj x).homComplex b b, v a = z :=
    ⟨fun b => (Subsingleton.elim a b) ▸ z, rfl⟩
  subst z
  have gv (b) : v b ∈ ((P.obj x).homComplex b b).G (0, 2) := Subsingleton.elim a b ▸ gz
  have cv (b) := (d.fullyMarked.concentratedCat x wx.fullyMarked b b).zeroDiff (v b)
  refine ⟨⟨v, gv, cv, ?_⟩, rfl⟩
  intro b k
  obtain rfl : b = k := Subsingleton.elim ..
  exact d.comm_endClass wx (gv b)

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

open MarkedContext BigradedDG.Curved DG.DGCat

lemma sends_of_mapsClass {A B : DG.DGCat} {U : Potential A} {V : Potential B}
    {f : A ⟶ B} (k : ConcentratedCat B)
    (h : ∀ a : A.Obj, MapsClass f (U.cls a) (V.cls (f.obj a))) :
    PreservesPotential U V f :=
  fun a => (k _ _).ext_cl (by
    have e : mapH (f.map a a) ((A.homComplex a a).cl (U.val a) (U.closed a)) = V.cls _ :=
      (h a).sends
    rw [mapH_cl] at e
    exact e)

variable {R : SplitDiagram (TotalContext C) DG.DGCat} {i j : I}

lemma StrandClass.slide {a : C i} {b : C j} (p : StrandClass R)
    (ha : shape a = strand) (hb : shape b = strand)
    {f : singleColor a ⟶ singleColor b} (hf : Active f) :
    MapsClass (R.map hf) (p.classAt a ha) (p.classAt b hb) := by
  obtain ⟨g, t⟩ : ∃ g : i ⟶ j, f.base = g := ⟨_, rfl⟩
  obtain rfl : b = IndexedSubstitution.carry g a :=
    (shape_eq_strand_iff.mp hb).trans
      (shape_eq_strand_iff.mp ((FunctorialWiring.shape_carry g a).trans ha)).symm
  obtain rfl := unary_unique ha hb hf (step_active g (StrandInsertion.single a)) t
  exact p.natural _ _ _ _

namespace MarkedQuotient

variable (b : MarkedQuotient R) (h : SiteGenerated R) (p : StrandClass R)
  {x y : MarkedContext C}

def At (x : MarkedContext C) (v : Potential (b.P.obj x)) : Prop :=
  ∀ ⦃i : I⦄ (c : C i) (k : shape c = strand)
    ⦃f : markedColor c k ⟶ x⦄ (hf : Active f) (a : (b.P.obj x).Obj),
    MapsClass (b.π.app _ ≫ b.P.map hf) (p.classAt c k) (v.cls a)

include h in
lemma fullyMarked_at (x : MarkedContext C) (m : MarkedStrand x) :
    ∃ v, b.At p x v := by
  obtain ⟨i, c, k, rfl⟩ := m.context
  let x := markedColor c k
  let d := b.markedReduction h
  obtain ⟨v, e⟩ := d.potential m ((mapClass (b.π.app x) rfl).map_degree (p.degree c k))
  refine ⟨v, ?_⟩
  intro j c' k' f hf a
  let := (d.strandSlots m.fullyMarked.strandsOnly).some
  obtain rfl : a = (b.π.app x).obj (strandUnitObject R c k) := Subsingleton.elim ..
  rw [← b.π.natural]
  exact (p.slide k' k ((active_context f).mpr hf)).comp ⟨rfl, e.symm⟩

omit [FunctorialWiring C] in
lemma sends_at {v : Potential (b.P.obj x)} {w : Potential (b.P.obj y)}
    {f : x ⟶ y} (hf : Active f) (m : MarkedStrand x) (n : MarkedStrand y)
    (s : b.At p x v) (t : b.At p y w) : PreservesPotential v w (b.P.map hf) := by
  obtain ⟨i, c, k, rfl⟩ := m.context
  refine sends_of_mapsClass (b.fullyMarked.concentratedCat y n.fullyMarked) fun a => ?_
  have u := s c k (Active.id _) a
  rw [b.P.map_id, comp_id] at u
  exact u.right (t c k hf _)

def strandPotentials : StrandPotentials b.P where
  potential x m := (b.fullyMarked_at h p x m).choose
  active a m n := b.sends_at p a m n (b.fullyMarked_at h p _ m).choose_spec
    (b.fullyMarked_at h p _ n).choose_spec

lemma strandPotentials_mapsClass (c : C i) (k : shape c = strand)
    (a : (b.P.obj (markedColor c k)).Obj) :
    MapsClass (b.π.app (markedColor c k)) (p.classAt c k)
      (((b.strandPotentials h p).potential _ (markedStrand_context k)).cls a) := by
  have u := (b.fullyMarked_at h p _ (markedStrand_context k)).choose_spec c k (Active.id _) a
  rw [b.P.map_id, comp_id] at u
  exact u

end MarkedQuotient

end

end OAI.CategoryTheory.StrictBar
