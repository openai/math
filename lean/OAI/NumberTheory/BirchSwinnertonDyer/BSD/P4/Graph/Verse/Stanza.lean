module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Verse.Quatrain
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxPlace

/-! # Stanza II: global folding of marked cohomology

After the faithful exact functor to the generic fiber, the inlets of
the augmentation form a coproduct in each parity. Thus (AB4)
exactness on the line implies exactness in the fold `stanza`. Also
the outlets commute with the differential, so we also have splitting
of individual pieces and thus the converse. In Counterpoint this
splitting is used for a local comparison by ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.Graph.Verse
open P3.Vol P3.Paired Probe Fold

variable {P : Probe.{u}} [P.Saturated]
variable {J U : Lat P} (v : Verse J U)

/-! ### Inlets give a coproduct at the generic point -/

variable {C : Type*} [Category C] [Abelian C]

section
variable {I : Type} {A B T J' : C} {X Y : I → C} {x : ∀ i, X i ⟶ B}

private lemma substitute (h : IsColimit (Cofan.mk B x)) (k : I)
    (a : SumFrame T (Y k) A) (b : SumFrame T J' B) {y : ∀ i, Y i ⟶ A}
    (e : ∀ i, i ≠ k → (Y i ≅ X i))
    (hx : x k ≫ b.fst = 0)
    (hx' : ∀ i, i ≠ k → x i ≫ b.snd = 0)
    (hy : y k = a.inr)
    (hy' : ∀ i hi, y i = (e i hi).hom ≫ x i ≫ b.fst ≫ a.inl) :
    Nonempty (IsColimit (Cofan.mk A y)) := by
  classical
  let pack (s : Cofan Y) : Cofan X :=
    Cofan.mk s.pt (fun i => if hi : i ≠ k then (e i hi).inv ≫ s.inj i else 0)
  refine ⟨Cofan.IsColimit.mk _ (fun s =>
    a.bin.desc (b.inl ≫ h.desc (pack s)) (s.inj k)) ?_ ?_⟩
  · intro s i
    change y i ≫ _ = _
    by_cases hi : i = k
    · subst i
      erw [hy, a.inr_desc]
    have ht : x i ≫ b.fst ≫ b.inl = x i :=
      b.hom_ext (by simp) (by simp [hx' i hi])
    have hs : x i ≫ h.desc (pack s) = (e i hi).inv ≫ s.inj i :=
      (h.fac (pack s) ⟨i⟩).trans (_root_.dite_eq_left hi)
    erw [hy' i hi, Category.assoc, Category.assoc, Category.assoc, a.inl_desc,
      ← Category.assoc b.fst, ← Category.assoc (x i), ht, hs, Iso.hom_inv_id_assoc]
  · intro s m hm
    change ∀ i, y i ≫ m = s.inj i at hm
    apply a.hom_ext'
    · have hb : b.fst ≫ a.inl ≫ m = h.desc (pack s) := by
        refine h.uniq (pack s) _ ?_
        rintro ⟨i⟩
        change x i ≫ _ = if hi : i ≠ k then _ else _
        split
        · rename_i hi
          erw [← hm i, hy' i hi]
          erw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc]
        · rename_i hi
          have : i = k := not_ne_iff.mp hi
          subst i
          erw [← Category.assoc, hx, zero_comp]
      erw [a.inl_desc, ← hb, b.inl_fst_assoc]
    · erw [a.inr_desc, ← hy]
      exact hm k

omit [Abelian C] in
private lemma away_only (h : IsColimit (Cofan.mk B x)) {y : ∀ i, Y i ⟶ B}
    (e : ∀ i, Y i ≅ X i)
    (hy : ∀ i, y i = (e i).hom ≫ x i) :
    Nonempty (IsColimit (Cofan.mk B y)) := by
  refine ⟨IsColimit.equivOfNatIsoOfIso (Discrete.natIso fun i => (e i.as).symm)
    (Cofan.mk B x) (Cofan.mk B y) (Cofan.ext (Iso.refl B) ?_) h⟩
  intro i
  change ((e i).hom ≫ x i) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact (hy i).symm
end

variable (F : Lat P ⥤ C) [F.Additive]

private lemma generates (h : v.ι.Generates F) : v.inlet.Generates F := by
  refine bothSlots ?_ ?_
  · let k : Slice 0 := ⟨0,rfl⟩
    have ne (i : Slice 0) (hi : i ≠ k) : i.val ≠ 0 := fun hz => hi (Subtype.ext hz)
    refine substitute (h 0).some k (v.couple'.image F) (v.couple.image F)
      (fun i hi => F.mapIso (v.away (ne i hi))) ?_ ?_ ?_ ?_
    · erw [SumFrame.image_fst, ← F.map_comp, v.mute₀, F.map_zero]
    · intro i hi
      erw [SumFrame.image_snd, ← F.map_comp, v.muteₙ _ (ne i hi), F.map_zero]
    · rfl
    · intro i hi
      erw [v.inlet_even i.2 (ne i hi), F.map_comp, F.map_comp, F.map_comp]
      rfl
  · refine away_only (h 1).some (fun i => F.mapIso (v.away (odd_ne i.2))) ?_
    intro i
    erw [inlet_odd, F.map_comp]
    rfl

private lemma generates_generic :
    v.inlet.Generates (Lat.toQFunctor P ⋙ QForm.genericFunctor P) := by
  refine v.generates _ (Feed.Generates.terms ?_ v.s v.t)
  intro i
  exact ⟨(coproductIsCoproduct _).ofIsoColimit
    (Cofan.ext (Lat.boxGenericIso _ (v.slim.goodBox.single i)) (Lat.ι_boxGenericIso _ _))⟩

/-! ### Splitting -/

private lemma inlet_ext {i : ZMod 2} {X : Lat P} {a b : v.total i ⟶ X}
    (h : ∀ n p, v.inlet n i p ≫ a = v.inlet n i p ≫ b) : a = b := by
  let G := Lat.toQFunctor P ⋙ QForm.genericFunctor P
  apply G.map_injective
  refine (v.generates_generic i).some.hom_ext ?_
  rintro ⟨⟨n,p⟩⟩
  change G.map (v.inlet n i p) ≫ G.map a = G.map (v.inlet n i p) ≫ G.map b
  rw [← G.map_comp, ← G.map_comp, h]

lemma totalD_outlet (n : ℤ) (i : ZMod 2) (p : (n : ZMod 2) = i) :
    v.totalD i ≫ v.outlet _ _ (Offset.suc.follows p) = v.outlet n i p ≫ v.lineD n := by
  refine v.inlet_ext (fun m q => ?_)
  rw [← Category.assoc, inlet_totalD, Category.assoc, ← Category.assoc (v.inlet m i q)]
  by_cases h : m = n
  · subst m
    rw [v.ports_dual.same, v.ports_dual.same, Category.comp_id, Category.id_comp]
  · rw [v.ports_dual.diff _ _ _ _ _ (show m+1 ≠ n+1 by omega),
      v.ports_dual.diff _ _ _ _ _ h, comp_zero, zero_comp]

variable (i : ZMod 2)

def sing (n : Slice i) : v.lineSC n ⟶ v.totalSC i where
  τ₁ := v.inlet n i n.2
  τ₂ := v.inlet _ _ (Offset.suc.follows n.2)
  τ₃ := v.inlet _ _ (Offset.suc.follows (Offset.suc.follows n.2))
  comm₁₂ := v.inlet_totalD ..
  comm₂₃ := v.inlet_totalD ..

def readBack (n : Slice i) : v.totalSC i ⟶ v.lineSC n where
  τ₁ := v.outlet n i n.2
  τ₂ := v.outlet _ _ (Offset.suc.follows n.2)
  τ₃ := v.outlet _ _ (Offset.suc.follows (Offset.suc.follows n.2))
  comm₁₂ := (v.totalD_outlet ..).symm
  comm₂₃ := (v.totalD_outlet ..).symm

lemma read_same (n : Slice i) : v.sing i n ≫ v.readBack i n = 𝟙 _ := by
  ext1 <;> exact v.ports_dual.same ..

lemma read_diff (n m : Slice i) (ne : n ≠ m) : v.sing i n ≫ v.readBack i m = 0 := by
  have : n.val ≠ m.val := fun h => ne (Subtype.ext h)
  ext1 <;> refine v.ports_dual.diff _ _ _ _ _ ?_
  · exact this
  · change n.val+1 ≠ m.val+1; omega
  · change n.val+1+1 ≠ m.val+1+1; omega

/-! ### Exactness in Q -/

private lemma exact_iff [HasCoproducts.{0} C] [AB4OfSize.{0} C] (g : v.inlet.Generates F) :
    ((v.totalSC i).map F).Exact ↔ ∀ n : Slice i, ((v.lineSC n).map F).Exact := by
  constructor
  · intro h n
    let R : Retract (v.lineSC n) (v.totalSC i) := ⟨_,_,v.read_same i n⟩
    rw [ShortComplex.exact_iff_isZero_homology] at h ⊢
    let r : Retract ((v.lineSC n).map F).homology ((v.totalSC i).map F).homology :=
      R.map (F.mapShortComplex ⋙ ShortComplex.homologyFunctor C)
    rw [IsZero.iff_id_eq_zero, ← r.retract, h.eq_of_src r.r 0, comp_zero]
  · intro h
    have pair : ExactPair (F.map (v.totalSC i).f) (F.map (v.totalSC i).g) := by
      refine ExactPair.of_isColimit (g i).some (g.reindex .suc i).some
        (g.reindex (.trans .suc .suc) i).some
        (Discrete.natTrans fun n => F.map (v.lineSC n.as).f)
        (Discrete.natTrans fun n => F.map (v.lineSC n.as).g)
        (fun n => (h n.as).pair) ?_ ?_
      · exact fun n => (F.mapShortComplex.map (v.sing i n.as)).comm₁₂
      · exact fun n => (F.mapShortComplex.map (v.sing i n.as)).comm₂₃
    exact pair.exact

private lemma exact_q_iff :
    ((v.totalSC i).map (Lat.toQFunctor P)).Exact ↔
      ∀ n : Slice i, ((v.lineSC n).map (Lat.toQFunctor P)).Exact := by
  simp only [← ShortComplex.exact_map_iff_of_faithful _ (QForm.genericFunctor P)]
  exact v.exact_iff _ _ v.generates_generic

/-! ### Reformulation: good marks iff exact cycle -/

lemma line_exact_iff :
    (∀ n : ℤ, ((v.lineSC n).map F).Exact) ↔ v.Rings F := by
  let K := CochainComplex.of (fun i => F.obj (v.line i))
    (fun i => F.map (v.lineD i)) (by intro i; rw [← F.map_comp, line_sq, F.map_zero])
  have d (i : ℤ) : K.d i (i+1) = F.map (v.lineD i) :=
    CochainComplex.of_d (fun j => F.obj (v.line j)) (fun j => F.map (v.lineD j)) i
  have e (n : ℤ) : ((v.lineSC n).map F).Exact ↔ K.ExactAt (n+1) := by
    rw [K.exactAt_iff' n _ (n+1+1) (by simp) (by simp)]
    have ep (S : ShortComplex C) : S.Exact ↔ ExactPair S.f S.g :=
      ⟨fun h => h.pair, fun h => h.exact⟩
    rw [ep, ep]
    change _ ↔ ExactPair (K.d _ _) (K.d _ _)
    rw [d, d]
    rfl
  have en : (∀ n, ((v.lineSC n).map F).Exact) ↔ K.Acyclic := by
    simp_rw [e]
    exact ⟨fun h n => by simpa using h (n-1), fun h n => h _⟩
  rw [en, acyclic_iff_goodMarks _ (fun i hi => F.map_isZero (v.line_isZero i hi))]
  refine goodMarks_ext (.refl _) (fun i hi => F.mapIso (v.away hi.ne')) ?_ ?_
  · erw [Iso.refl_hom, Category.id_comp, d 0, lineD_zero]
    change F.map v.note = F.map v.note ≫ F.map (𝟙 _)
    rw [F.map_id, Category.comp_id]
  · intro n hn
    erw [d, Pair.complex'_d, ← Blocks.map_d, Functor.mapIso_hom, Functor.mapIso_hom,
      ← F.map_comp, ← F.map_comp, v.lineD_away n hn.ne' (by omega), Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The augmented cyclic complex is exact. -/
def Plays : Prop :=
  ExactPair (F.map v.d) (F.map v.e) ∧ ExactPair (F.map v.e) (F.map v.d)

lemma total_exact_iff :
    (∀ i, ((v.totalSC i).map F).Exact) ↔ v.Plays F :=
  ⟨fun h => ⟨(h 0).pair,(h 1).pair⟩, fun h => bothSlots h.1.exact h.2.exact⟩

lemma plays_iff_rings_of_slices
    (e : ∀ i, ((v.totalSC i).map F).Exact ↔ ∀ n : Slice i, ((v.lineSC n).map F).Exact) :
    v.Plays F ↔ v.Rings F := by
  rw [← total_exact_iff, ← line_exact_iff]
  simp_rw [e]
  exact ⟨fun h n => h _ ⟨n,rfl⟩, fun h _ n => h n⟩

theorem stanza_iff : v.Plays (Lat.toQFunctor P) ↔ v.Sonorous :=
  v.plays_iff_rings_of_slices _ v.exact_q_iff

lemma stanza (h : v.Sonorous) :
    ExactPair ((Lat.toQFunctor P).map v.d) ((Lat.toQFunctor P).map v.e) ∧
      ExactPair ((Lat.toQFunctor P).map v.e) ((Lat.toQFunctor P).map v.d) :=
  v.stanza_iff.mpr h

end BSD.P4.Graph.Verse

end OAI.NumberTheory.BirchSwinnertonDyer
