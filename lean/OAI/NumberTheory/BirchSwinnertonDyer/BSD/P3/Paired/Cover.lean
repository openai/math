module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Step

/-!
# Descent on paired complexes

A map of paired data that is epi onto summands, with basic pairing
on the complement. Applications:

* Check differential descends onto such summands: `isDiff`.
* Check identities after precomposing: `cancel`, `cancelTerm`.
* Descend formulas for maps out of a paired complex: `chain`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C]
variable {I : Type*} [AddCommGroup I] [One I] {R S : I → C}

/-- An intertwiner that covers a summand, off which the target blocks
are the basic pairing. Note that for the cancellation property we only
need epiness onto those summands, not split epi. -/
structure Cover (x : Blocks R) (y : Blocks S)
    (p : ∀ i, R i ⟶ S i) (e : ∀ i, S i ⟶ S i) : Prop where
  inter : Inter x y p
  onto : ∀ (i : I) {T : C} (f g : S i ⟶ T), p i ≫ f = p i ≫ g → e i ≫ f = e i ≫ g
  proj : ∀ i, p i ≫ e i = p i
  src : ∀ (t : Tag) i, e i ≫ (y - Blocks.basic S).get t i = (y - Blocks.basic S).get t i

namespace Cover
attribute [reassoc] proj src

section
variable {x : Blocks R} {y : Blocks S} {p : ∀ i, R i ⟶ S i}
    {e : ∀ i, S i ⟶ S i} (h : Cover x y p e)
include h


lemma cancel (i : I) {T : C} (f g : S i ⟶ T)
    (hf : e i ≫ f = f) (hg : e i ≫ g = g) (eq : p i ≫ f = p i ≫ g) :
    f = g := hf.symm.trans ((h.onto i f g eq).trans hg)

@[reassoc] lemma idem (i : I) : e i ≫ e i = e i := by
  simpa using h.onto i _ (𝟙 _) (show p i ≫ e i = _ by rw [h.proj, Category.comp_id])

@[reassoc] lemma dst (t : Tag) (i : I) :
    (y - Blocks.basic S).get t i ≫ e _ = (y - Blocks.basic S).get t i := by
  apply h.cancel _ _ _ (h.src_assoc ..) (h.src ..)
  have g := h.inter.sub_blocks (Blocks.basic_inter _)
  rw [g.get_assoc, h.proj, g.get]

lemma inter_e : Inter y y e := by
  have g : Inter (y - Blocks.basic S) (y - Blocks.basic S) e :=
    Inter.of_get fun t i => (h.src t i).trans (h.dst t i).symm
  simpa using g.add_blocks (Blocks.basic_inter _)

lemma inter_compl : Inter (Blocks.basic S) y (fun i => 𝟙 _ - e i) := by
  have g : Inter 0 (y - Blocks.basic S) (fun i => 𝟙 _ - e i) := by
    refine Inter.of_get fun t i => ?_
    rw [Blocks.zero_get, zero_comp, Preadditive.sub_comp, Category.id_comp, h.src, sub_self]
  simpa using g.add_blocks (Blocks.basic_inter _)


lemma isDiff (hx : IsDiff x) : IsDiff y := by
  apply IsDiff.of_jointly_epi
  intro i T f test
  have he : e i ≫ f = 0 := by
    rw [h.onto i f 0 (by rw [comp_zero]; exact test _ _ hx h.inter), comp_zero]
  have z := test _ _ (Blocks.basic_isDiff _) h.inter_compl
  rwa [Preadditive.sub_comp, Category.id_comp, he, sub_zero] at z

lemma ontoTerm (s : Sums R) (t : Sums S) (j : I) {T : C} (f g : (t j).pt ⟶ T)
    (eq : (s j).map (t j) (p _) (p _) ≫ f = (s j).map (t j) (p _) (p _) ≫ g) :
    (t j).map (t j) (e _) (e _) ≫ f = (t j).map (t j) (e _) (e _) ≫ g := by
  apply (t j).hom_ext'
  · rw [BinSum.inl_map_assoc, BinSum.inl_map_assoc]
    apply h.onto
    simpa using (s j).inl ≫= eq
  · rw [BinSum.inr_map_assoc, BinSum.inr_map_assoc]
    apply h.onto
    simpa using (s j).inr ≫= eq

lemma cancelTerm (s : Sums R) (t : Sums S) (j : I) {T : C} (f g : (t j).pt ⟶ T)
    (hf : (t j).map (t j) (e _) (e _) ≫ f = f)
    (hg : (t j).map (t j) (e _) (e _) ≫ g = g)
    (eq : (s j).map (t j) (p _) (p _) ≫ f = (s j).map (t j) (p _) (p _) ≫ g) : f = g :=
  hf.symm.trans ((h.ontoTerm s t j f g eq).trans hg)


@[reassoc] lemma step (t : Sums S) (j : I) :
    (t j).map (t j) (e _) (e _) ≫ stepX (y - Blocks.basic S).get t t j =
      stepX (y - Blocks.basic S).get t t j := by
  rw [stepX_square _ _ e (fun _ => 𝟙 _) _ t t t t, BinSum.map_id, Category.comp_id]
  intro u i
  rw [Category.comp_id, h.src]

lemma chain (s : Sums R) (t : Sums S) {T : I → C} (d : ∀ i, T i ⟶ T (i+1))
    (f : ∀ i, (s i).pt ⟶ T i) (g : ∀ i, (t i).pt ⟶ T i)
    (chainF : ∀ i, f i ≫ d i = x.d s i ≫ f (i+1))
    (active : ∀ i, (t i).map (t i) (e _) (e _) ≫ g i = g i)
    (eq : ∀ i, (s i).map (t i) (p _) (p _) ≫ g i = f i)
    (i : I) : g i ≫ d i = y.d t i ≫ g (i+1) := by
  apply h.cancelTerm s t
  · rw [← Category.assoc, active]
  · rw [h.inter_e.d_assoc, active]
  · rw [← Category.assoc, eq, chainF, h.inter.d_assoc, eq]

end

variable {X Y : Pair C I} (p : X ⟶ Y) {e : ∀ i, Y.R i ⟶ Y.R i}
    (h : Cover X.blocks Y.blocks p.f e) (s : Sums X.R) (t : Sums Y.R)
include h


@[reassoc] lemma shiftIter (n : ℕ) (hn : 0 < n) (i : I) :
    (t i).map (t i) (e _) (e _) ≫ (Y.shiftIter t n).f i = (Y.shiftIter t n).f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Pair.shiftIter_succ]
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [Pair.shiftIter_zero, Category.id_comp, Pair.shiftMap_f]
      exact h.step t i
    · rw [HomologicalComplex.comp_f, ← Category.assoc, ih hn]

lemma chainMap {T : CochainComplex C I} (φ : X.complex' s ⟶ T)
    (ψ : ∀ i, (Y.complex' t).X i ⟶ T.X i)
    (active : ∀ i, (t i).map (t i) (e _) (e _) ≫ ψ i = ψ i)
    (eq : ∀ i, (Pair.complexMap' s t p).f i ≫ ψ i = φ.f i)
    (i : I) :
    ψ i ≫ T.d i (i+1) = (Y.complex' t).d i (i+1) ≫ ψ (i+1) := by
  rw [Pair.complex'_d]
  refine h.chain s t (fun i => T.d i (i+1)) φ.f ψ ?_ active eq i
  exact fun i => by simpa only [Pair.complex'_d] using! φ.comm i (i+1)

end Cover
end BSD.P3.Paired

end OAI.NumberTheory.BirchSwinnertonDyer
