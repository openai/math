module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Clip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Spring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Rational comparison at the cut
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

local notation:max "Q " p:max => Frac.functor (some (p : ℕ))

namespace Melt

variable {X Y X' Y' Z : C} {p : ℕ}

lemma one {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y Z : C} {p : ℕ} (t : BinSum X Y) {g : (Q p).obj t.pt ⟶ Z}
    (l : (Q p).map t.inl ≫ g = 0) :
    g = (Q p).map t.snd ≫ (Q p).map t.inr ≫ g := by
  calc
    _ = (Q p).map (𝟙 _) ≫ g := by simp
    _ = _ := by rw [← t.total, Functor.map_add, add_comp, Functor.map_comp, assoc, l,
      comp_zero, zero_add, Functor.map_comp, assoc]

lemma both (t : BinSum X Y) {g : (Q p).obj t.pt ⟶ Z}
    (l : (Q p).map t.inl ≫ g = 0) (r : (Q p).map t.inr ≫ g = 0) :
    g = 0 := by rw [one t l, r, comp_zero]

lemma epi (s : BinSum X Y) (t : BinSum X' Y') (f : s.pt ⟶ t.pt)
    {x : X ⟶ X'} {y : Y ⟶ Y'}
    (l : s.inl ≫ f = x ≫ t.inl) (r : f ≫ t.snd = s.snd ≫ y)
    (ex : Epi ((Q p).map x)) (ey : Epi ((Q p).map y)) :
    Epi ((Q p).map f) := by
  apply epi_of_cancel_zero
  intro Z g h
  have z : (Q p).map t.inl ≫ g = 0 := by
    rw [← cancel_epi ((Q p).map x), ← assoc, ← Functor.map_comp, ← l, Functor.map_comp, assoc,
      h, comp_zero, comp_zero]
  refine both t z ?_
  rw [one t z, ← assoc, ← Functor.map_comp, r, Functor.map_comp, assoc] at h
  rw [← cancel_epi ((Q p).map y), ← cancel_epi ((Q p).map s.snd), h, comp_zero, comp_zero]

open Frac

lemma pair (s : BinSum X Y) {U : Subobject X} {V : Subobject Y}
    (u : Spans (some p) U) (v : Spans (some p) V) :
    Spans (some p) (s.subobj U V) := by
  unfold Spans
  rw [BinSum.subSum_arrow]
  exact epi _ _ _ (BinSum.inl_map ..) (BinSum.map_snd ..) u v

lemma inclusion {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X : C} {p : ℕ} {U V : Subobject X} (h : U ≤ V) (u : Spans (some p) U) :
    Epi ((Q p).map (ofLE _ _ h)) := by
  have a := u.isIso
  have b := (u.mono h).isIso
  rw [← comp_id ((Q p).map (ofLE _ _ h)), ← IsIso.hom_inv_id ((Q p).map V.arrow),
    ← assoc, ← Functor.map_comp, ofLE_arrow]
  infer_instance

lemma cleared {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X : C} {p : ℕ} {U V : Subobject X} (h : U ≤ V) {n : ℕ} (s : scale p n V ≤ U) :
    Epi ((Q p).map (ofLE _ _ h)) := by
  rw [scale_nat] at s
  let f := (show MapsTo _ _ _ from s).restrict
  have eq : f ≫ ofLE _ _ h = p ^ n • 𝟙 _ := by
    rw [← cancel_mono V.arrow, assoc, ofLE_arrow, MapsTo.restrict_arrow, comp_nsmul, nsmul_comp, comp_id, id_comp]
  have invp := (Frac.isLocal_some_iff ..).mp (Frac.isLocal_obj (some p) (V : C))
  have inv : IsIso (p ^ n • 𝟙 ((Q p).obj (V : C))) := by rw [← pn_nat invp]; infer_instance
  exact epi_of_epi_fac (show (Q p).map f ≫ _ = p ^ n • 𝟙 _ by
    rw [← Functor.map_comp, eq, Functor.map_nsmul, (Q p).map_id])

lemma test {f : X ⟶ Z} {g : Y ⟶ Z} (epi : Epi (f ≫ (imageSubobject g).proj))
    {u : (Q p).obj Z ⟶ X'}
    (a : (Q p).map f ≫ u = 0) (b : (Q p).map g ≫ u = 0) : u = 0 := by
  let t := BinSum.std X Y
  have : Epi (t.desc f g) := by
    apply epi_of_cancel_zero
    intro W w h
    have e : (imageSubobject g).arrow ≫ w = 0 := by
      rw [← cancel_epi (factorThruImageSubobject g)]
      simpa using t.inr ≫= h
    obtain ⟨v, rfl⟩ : ∃ v, (imageSubobject g).proj ≫ v = w := ⟨_, cokernel.π_desc _ _ e⟩
    have z : v = 0 := by
      rw [← cancel_epi (f ≫ (imageSubobject g).proj)]
      simpa using t.inl ≫= h
    rw [z, comp_zero]
  rw [← cancel_epi ((Q p).map (t.desc f g)), comp_zero]
  apply both t <;> rw [← assoc, ← Functor.map_comp] <;> simp [a, b]

lemma through {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {A B C' : CochainComplex C ℤ}
    (f : A ⟶ C') (k : B ⟶ C') [∀ i, Mono (k.f i)]
    (h : ∀ i {W : C} (w : C'.X i ⟶ W), k.f i ≫ w = 0 → f.f i ≫ w = 0) :
    ∃ a, a ≫ k = f := by
  have l i : ∃ a, a ≫ k.f i = f.f i := by
    exact ⟨_, (IsSES.cokernel (k.f i)).lift_f _ (h _ _ (cokernel.condition _))⟩
  choose z hz using l
  exact ⟨⟨z, fun i j _ => by rw [← cancel_mono (k.f j), assoc, ← k.comm, ← assoc, hz, f.comm, assoc, hz]⟩,
    by ext i; exact hz i⟩

end Melt

namespace Bulb

variable {P : Plan r j A} {R : CochainComplex C ℤ} {M L : ∀ i, Subobject (R.X i)} (B : Bulb P R M L)

lemma spans (i) : Frac.Spans (some (p : ℕ)) (P.Pot B.m i) :=
  Melt.pair _ (High.pot_spans ..) (High.pot_spans ..)

lemma spans_saucer (i) : Frac.Spans (some (p : ℕ)) (P.Saucer B.m i) :=
  (B.spans i).mono (B.more i)

lemma full : IsIso ((melt p).map B.saucer_sub.ι) := by
  refine @Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro i
  exact (B.spans_saucer i).isIso

lemma bark_close : Close p (↑) L B.bark :=
  .scaled _ _ (by push_cast; exact B.m.poly_swell.neg)

lemma span_bark (close : Close p (↑) M L) (i) :
    IsIso ((Q p).map (ofLE _ _ (B.reaches i).2)) := by
  obtain ⟨c, -, hc⟩ := (close.trans B.bark_close).2.big.choose_poly
  have := Melt.cleared (B.reaches i).2 (hc i)
  exact isIso_of_mono_of_epi _

lemma burst_rat (close : Close p (↑) M L) : IsIso ((melt p).map B.burst) := by
  refine @Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro i
  have := B.span_bark close i
  have := Melt.epi (B.fork i) (B.cord i) _ (B.burst_left i) (B.burst_snd i)
    (Melt.inclusion _ (B.spans _)) inferInstance
  exact isIso_of_mono_of_epi ((Q p).map (B.burst.f i))

lemma pay (i) {W : C} (z : (Q p).obj (B.vase.X i) ⟶ W)
    (hz : (Q p).map (B.put.f i) ≫ z = 0) :
    (Q p).map (B.s i).inl ≫ z = 0 ∧
    (Q p).map ((B.bark i).arrow ≫ (B.s i).inr) ≫ z = 0 := by
  rw [put_f] at hz
  have := (B.spans_saucer (i + 1)).isIso
  constructor
  · rw [← cancel_epi ((Q p).map (P.Saucer B.m (i + 1)).arrow), ← assoc, ← Functor.map_comp]
    rw [← (B.cord i).inl_map (B.s i) _ (B.bark i).arrow, Functor.map_comp, assoc, hz, comp_zero, comp_zero]
  · rw [← (B.cord i).inr_map (B.s i) (P.Saucer B.m (i + 1)).arrow, Functor.map_comp, assoc, hz, comp_zero]

lemma clear_leak (i) {W : C} (z : (Q p).obj (R.X i) ⟶ W)
    (hz : (Q p).map (B.bark i).arrow ≫ z = 0) :
    (Q p).map (B.leak.f i) ≫ z = 0 := by
  have := (B.spans_saucer i).isIso
  rw [← cancel_epi ((Q p).map (P.Saucer B.m i).arrow), ← assoc, ← Functor.map_comp,
    ← (B.drains i).restrict_arrow, Functor.map_comp, assoc, hz, comp_zero, comp_zero]
end Bulb

namespace Flower

variable {P : Plan r j A} {R : CochainComplex C ℤ} {L : ∀ i, Subobject (R.X i)}
  {s : Well r j A R} (b : Flower P s L)

lemma clear_pr (i) {W : C} (z : (Q p).obj (R.X i) ⟶ W)
    (hz : (Q p).map (b.bark i).arrow ≫ z = 0) :
    (Q p).map (s.pr.f i) ≫ z = 0 := by
  apply Melt.test (s.pushes i)
  · rw [← assoc, ← Functor.map_comp, ← comp_f, ← b.seam, comp_f, Functor.map_comp, assoc,
      b.clear_leak _ _ hz, comp_zero]
  · rw [← assoc, ← Functor.map_comp, s.incl_pr, ← ofLE_arrow (b.reaches i).2,
      Functor.map_comp, assoc, hz, comp_zero]

lemma melt_put (i) : Mono (((melt p).map b.put).f i) :=
  inferInstanceAs (Mono ((Q p).map (b.put.f i)))

lemma restricts : ∃ f, f ≫ (melt p).map b.put = (melt p).map b.compare := by
  have := fun i => b.melt_put i
  refine Melt.through _ _ ?_
  intro i W w h
  obtain ⟨l, r⟩ := b.pay i w h
  rw [Functor.map_comp, assoc] at r
  change (Q p).map (b.compare.f i) ≫ w = 0
  rw [compare, Well.float, flask.send_f]
  apply Melt.both (flask.split _ _)
  · rw [← assoc, ← Functor.map_comp, BinSum.inl_map, Functor.map_comp, assoc, l, comp_zero]
  · rw [← assoc, ← Functor.map_comp, BinSum.inr_map, Functor.map_comp, assoc, b.clear_pr i _ r]

/-- After rationalization, the comparison F → ambient fiber
pulls back uniquely to the fiber built using the positive cut residue
(the part spanned by M), and this restricted comparison is
a quasi-isomorphism. See also `Bulb.full` (`YD` spans the disk). -/
lemma natural
    (close : Close p (↑) s.M L) (q : QuasiIso b.grow) :
    ∃ f, f ≫ (melt p).map b.put = (melt p).map b.compare ∧
      (melt p).map b.anchor ≫ f = (melt p).map b.grow ≫ (melt p).map b.burst ∧
      QuasiIso f := by
  obtain ⟨f, h⟩ := b.restricts
  have e : (melt p).map b.anchor ≫ f = (melt p).map b.grow ≫ (melt p).map b.burst := by
    have : Mono ((melt p).map b.put) := by
      constructor
      intro X u v h
      ext i
      have := b.melt_put i
      rw [← cancel_mono (((melt p).map b.put).f i), ← comp_f, ← comp_f, h]
    rw [← cancel_mono ((melt p).map b.put), assoc, h, ← Functor.map_comp, b.commute]
    simp only [Functor.map_comp, assoc]
  refine ⟨f, h, e, ?_⟩
  have := b.qi
  have := b.burst_rat close
  have : QuasiIso ((melt p).map b.anchor ≫ f) := by rw [e]; infer_instance
  exact quasiIso_of_comp_left ((melt p).map b.anchor) f

end Flower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
