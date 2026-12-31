module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Residue
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PDMap

/-! # Comparing diagonal classes across resolutions

If we have compatible cohomology maps on the varieties, on their squares,
and on resolutions, carrying stamp class to stamp class, then diagonal class
corresponds. Indeed the correction terms on positive exceptional powers
are respected (no compatibility on exceptional varieties required).
Thus, assuming PD, bijectivity.

Also a sliced vanishing test for detecting connected components. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Fall

open CategoryTheory NumberTheory.Langlands.AG Space HTheory Function

variable {K L R : Type} [Field K] [Field L] [Field R]
  {T : HTheory K R} {U : HTheory L R} {d : ℕ}
  {X : Over (spec K)} {S : Square X d} {ρ : Resolution d S.diag}
  {X' : Over (spec L)} {S' : Square X' d} {ρ' : Resolution d S'.diag}

lemma corr_pull (h : T.Residue ρ) {n} (y : T.H S.Y n) :
    h.corr (T.pull ρ.j n (T.pull ρ.π n y)) = 0 := by
  rw [← T.pull_comp_apply, ρ.w, T.pull_comp_apply]
  generalize T.pull S.diag n y = x
  let s : GAlg.PSlot d n := ⟨⟨0, h.pos⟩, n, rfl⟩
  have e : ρ.slot T s x = _ := (ρ.slot_apply T s x).trans ((T.H _).cup_one _ _)
  rw [← e, h.corr_slot, ite_eq_left rfl]

/-- Compatible comparison. The arrow on the resolution is not required
to be invertible. -/
structure Across
    (ρ : Resolution d S.diag) (ρ' : Resolution d S'.diag)
    (f : (T.H X).Hom (U.H X'))
    (g : (T.H S.Y).Hom (U.H S'.Y))
    (b : (T.H ρ.B).Hom (U.H ρ'.B)) : Prop where
  left (i x) : g i (T.pull S.l i x) = U.pull S'.l i (f i x)
  right (i x) : g i (T.pull S.r i x) = U.pull S'.r i (f i x)
  square (i x) : b i (T.pull ρ.π i x) = U.pull ρ'.π i (g i x)
  e : b 2 (ρ.e T) = ρ'.e U

namespace Across

variable {f : (T.H X).Hom (U.H X')}
  {g : (T.H S.Y).Hom (U.H S'.Y)} {b : (T.H ρ.B).Hom (U.H ρ'.B)}
  (a : Across (T := T) (U := U) ρ ρ' f g b)
  (h : T.Residue ρ) (h' : U.Residue ρ')
include a

lemma term {n} (s : GAlg.PSlot d n) (x) :
    b n (ρ.term T s x) = ρ'.term U s (f _ x) := by
  rw [ρ.term_apply, ρ'.term_apply, GAlg.Hom.map_cup, GAlg.Hom.map_pow, a.e,
    T.pull_comp_apply, U.pull_comp_apply, a.square, a.left]

lemma corr {n} (x : T.H ρ.E n) :
    h'.corr (U.pull ρ'.j n (b n (h.corr x))) = b n (h.corr x) := by
  induction x using ρ.induction h.basis with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | slot s x =>
    rw [h.corr_slot]
    split
    · simp only [map_zero]
    · rw [a.term, ρ'.pull_term, h'.corr_slot, ite_eq_right ‹_›]

lemma z : g (2 * d) h.z = h'.z := by
  have e := corr_pull h' (g (2 * d) h.z)
  rw [← a.square, h.pull_z, map_sub, map_sub, map_sub, a.corr h h',
    GAlg.Hom.map_pow, a.e, GAlg.Hom.map_pow] at e
  apply h'.descent.injective
  rw [← a.square, h'.pull_z, h.pull_z, map_sub, GAlg.Hom.map_pow, a.e,
    ← sub_eq_zero.mp e]
  rfl

end Across

lemma slice {A : GAlg R}
    {h : T.Residue ρ} (pd : T.PD S h.z)
    (f : (T.H X).Hom A) (g : (T.H S.Y).Hom A)
    (left : ∀ i, i ≠ 0 → ∀ x, g i (T.pull S.l i x) = 0)
    (right : ∀ i x, g i (T.pull S.r i x) = f i x)
    {n} (w) :
    f n (T.pull (S.slice S.pt) n w) = g n w := by
  induction w using pd.kunneth.induction with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | @pure i j e x y =>
    rw [GAlg.cross_apply, GAlg.Hom.map_cup, GAlg.Hom.map_cup, GAlg.Hom.map_cup,
      pd.pr, right]
    by_cases hi : i = 0
    · subst i
      obtain ⟨_, rfl⟩ := pd.connected.2 x
      simp only [map_smul, GAlg.Hom.map_one]
    · rw [pd.pl hi, left i hi, map_zero]

lemma Across.bijective
    {f : (T.H X).Hom (U.H X')}
    {g : (T.H S.Y).Hom (U.H S'.Y)} {b : (T.H ρ.B).Hom (U.H ρ'.B)}
    (a : Across (T := T) (U := U) ρ ρ' f g b)
    {h : T.Residue ρ} {h' : U.Residue ρ'}
    (pd : T.PD S h.z) (pd' : U.PD S' h'.z)
    (n) :
    Bijective (f n) := by
  suffices m : GAlg.PDMap pd pd' f g 1 from m.bijective n
  let p := U.pull (S'.slice S'.pt)
  refine ⟨fun e x y => ?_, slice pd f (p.comp g) ?_ ?_, ?_, one_ne_zero⟩
  · rw [GAlg.cross_apply, GAlg.Hom.map_cup, a.left, a.right, GAlg.cross_apply]
  · intro i hi x
    exact (congrArg (p i) (a.left i x)).trans (pd'.pl hi _)
  · intro i x
    exact (congrArg (p i) (a.right i x)).trans (pd'.pr _)
  · rw [one_smul, a.z h h']

/-- There can't be an arrow from cohomology of the resolution killing
stamp class, zero on positive left pull and injective on right pull. -/
lemma no_slice {A : GAlg R}
    {h : T.Residue ρ} (pd : T.PD S h.z)
    (f : (T.H X).Hom A) (g : (T.H S.Y).Hom A) (b : (T.H ρ.B).Hom A)
    (inj : Injective (f (2 * d)))
    (left : ∀ i, i ≠ 0 → ∀ x, g i (T.pull S.l i x) = 0)
    (right : ∀ i x, g i (T.pull S.r i x) = f i x)
    (square : ∀ i x, b i (T.pull ρ.π i x) = g i x)
    (e : b 2 (ρ.e T) = 0) :
    False := by
  have ep (m) (hm : m ≠ 0) : b _ ((T.H ρ.B).pow (ρ.e T) m) = 0 := by
    cases m with
    | zero => contradiction
    | succ => rw [GAlg.pow_succ, GAlg.Hom.map_cup, e, map_zero]
  have ec (x : T.H ρ.E (2 * d)) : b _ (h.corr x) = 0 := by
    induction x using ρ.induction h.basis with
    | zero => simp only [map_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | slot =>
      rw [h.corr_slot]
      split
      · exact map_zero _
      · rw [ρ.term_apply, GAlg.Hom.map_cup, ep _ ‹_›, map_zero]
  apply pd.nonzero
  apply inj
  rw [slice pd f g left right, ← square, h.pull_z, map_sub, ec, ep _ h.pos.ne',
    sub_self, map_zero]

end Fall
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
