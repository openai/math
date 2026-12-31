module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Roll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.CenterLim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
# Literal passage

Take limits on bounded arrows, using neutral bundles of the prescribed ranks.
Reduce imprint compatibility to a shifted-window compatibility lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith

/-- Compatibility with translating points represented on fixed windows.
For this application we only require it when all ranks agree. -/
class OrbitAPI : Prop where
  win_shift {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    [∀ i, (R i).Full] [S.Full]
    {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    (br : PlaceBridge d v w)
    {A : ∀ i, (R i).Bundle} {B : S.Bundle}
    (q : Bridge d A B) (rank : ∀ i, (A i).rank = B.rank)
    {a b a' b' t : ℝ} (ab : a ≤ b) (ab' : a' ≤ b')
    (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) (Y : ∀ i, Sb ((v i).reduce a' b' (A i).obj)) :
    (∀ i, (v i).grow _ _ (A i) (X i) = shift ((v i).grow _ _ (A i) (Y i)) t) →
      w.grow _ _ B (br.win q _ _ X) = shift (w.grow _ _ B (br.win q _ _ Y)) t

theorem stamp_eq {R : Arith} {v : R.Place} [v.Central] {A B : R.Bundle} {t : ℝ}
    {f : v.Lhom A B} (h : v.HasBound f t) :
    v.stamp A B f t = shift (v.grow _ _ B (h.costImage (2*t))) t := by
  rw [Place.stamp, dite_eq_left h]
  rfl

theorem grow_injective {R : Arith} (v : R.Place) (a b : ℝ) (A : R.Bundle) :
    Function.Injective (v.grow a b A) :=
  fun _ _ h => (v.growEquiv a b A).injective (Subtype.ext h)

namespace ReelCase

variable [GoodModelAPI] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : ℕ} [Fact p.Prime]
    {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    {br : PlaceBridge d v w} {f : ∀ i, ReelCase p (v i)} {g : ReelCase p w}
    {q : ∀ a X, Bridge d (fun i => (f i).bundle a X) (g.bundle a X)}
    (hf : ∀ i, (f i).Valid)

include hf

theorem Tack.spools [OrbitAPI] [∀ i, (R i).Full] [S.Full] (hg : g.Valid)
    (k : Tack br f g q) (a X) : Spools br f g a X (q a X) := by
  let : ∀ i, (v i).Central := fun i => (f i).central
  let := g.central
  intro F c h hc b
  have hb := fun i => (hf i).law.cost_bound a h.small b.hom
  have hb' := hg.law.cost_bound a h.small b.hom
  have ht := mul_nonneg a.prop.le hc
  apply grow_injective w _ _ (g.bundle a X)
  rw [grow_chip _ _ _ hc, imprint, stamp_eq hb',
    ← (k a h.small).win_costImage hb hb']
  refine OrbitAPI.win_shift br (q a X)
    (fun i => ((hf i).law.rank_eq a X).trans (hg.law.rank_eq a X).symm)
    (neg_le_self ht) (neg_nonpos.mpr (mul_nonneg (by norm_num) ht)) _ _ (fun i => ?_)
  rw [grow_chip _ _ _ hc, imprint, stamp_eq (hb i)]

theorem Tack.valid (k : Tack br f g q) : g.Valid := by
  let : ∀ i, (v i).Central := fun i => (f i).central
  let := g.central
  refine ⟨⟨fun a => ?_, fun a X => ?_, fun a X Y M c h b => ?_⟩, fun a X => ?_⟩
  · constructor
    · intro X
      apply (k a .id).unique
      exact (br.LMaps_aid (q a X)).congr (.of_forall fun i => (((hf i).law.law a).id X).symm)
    · intro X Y M N h j
      apply (k a (h.add j)).unique
      exact ((k a h).add (k a j)).congr (.of_forall fun i => (((hf i).law.law a).add h j).symm)
    · intro X Y Z M N h j
      apply (k a (h.seq j)).unique
      exact ((k a h).seq (k a j)).congr (.of_forall fun i => (((hf i).law.law a).seq h j).symm)
    · intro X Y M N h e
      apply (k a h).unique
      exact (k a (h.congr e)).congr (.of_forall fun i => (((hf i).law.law a).congr h e).symm)
  · exact tendsto_nhds_unique (q a X).tendsto_rank
      (tendsto_const_nhds.congr fun i => ((hf i).law.rank_eq a X).symm)
  · exact (k a h).hasBound (.of_forall fun i => (hf i).law.cost_bound a h b)
  · exact (q a X).neutral (.of_forall fun i => (hf i).neutral _ _)

variable [w.Central] {A : PosReal → Block → S.Bundle}
    (br) (target : ∀ a X, Bridge d (fun i => (f i).bundle a X) (A a X))

theorem exists_projected (a) {X Y} (M : Ink X Y (QpBar p)) :
    letI : ∀ i, (v i).Central := fun i => (f i).central
    ∃ G, M.Small → br.LMaps (target a X) (target a Y) (fun i => ((f i).shelf a).map M) G := by
  let : ∀ i, (v i).Central := fun i => (f i).central
  by_cases h : M.Small
  · obtain ⟨c, b⟩ := h.bound
    obtain ⟨G, k⟩ := br.exists_LMaps (target a X) (target a Y) (.of_forall fun i =>
      (hf i).law.cost_bound a h b)
    exact ⟨G, fun _ => k⟩
  · exact ⟨0, fun k => (h k).elim⟩

/-- Target shelf on prescribed objects. -/
def project : Shelf p w.L :=
  fun a => ⟨A a, fun M => (exists_projected br hf target a M).choose⟩

theorem tack_project : Tack br f (mk (project br hf target)) target :=
  fun a _ _ M h => (exists_projected br hf target a M).choose_spec h

end ReelCase

theorem rolling [OrbitAPI] : RollingAPI where
  carry {_ I _ R _ _ _ _ _} := by
    intro d v w f br hf
    let : ∀ i, (v i).Central := fun i => (f i).central
    let := br.central
    let q := fun a X => d.bridge (UI.of_neutral
      ⟨_, .of_forall fun i => ((hf i).law.rank_eq a X).le⟩
      (.of_forall fun i => (hf i).neutral a X))
    have k := ReelCase.tack_project br hf q
    have j := k.valid hf
    exact ⟨_, j, q, k, k.spools hf j⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
