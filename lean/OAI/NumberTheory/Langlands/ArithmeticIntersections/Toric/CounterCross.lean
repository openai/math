module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Persistence
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SitePrimitive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site.SiteDictionary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Coarse
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups

/-!
# Crossings respect packets also by pullback

A strengthening for clarity. The given inclusion under a crossing
already implies the specialized source packet is exactly the
preimage of the specialized target packet, by using separated complements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open Arith
open scoped Ac

namespace Site

private def mate (p : Nat.Primes) (P : Site) : Site :=
  if p.val ∣ nDen P then .origin else .infinity

private theorem mate_over (p P F) : (mate p P).Over F := by
  unfold mate
  split
  · exact over_origin
  · exact over_infinity

private theorem mate_same {p P Q j} (h : Matched p j P Q) :
    mate p P = mate p Q := by
  have inv (k : ℕ) (X : Site) : nDen ((frob p)^[k] X) = nDen X := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ ih
      cases (frob p)^[k] X <;> rfl
  unfold mate
  rw [← inv j.toNat P, ← inv (-j).toNat Q, h]

private theorem mate_matches (p j P) : Matched p j (mate p P) (mate p P) := by
  have hx : frob p (mate p P) = mate p P := by
    unfold mate
    split <;> rfl
  rw [Matched, Function.iterate_fixed hx, Function.iterate_fixed hx]

private theorem mate_dist {F : LField} (v : FinPlace F) {P : Site} (h : P.Over F) :
    dist v P (mate v.p P) = 1 := by
  have prim : max (v.toPlace.abv (num' F P)) (v.toPlace.abv (den' F P)) = 1 :=
    (dictionary.cols h).2.2.2.1 v
  have ih : v.toPlace.abv (den' F P) < 1 ↔ v.p.val ∣ nDen P := by
    rw [v.abv_int_lt_one_iff, den'_eq, v.natCast_mem]
  unfold mate
  split
  · rename_i hp
    simp only [dist, det', den', num', mul_one, zero_mul, sub_zero]
    exact (max_eq_iff.mp prim).elim And.left (fun e => ((ih.mpr hp).ne e.1).elim)
  · rename_i hp
    rw [dist_comm]
    simp only [dist, det', den', num', one_mul, mul_zero, sub_zero]
    exact le_antisymm ((le_max_right ..).trans_eq prim) (not_lt.mp (mt ih.mp hp))

end Site

namespace Jets

private theorem compl {R : Arith} [R.Grouping] {ι : Type} {u : R.Place} {v : ι → R.Place}
    (h : u.Groups v) {l t} {X : R.C} {x y : Sb (u.reduce l t X)}
    (hc : ∀ i, IsCompl ((u.partOut (v i) l t X).push x) ((u.partOut (v i) l t X).push y)) :
    IsCompl x y := by
  constructor
  · apply disjoint_iff_inf_le.mpr
    apply pool h
    intro i
    rw [(h.sector i).partOut_push_inf, Mor.push_bot, (hc i).inf_eq_bot]
  · apply codisjoint_iff_le_sup.mpr
    apply pool h
    intro i
    rw [Mor.push_sup, (hc i).sup_eq_top]
    exact le_top

variable [HaveGroupingKit] [HaveCanSpec]
variable {B : Base} [B.Valid] {L : ℝ} {J : Jets B L}

private theorem mate_compl (persist : Persistence) (extra : J.Extra)
    (p : Nat.Primes) (hp : 5 ≤ p.val)
    (a : Shape) (I : Box L) (w : ℝ) (i : ℕ) (P : Site) (d : ℝ) {x y : ℝ} (h : x ≤ y) :
    IsCompl
      (B.P.sp p x y _ (J.pkt a I w i P d))
      (B.P.sp p x y _ (J.pkt a I w i (Site.mate p P) (a i - d))) := by
  classical
  obtain ⟨F, _, over⟩ := persist.sites ⊥ {P}
  have hu := B.groups_prime F p
  apply compl hu
  rintro ⟨v, rfl⟩
  have res := hu.canSpec.2 ⟨v, rfl⟩ x y (J.S a I w)
  change IsCompl
    ((B.prime v.p).partOut _ x y _ |>.push ((B.prime v.p).canSpec.sp x y _ _))
    ((B.prime v.p).partOut _ x y _ |>.push ((B.prime v.p).canSpec.sp x y _ _))
  rw [res, res]
  have hp' := over _ (Finset.mem_singleton_self P)
  exact (extra.sp_harmony v a I w ⊥ hp h (Or.inl rfl)).isCompl i d hp'
    (Site.mate_over ..) (Site.mate_dist v hp')

omit [HaveGroupingKit] [HaveCanSpec] in
private theorem by_complement {C : Ac.{0}} [Abel C] {X Y : C} {f : Mor X Y}
    (hf : f.Monic) {x x' : Sb X} {y y' : Sb Y}
    (hx : IsCompl x x') (hy : IsCompl y y')
    (h : f.push x ≤ y) (h' : f.push x' ≤ y') :
    f.pull y = x := by
  symm
  refine eq_of_le_of_inf_le_of_le_sup (z := x') (f.gc _ _ |>.mp h) ?_ ?_
  · refine (inf_le_inf le_rfl (f.gc _ _ |>.mp h')).trans ?_
    rw [← Mor.pull_inf, hy.inf_eq_bot, Mor.pull_bot, Mor.monic_iff_ker.mp hf]
    exact bot_le
  · rw [hx.sup_eq_top]
    exact le_top

theorem Laws.cross_pull (persist : Persistence) (h : J.Laws) (extra : J.Extra)
    {p : Nat.Primes} {j} (a) {I K} (w) {x y} (i) {P Q : Site} (d)
    (hp : 5 ≤ p.val) (c : Cross p j I K x y) (m : Site.Matched p j P Q) :
    ((J.tape a).cross p I K w x y).pull (B.P.sp p x y _ (J.pkt a I w i Q d)) =
      B.P.sp p x y _ (J.pkt a K w i P d) :=
  by_complement (ETape.Valid.cross_monic (t := J.tape a) ⟨h.tape a, B.valid_P⟩ c w)
    (mate_compl persist extra p hp a K w i P d c.le)
    (mate_compl persist extra p hp a I w i Q d c.le)
    (h.cross _ _ _ _ hp c m)
    (h.cross _ _ _ _ hp c (by rw [Site.mate_same m]; exact Site.mate_matches ..))

end Jets
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
