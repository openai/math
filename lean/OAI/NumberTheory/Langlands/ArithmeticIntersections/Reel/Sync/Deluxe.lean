module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Embed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Twist
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Synchronization on *all* small literal arrows

`Agrees` uses the ordinary realization directly, on each sector. It asks only for
the action of sector coefficients, for matrices of bound zero.

Here is a dictionary. Suppose a prime action has been reconstructed from the
realization (with `SectorMatch`, i.e., agreeing on each sector via our tower).
Then `Agrees` gives agreement on the whole prime for every small literal arrow:
sample its matrix in ordinary coordinates, realize it by that action, and tensor
with the identity of the passive factor.

To see this for bound zero, use that a small arrow takes coefficients in a
finite extension of ℚ_p: after choosing a sufficiently fine level, its
entries really are sector coefficients. For general bound, introduce a denominator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {s : OC.Scale} {l : Lens s} {B : Base} {d : Realization s B}
  {b : Archive B} {e : Seating l d b}
  {C : Centers B} {T : PlaceTower} {X Y Z : Block} {p : Nat.Primes}

private theorem liftable (T : PlaceTower) {M : Ink X Y (QpBar p)}
    (hm : M.Fixed) (hb : M.Bound 0) :
    ∃ n, ∀ v : AbovePrime (T.K n) p, ∃ N : Ink X Y (Place.finite v.1).Comp,
      N.Bound 0 ∧ ∀ᶠ i in atTop, M i = embed (T.castComp _ v) N i := by
  obtain ⟨E, he, hf⟩ := (hm.and (stages_eventually_finite _)).exists
  obtain ⟨n, hn⟩ := (T.eventually_cover E).exists
  refine ⟨n, fun v => ?_⟩
  let N := embed (Function.invFun (T.castComp _ v)) M
  have h : ∀ᶠ i in atTop, M i = embed (T.castComp _ v) N i := by
    filter_upwards [he] with i hi
    exact Matrix.ext fun y x => (Function.invFun_eq (hn v (hi y x))).symm
  have k (x) : ‖T.castComp _ v x‖ = ‖x‖ := by
    simpa using (T.isometry_castComp _ v).dist_eq x 0
  exact ⟨N, (embed_bound _ k N 0).mp (hb.congr h), h⟩

theorem Lens.sample_small (l : Lens s) (a : PosReal) {M : Ink X Y (QpBar p)} (hm : M.Small) :
    (l.sample a M).Small := by
  obtain ⟨hf, _, h⟩ := hm
  exact ⟨l.sample_tame a h, hf.mono fun _ he => (l.grows a).eventually he⟩

variable [B.R.SlopeTensor]

/-- Active prime action, tensored with the identity on a passive bundle. -/
@[implicit_reducible]
def padded (l : Lens s) (a : PosReal) [(B.prime p).Central]
    (I : PrimeAct d p) (P : B.R.Bundle) (M : Ink X Y (QpBar p)) :
    (B.prime p).Lhom ((active l d a X).tensor P) ((active l d a Y).tensor P) :=
  I.map (.leaf _) (.leaf _) (l.sample a M) ⊗ₐ aid ((B.prime p).atL P.inB)

section Padded

variable (l : Lens s) (a : PosReal) [(B.prime p).Central]
    {I : PrimeAct d p} (hi : I.Law T) (P : B.R.Bundle) {M : Ink X Y (QpBar p)}

include hi

private theorem padded_congr (hm : M.Small) {N : Ink X Y (QpBar p)}
    (h : ∀ᶠ i in atTop, M i = N i) :
    padded l a I P M = padded l a I P N := by
  have k := hi.inc.congr (A := .leaf _) (B := .leaf _) (N := l.sample a N)
    (l.sample_small a hm) ((l.grows a).eventually h)
  unfold padded
  exact congrArg (· ⊗ₐ aid ((B.prime p).atL P.inB)) k

private theorem padded_seq (hm : M.Small) {N : Ink Y Z (QpBar p)} (hn : N.Small) :
    padded l a I P (M.seq N) = padded l a I P M ≫ₐ padded l a I P N := by
  unfold padded
  erw [← tMap_seq, Mor.aid_seq]
  have k := hi.inc.seq (A := .leaf _) (B := .leaf _) (D := .leaf _)
    (l.sample_small a hm) (l.sample_small a hn)
  exact congrArg (· ⊗ₐ aid ((B.prime p).atL P.inB)) k

end Padded

variable [B.Regular] [B.R.Grouping]

set_option backward.isDefEq.respectTransparency.types false in
private theorem integral (hb : b.Valid) (he : Agrees C T e) (a : PosReal)
    {M : Ink X Y (QpBar p)} (hm : M.Small) (hb0 : M.Bound 0) :
    letI := (b p).central
    letI : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
    ∀ I : PrimeAct d p, I.Law T → I.SectorMatch T →
      ((b p).shelf a).map M ≫ₐ (B.prime p).ambToL (e.iso a p Y).hom =
      (B.prime p).ambToL (e.iso a p X).hom ≫ₐ padded l a I (e.pad a) M := by
  let := (b p).central
  let : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
  intro I hi hk
  obtain ⟨n, hn⟩ := liftable T hm.fixed hb0
  apply (B.groups_prime (T.K n) p).resL_ext
  intro v
  obtain ⟨N, hN, h⟩ := hn v
  have k := B.subsector_prime v.2
  rw [(hb p).law.law a |>.congr hm h, padded_congr l a hi _ hm h]
  rw [k.resL_seq, k.resL_seq]
  unfold padded Arith.Place.ambToL
  rw [k.resL_map, k.resL_map, k.resL_tensor, k.resL_aid]
  erw [(hk.localExact n v (.leaf _) (.leaf _) _ (l.sample_tame a hN)).2]
  exact he a p n v X Y N hN

/-- On all small literal matrices: through the global isomorphisms of the seating,
the archive action coincides with the ordinary-coordinate action on the active
factor, tensored with identity. -/
theorem deluxe (hb : b.Valid) (he : Agrees C T e) (a : PosReal)
    {M : Ink X Y (QpBar p)} (hm : M.Small) :
    letI := (b p).central
    letI : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
    ∀ I : PrimeAct d p, I.Law T → I.SectorMatch T →
      ((b p).shelf a).map M ≫ₐ (B.prime p).ambToL (e.iso a p Y).hom =
      (B.prime p).ambToL (e.iso a p X).hom ≫ₐ padded l a I (e.pad a) M := by
  let := (b p).central
  let : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
  intro I hi hk
  obtain ⟨c, hc, hc'⟩ := (hm.eventually.and (eventually_ge_atTop 0)).exists
  let S := Twist.shift p X (-c)
  have h : S.Good := Twist.good_shift
  have hs : S.hom.Bound (-c) := Twist.shift_bound
  have hs' : S.hom.Bound 0 := hs.mono (neg_nonpos.mpr hc')
  have hsm : (S.hom.seq M).Bound 0 := (hs.seq hc).mono (neg_add_cancel c).le
  have law := (hb p).law.law a
  let g := ((b p).shelf a).map S.inv
  have cancel : g ≫ₐ ((b p).shelf a).map S.hom = aid _ := by
    erw [← law.seq h.inv_small h.small, ← law.id]
    exact law.congr (h.inv_small.seq h.small) h.right
  have k := integral hb he a (h.small.seq hm) hsm I hi hk
  rw [law.seq h.small hm, padded_seq l a hi _ h.small hm, Mor.seq_assoc,
    ← Mor.seq_assoc ((B.prime p).ambToL _), ← integral hb he a h.small hs' I hi hk,
    Mor.seq_assoc] at k
  have r := congrArg (g ≫ₐ ·) k
  rwa [← Mor.seq_assoc, ← Mor.seq_assoc g, cancel, Mor.aid_seq, Mor.aid_seq] at r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
