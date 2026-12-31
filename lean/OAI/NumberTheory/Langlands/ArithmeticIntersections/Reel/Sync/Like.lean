module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Embed
public import OAI.NumberTheory.Langlands.BasePaths
public import OAI.NumberTheory.Langlands.OC.ResLoc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor

/-!
# Changing compatible place tower levels

The synchronization square at a sector follows from the squares at every
finer sector, provided the matrices are read using compatible embeddings.
This is useful for relaying with varying place towers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable [PathAPI] [AdeleBoxBound]
  {B : Base} [B.Regular] [B.R.Grouping] [B.R.SlopeTensor]
  {s : OC.Scale} {l : Lens s} {d : Realization s B}
  {b : Archive B} {e : Seating l d b}
  {a : PosReal} {p : Nat.Primes} {X Y : Block}

omit [PathAPI] [AdeleBoxBound] [B.Regular] [B.R.SlopeTensor] in
private theorem res_restrict {u v : B.R.Place} [u.Central] [v.Central]
    (ku : u.SectorOf (B.prime p)) (kv : v.SectorOf (B.prime p)) (h : v.SectorOf u)
    (M : Ink X Y (QpBar p)) :
    u.resL v (restriction b a u M) = restriction b a v M :=
  letI := (b p).central
  ku.resL_trans h kv _

private theorem finer {F E : LField} (le : F ≤ E)
    (v : FinPlace F) (hp : v.p = p)
    [(B.place F (.finite v)).Central] [∀ w : FinPlace E, (B.place E (.finite w)).Central]
    {M : Ink X Y (Place.finite v).Comp} (hm : M.Bound 0) (N : Ink X Y (QpBar p))
    (hf : ∀ (w : FinPlace E) (_ : w.p = p)
      (hw : w.restrict (LField.incl le) = v),
      Square e a (Place.finite w)
        (embed (Place.map (w := .finite w) _ (congrArg Place.finite hw)) M) N) :
    Square e a (Place.finite v) M N := by
  apply (B.groups_fin le v).resL_ext
  rintro ⟨w, hw⟩
  have k := (B.groups_fin le v).sector ⟨w, hw⟩
  have hp' : w.p = p := by rw [← w.p_restrict (LField.incl le), hw, hp]
  rw [k.resL_seq, k.resL_seq,
    res_restrict (B.subsector_prime hp) (B.subsector_prime hp') k,
    k.resL_tensor, k.resL_aid]
  unfold Arith.Place.ambToL act
  rw [k.resL_map, k.resL_map,
    d.resL_loc le (w := .finite w) (congrArg Place.finite hw) _ _ (l.sample_tame a hm)]
  exact hf w hp' hw

/-- If S is like T at level n and prime p, synchronization at S supplies
the squares at T's level n. The testing center at the latter level can be
chosen independently. -/
theorem Agrees.like {C : Centers B} {S T : PlaceTower} (hs : Agrees C S e)
    {n : ℕ} (like : S.Like T n p)
    (v : AbovePrime (T.K n) p) [(B.place _ (Place.finite v.val)).Central]
    {M : Ink X Y (Place.finite v.val).Comp} (hm : M.Bound 0) :
    Square e a (Place.finite v.val) M (embed (T.castComp _ v) M) := by
  obtain ⟨m, h, k⟩ := like
  let : ∀ w : FinPlace (S.K m), (B.place _ (.finite w)).Central := fun w => C _ _
  apply finer h v.1 v.2 hm
  intro w hp hw
  let f := Place.map (w := .finite w) (GField.incl h) (congrArg Place.finite hw)
  let u : AbovePrime (S.K m) p := ⟨w, hp⟩
  have hk (x) : S.castComp _ u (f x) = T.castComp _ v x := by
    refine (Place.finite v.val).comp_ext
      ((S.isometry_castComp _ u).continuous.comp (Place.continuous_map ..))
      (T.isometry_castComp _ v).continuous ?_ x
    intro y
    erw [Function.comp_apply, Place.map_algebraMap, S.castComp_algebraMap, T.castComp_algebraMap]
    exact k v u hw y
  have he : embed (S.castComp _ u) (embed f M) = embed (T.castComp _ v) M :=
    funext fun _ => Matrix.ext fun _ _ => hk _
  rw [← he]
  exact hs a p m u _ _ _ ((embed_bound f (Place.norm_map _ _) ..).mpr hm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
