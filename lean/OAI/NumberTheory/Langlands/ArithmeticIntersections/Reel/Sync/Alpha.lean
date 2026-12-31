module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Deluxe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# In particular, synchronization identifies scalar actions

An example spelling out one consequence of `deluxe`. Consider a fixed
global constant *x* in a field of our tower and map it into ℚ_p-bar
using a designated embedding. Take the literal matrix "multiply by *x*"
with this coefficient at every size. Then on the corresponding sector
it acts by the global scalar of our arithmetic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {s : OC.Scale} {l : Lens s} {p : Nat.Primes} {X : Block}

/-- The scalar diagonal at every size. -/
def diagonal (X : Block) (z : QpBar p) : Ink X X (QpBar p) :=
  fun _ => z • 1

theorem diagonal_bound (z : QpBar p) : (diagonal X z).Bound 0 := by
  intro c hc
  have h : Tendsto (fun i : ℕ => Real.exp (c * i)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [h.eventually (eventually_ge_atTop ‖z‖)] with i hi y x
  rw [diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rwa [mul_one]
  · rw [mul_zero, norm_zero]
    positivity

theorem diagonal_small (z : QpBar p) : (diagonal X z).Small := by
  refine ⟨?_, _, diagonal_bound z⟩
  filter_upwards [stages_eventually_mem _ z] with E h
  refine .of_forall fun i y x => ?_
  rw [diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rwa [mul_one]
  · rw [mul_zero]; exact E.zero_mem

private theorem small_scalar (z : QpBar p) :
    (Mat.scalar (s := s) (fun _ => z)).Small := by
  refine ⟨⟨rfl, ‖z‖, fun c hc => .of_forall fun i y x => ?_⟩,
    (stages_eventually_mem _ z).mono fun _ h => .of_forall fun _ _ _ => h⟩
  have hi : (1 : ℝ) ≤ s.K i := by exact_mod_cast s.K_pos i
  rw [Mat.scalar_apply]
  exact (hc.le.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hc.le) hi)).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

private theorem shift_scalar (a : PosReal) (z : QpBar p) :
    (Mat.id (Space.unit s)).tensor (l.sample a (diagonal X z)) =
      (Mat.scalar (fun _ => z)).tensor (Mat.id _) := by
  apply Mat.ext
  intro i
  rintro ⟨⟨⟩, y⟩ ⟨⟨⟩, x⟩
  rw [Mat.tensor_apply, Mat.tensor_apply, Mat.id_apply, Mat.id_apply, Mat.scalar_apply,
    Matrix.one_apply_eq, one_mul]
  rfl

private theorem pad_slide {R : Ac} [Tensor R] {X Y P U : R}
    (e : IsoA X (Y ⊗ₒ P)) (f : Mor X X) (g : Mor Y Y) (z : Mor U U)
    (he : f ≫ₐ e.hom = e.hom ≫ₐ (g ⊗ₐ aid P))
    (hz : aid U ⊗ₐ g = z ⊗ₐ aid Y) :
    aid U ⊗ₐ f = z ⊗ₐ aid X := by
  have k : aid U ⊗ₐ (g ⊗ₐ aid P) = z ⊗ₐ aid (Y ⊗ₒ P) := by
    apply (tAssoc U Y P).hom_isIso.cancel_left.mp
    rw [← tAssoc_nat, hz, tAssoc_nat, tMap_aid]
  apply ((IsoA.refl U).tensor e).hom_isIso.cancel_right.mp
  change _ ≫ₐ (aid U ⊗ₐ e.hom) = _ ≫ₐ (aid U ⊗ₐ e.hom)
  rw [← tMap_seq, he, tMap_seq, k, ← tMap_seq, ← tMap_seq,
    Mor.aid_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq]

variable {B : Base} {d : Realization s B} {b : Archive B}
    [B.R.SlopeTensor] [B.Regular]
    {T : PlaceTower} {C : Centers B}

theorem diagonal_eq [B.R.Grouping] (hb : b.Valid) (h : Synced C l d T b)
    (a : PosReal) (z : QpBar p) :
    letI := (b p).central
    letI : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
    ∀ I : PrimeAct d p, I.Law T → I.SectorMatch T →
      aid (tUnit (B.prime p).L) ⊗ₐ ((b p).shelf a).map (diagonal X z) =
        I.map .one .one (.scalar (fun _ => z)) ⊗ₐ aid (((b p).shelf a).obj X) := by
  let := (b p).central
  let : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
  intro I hi hk
  obtain ⟨e, he⟩ := h
  let A := Wire.leaf (l.space a X)
  let j := e.iso a p X
  let j' : IsoA ((b p).bundle a X).inB (e.side a X).inB :=
    ⟨j.hom, j.inv, j.hom_inv, j.inv_hom⟩
  refine pad_slide ((B.prime p).atL.iso j') _ (I.inc.map A A (l.sample a (diagonal X z))) _
    (deluxe hb he a (diagonal_small z) I hi hk) ?_
  erw [← hi.inc.id .one, ← hi.inc.id A,
    ← hi.inc.tensor ((Mat.small_admission _).ofFn rfl _) (l.sample_small a (diagonal_small z)),
    ← hi.inc.tensor (small_scalar z) ((Mat.small_admission _).ofFn rfl _)]
  erw [shift_scalar]
  rfl

private theorem res_slide {R : Arith} {u v : R.Place}
    [R.SlopeTensor] [R.Grouping] [u.Central] [v.Central]
    (k : v.SectorOf u) (X Y : R.B)
    (z : Mor (u.atL X) (u.atL X)) (g : Mor (u.atL Y) (u.atL Y))
    (h : aid (u.atL X) ⊗ₐ g = z ⊗ₐ aid (u.atL Y))
    {w} (e : u.resL v z = w) :
    aid (v.atL X) ⊗ₐ u.resL v g = w ⊗ₐ aid (v.atL Y) := by
  rw [← k.resL_aid, ← k.resL_aid Y, ← e, ← k.resL_tensor, h, k.resL_tensor]

/-- In a synchronized archive, a fixed global scalar gives the expected action
on its sector. (Both sides are written on the unit tensored with the block.) -/
theorem alpha [HavePrimeSector] [B.R.GroupingKit] [B.R.Full]
    (hb : b.Valid) (h : Synced C l d T b) (a : PosReal)
    {n} (v : AbovePrime (T.K n) p) (x : T.K n) :
    let w := B.place _ (.finite v.1)
    letI := C _ (.finite v.1)
    aid (tUnit w.L) ⊗ₐ restriction b a w (diagonal X (T.emb p n v x)) =
      w.ambToL (A := B.R.unit) (B := B.R.unit) (B.scalar ((T.K n).emb x)) ⊗ₐ
        aid (w.atL ((b p).bundle a X).inB) := by
  let := (b p).central
  let : ∀ n v, (PrimeAct.sector B T p n v).Central := fun _ _ => C _ _
  obtain ⟨I, hi, hk⟩ := HavePrimeSector.exists_prime d T p
  let := C _ (.finite v.1)
  exact res_slide (B.subsector_prime v.2) B.R.unit.inB ((b p).bundle a X).inB
    (I.map .one .one (.scalar (fun _ => T.emb p n v x)))
    (((b p).shelf a).map (diagonal X (T.emb p n v x)))
    (diagonal_eq hb h a _ I hi hk) (hk.scalarExact n v x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
