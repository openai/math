module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Cadence

/-! Sweep the cells in descending order. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)

variable {r} {I : Box L} {V : (r.t'.S I 0).Cut}
  {y : (t.S I 0).Cut} {K : ι → U.Cut} {pct : ℝ}

variable [Fintype ι] {x : (t.S I 0).Cut} {c d : ℝ}

omit [Fintype ι] in
lemma Prelude.all (f : r.Prelude I x c) :
    (⨆ j, r.beat I x j) = x := by
  refine Eq.trans (iSup_congr ?_) (Shutter.Facets.pieces _ f.holds)
  exact fun j => inf_comm ..

lemma sweep (f : r.Prelude I x c) (g : r.Prelude I y d) (xy : x ≤ y)
    (P : (t.S I 0).Cut → ℝ) (cost : ι → ℝ)
    (h : ∀ p q i, r.Next I y p q i → (rk q-rk p)*cost i ≤ P q-P p) :
    (d-c) * (t.c * ∑ i, k.weight i * cost i) ≤ P y - P x := by
  classical
  let a (s : Finset ι) (j) := r.beat I (if j ∈ s then x else y) j
  let w s := ⨆ j, a s j
  have z (s : Finset ι) :
      (d-c) * (t.c * ∑ i ∈ s, k.weight i * cost i) ≤ P y - P (w s) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|ns
      · simp [w,a,g.all]
      obtain ⟨i,m,max⟩ := Finset.exists_max_image s r.order ns
      let s' := s.erase i
      have n : r.Next I y (w s) (w s') i := by
        constructor
        · intro _
          refine iSup_le fun j => iSup_le fun b => ?_
          have nm : j ∉ s := fun mj => b.1.not_ge (max _ mj)
          exact le_iSup_of_le j (by simp [a,nm])
        · refine le_antisymm (iSup_le fun j => ?_) (sup_le (iSup_mono fun j => ?_) ?_)
          · by_cases l : j=i
            · simp [a,s',l]
            · exact le_trans (le_iSup_of_le j (by simp [a,s',l])) le_sup_left
          · by_cases l : j=i
            · simp [a,s',l,m]
              exact inf_le_inf xy le_rfl
            · simp [a,s',l]
          · exact le_iSup_of_le i (by simp [a,s'])
      have z : (w s) ⊓ r.beat I y i = r.beat I x i := by
        have e : k.cell I 0 i ⊓ w s = a s i :=
          (k.shade _ _).piece (fun _ => inf_le_right) i
        rw [inf_comm,beat,inf_assoc,e]
        simp [a,m,beat,←inf_assoc,xy]
      have EQ := rk_sup_add_rk_inf (w s) (r.beat I y i)
      rw [←n.step,z,f.price,g.price] at EQ
      have e : rk (w s') - rk (w s) = (d-c)*(t.c*k.weight i) := by linarith
      specialize h _ _ _ n
      specialize ih s' (Finset.erase_ssubset m)
      rw [e] at h
      rw [← Finset.add_sum_erase _ _ m]
      change (d-c)*(t.c*(_+∑ j ∈ s', _)) ≤ _
      linarith
  simpa [w,a,f.all] using z Finset.univ

lemma sweep_const (f : r.Prelude I x c) (g : r.Prelude I y d) (xy : x ≤ y)
    (P : (t.S I 0).Cut → ℝ) (cost : ℝ)
    (h : ∀ p q i, r.Next I y p q i → (rk q-rk p)*cost ≤ P q-P p) :
    (d-c) * (t.c * cost) ≤ P y - P x := by
  simpa only [←Finset.sum_mul,k.sum,one_mul] using sweep f g xy P (fun _ => cost) h

def noiseRate (r : Trio k E U) (a) :=
  t.c * ∑ i, k.weight i * r.noise i a

namespace Verse
variable (v : r.Verse I V y K pct) (f : r.Prelude I x c) (g : r.Prelude I y d) (xy : x ≤ y)
include v f g xy

lemma count :
    (d-c) * (pct * r.t'.c) ≤ diff (r.up I x) (r.up I y) V := by
  change (d-c) * (pct * (t.c * (E.tensor U).rank)) ≤ _
  rw [mul_left_comm pct]
  exact sweep_const f g xy (fun z => rk (V ⊓ r.up I z)) _ (fun _ _ _ => v.stock)

variable (j : r.Fitting)
include j

lemma rises (a) :
    diff (r.up I x) (r.up I y) (r.loud I a ⊓ V) ≤
      (d-c)*(r.frac * rate (play r.main) a + (pct-r.frac)*rate (play r.heavy) a)
      + (diff (r.up I x) (r.up I y) V - (d-c)*(pct*r.t'.c)) := by
  have w := sweep_const f g xy
    (fun z => r.frac * rk (r.loud I a ⊓ r.up I z) +
      (pct-r.frac)*rk (r.lift I a ⊓ r.up I z) +
      rk (V ⊓ r.up I z) - rk (r.loud I a ⊓ V ⊓ r.up I z))
    (pct*(E.tensor U).rank) fun p q i h => by
      have e := v.debit h j a
      unfold diff at e
      linarith only [e]
  rw [f.loud,g.loud,f.lift,g.lift, mul_left_comm t.c,
    show t.c * (E.tensor U).rank = r.t'.c from rfl] at w
  unfold diff
  linarith only [w]

lemma falls (a) :
    (d-c) * (r.frac * level r.main a + (pct-r.frac)*level r.light a - r.noiseRate a)
      ≤ diff (r.up I x) (r.up I y) (r.dry I a ⊓ V) := by
  have w := sweep f g xy (fun z => rk (r.dry I a ⊓ V ⊓ r.up I z)) _
    (fun _ _ _ h => v.gain_bound h j a)
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib, Finset.sum_add_distrib] at w
  have h (s : ℝ) (x : ι → ℝ) :
      s * (t.c * ∑ i, k.weight i * x i) =
      t.c * ∑ i, k.weight i * (s * x i) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [r.range.atLevel,(r.low.cyl r.live).atLevel,h,h,mul_sub,mul_add]
  exact w
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Verse
