module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Readout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sp
import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ix.IndexOp

/-!
# Recovering the paired scalar index from slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Langlands

open Arith
open scoped Langlands.Ac

variable {R : Arith} {A : Palettes R} {K : Set GField} {x : Hub R}
variable {w t : ℝ} {p : Nat.Primes}

/-- Detect width t via uncolored strips in the first period. -/
private theorem period_bound (ha : A.Good K) (hx : x.Readout A K w)
    (ht : t ≤ w) (U : x.X.Cut)
    (h : ∀ {B : Box 0.54} {d : ℝ}, B.age * logPrime p < t →
      0 < d → d ≤ (t - B.age * logPrime p) * B.band.lower →
      A.P.sp p 0 d x.X (x.slot ⊥ B.profile) ≤ A.P.sp p 0 d x.X U) :
    t ≤ rk U := by
  let : (A.P.spec p).Good := (ha.good ha.bot).spec _
  have hp : 0 < logPrime p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  by_contra! ne
  obtain ⟨r, hr, rt⟩ := exists_between ne
  have rp : 0 < r := lt_of_le_of_lt ((Sb.rk_bot _).symm.le.trans (rk_mono bot_le)) hr
  let b := r / logPrime p
  have bp : 0 < b := div_pos rp hp
  have beq : b * logPrime p = r := div_mul_cancel₀ _ hp.ne'
  let d := t-r
  have dp : 0 < d := sub_pos.mpr rt
  obtain ⟨s, hs⟩ := FBand.exists_partition hp.le (by norm_num : (0 : ℝ) < 0.54)
  let box (I) : Box 0.54 := ⟨I,b,bp⟩
  let f (I) := A.P.sp p 0 d x.X (x.slot ⊥ (box I).profile)
  have rw' : r ≤ w := rt.le.trans ht
  have ind : s.SupIndep f := hx.period p 0 d bp hs (by simp) (by rwa [sub_zero, beq])
  have sub : s.sup f ≤ A.P.sp p 0 d x.X U :=
    Finset.sup_le fun I hI => h (beq.trans_lt rt) dp <| by
      change _ ≤ (t-b*_) * I.lower
      rw [beq]
      exact le_mul_of_one_le_right dp.le (Real.one_le_exp (hs.lo hI))
  let c := (A.P.place p).weight * width 0 d
  have cp : 0 < c := mul_pos (A.P.place p).weight_pos (by simp [width,dp])
  absurd hr
  apply not_lt_of_ge
  apply le_of_mul_le_mul_left _ cp
  calc
    c * r = ∑ I ∈ s, c * (b * I.len) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hs.sum_len, sub_zero, beq]
    _ = rk (s.sup f) := by
      rw [ind.rk_sup rk_sb_bot]
      refine Finset.sum_congr rfl fun I hI => ?_
      have le : (box I).mass ≤ w := calc
        b * I.len ≤ b * logPrime p := mul_le_mul_of_nonneg_left
          (by unfold FBand.len; linarith [hs.lo hI, hs.hi hI]) bp.le
        _ ≤ _ := beq.le.trans rw'
      dsimp only [f, PrimePlaces.sp]
      rw [Specialization.rk_sp]
      have h' := (hx.fields ha.bot).slot.slot_rank (box I).profile
      rw [Box.mass_profile, min_eq_right le, one_mul] at h'
      exact congrArg (c * ·) h'.symm
    _ ≤ rk (A.P.sp p 0 d x.X U) := rk_mono sub
    _ = _ := (A.P.spec p).rk_sp ..

/-- Any neutral kernel passing this increment test contains that prime index. -/
theorem Hub.Readout.index_le (ha : A.Good K) (hx : x.Readout A K w)
    (ht : 0 ≤ t) (hw : t ≤ w)
    (Y : R.Bundle) (n : Y.Neutral)
    (f : Mor x.X.obj Y.obj) (hf : f.Epic)
    (h : ∀ {B : Box 0.54} {d : ℝ}, B.age * logPrime p < t →
      0 < d → d ≤ (t - B.age * logPrime p) * B.band.lower →
      A.P.sp p 0 d x.X (x.slot ⊥ B.profile) ≤ (((A.P.place p).reduce 0 d).map f).ker) :
    x.L (Finsupp.single p t) ≤ (x.X.map Y f).ker := by
  let : (A.P.spec p).Good := (ha.good ha.bot).spec _
  let i := Finsupp.single p t
  have hi : 0 ≤ i := Finsupp.single_nonneg.mpr ht
  have ri : rk (x.L i) = t := (hx.works.rank_L hi).trans (by
    rw [show i.degree = t from Finsupp.degree_single _ _, min_eq_right hw, one_mul])
  refine inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left (ri.le.trans ?_))
  apply period_bound (p := p) ha hx hw
  intro B d fit dp dur
  have meet := (Sp.push_iff (A.P.spec p) 0 d x.X Y hf (x.L i)).mp
    (Sp.push_clear _ _ _ _ _ hx.works.neutral n f (hx.works.clear hi))
  rw [Sp.ker _ _ _ _ _ hf] at meet
  exact (le_inf (hx.works.increment fit hw dp.le (by simpa using dur))
    (h fit dp dur)).trans meet.ge

set_option backward.isDefEq.respectTransparency.types false in
/-- Matching slots with a spindle identifies the entire index. In applying
to powered paired stages, x is the paired hub *after* amplification. -/
theorem Hub.Readout.index_spindle (ha : A.Good K) (hx : x.Readout A K w)
    {s : Spindle R} (hs : s.Valid A Set.univ 1) (hy : (s.hub w).Readout A Set.univ w)
    (e : IsoA x.X.obj (s.hub w).X.obj)
    (slot : ∀ f, (x.X.map (s.hub w).X e.hom).push (x.slot ⊥ f) = (s.hub w).slot ⊥ f)
    {i : Ix} (hi : 0 ≤ i) :
    (x.X.map (s.hub w).X e.hom).push (x.L i) = (s.hub w).L i := by
  refine eq_of_le_of_rk_ge ?_ ?_
  case refine_2 =>
    exact (((len R.G).sb_push_monic (x.X.mapIso (s.hub w).X e).hom_monic (x.L i)).trans
      ((hx.works.rank_L hi).trans (hy.works.rank_L hi).symm)).ge
  have single (p : Nat.Primes) (t : ℝ) (ht : 0 ≤ t) :
      (x.X.map (s.hub w).X e.hom).push (x.L (Finsupp.single p t)) ≤
        (s.hub w).L (Finsupp.single p t) := by
    let : (A.P.spec p).Good := (ha.good ha.bot).spec _
    have single := Finsupp.single_nonneg (i := p) |>.mpr ht
    by_cases ht' : t ≤ w
    · have hop := Hop.of_le single ((Finsupp.degree_single p _).le.trans ht')
      have link : (s.hub w).toNode.Link _ _ _ := hs.shaft.link hop
      rw [← link.ker, Mor.push_le_iff, ← Mor.ker_seq, ← Bundle.map_seq]
      apply hx.index_le ha ht ht' _ (hs.holds hop.tgt).neutral _
        (e.hom_epic.seq link.epic)
      intro B d fit dp dur
      rw [AF.map_seq, Mor.ker_seq, ← Mor.push_le_iff]
      exact ((A.P.spec p).push_sp_le 0 d x.X (s.hub w).X e.hom (slot _).le).trans
        (hy.kernel fit ht' dp.le (by simpa using dur) link)
    · refine le_top.trans (eq_of_le_of_rk_ge le_top ?_).ge
      rw [Sb.rk_top]
      refine le_trans ?_ (hy.works.rank_L single).ge
      rw [Finsupp.degree_single, min_eq_left (le_of_not_ge ht')]
      exact hy.works.rank.le
  refine Ix.induction (motive := fun i =>
    (x.X.map (s.hub w).X e.hom).push (x.L i) ≤ (s.hub w).L i) hi ?_ single ?_
  · simpa using single ⟨2, Nat.prime_two⟩ 0 le_rfl
  · intro i j hi hj ih ih'
    rw [hx.works.sup hi hj, hy.works.sup hi hj, Mor.push_sup]
    exact sup_le_sup ih ih'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
