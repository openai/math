module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Fee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rich
import OAI.NumberTheory.Langlands.RawPP.Height.Pays.PaysBasic
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Splitting into blocks under specialization in a pane
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {I : Type} [Fintype I]

variable (I) in
structure Patch (s : Strip G) where
  cell : I → Cell G
  subset (k) : (cell k).set ⊆ s.cell.set
  disjoint : Pairwise fun k l => Disjoint (cell k).set (cell l).set

namespace Patch
variable {s : Strip G} (X : Patch I s)

def strip (k : I) : Strip G := ⟨X.cell k, s.age, s.pos⟩
def pack : StripPack G := { ι := I, strip := X.strip, disjoint := X.disjoint }

theorem le : X.pack.profile ≤ s.profile :=
  X.pack.profile_le fun k z hz => by
    rw [Strip.profile, s.cell.strip_apply, indicator_of_mem (X.subset k hz)]
    exact le_max_left _ _

end Patch

omit [Fintype I] in
private theorem gap_join {V : RankPP Mat} {a} (s : Finset I) (x y : I → V.pred a) :
    V.len.gap (s.sup x) (s.sup y) ≤ ∑ i ∈ s, V.len.gap (x i) (y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (V.mono.gap_sup ..).trans (add_le_add le_rfl ih)

private theorem lower {V : RankPP Mat} {a} (x y : I → V.pred a) (h : ∀ i, x i ≤ y i)
    (hy : V.len (Finset.univ.sup y) = ∑ i, V.len (y i)) :
    ∑ i, V.len (x i) ≤ V.len (Finset.univ.sup x) := by
  have e i : V.len.gap (y i) (x i) = V.len (y i) - V.len (x i) := by
    rw [V.len.gap_eq, sup_eq_left.mpr (h i)]
  have t := (V.mono.sub_le_gap _ _).trans (gap_join Finset.univ y x)
  simpa only [e, Finset.sum_sub_distrib, hy, sub_le_sub_iff_left] using t

namespace Enrichment

variable {S : Space} {ι : Type} [LinearOrder ι] {T : Stage G ι S}
  (E : Enrichment T) {i j : ι} (h : i < j) (b : Bin G) (d : ℝ≥0) (p : Pack)

local notation "W" => E.pane j i h b d

private theorem early_sup (f g : Profile G) :
    (W).sp (put T p i (f ⊔ g)) = (W).sp (put T p i f) ⊔ (W).sp (put T p i g) := by
  rw [put_sup, ← (W).bonus_zero_iff_sup]
  have pay : (T.gauge j).Pays (fun _ : Unit => 1) (fun _ => W) :=
    E.pays j (fun _ : Unit => i) (fun _ => b) (fun _ => d) (fun _ => h)
      (fun _ _ n => False.elim (n (Subsingleton.elim _ _)))
  exact pay.bonus_zero (fun _ => zero_le_one) (i := ()) zero_lt_one
    (T.fresh p f h) (T.fresh p g h)

omit [Fintype I] in
private theorem early_join (u : Finset I) (f : I → Profile G) :
    (W).sp (put T p i (u.sup f)) = u.sup (fun k => (W).sp (put T p i (f k))) := by
  classical
  induction u using Finset.induction with
  | empty =>
    change (W).sp (put T p i 0) = ⊥
    rw [put_zero, (W).sp_bot]
  | @insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, E.early_sup, ih]

variable {s t : Strip G}

private theorem parts_le (m : ι) (X : Patch I s) :
    (Finset.univ.sup fun k => (W).sp (put T p m (X.strip k).profile)) ≤
      (W).sp (put T p m X.pack.profile) := by
  rw [X.pack.profile_eq_sup]
  exact Finset.sup_le fun k hk => (W).mono (put_mono T p m
    (Finset.le_sup (f := fun k => (X.strip k).profile) hk))

private theorem parts_early (X : Patch I s) :
    (Finset.univ.sup fun k => (W).sp (put T p i (X.strip k).profile)) =
      (W).sp (put T p i X.pack.profile) := by
  rw [X.pack.profile_eq_sup, E.early_join]
  rfl

private theorem parts_indep (X : Patch I s) (hs : X.pack.profile.mass ≤ p.size) :
    (W).dst.len (Finset.univ.sup fun k => (W).sp (put T p i (X.strip k).profile)) =
      ∑ k, (W).dst.len ((W).sp (put T p i (X.strip k).profile)) := by
  rw [E.parts_early]
  simp only [(W).len, ← Finset.mul_sum]
  rw [pack_len_sum T p i X.pack hs]
  rfl

private theorem pack_to_strip (m n : ι) (he : m = i ∨ n = i)
    (X : Patch I s) (Y : Patch I t)
    (through : ∀ k, (W).sp (put T p m (X.strip k).profile) ≤
      (W).sp (put T p n (Y.strip k).profile)) :
    (W).sp (put T p m X.pack.profile) ≤ (W).sp (put T p n t.profile) := by
  rcases le_total p.size t.profile.mass with full | ht
  · rw [put_full T p n _ full, (W).sp_top]
    exact le_top
  let x k := (W).sp (put T p m (X.strip k).profile)
  let y k := (W).sp (put T p n (Y.strip k).profile)
  suffices (W).sp (put T p m X.pack.profile) = Finset.univ.sup x by
    rw [this]
    calc
      _ ≤ Finset.univ.sup y := Finset.sup_le fun k hk =>
        (through k).trans (Finset.le_sup (f := y) hk)
      _ ≤ _ := (E.parts_le h b d p n Y).trans ((W).mono (put_mono T p n Y.le))
  rcases he with e | e
  · subst m
    exact (E.parts_early h b d p X).symm
  subst n
  refine ((W).dst.strict.eq_of_le (E.parts_le h b d p m X) ?_).symm
  apply le_trans _ (lower x y through (E.parts_indep h b d p Y
    ((Profile.mass_le_mass Y.le).trans ht)))
  simp only [x, (W).len, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (W).nonneg
  rw [put_pack]
  exact len_join _ _

/-- If paired subpieces satisfy the inclusion, so does the whole, up to
the missed mass of the source. At least one epoch must be the earlier one:
if it's the source, its pieces specialize spanning its subpack; if it's
the target, the specialized target pieces retain independence (target
within width), so the source subpieces also specialize independently. -/
theorem block_bound (m n : ι) (he : m = i ∨ n = i)
    (X : Patch I s) (Y : Patch I t)
    (through : ∀ k, (W).sp (put T p m (X.strip k).profile) ≤
      (W).sp (put T p n (Y.strip k).profile))
    (ε : ℝ) (hε : s.profile.mass - X.pack.profile.mass ≤ ε) :
    p.size * (W).gap (put T p m s.profile) (put T p n t.profile) ≤ (W).scale * ε := by
  have incl := E.pack_to_strip h b d p m n he X Y through
  have hgap := (W).dst.mono.gap_antitone ((W).sp (put T p m s.profile)) incl
  apply le_trans (mul_le_mul_of_nonneg_left (hgap.trans ((W).gap_le_scale ..)) p.size_pos.le)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (W).nonneg
  rw [S.len.gap_eq, sup_eq_left.mpr (put_mono T p m X.le), mul_sub, put_len, put_len]
  have nonneg := (sub_nonneg.mpr (Profile.mass_le_mass X.le)).trans hε
  rcases le_total p.size X.pack.profile.mass with ha | ha
  · rw [min_eq_left ha]
    exact (sub_nonpos.mpr (min_le_left ..)).trans nonneg
  · rw [min_eq_right ha]
    exact (sub_le_sub (min_le_right ..) le_rfl).trans hε

end Enrichment
end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
