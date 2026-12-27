module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Steps.Slip


@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] {L : C} {ι : Type} [Fintype ι]

namespace Band
variable {I J : Band}

private lemma enlarge_aux {w : ℝ} (h : I.width+J.width ≤ w) (hl : I.lo ≤ J.lo) :
    ∃ M N : Band, M.hi ≤ N.lo ∧ w = M.width + N.width ∧
      ∀ x, x ∈ I ∨ x ∈ J → x ∈ M ∨ x ∈ N := by
  refine ⟨I, ⟨max I.hi J.lo, w-I.width, by linarith [J.pos]⟩,
    le_max_left .., (add_sub_cancel ..).symm, ?_⟩
  simp only [mem, hi]
  grind

lemma enlarge {w : ℝ} (h : I.width+J.width ≤ w) :
    ∃ M N : Band, M.hi ≤ N.lo ∧ w = M.width + N.width ∧
      ∀ x, x ∈ I ∨ x ∈ J → x ∈ M ∨ x ∈ N := by
  rcases le_total I.lo J.lo with l|l
  · exact enlarge_aux h l
  · obtain ⟨M, N, a, b, c⟩ := enlarge_aux (w := w) (by linarith) l
    exact ⟨M, N, a, b, fun _ k => c _ k.symm⟩
end Band


namespace Steps
variable {R : Steps ι L} {e : Edge ι} {I J K : Band} {a b δ : ℝ} {u : El L}

lemma Interpolates.mono_band (p : R.Interpolates) (w : J.width + K.width ≤ I.width)
    (hu : R.Bdd u) (sp : ∀ᶠ x in R.supp u, a ≤ total x ∧ total x < b)
    (two : ∀ᶠ x in R.supp u, x e.i ∈ J ∨ x e.i ∈ K)
    (k : ap (R.slip e I b) u = 0) : u = 0 := by
  obtain ⟨M, N, d, v, c⟩ := Band.enlarge w
  exact (p e I M N d v a b u hu sp).unique
    ⟨hu, sp, two.mono (fun _ => c _), rfl⟩
    ⟨R.bdd_zero, R.ev_zero, R.ev_zero, by rw [map_zero, k]⟩

lemma slip_bdd (hu : R.Bdd u) : R.Bdd (ap (R.slip e I b) u) := by
  rw [slip, ap_comp, Cuts.bdd_iff]
  apply Tight.omitted e.j
  · obtain ⟨a, _, ha⟩ := hu.tight total
    exact ⟨a, b, (R.ev_cut _ (R.raises_total e I (ha.mono fun _ hx => hx.1))).and (R.cut_low ..)⟩
  · intro i hi
    by_cases k : i = e.i
    · rw [k]
      exact Tight.band (R.ev_cut _ (R.output ..))
    · rw [← ap_comp]
      exact ((R.level_spec ⟨k, hi⟩).crop _ u).tight (hu.tight _)

variable [LengthInf C]

lemma level_diff (hr : R.Regular) (hu : R.Bdd u) :
    R.LevelAt (R.slip e I b) (total - e.pair) u :=
  Cuts.levelAt_crop
    (fun _ hs => Cuts.level_diff hr (R.compactOut _ hs)
      fun _ h => ((R.level_spec h).crop _).crop _)
    (fun _ => slip_bdd) hu

/-- The crossed test in one small total window. -/
lemma Interpolates.corner (p : R.Interpolates) (hr : R.Regular)
    (d : 0 < δ) (w : J.width + K.width + 2*δ ≤ I.width)
    (hu : R.Bdd u) (sp : ∀ᶠ x in R.supp u, b-δ ≤ total x ∧ total x < b)
    (two : ∀ᶠ x in R.supp u, x e.i ∈ J ∨ x e.j ∈ K)
    (k : ap (R.slip e I b) u = 0) : u = 0 := by
  apply R.narrow_zero (hu.tight (total-e.pair)) d
  intro S v
  let A : Band := ⟨b-δ-S.hi-K.hi, K.width+2*δ, by linarith [K.pos]⟩
  refine p.mono_band (I := I) (e := e) (J := J) (K := A) (by dsimp [A]; linarith)
    (hu.cut _) (R.ev_cut _ sp) ?_ ?_
  · rw [R.cut_iff]
    filter_upwards [sp, two] with x wx hj sx
    apply hj.imp_right
    simp only [Band.mem_cut, Band.mem, LinearMap.sub_apply, e.pair_apply] at sx
    simp only [A, Band.hi, Band.mem]
    intro h
    constructor <;> linarith
  · rw [(level_diff hr hu).band_comm, k, map_zero]


lemma Interpolates.injects (p : R.Interpolates) (hr : R.Regular) : R.Injects := by
  intro e I J K w b u hu low two k
  obtain ⟨δ, d, d'⟩ := exists_between (half_pos (sub_pos.mpr w))
  by_contra n
  let S := {a | ∀ᶠ x in R.supp u, a ≤ total x}
  have lt {a} (h : a ∈ S) : a < b := by
    by_contra! ba
    exact n (R.eq_zero ((low.and h).mono fun _ hx => hx.1.not_ge (ba.trans hx.2)))
  have bound : BddAbove S := ⟨b, fun _ h => (lt h).le⟩
  have ne : S.Nonempty := by
    obtain ⟨a, _, ha⟩ := hu.tight total
    exact ⟨a, ha.mono fun _ hx => hx.1⟩
  obtain ⟨a, ha, big⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) d)
  let c := min b (a+δ)
  have n' : c ∉ S := fun h =>
    (le_total b (a+δ)).elim
      (fun le => (lt h).ne (min_eq_left le))
      (fun le => (le_csSup bound h).not_gt (by unfold c; rw [min_eq_right le]; linarith))
  apply n'
  apply R.high_iff.mpr
  rw [eq_comm, ← sub_eq_zero, ← R.ap_compl]
  refine p.corner hr d (J := J) (K := K) (I := I) (by linarith)
    (hu.cut _) (b := c) ?_ (R.ev_cut _ two) ?_
  · refine Eventually.and (R.ev_cut _ ?_) (R.cut_low ..)
    exact Eventually.mono ha (fun _ hx => (show c-δ ≤ a from
      sub_le_iff_le_add.mpr (min_le_right ..)).trans hx)
  · rw [slip_zero, R.ap_compl, map_sub]
    exact R.ev_sub (k.mono fun _ hx => (min_le_left ..).trans hx)
      (R.raises_total _ _ (R.cut_high ..))

theorem injects_impl (R : Steps ι L)
    (h : 7 ≤ Fintype.card ι) (hr : R.Regular) (hs : R.CanScale) : R.Injects :=
  (R.interpolates h hr hs).injects hr

end Steps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
