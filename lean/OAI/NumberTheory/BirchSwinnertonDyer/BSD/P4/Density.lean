module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon

variable (X : Ribbon) (C : Context)

/-- Non-root factor at a single axis. -/
def factor (i : ℝ) : ℝ :=
  if i = X.star.root then 1 else
    (if i ∈ X.star.face then (X.star.spoke i).mass else X.width i) / C.R.b

/-- Expected rank per duration on a band (see `BandRank`). -/
def density : ℝ :=
  (Fintype.card X.coeff.ι : ℝ) / C.R.b * ∏ᶠ i, X.factor C i

/-- Coefficient words for which band rank is available. -/
def Ranked (w : Wrd Unit) : Prop :=
  ∀ {C : Context} {X : Ribbon}, X.Valid C → X.coeff = w → ∀ v k l,
    C.R.rankA.mat (((X.wide C).band v).B k l).proj = X.density C * max (l-k) 0

lemma Valid.band_rank {X : Ribbon} {C : Context} (hx : X.Valid C)
    (hw : Ranked X.coeff) (v k l) :
    C.R.rankA.mat (((X.wide C).band v).B k l).proj = X.density C * max (l-k) 0 :=
  hw hx rfl ..

@[simp]
lemma factor_root : X.factor C X.star.root = 1 := ite_eq_left rfl

lemma factor_spectator {i} (hi : i ∉ X.star.face) :
    X.factor C i = X.width i / C.R.b := by
  have : i ≠ X.star.root := fun h => hi (h ▸ X.star.root_mem)
  simp [factor, this, hi]

lemma factor_leaf {i} (hi : i ∈ X.leaves) :
    X.factor C i = (X.star.spoke i).mass / C.R.b := by
  have h := X.mem_leaves.mp hi
  simp [factor, h.1, h.2]

lemma factor_off {i} (hi : i ∉ X.axes C) :
    X.factor C i = 1 := by
  have h := not_or.mp (X.mem_live.not.mp hi)
  rw [factor_spectator X C h.1, width, not_ne_iff.mp h.2, C.R.width_ref, div_self C.R.b_pos.ne']

lemma mulSupport_factor : Function.mulSupport (X.factor C) ⊆ X.axes C :=
  fun _ h => by_contradiction (fun e => h (X.factor_off C e))

lemma density_eq_prod {s : Finset ℝ} (hs : X.axes C ⊆ s) :
    X.density C =
      (Fintype.card X.coeff.ι : ℝ) / C.R.b * ∏ i ∈ s, X.factor C i := by
  rw [density, finprod_eq_prod_of_mulSupport_subset _ ((X.mulSupport_factor C).trans hs)]

lemma density_split {s : Finset ℝ} (hs : X.axes C ⊆ s) :
    X.density C =
      (Fintype.card X.coeff.ι : ℝ) / C.R.b *
        (∏ i ∈ X.leaves, (X.star.spoke i).mass / C.R.b) *
        ∏ i ∈ (s \ X.star.face), X.width i / C.R.b := by
  have hf : X.star.face ⊆ s := Finset.coe_subset.mp ((X.face_live C.R.ref).trans hs)
  have hout : (∏ i ∈ s \ X.star.face, X.factor C i) =
      ∏ i ∈ s \ X.star.face, X.width i / C.R.b :=
    Finset.prod_congr rfl fun i hi => X.factor_spectator C (Finset.mem_sdiff.mp hi).2
  have hin : (∏ i ∈ X.star.face, X.factor C i) =
      ∏ i ∈ X.leaves, (X.star.spoke i).mass / C.R.b := by
    rw [← X.insert_leaves, Finset.prod_insert (by simp [leaves]), factor_root, one_mul]
    exact Finset.prod_congr rfl fun i hi => X.factor_leaf C hi
  rw [X.density_eq_prod C hs, ← Finset.prod_sdiff hf, hin, hout]; ring

lemma density_nominal (h : ∀ i ∉ X.star.face, X.base i = C.R.ref) :
    X.density C =
      (Fintype.card X.coeff.ι : ℝ) / C.R.b *
        (∏ i ∈ X.leaves, (X.star.spoke i).mass / C.R.b) := by
  have hs : X.axes C ⊆ X.star.face := by
    intro i hi
    by_contra e
    exact (hi.resolve_left e) (h i e)
  rw [X.density_split C hs, Finset.sdiff_self, Finset.prod_empty, mul_one]

variable {X C}

lemma Valid.factor_nonneg (hx : X.Valid C) (i) :
    0 ≤ X.factor C i := by
  unfold factor
  split
  · exact zero_le_one
  · refine div_nonneg ?_ C.R.b_pos.le
    split
    · exact Spoke.mass_nonneg _
    · exact hx.spectator i (by assumption)

lemma Valid.density_nonneg (hx : X.Valid C) :
    0 ≤ X.density C := by
  rw [X.density_eq_prod C hx.coe_support.ge]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) C.R.b_pos.le)
    (Finset.prod_nonneg fun i _ => hx.factor_nonneg i)

end BSD.P4.Ribbon

namespace BSD.P4.Wide

open P2 Log _root_.CategoryTheory CategoryTheory

variable {V : Type} {R : Realization} (X : Wide V (Raw R.A))

/-- Arithmetic band rank. -/
def dimB (v : V) (k l : ℝ) : ℝ :=
  R.rankA.mat ((X.band v).B k l).proj

/-- Arithmetic section rank (relevant at high twists). -/
def dimE (a : Pole V) : ℝ :=
  R.rankA.mat (X.E a).proj

lemma dimE_bump (hx : X.IsSplit)
    {a b} (ha : X.High a) {v} (h : Bump v a b) :
    X.dimE b = X.dimE a + X.dimB v (-b v) (-a v) := by
  obtain ⟨s⟩ := hx.bump ha h
  exact R.rankA_binary _ _ _ _ s.i_r s.s_p s.zero s.total

section Sandwich
variable {X} (hx : X.IsSplit) {d : ℝ} {w : V}
  (h : ∀ k l, X.dimB w k l = d * max (l-k) 0)

include hx h

lemma le_dimE {a} (ha : X.High a) :
    d * (deg a - X.ceil) ≤ X.dimE a := by
  let b := a.update w (a w + X.ceil - deg a)
  have hb : X.High b := by rw [Data.High, deg_update]; linarith
  have hp : Bump w b a :=
    Bump.of_update (by linarith [show X.ceil ≤ deg a from ha])
  rw [X.dimE_bump hx hb hp, h]
  rw [show -b w - -a w = deg a - X.ceil by rw [update_self_apply]; ring,
    max_eq_left (sub_nonneg.mpr ha)]
  exact le_add_of_nonneg_left (R.rankA.nonneg _)

lemma dimE_le (hf : X.floor ≤ X.ceil) {a} (ha : X.High a) :
    X.dimE a ≤ d * (deg a - X.floor) := by
  let b := a.update w (a w + X.floor - deg a)
  have hb : X.Low b := by rw [Data.Low, deg_update]; linarith
  have hp : Bump w b a :=
    Bump.of_update (by linarith [show X.ceil ≤ deg a from ha])
  have := hx.detect hb ha hp
  calc
    _ ≤ X.dimB w (-a w) (-b w) :=
      R.rankA_le_of_retract _ _ (IsSplitMono.id (X.read w (-b w) ha le_rfl))
    _ = _ := by
      rw [h, show -b w - -a w = deg a - X.floor by rw [update_self_apply]; ring,
        max_eq_left (sub_nonneg.mpr (hf.trans ha))]

lemma dimB_error [Nontrivial V] (hf : X.floor ≤ X.ceil)
    (v : V) {k l} (hkl : k ≤ l) :
    |X.dimB v k l - d * (l-k)| ≤ d * (X.ceil - X.floor) := by
  obtain ⟨a, ha, _, av⟩ := X.raise_away ((0 : Pole V).update v (-l)) v
  rw [update_self_apply] at av
  let b := a.update v (-k)
  have hp : Bump v a b := .update (by rw [av]; exact neg_le_neg hkl)
  have hb := ha.mono hp.le
  have e := X.dimE_bump hx ha hp
  rw [av, update_self_apply, neg_neg, neg_neg] at e
  have diff : deg b - deg a = l-k := by rw [deg_update, av]; ring
  rw [← diff, abs_le]
  constructor <;>
    linarith [le_dimE hx h ha, dimE_le hx h hf ha, le_dimE hx h hb, dimE_le hx h hf hb]

end Sandwich

lemma dimB_empty {k l} (h : l ≤ k) (v) : X.dimB v k l = 0 := by
  change R.rankA.raw (𝟙 ((X.band v).B k l)) = 0
  rw [((X.band v).empty h).eq_of_src (𝟙 _) 0, R.rankA.raw_zero]

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
