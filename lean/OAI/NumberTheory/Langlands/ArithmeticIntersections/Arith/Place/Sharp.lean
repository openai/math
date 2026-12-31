module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunsAt.Affine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLoss

/-!
# Loss through a window

For an isogeny the kernel degree at reduction equals the degree of
the reduction of its cokernel. Thus it is at most the loss, with
equality iff the corresponding transition kills the cokernel.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y : R.C} (v : R.Place)

lemma kerDeg_reduce (a b : ℝ) {f : Mor X Y} [IsBundle X] [IsBundle Y]
    (h : R.rk X = R.rk Y) :
    v.kerDeg a b f = R.deg (v.reduce a b f.range.quot) := by
  obtain ⟨hex,hep⟩ := v.reduce_rightExact a b f.exact_range f.range.proj_epic
  have seq := R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, hep⟩
  rw [← ExactA.iff_range.mp hex, deg_reduce, ← h, ← deg_reduce,
    R.deg_exact (((v.reduce a b).map f).short_factor)] at seq
  unfold kerDeg
  linarith only [seq]

lemma deg_drop (X : R.C) [IsTorsion X] {a b} (le : a ≤ b) :
    R.deg (v.reduce a b X) + R.deg (v.trans a b X).range.obj = R.deg X := by
  have h := R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, v.proj_epic a b X⟩
  rw [← ExactA.iff_range.mp (v.proj_exact le X), deg_shift, IsTorsion.rk_eq, zero_mul, add_zero] at h
  rw [add_comm, ← h]

lemma deg_reduce_le (X : R.C) [IsTorsion X] (a b : ℝ) :
    R.deg (v.reduce a b X) ≤ R.deg X := by
  rcases le_total b a with le|le
  · rw [R.deg_eq_zero_of (v.reduce_isZero le X)]
    exact R.deg_nonneg _
  exact (le_add_of_nonneg_right (R.deg_nonneg _)).trans_eq (v.deg_drop X le)

lemma deg_reduce_eq_iff (X : R.C) [IsTorsion X] {a b} (le : a ≤ b) :
    R.deg (v.reduce a b X) = R.deg X ↔ v.Killed (b - a) X := by
  rw [v.killed_diff_iff le, ← v.deg_drop X le]
  constructor
  · intro h
    have hz : IsZeroA (v.trans a b X).range.obj := R.deg_eq_zero.mp (by linarith only [h])
    rw [← (v.trans a b X).factor_incl, hz.eq_to (v.trans a b X).factor, Mor.zero_seq]
  intro h
  rw [h, Mor.range_zero, R.deg_bot, add_zero]

section Isogeny

variable [IsBundle X] [IsBundle Y] {f : Mor X Y}
  (h : (R.η.map f).IsIso)
include h

omit [IsBundle X] [IsBundle Y] in
lemma rk_isogeny : R.rk X = R.rk Y :=
  R.rank_iso h.iso

omit [IsBundle Y] in
lemma seq_isogeny : ShortExactA f f.range.proj :=
  ⟨(R.η_monic_iff f).mp h.monic, f.exact_range, f.range.proj_epic⟩

omit [IsBundle Y] in
lemma torsion_isogeny : IsTorsion f.range.quot :=
  R.rk_eq_zero.mp (by linarith only [R.rk_exact (seq_isogeny h), rk_isogeny h])

lemma kerDeg_le (a b) : v.kerDeg a b f ≤ R.deg Y - R.deg X := by
  have := torsion_isogeny h
  rw [v.kerDeg_reduce _ _ (rk_isogeny h), R.deg_exact (seq_isogeny h), add_sub_cancel_left]
  exact v.deg_reduce_le _ a b

lemma kerDeg_eq_iff {a b} (le : a ≤ b) :
    v.kerDeg a b f = R.deg Y - R.deg X ↔ v.Killed (b - a) f.range.quot := by
  have := torsion_isogeny h
  rw [v.kerDeg_reduce _ _ (rk_isogeny h), R.deg_exact (seq_isogeny h),
    add_sub_cancel_left, v.deg_reduce_eq_iff _ le]

lemma capturesLoss_iff {d} (hd : 0 ≤ d) :
    v.CapturesLoss f d ↔ v.Killed d f.range.quot := by
  rw [CapturesLoss, v.kerDeg_eq_iff h hd, sub_zero]

variable {v}

lemma CapturesLoss.eq {d} (hd : 0 ≤ d) (hc : v.CapturesLoss f d)
    {a b} (le : d ≤ b - a) : v.kerDeg a b f = R.deg Y - R.deg X :=
  (v.kerDeg_eq_iff h (sub_nonneg.mp (hd.trans le))).mpr
    (((v.capturesLoss_iff h hd).mp hc).mono le)

lemma CapturesLoss.mono {d d'} (hd : 0 ≤ d) (hc : v.CapturesLoss f d)
    (le : d ≤ d') : v.CapturesLoss f d' :=
  hc.eq h hd (by simpa using le)

omit [IsBundle X] [IsBundle Y] in
lemma CapturesLoss.sharp {d} (hd : 0 ≤ d) (hc : v.CapturesLoss f d) :
    v.Sharp f where
  generic := h
  approx _ he := ⟨0,d, hd, hc.symm.trans_lt (lt_add_of_pos_right _ he)⟩

lemma VanishesTo.loss_lower {d} (hd : 0 ≤ d) (hc : v.VanishesTo f d) :
    v.weight * d * R.rk X ≤ R.deg Y - R.deg X := by
  have b := v.kerDeg_le h 0 d
  rwa [kerDeg, hc hd (by simp), Mor.ker_zero, R.deg_top, deg_reduce, width, sub_zero,
    max_eq_left hd] at b

omit h [IsBundle Y] in
lemma CapturesLoss.loss_upper {d} (hd : 0 ≤ d) (hc : v.CapturesLoss f d) :
    R.deg Y - R.deg X ≤ v.weight * d * R.rk X := by
  unfold CapturesLoss kerDeg at hc
  rw [← hc]
  refine (R.deg_strictMono.monotone le_top).trans_eq ?_
  rw [R.deg_top, deg_reduce, width, sub_zero, max_eq_left hd]

end Isogeny

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end

/-!
# Sharpness descends

Passage under a commuting square of isogenies.
Sharpness and loss capture descend if:
* the target comparison out of the sharp side is epic, or
* the target comparison into the sharp side is monic and the source
  comparison is saturated.

Both cases follow by comparing the degrees of the "tails" (images of the transition
on the cokernels). The respective vanishing results are simpler.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y X' Y' Z : R.C} {v : R.Place}
variable {f : Mor X Y} {g : Mor X' Y'} {d : ℝ}

structure TailLE (v : R.Place) (g : Mor X' Y') (f : Mor X Y) : Prop where
  left : (R.η.map g).IsIso
  right : (R.η.map f).IsIso
  le {a b} (h : a ≤ b) :
    R.deg Y' - R.deg X' - v.kerDeg a b g ≤ R.deg Y - R.deg X - v.kerDeg a b f

lemma TailLE.sharp (h : v.TailLE g f) (hf : v.Sharp f) : v.Sharp g where
  generic := h.left
  approx ε he := by
    obtain ⟨a,b,le,hh⟩ := hf.approx ε he
    exact ⟨a,b,le, by linarith only [hh, h.le le]⟩

lemma TailLE.capturesLoss [IsBundle X'] [IsBundle Y'] (h : v.TailLE g f)
    (hf : v.CapturesLoss f d) (hd : 0 ≤ d) : v.CapturesLoss g d := by
  unfold CapturesLoss at *
  linarith only [hf, h.le hd, v.kerDeg_le h.left 0 d]

lemma tail_eq [IsBundle X] [IsBundle Y] (v : R.Place)
    (hf : (R.η.map f).IsIso) {a b} (le : a ≤ b) :
    R.deg Y - R.deg X - v.kerDeg a b f =
      R.deg (v.trans a b f.range.quot).range.obj := by
  have := torsion_isogeny hf
  rw [v.kerDeg_reduce _ _ (rk_isogeny hf), R.deg_exact (seq_isogeny hf), add_sub_cancel_left]
  linarith only [v.deg_drop f.range.quot le]

private lemma descend {i : Mor X Y} {j : Mor X' Y'}
    {s : Mor X X'} {t : Mor Y Y'} (sq : i ≫ₐ t = s ≫ₐ j) :
    ∃ u, i.range.proj ≫ₐ u = t ≫ₐ j.range.proj := by
  apply i.range.proj_epic.exists_desc
  rw [Sb.ker_proj, Mor.range_le_ker_iff, ← Mor.seq_assoc, sq, Mor.seq_assoc,
    j.exact_range.seq_eq_zero, Mor.seq_zero]

section

variable [IsBundle X] [IsBundle Y] [IsBundle X'] [IsBundle Y']
  (v : R.Place) (hf : (R.η.map f).IsIso) (hg : (R.η.map g).IsIso)
include hf hg

lemma tailLE_epi {s : Mor X X'} {t : Mor Y Y'} (ht : t.Epic)
    (sq : f ≫ₐ t = s ≫ₐ g) : v.TailLE g f := by
  obtain ⟨u,hu⟩ := descend sq
  have eu : u.Epic := Mor.Epic.of_seq (f := f.range.proj) (by rw [hu]; exact ht.seq g.range.proj_epic)
  refine ⟨hg,hf,?_⟩
  intro a b le
  have eq := congrArg Mor.range (v.trans_nat a b u)
  have := torsion_isogeny hf
  rw [Mor.range_seq, ((v.shift_exact a).map_epic eu).range, Mor.push_top, Mor.range_seq] at eq
  rw [v.tail_eq hg le, v.tail_eq hf le, eq, R.deg_push]
  exact sub_le_self _ (R.deg_nonneg _)

lemma tailLE_mono {s : Mor X' X} {t : Mor Y' Y} (ht : t.Monic)
    {q : Mor X Z} [IsBundle Z] (sat : ExactA s q) (sq : g ≫ₐ t = s ≫ₐ f) :
    v.TailLE g f := by
  -- The square is pullback on the images: quotient by the subbundle `s`
  -- detects via generic fibre.
  have inc : t.pull f.range ≤ g.range := by
    let k := t.pull f.range
    obtain ⟨z,hz⟩ := (seq_isogeny hf).monic.exists_lift (k.incl ≫ₐ t)
      (by rw [Mor.range_seq, Sb.range_incl, Mor.push_le_iff])
    let u := hg.iso.inv
    have uh : u ≫ₐ R.η.map g = aid _ := hg.iso.inv_hom
    have gen : R.η.map z = R.η.map k.incl ≫ₐ u ≫ₐ R.η.map s := by
      apply hf.monic.cancel.mp
      rw [← AF.map_seq, hz, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq _ s, ← sq,
        AF.map_seq, AF.map_seq, ← Mor.seq_assoc u, uh, Mor.aid_seq]
    have zin : z.range ≤ s.range := by
      rw [sat.range, Mor.range_le_ker_iff]
      apply IsBundle.detect
      rw [AF.map_seq, gen, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq _ s, sat.seq_eq_zero]
      simp
    have e := f.push_mono zin
    rw [← Mor.range_seq, ← Mor.range_seq, hz, ← sq, Mor.range_seq, Mor.range_seq,
      Sb.range_incl, ht.push_le_push] at e
    exact e
  obtain ⟨u,hu⟩ := descend sq
  have mu : u.Monic := by
    rw [Mor.monic_iff_ker, ← le_bot_iff, ← g.range.proj_epic.pull_le_pull,
      ← Mor.ker_seq, hu, Mor.ker_seq, Sb.ker_proj, Mor.pull_bot, Sb.ker_proj]
    exact inc
  refine ⟨hg,hf,?_⟩
  intro a b le
  have := torsion_isogeny hf
  rw [v.tail_eq hg le, v.tail_eq hf le,
    ← R.deg_push_of_monic ((v.shift_exact b).map_monic mu), ← Mor.range_seq, ← trans_nat]
  exact R.deg_strictMono.monotone (Mor.range_seq_le ..)

end

lemma VanishesTo.of_epi {s : Mor X X'} {t : Mor Y Y'}
    (hf : v.VanishesTo f d) (hs : s.Epic) (sq : f ≫ₐ t = s ≫ₐ g) :
    v.VanishesTo g d := by
  intro a b le h
  rw [← ((v.reduce_rightExact a b).map_epic hs).cancel, ← AF.map_seq, ← sq, AF.map_seq, hf le h]
  simp

lemma VanishesTo.of_mono {s : Mor X' X} {t : Mor Y' Y}
    (hf : v.VanishesTo f d) (ht : ∀ a b, ((v.reduce a b).map t).Monic)
    (sq : g ≫ₐ t = s ≫ₐ f) :
    v.VanishesTo g d := by
  intro a b le h
  rw [← (ht a b).cancel, ← AF.map_seq, sq, AF.map_seq, hf le h]
  simp

lemma Sharp.factors [IsBundle X] [IsBundle Y] [IsBundle Z] {g : Mor Y Z}
    (sharp : v.Sharp (f ≫ₐ g)) (hf : (R.η.map f).IsIso) (hg : (R.η.map g).IsIso) :
    v.Sharp f ∧ v.Sharp g := by
  have exact : ExactA (aid X) (0 : Mor X X) := ExactA.iff_range.mpr (by simp)
  exact ⟨(v.tailLE_mono sharp.generic hf (seq_isogeny hg).monic exact (by simp)).sharp sharp,
    (v.tailLE_epi sharp.generic hg (Mor.IsIso.aid _).epic (s := f) (by simp)).sharp sharp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end

/-! A sharp isogeny reduces to an isomorphism away from the sharp place. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v w : R.Place} {X Y : R.C} {f : Mor X Y}
  [IsBundle X] [IsBundle Y]

lemma Sharp.away_kerDeg (h : v.Sharp f) (cp : v.Coprime w) (a b : ℝ) :
    w.kerDeg a b f = 0 := by
  refine le_antisymm ?_ (R.deg_nonneg _)
  by_contra! hp
  obtain ⟨c,d,_,he⟩ := h.approx _ hp
  have := torsion_isogeny h.generic
  rw [v.kerDeg_reduce _ _ (rk_isogeny h.generic), w.kerDeg_reduce _ _ (rk_isogeny h.generic),
    R.deg_exact (seq_isogeny h.generic), add_sub_cancel_left] at he
  exact he.not_ge (add_deg_reduce_le cp _ _ _ _ _)

lemma Sharp.away (h : v.Sharp f) (cp : v.Coprime w) (a b : ℝ) :
    ((w.reduce a b).map f).IsIso := by
  have hk := h.away_kerDeg cp a b
  rw [Mor.isIso_iff]
  refine ⟨Mor.monic_iff_ker.mpr (R.eq_bot_of_deg_eq_zero hk), ?_⟩
  have hex := (w.reduce_rightExact a b f.exact_range f.range.proj_epic).1
  rw [w.kerDeg_reduce _ _ (rk_isogeny h.generic)] at hk
  exact hex.epic_iff.mpr ((R.deg_eq_zero.mp hk).eq_to _)

lemma Sharp.isIso (h : v.Sharp f) (h' : w.Sharp f) (cp : v.Coprime w) :
    f.IsIso := by
  have := torsion_isogeny h.generic
  have zero : IsZeroA f.range.quot := by
    by_contra hh
    obtain ⟨a,b,_,he⟩ := h'.approx _ (R.deg_pos hh)
    rw [h.away_kerDeg cp, zero_add, R.deg_exact (seq_isogeny h.generic),
      add_sub_cancel_left] at he
    exact he.false
  rw [Mor.isIso_iff]
  exact ⟨(seq_isogeny h.generic).monic, f.exact_range.epic_iff.mpr (zero.eq_to _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end

/-! Affinity of degree under commuting sharp radices. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v w : R.Place} {X Y X' Y' : R.C}
variable [IsBundle X] [IsBundle Y]

lemma sharp_mono {f : Mor X Y} (hf : v.Sharp f) : R.deg X ≤ R.deg Y :=
  sub_nonneg.mp ((R.deg_nonneg _).trans (v.kerDeg_le hf.generic 0 0))

lemma sharp_loss_eq [IsBundle X'] [IsBundle Y']
    {f : Mor X Y} {g : Mor X' Y'} {s : Mor X X'} {t : Mor Y Y'}
    (cp : w.Coprime v)
    (hf : v.Sharp f) (hg : v.Sharp g) (hs : w.Sharp s) (ht : w.Sharp t)
    (sq : f ≫ₐ t = s ≫ₐ g) :
    R.deg Y - R.deg X = R.deg Y' - R.deg X' := by
  have ker (a b) : v.kerDeg a b f = v.kerDeg a b g := by
    have ms := hs.away cp a b
    have e := congrArg (fun u => ((v.reduce a b).map u).ker) sq
    rw [AF.map_seq, AF.map_seq, (ht.away cp a b).monic.ker_seq, Mor.ker_seq] at e
    unfold kerDeg
    rw [← R.deg_push_of_monic ms.monic, e, ms.epic.push_pull]
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,b,_,he⟩ := hf.approx _ (sub_pos.mpr h)
    linarith only [ker a b, v.kerDeg_le hg.generic a b,he]
  · by_contra! h
    obtain ⟨a,b,_,he⟩ := hg.approx _ (sub_pos.mpr h)
    linarith only [ker a b, v.kerDeg_le hf.generic a b,he]

lemma runsAt_deg (cp : w.Coprime v) (A : ℝ → R.C) [∀ x, IsBundle (A x)]
    (r s : (a b : ℝ) → Mor (A a) (A b))
    (hr : ∀ a b, a ≤ b → v.Sharp (r a b))
    (hs : ∀ a b, a ≤ b → w.Sharp (s a b))
    (sq : ∀ a b t, a ≤ b → 0 ≤ t →
      r a (a+t) ≫ₐ s (a+t) (b+t) = s a b ≫ₐ r b (b+t)) :
    RunsAt (fun x => R.deg (A x)) (R.deg (A 1) - R.deg (A 0)) :=
  .of_squares (fun _ _ h => sharp_mono (hr _ _ h))
    fun _ _ _ hab ht =>
      sharp_loss_eq cp (hr _ _ (le_add_of_nonneg_right ht))
        (hr _ _ (le_add_of_nonneg_right ht)) (hs _ _ hab)
        (hs _ _ (add_le_add hab le_rfl)) (sq _ _ _ hab ht)


lemma runsAt_deg_rev (cp : w.Coprime v) (A : ℝ → R.C) [∀ x, IsBundle (A x)]
    (r s : (a b : ℝ) → Mor (A b) (A a))
    (hr : ∀ a b, a ≤ b → v.Sharp (r a b))
    (hs : ∀ a b, a ≤ b → w.Sharp (s a b))
    (sq : ∀ a b t, a ≤ b → 0 ≤ t →
      r b (b+t) ≫ₐ s a b = s (a+t) (b+t) ≫ₐ r a (a+t)) :
    RunsAt (fun x => -R.deg (A x)) (-R.deg (A 1) - -R.deg (A 0)) :=
  .of_squares (fun _ _ h => neg_le_neg (sharp_mono (hr _ _ h)))
    fun a b t hab ht => by
      have e := sharp_loss_eq cp (hr _ _ (le_add_of_nonneg_right ht))
        (hr _ _ (le_add_of_nonneg_right ht)) (hs _ _ (add_le_add hab le_rfl))
        (hs _ _ hab) (sq _ _ _ hab ht)
      linarith only [e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end
