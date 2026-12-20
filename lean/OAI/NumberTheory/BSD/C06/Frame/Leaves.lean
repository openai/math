module

public import OAI.NumberTheory.BSD.C06.Frame.Row
public import OAI.NumberTheory.BSD.C06.Frame.Fusion

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame

/- As in exists_fresh_rename, avoiding countably many finite sets. -/
lemma exists_fresh_seq (I : Scope) (avoid : ℕ → Scope) :
    ∃ f, Renames I f ∧ ∀ n, Disjoint (I.image f) (avoid n) := by
  let bad n := I.biUnion fun i => (avoid n).image fun j => j.tag - i.tag
  have ex : ∃ r : ℝ, ∀ n, r ∉ bad n := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact (Set.countable_iUnion (fun n => (bad n).countable_toSet)).mono
      fun _ _ => Set.mem_iUnion.mpr (h _)
  obtain ⟨r, hr⟩ := ex
  let f (i : Axis) := { i with tag := i.tag + r }
  refine ⟨f, ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩, fun n => Finset.disjoint_left.mpr ?_⟩
  · intro i _ j _ e
    have c := congrArg Axis.color e
    have d := congrArg Axis.div e
    exact Axis.ext c d
      (add_right_cancel (congrArg Axis.tag e))
  · intro j h hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact hr n (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image.mpr ⟨_, hj, add_sub_cancel_left _ _⟩⟩)

open Copy

variable {E : Geo} {R : RankStage} {σ τ ι : Type} {u : Pattern σ}

/-- Coin condition for the relation cut of a row of size n. -/
def ForRelation (f : Coin (Good σ)) (u : Pattern σ) (D : Width) (n : ℝ) : Prop :=
  ∀ g, f g = 1 - g.poly u (dflt u.scope + D) / n

namespace ForRelation

variable {f : Coin (Good σ)} {D : Width} {n : ℝ}

lemma continuous (h : ForRelation f u D n) : Continuous f.run := by
  rw [funext h]
  exact continuous_const.sub ((Good.continuous_eval _ _).div_const _)

lemma unique (h : ForRelation f u D n) {f'} (h' : ForRelation f' u D n) :
    f = f' :=
  Coin.ext fun g => (h g).trans (h' g).symm

lemma rename_iff {k} (hr : Renames u.scope k) :
    ForRelation f (u.rename k) (renameW u.scope k D) n ↔ ForRelation f u D n := by
  simp only [ForRelation, Good.rename_add_eval _ hr]

lemma pre (h : ForRelation f u D n) (k : σ → τ) :
    ForRelation (f.pre (Good.continuous_res k).measurable) (u.map k) D n := by
  intro g
  rw [Coin.pre_apply, h, Good.res_poly, Pattern.scope_map]

lemma exists_for_large [GoodCompact]
    (d : Inc u.scope D) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ f, ForRelation f u D m := by
  have ct := Good.continuous_eval u (dflt u.scope + D)
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image ct.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max b 0)
  refine ⟨n, fun m hm => ?_⟩
  replace hn := hn.trans_le (Nat.cast_le.mpr hm)
  obtain ⟨bm, pos⟩ := max_lt_iff.mp hn
  let f : Coin (Good σ) :=
    { run := fun g => 1 - g.poly u (dflt u.scope + D) / m
      measurable := (continuous_const.sub (ct.div_const _)).measurable
      nonneg := fun g => sub_nonneg.mpr ((div_le_one pos).mpr
        ((hb ⟨g, Set.mem_univ _, rfl⟩).trans bm.le))
      le_one := fun g => sub_le_self _ (div_nonneg
        (g.nonneg_valid _ ((dflt_valid u.allDiv).add d)) pos.le) }
  exact ⟨f, fun _ => rfl⟩

end ForRelation

namespace Tape

variable {A : R.C.Obj} {T : Tape E R σ A}

/-- Atomic readings: row kernel in any model fitting T. -/
def atoms (T : Tape E R σ A) : Atoms σ (Good σ) A where
  atom {ι} _ u S f :=
    ∃ (m : Model E R u.scope A) (r : Row ι),
      T.Fits u m ∧ r.Universal E u.scope ∧ ForRelation f u r.D (size ι) ∧
      S = m.kernel r

lemma Fits.atom [Finite ι] [Nonempty ι] {m : Model E R u.scope A}
    (h : T.Fits u m) {r : Row ι} (hr : r.Universal E u.scope)
    {f : Coin (Good σ)} (hf : ForRelation f u r.D (size ι)) :
    T.atoms.Gen u (m.kernel r) f :=
  .atom ⟨m, r, h, hr, hf, rfl⟩

variable [LexPSD] [GoodCompact]

/-- Public coin for any admissible increment. Obtain at a uniform
size by moving away from countably many finite sets at once. -/
lemma Realizes.publicCoin (h : T.Realizes) {D} (d : Inc u.scope D) :
    ∃ (f : Coin (Good σ)) (c : ℝ), f ∈ T.atoms.publicCoins ∧
      ForRelation f u D c ∧ 0 < c := by
  obtain ⟨n, hn⟩ := ForRelation.exists_for_large d
  let Can (m : ℕ) (s : Scope) : Prop := n < m ∧
    ∃ k : Axis → Axis, Renames u.scope k ∧ Disjoint (u.rename k).scope s ∧
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (r : Row ι),
      r.Universal E (u.rename k).scope ∧ r.D = renameW u.scope k D ∧ Nat.card ι = m
  have ex : ∃ m, ∀ s, Can m s := by
    by_contra! fail
    choose avoid ha using fail
    obtain ⟨k, hr, hk⟩ := exists_fresh_seq u.scope avoid
    have di : Inc (u.rename k).scope (renameW u.scope k D) := by
      rw [Pattern.scope_rename hr]
      exact d.rename hr
    obtain ⟨ι, fin, pos, r, dr, uni, card⟩ := Row.exists_universal E (u.rename k).allDiv di (n+1)
    apply ha (Nat.card ι)
    exact ⟨card, k, hr, by rw [Pattern.scope_rename hr]; exact hk _, ι, fin, pos, r, uni, dr, rfl⟩
  obtain ⟨m, hm⟩ := ex
  have nm := (hm ∅).1
  obtain ⟨f, hf⟩ := hn m nm.le
  refine ⟨f, m, ?_, hf, Nat.cast_pos.mpr (Nat.zero_le n |>.trans_lt nm)⟩
  intro s
  obtain ⟨_, k, hr, dis, ι, fin, pos, r, uni, dr, card⟩ := hm s
  obtain ⟨p, hp⟩ := h (u.rename k)
  exact ⟨ι, fin, _, _, dis, hp.atom uni
    (by rwa [dr, ForRelation.rename_iff hr, size, card])⟩

theorem Realizes.rich [WProp] (h : T.Realizes) : Rich T.atoms.publicCoins := by
  apply Atoms.rich
  · rintro _ _ _ _ _ _ ⟨_, _, _, _, hf, _⟩
    exact hf.continuous
  · intro a b hab
    obtain ⟨u, D, d, lt⟩ := Good.exists_lt_dflt_add hab.symm
    obtain ⟨f, c, hf, rel, pos⟩ := h.publicCoin d
    exact ⟨f, hf, by rw [rel, rel]; exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right pos).mpr lt) _⟩

open HeckeWeil.AR

variable {x : Label A.Cut (Good σ)}

lemma Fits.label_kernel {m : Model E R u.scope A} (h : T.Fits u m)
    (hx : T.atoms.ReadingLaw x) (s : Set (Good σ))
    [Finite ι] {r : Row ι} (hr : r.Ok E u.scope) :
    m.kernel r ≤ (arrow ι (x.proj s)).comap (m.kernel r) := by
  rw [← Model.respects_move]
  let V := dflt u.scope + r.D
  have dr : r.D = V - dflt u.scope := (add_sub_cancel_left ..).symm
  have d : Inc u.scope (V - dflt u.scope) := dr ▸ hr.inc
  obtain ⟨n, hn⟩ := ForRelation.exists_for_large d
  have ex := exists_square_universal (f := m.move m (x.proj s)) m.ad m.pd
    (dflt_valid m.ad) (Finset.Subset.refl _) d n
  obtain ⟨_, sq⟩ := ex (by
    intro κ _ _ p dp hp hk
    rw [Model.respects_move]
    obtain ⟨f, hf⟩ := hn (Nat.card κ) hk
    have read := hx (h.atom hp (f := f) (by rwa [dp]))
    exact fun _ ha => (read.stable s).mem ha)
  exact sq.respects hr dr

lemma Realizes.label_profile [MarkAPI] (h : T.Realizes)
    (hx : T.atoms.ReadingLaw x) (s : Set (Good σ)) (i : σ) (e : Edge) :
    (T.profile i e).Maps (x.proj s) (T.profile i e) := by
  obtain ⟨m, hm⟩ := h (.single e i)
  rw [← hm (Pattern.mem_single.mpr rfl), Model.maps_profile_iff]
  intro ι _ r hr
  exact hm.label_kernel hx s (by rwa [Pattern.scope_single])

end Tape

/-! ## Tilted Euler polynomial for a coin -/

open MeasureTheory

section Tilt

variable [GoodCompact] (μ : Measure (Good σ)) [IsFiniteMeasure μ]

lemma integrable_weighted (f : Coin (Good σ)) (u : Pattern σ) (W : Width) :
    Integrable (fun g : Good σ => f g * g.poly u W) μ := by
  have h : Integrable (fun g : Good σ => g.poly u W) μ :=
    Represents.integrable μ (ev u W)
  refine h.mono (f.measurable.aestronglyMeasurable.mul h.1)
    (Filter.Eventually.of_forall fun g => ?_)
  rw [norm_mul, Real.norm_of_nonneg (f.nonneg g)]
  exact mul_le_of_le_one_left (norm_nonneg _) (f.le_one g)

/-- Weighting the good-state barycenter by a coin. -/
def tilt (f : Coin (Good σ)) (u : Pattern σ) : EP.Poly :=
  EP.Poly.mk (fun W => ∫ g, f g * g.poly u W ∂μ) (by
    constructor
    · intro W; simp only [EP.Poly.project]
    · intro x hx W t
      have H := integrable_weighted μ f u
      rw [← integral_sub (H _) (H _), ← integral_const_mul,
        ← integral_add (H _)]
      swap
      · exact ((H (W + FMat.outer x)).sub (H W)).const_mul t
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [EP.Poly.affine _ hx]
      ring)

lemma tilt_apply (f : Coin (Good σ)) (u : Pattern σ) (W : Width) :
    tilt μ f u W = ∫ g, f g * g.poly u W ∂μ := by
  rw [tilt, EP.Poly.mk_apply]

lemma tilt_zero (u : Pattern σ) (W : Width) : tilt μ 0 u W = 0 := by simp [tilt_apply]

lemma Represents.tilt_one {μ : Measure (Good σ)} [IsFiniteMeasure μ]
    {F} (h : Represents F μ) (u : Pattern σ) (W : Width) :
    tilt μ 1 u W = F u W := by
  rw [tilt_apply, h.eval]
  simp only [Coin.one_apply, one_mul]

lemma tilt_dflt (f : Coin (Good σ)) (u : Pattern σ) :
    tilt μ f u (dflt u.scope) = Coin.mass μ f := by
  simp only [tilt_apply, Good.normalized, mul_one, Coin.mass]

lemma tilt_modular (f k : Coin (Good σ)) (u : Pattern σ) (W : Width) :
    tilt μ (f * k) u W + tilt μ (f.either k) u W =
      tilt μ f u W + tilt μ k u W := by
  simp only [tilt_apply]
  rw [← integral_add (integrable_weighted ..) (integrable_weighted ..),
      ← integral_add (integrable_weighted ..) (integrable_weighted ..)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [Coin.either_apply, Coin.mul_apply]
  ring

/-- Tilt identity for fusing an atom with any coin. -/
lemma ForRelation.tilt_mul {f : Coin (Good σ)} {D : Width} {n : ℝ}
    (hf : ForRelation f u D n) (hn : 0 < n) (d : Inc u.scope D)
    {v} (le : u ≤ v) {W} (hw : Tail v.scope u.scope W) (k : Coin (Good σ)) :
    n * tilt μ (f * k) v W =
      n * tilt μ k v W - tilt μ k v (W + D) := by
  simp only [tilt_apply]
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((integrable_weighted ..).const_mul _) (integrable_weighted ..)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  rw [Coin.mul_apply, hf, Good.tail_add_eval g le hw d.supp]
  field_simp

lemma ForRelation.tilt_single {f : Coin (Good σ)} {D : Width} {n : ℝ}
    (hf : ForRelation f u D n) (hn : 0 < n) (d : Inc u.scope D)
    {v} (le : u ≤ v) {W} (hw : Tail v.scope u.scope W) :
    n * tilt μ f v W =
      n * tilt μ 1 v W - tilt μ 1 v (W + D) := by
  have e : f * 1 = f := Coin.ext fun _ => by simp
  simpa only [e] using hf.tilt_mul μ hn d le hw 1

end Tilt

end OAI.NumberTheory.BSD.C06.Frame
