module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Stage

/-!
# Kernel of observation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

/-! ### Basic calculations for null twists and widths -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

namespace Space

variable {s : Space P S} {d e : Twist P S} {x : ℕ} {p : P}

theorem Null.add (h : s.Null d) (h' : s.Null e) : s.Null (d + e) :=
  fun r ↦ s.null.add_mem (h r) (h' r)

theorem Null.sub (h : s.Null d) (h' : s.Null e) : s.Null (d - e) :=
  fun r ↦ s.null.sub_mem (h r) (h' r)

theorem null_zero : s.Null 0 := fun _ ↦ s.null.zero_mem

theorem null_mark : s.Null (mark x p) := fun _ ↦ s.null.zero_mem

theorem Null.add_mark (h : s.Null d) : s.Null (d + mark x p) := h.add null_mark

theorem Null.sub_mark (h : s.Null d) : s.Null (d - mark x p) := h.sub null_mark

theorem pole_whole (g : Finset P) :
    s.bed.pole (whole g) = s.price g := map_sum s.bed.pole id _

theorem price_singleton (p : P) : s.price {p} = s.bed.pole p := by simp [price]

variable [PartialOrder S] [Turn S]

theorem w_cut : s.bed.w (d - mark x p) x = s.bed.w d x - s.bed.pole p := by
  simp [Bed.w_sub]

theorem w_cut_ne {i : ℕ} (hi : i ≠ x) :
    s.bed.w (d - mark x p) i = s.bed.w d i := by
  simp [Bed.w_sub, Ne.symm hi]

theorem High.cut (h : s.High d) (hp : s.bed.pole p ≤ s.bed.w d x) :
    s.High (d - mark x p) := by
  refine ⟨h.1.sub_mark, fun i ↦ ?_⟩
  by_cases hi : i = x
  · rw [hi, w_cut]
    exact sub_nonneg.mpr hp
  rw [w_cut_ne hi]
  exact h.2 _

variable [Lattice P]

theorem OK.high_zero (ok : s.OK) : s.High 0 :=
  ⟨null_zero, fun i ↦ by simpa using (ok.pos i).le⟩

theorem OK.high_mono (ok : s.OK) (h : s.High d) (h' : s.Null e) (hle : d ≤ e) :
    s.High e :=
  ⟨h', fun i ↦ (h.2 i).trans (ok.bed.w_mono hle i)⟩

theorem OK.fresh (ok : s.OK) {w : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) :
    ∃ q, Off q p ∧ s.bed.pole q = w := by
  obtain ⟨q, -, h, e⟩ := ok.bed.fresh p w hp hw
  exact ⟨q, h, e⟩

theorem critical_singleton (hp : 0 ≤ p) (eq : s.bed.pole p = s.bed.w d x) :
    s.Critical x d {p} := ⟨.singleton hp, (price_singleton p).trans eq⟩

theorem OK.critical (ok : s.OK) (x : ℕ) (hd : s.High d) :
    ∃ g, s.Critical x d g := by
  obtain ⟨_, h, e⟩ := ok.fresh le_rfl (hd.2 x)
  exact ⟨_, critical_singleton h.left e⟩

theorem OK.price_le (ok : s.OK) [IsOrderedAddMonoid P] {g : Finset P}
    (hg : Apart g) (hp : p ∈ g) : s.bed.pole p ≤ s.price g := by
  rw [← pole_whole]
  exact ok.bed.pole_mono (hg.le_whole hp)

end Space

end

/-! ### Agreement on a mark -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

variable {x : ℕ} {m : P} {d e f : Twist P S}

namespace Parallel

theorem refl : Parallel x d d := ⟨fun _ _ ↦ rfl, rfl⟩

theorem symm (h : Parallel x d e) : Parallel x e d :=
  ⟨fun i hi ↦ (h.1 i hi).symm, h.2.symm⟩

theorem trans (h : Parallel x d e) (h' : Parallel x e f) : Parallel x d f :=
  ⟨fun i hi ↦ (h.1 i hi).trans (h'.1 i hi), h.2.trans h'.2⟩

theorem cut : Parallel x (d - mark x m) d :=
  ⟨fun _ hi ↦ by simp [Ne.symm hi], by simp⟩

theorem eq (h : Parallel x d e) :
    d = e - mark x (e.1 x - d.1 x) := by
  refine Prod.ext (Finsupp.ext fun i ↦ ?_) (by simp [h.2])
  by_cases hi : i = x
  · simp [hi]
  simp [Ne.symm hi, h.1 i hi]

end Parallel

variable [Lattice P]

namespace Agree

theorem off (h : Agree x m d e) : Off |d.1 x - e.1 x| m := h

theorem refl [IsOrderedAddMonoid P] (hm : 0 ≤ m) : Agree x m d d := by
  simpa only [Agree, sub_self, abs_zero] using! Off.zero hm

theorem symm (h : Agree x m d e) : Agree x m e d := by rwa [Agree, abs_sub_comm]

variable [IsOrderedAddMonoid P]

theorem trans (h : Agree x m d e) (h' : Agree x m e f) : Agree x m d f := by
  simpa only [sub_add_sub_cancel] using! h.off.abs_add h'.off

theorem cut {p : P} (h : Off p m) : Agree x m d (d - mark x p) := by
  simpa [Agree, abs_of_nonneg h.left] using! h

theorem of_step {p : P} (h : Off p m) (eq : d.1 x - e.1 x = p) :
    Agree x m d e := by rwa [Agree, eq, abs_of_nonneg h.left]

theorem step [PartialOrder S] (h : Agree x m d e) (hle : e ≤ d) :
    Off (d.1 x - e.1 x) m := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr (hle.1 x))] using h.off

end Agree

theorem blend_parallel : Parallel x (blend x e d) e :=
  ⟨fun i hi ↦ by simp [blend, Ne.symm hi], by simp [blend]⟩

variable [IsOrderedAddMonoid P]

theorem blend_agree (h : Agree x m d e) : Agree x m (blend x e d) e := by
  apply Agree.of_step (p := (d.1 x - e.1 x) ⊔ 0)
  · exact h.off.mono le_sup_right (sup_le (le_abs_self _) (abs_nonneg _))
  simp [blend]

variable [PartialOrder S] [IsOrderedAddMonoid S]

theorem le_blend_left : e ≤ blend x e d :=
  le_add_of_nonneg_right (mark_nonneg.mpr le_sup_right)

omit [IsOrderedAddMonoid S] in
theorem le_blend_right (h : Parallel x d e) : d ≤ blend x e d := by
  refine ⟨fun i ↦ ?_, by simp [blend, h.2]⟩
  by_cases hi : i = x
  · simp only [blend, Prod.fst_add, Finsupp.add_apply, hi, mark_fst,
      Finsupp.single_eq_same]
    exact sub_le_iff_le_add'.mp le_sup_left
  simp [blend, h.1 i hi, Ne.symm hi]

end

/-! ### Common null upper -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace Space

variable {s : Space P S} {d e u : Twist P S}

/-- Common upper preserving unchanged coordinates, using sup on poles. -/
structure Upper (s : Space P S) (d e u : Twist P S) : Prop where
  null : s.Null u
  left : d ≤ u
  right : e ≤ u
  pole : ∀ x, u.1 x = d.1 x ⊔ e.1 x
  same : ∀ r, d.2 r = e.2 r → u.2 r = d.2 r

omit [IsOrderedAddMonoid P] in
theorem OK.common (ok : s.OK) (hd : s.Null d) (he : s.Null e) :
    ∃ u, s.Upper d e u := by
  classical
  have h (r) : ∃ q ∈ s.null, d.2 r ≤ q ∧ e.2 r ≤ q ∧ (d.2 r = e.2 r → q = d.2 r) := by
    by_cases h : d.2 r = e.2 r
    · exact ⟨d.2 r, hd _, le_rfl, h.ge, fun _ ↦ rfl⟩
    obtain ⟨v, hv, hv0, hv'⟩ := ok.upper (s.null.sub_mem (hd r) (he r))
    exact ⟨v + e.2 r, s.null.add_mem hv (he r), sub_le_iff_le_add.mp hv',
      le_add_of_nonneg_left hv0, fun e ↦ (h e).elim⟩
  choose q hq hqd hqe hqs using h

  have hf (r) (hn : q r ≠ 0) : r ∈ d.2.support ∪ e.2.support := by
    simp only [Finset.mem_union, Finsupp.mem_support_iff]
    by_contra! h
    exact hn ((hqs r (h.1.trans h.2.symm)).trans h.1)
  exact ⟨(d.1 ⊔ e.1, Finsupp.onFinset _ q hf), hq, ⟨le_sup_left, hqd⟩,
    ⟨le_sup_right, hqe⟩, fun _ ↦ rfl, hqs⟩

omit [Turn S] [IsOrderedAddMonoid S] in
theorem Upper.agree (h : s.Upper d e u) {x : ℕ} {m : P} (ha : Agree x m d e) :
    Agree x m u d := by
  apply Agree.of_step _ rfl
  refine ha.symm.off.mono (sub_nonneg.mpr (h.left.1 x)) (sub_le_iff_le_add.mpr ?_)
  rw [h.pole]
  exact sup_le (le_add_of_nonneg_left (abs_nonneg _))
    (sub_le_iff_le_add.mp (le_abs_self _))

end Space

end

/-! ### Kernel of observation -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P]

namespace Model

variable {s : Space P S} {E : Point} {M : Model s E}
variable {x : ℕ} {m p : P} {d e : Twist P S}

theorem le_ker_of (hd : s.Null d) (ha : Agree x m d e) :
    M.W (d - mark x m) ≤ M.ker x m e :=
  le_iSup₂_of_le d ⟨hd, ha⟩ le_rfl

variable [IsOrderedAddMonoid P]

theorem le_ker (hd : s.Null d) (hm : 0 ≤ m) :
    M.W (d - mark x m) ≤ M.ker x m d :=
  le_ker_of hd (.refl hm)

theorem ker_mono (M : Model s E) (ha : Agree x m d e) : M.ker x m d ≤ M.ker x m e :=
  iSup₂_le fun _ h ↦ le_ker_of h.1 (h.2.trans ha)

theorem ker_eq (M : Model s E) (ha : Agree x m d e) : M.ker x m d = M.ker x m e :=
  le_antisymm (M.ker_mono ha) (M.ker_mono ha.symm)

variable [PartialOrder S] [Turn S] [IsOrderedAddMonoid S]

namespace OK

variable (ok : M.OK)
include ok

theorem cut_mono (hd : s.Null d) (hm : 0 ≤ m) :
    M.W (d - mark x m) ≤ M.W d :=
  ok.mono hd.sub_mark hd (sub_le_self _ (mark_nonneg.mpr hm))

theorem cut_compare (hd : s.Null d) (hle : p ≤ m) :
    M.W (d - mark x m) ≤ M.W (d - mark x p) :=
  ok.mono hd.sub_mark hd.sub_mark (sub_le_sub_left (mark_le_mark.mpr hle) d)

theorem cut_up (hd : s.Null d) (he : s.Null e) (hle : d ≤ e) :
    M.W (d - mark x m) ≤ M.W (e - mark x m) :=
  ok.mono hd.sub_mark he.sub_mark (sub_le_sub_right hle _)

theorem ker_witness (hd : s.Null d) (hm : 0 ≤ m) {z : M.V} (hz : z ∈ M.ker x m d) :
    ∃ u, s.Null u ∧ Agree x m u d ∧ z ∈ M.W (u - mark x m) := by
  let p : Submodule E.R M.V :=
    { carrier := {w | ∃ u, s.Null u ∧ Agree x m u d ∧ w ∈ M.W (u - mark x m)}
      zero_mem' := ⟨d, hd, .refl hm, Submodule.zero_mem _⟩
      add_mem' := by
        rintro a b ⟨u, hu, eu, ha⟩ ⟨v, hv, ev, hb⟩
        obtain ⟨t, h⟩ := ok.space.common hu hv
        exact ⟨t, h.null, (h.agree (eu.trans ev.symm)).trans eu, Submodule.add_mem _
          (ok.cut_up hu h.null h.left ha) (ok.cut_up hv h.null h.right hb)⟩
      smul_mem' := by
        rintro c a ⟨u, hu, eu, ha⟩
        exact ⟨u, hu, eu, Submodule.smul_mem _ c ha⟩ }
  have : M.ker x m d ≤ p := iSup₂_le fun u h _ hw ↦ ⟨u, h.1, h.2, hw⟩
  exact this hz

/-- Saturation: on a twist, vanishing of an observation is the corresponding cut. -/
theorem sat (hd : s.Null d) (hm : 0 ≤ m) {z : M.V} (hz : z ∈ M.W d)
    (hz' : z ∈ M.ker x m d) : z ∈ M.W (d - mark x m) := by
  obtain ⟨u, hu, eu, hz'⟩ := ok.ker_witness hd hm hz'
  obtain ⟨t, h⟩ := ok.space.common hd hu
  exact ok.meet hd h.null h.left hm ((h.agree eu.symm).step h.left)
    ⟨hz, ok.cut_up hu h.null h.right hz'⟩

theorem detect (hd : s.High d) (hm : 0 ≤ m) (hw : s.bed.pole m = s.bed.w d x)
    {z : M.V} (hz : z ∈ M.W d) (hz' : z ∈ M.ker x m d) : z = 0 := by
  have h := ok.sat hd.1 hm hz hz'
  rw [ok.vanish (hd.cut hw.le) (i := x) (by rw [Space.w_cut, hw, sub_self])] at h
  exact h

omit [IsOrderedAddMonoid S] in
/-- Project into the other piece. -/
theorem split (hd : s.Null d) (h : Off p m) (hh : s.High ((d - mark x p) - mark x m)) :
    M.W d ≤ M.ker x m d ⊔ M.W (d - mark x p) := by
  have hh' : s.High (d - mark x (m + p)) := by
    rwa [add_comm, map_add, ← sub_sub]
  exact (ok.crt h.right h.left h.symm hh').trans (sup_le_sup (le_ker hd h.right) le_rfl)

/-- A sufficiently wide twist sees the whole observation image within its parallel family.
No source width requirement. -/
theorem reach (hd : s.Null d) (hpar : Parallel x d e) (ha : Agree x m d e)
    (he : s.Null e) (hh : s.High (e - mark x m)) :
    M.W d ≤ M.ker x m e ⊔ M.W e := by
  let u := blend x e d
  have hu : s.Null u := he.add_mark
  apply le_trans (ok.mono hd hu (le_blend_right hpar))
  have h : Agree x m u e := blend_agree ha
  have hp : Parallel x e u := blend_parallel.symm
  rw [← M.ker_eq h, hp.eq]
  exact ok.split hu (h.step le_blend_left) (by rwa [← hp.eq])

end OK
end Model

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
