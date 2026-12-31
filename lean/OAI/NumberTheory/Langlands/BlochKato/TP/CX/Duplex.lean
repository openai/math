module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Totals
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dial.VolumeKnob

/-!
# Two-axis critical readings
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}

variable {p : Panel K} {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {x y : ℕ} {a b : HP I K} {d : HD I K}

local notation "W" => Bed.w (p.bed I)

theorem short_bij {R : Type} [Ring R] {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}
    (h : Short f g) (v : ∀ i, X.Van i) : g.Quasi := by
  intro i
  refine ⟨?_,fun z => (h.exact_H_δ i _ rfl z).mp ((v _).elim ..)⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (h.exact_H i y).mp hy
  rw [(v i).elim x 0, map_zero]

structure Zenith (p : Panel K) (d : HD I K) : Prop where
  rect : d.2 = 0
  high : ∀ i, 0 ≤ Bed.w (p.bed I) d i

namespace Zenith

variable (H : Zenith p d)
include H

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem drop (wa : W d x = HP.width a) :
    Zenith p (d - mark x a) ∧ W (d - mark x a) x = 0 := by
  have h : W (d - mark x a) x = 0 := by simp [Bed.w_sub, wa]
  refine ⟨⟨by simp [H.rect],fun i => ?_⟩,h⟩
  by_cases hi : x = i
  · subst i; exact h.ge
  simpa [Bed.w_sub, hi] using H.high i

variable (u : p.Use F)
include u

theorem gone (wa : W d x = 0) : ∀ i, (F.slot ∅ d).Van i :=
  u.loom.rect_van rfl H.rect H.high wa

theorem single (ha : 0 ≤ a) (wa : W d x = HP.width a) :
    (F.res (Set.empty_subset {mark x a}) d).Quasi := by
  obtain ⟨h,e⟩ := H.drop wa
  have row : F.Pierce ∅ {mark x a} (mark x a) :=
    by simpa using (F.monic_empty (mark_nonneg.mpr ha : 0 ≤ mark x a)).pierce
  exact short_bij (row.sub_row d).short (h.gone u e)

theorem cast (ha : 0 ≤ a) (wa : W d x = HP.width a) :
    Bijective (F.castH {mark x a} d) :=
  (H.single u ha wa 0).comp (u.loom.pos.castEmpty d)

theorem twin (ne : x ≠ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (wa : W d x = HP.width a) (wb : W d y = HP.width b) :
    Bijective (F.castH {mark y b, mark x a} d) := by
  obtain ⟨h,e⟩ := H.drop wb
  have q : (F.cut {mark x a} (mark y b) d).Quasi := by
    refine short_bij ((u.monic (.marks ne.symm hb ha)).short d) (fun i => ?_)
    exact ((h.single (x := x) u ha (by simpa [Bed.w_sub, ne.symm] using wa)).van_iff i).mp (h.gone u e i)
  exact (q 0).comp (H.cast u ha wa)

end Zenith

/-- Critical at an active ray, passive to be read negatively. -/
structure Cradle (p : Panel K) (d : HD I K) (x y : ℕ) (a : HP I K) (m : HB I) : Prop where
  ok : p.OK
  ne : x ≠ y
  rect : d.2 = 0
  high : ∀ i, y ≠ i → 0 ≤ (p.bed I).w d i
  low : ∀ i, Enough ((p.bed I).w d i)
  active : (p.bed I).w d x = HP.width a
  chopped : ∃ A, Chop I.oneBlock A a ∧ Enough (HP.width A)
  cool : (p.bed I).w d y = -m
  nn : 0 ≤ m
  enough : Enough m

/-- Raise at passive axis twice with disjoint witnesses at equal mass. -/
structure Duet (d : HD I K) (y : ℕ) (m : HB I)
    (b c : HP I K) (f : HD I K) : Prop where
  top : d + mark y b + mark y c = f
  left : HP.width b = m
  right : HP.width c = m
  apart : b ⊓ c = 0

variable {m : HB I} {c : HP I K} {f : HD I K}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem Duet.swap (j : Duet d y m b c f) : Duet d y m c b f :=
  ⟨(add_right_comm ..).trans j.top,j.right,j.left,(inf_comm ..).trans j.apart⟩

theorem Duet.nn (j : Duet d y m b c f) : 0 ≤ b := j.apart.ge.trans inf_le_left

end

namespace Cradle

variable (h : Cradle p d x y a m)
include h

local notation "S" => ({mark x a} : Set (HD I K))

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem ann : 0 ≤ a := h.chopped.choose_spec.1.nonneg

private theorem y1 (j : Duet d y m b c f) : W (d + mark y b) y = 0 := by
  simp [Bed.w_add, h.cool, j.left]

theorem xw (j : Duet d y m b c f) : W f x = HP.width a := by
  simpa [← j.top, Bed.w_add, h.ne.symm] using h.active

theorem yw (j : Duet d y m b c f) : W f y = m := by
  rw [← j.top, Bed.w_add, h.y1 j]; simp [j.right]

theorem zenith (j : Duet d y m b c f) : Zenith p f := by
  refine ⟨by simp [← j.top, h.rect], fun i => ?_⟩
  by_cases e : y = i
  · subst i; rw [h.yw j]; exact h.nn
  simpa [← j.top, Bed.w_add, e] using h.high i e

theorem pocket (j : Duet d y m b c f) : Pocket p f := by
  obtain ⟨rect,high⟩ := h.zenith j
  obtain ⟨A,ch,wide⟩ := h.chopped
  refine Pocket.from_chop h.ok ch wide rect high ?_ (h.xw j)
  intro i
  by_cases e : y = i
  · subst i; rw [h.yw j]; exact h.enough
  simpa [← j.top, Bed.w_add, e] using h.low i

end

variable (u : p.Use F)
include u

theorem pierce (hb : 0 ≤ b) :
    F.Pierce S {mark y b, mark x a} (mark y b) :=
  (u.monic (.marks h.ne.symm hb h.ann)).pierce

theorem bounce (j : Duet d y m b c f) :
    F.Bounce S {mark y b, mark x a} d (d + mark y b) f := by
  have v : ∀ i, (F.slot S (d + mark y b)).Van i := by
    have zh : Zenith p (d + mark y b) := by
      refine ⟨by simp [h.rect],fun i => ?_⟩
      by_cases e : y = i
      · subst i; exact (h.y1 j).ge
      simpa [Bed.w_add,e] using h.high i e
    have cut := zh.single (x := x) u h.ann (by simpa [Bed.w_add,h.ne.symm] using h.active)
    exact fun i => (cut.van_iff i).mp (zh.gone u (h.y1 j) i)
  have row := (h.pierce u j.nn).add d
  have free := (u.loom.covered y j.apart).symm.waive.cut
    (Op.layer (mark y b) S)
  have fee := (le_add_of_nonneg_right free.nonneg).trans j.top.le
  exact ⟨row, ⟨row.delta_inj rfl (v _),row.delta_surj rfl (v _)⟩,
    fee, free.high fee j.top.ge _,
    (h.zenith j).twin u h.ne h.ann j.nn (h.xw j) ((h.yw j).trans j.left.symm)⟩

theorem jump_flip (j : Duet d y m b c f) (z) :
    (h.bounce u j).jump z = - (h.bounce u j.swap).jump z :=
  (h.bounce u j).flip (h.bounce u j.swap) (h.pierce u j.nn)
    (h.pierce u j.swap.nn) (u.loom.covered y j.apart) rfl rfl j.top z

omit u [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem drape (j : Duet d y m b c f) {t} {c'} (eq : t = f + mark y c') (z : b ⊓ c' = 0) :
    (p.bed I).Drape y b f t :=
  ⟨(h.zenith j).rect,(h.zenith j).high,(h.yw j).trans j.left.symm,c',eq,z⟩

variable {w : Wallet F} {c' : HP I K} {g : HD I K} (vw : w.Valid p)
include vw

private theorem blink_same (j : Duet d y m b c f) (k : Duet d y m b c' g) :
    w.blink f g
      ((h.bounce u j).jump.trans (h.bounce u k).jump.symm).toLinearMap := by
  let t := f + mark y c'
  have eq : t = g + mark y c := by
    dsimp [t]; rw [← j.top,add_right_comm, k.top]
  have jf := h.drape j (t := t) rfl k.apart
  have kg := h.drape k eq j.apart
  refine (congrArg (w.blink f g) ?_).mpr (vw.fetch (h.pocket k) (h.pocket j) kg jf)

  apply LinearMap.ext
  intro z
  change (h.bounce u k).jump.symm ((h.bounce u j).jump z) =
    F.fetch g t (mark y b) (F.Wup jf.le z)
  rw [LinearEquiv.symm_apply_eq]
  have free := (u.loom.covered y k.apart).symm.waive.cut (Op.layer (mark y b) S)
  refine (h.bounce u j).match_cut (h.bounce u k) jf.le kg.le (free.high jf.le le_rfl _).1 _ _ ?_
  have eq := (u.loom.readway rfl kg).castH_fetch (F.Wup jf.le z)
  have h2 := congrArg ((F.res (Op.layer (mark y b) S) t).H 0) eq.symm
  rw [res_castH, res_castH] at h2
  rw [up_castH, up_castH]
  exact h2

theorem blink_opposite (j : Duet d y m b c f) (k : Duet d y m c' b g) :
    w.blink f g ((h.bounce u j).jump.trans (h.bounce u k).jump.symm).toLinearMap ∧
    w.blink g f ((h.bounce u k).jump.trans (h.bounce u j).jump.symm).toLinearMap := by
  constructor
  · refine (congrArg (w.blink f g) ?_).mpr (vw.neg (h.pocket j) (h.pocket k)
      (h.blink_same u vw j k.swap))
    apply LinearMap.ext
    intro z
    change (h.bounce u k).jump.symm ((h.bounce u j).jump z) =
      -(h.bounce u k.swap).jump.symm ((h.bounce u j).jump z)
    rw [LinearEquiv.symm_apply_eq,map_neg,h.jump_flip u k,LinearEquiv.apply_symm_apply,neg_neg]
  · refine (congrArg (w.blink g f) ?_).mpr (vw.neg (h.pocket k) (h.pocket j)
      (h.blink_same u vw k.swap j))
    apply LinearMap.ext
    intro z
    change (h.bounce u j).jump.symm ((h.bounce u k).jump z) =
      -(h.bounce u j).jump.symm ((h.bounce u k.swap).jump z)
    rw [h.jump_flip u k,map_neg]

end Cradle
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
