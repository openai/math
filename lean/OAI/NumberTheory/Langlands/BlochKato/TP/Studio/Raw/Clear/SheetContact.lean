module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Prism
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Algebra

/-!
# Contact of sheets
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw.Clear

private theorem cover_inf {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    {D E F H p : Submodule R V} (e : E ≤ D) (f : F ≤ D)
    (h : (E ⊔ D ⊓ p) ⊓ (F ⊔ D ⊓ p) ≤ H ⊔ D ⊓ p) :
    (E ⊔ p) ⊓ (F ⊔ p) ≤ H ⊔ p := by
  rintro z ⟨hE,hF⟩
  obtain ⟨x,hx,r,hr,rfl⟩ := Submodule.mem_sup.mp hE
  obtain ⟨y,hy,s,hs,eq⟩ := Submodule.mem_sup.mp hF
  apply Submodule.add_mem _ _ (Submodule.mem_sup_right hr)
  refine (h.trans (sup_le_sup le_rfl inf_le_right)) ⟨Submodule.mem_sup_left hx, Submodule.mem_sup.mpr
    ⟨y,hy,x-y,⟨D.sub_mem (e hx) (f hy),?_⟩,add_sub_cancel ..⟩⟩
  rw [← add_sub_add_right_eq_sub x y r, ← eq, add_sub_add_left_eq_sub]
  exact p.sub_mem hs hr

variable [Grid.Theory] (h : U.Clear I) {g : Grid.Gauge U.system}
include h

local notation "t" => P.hbar I b

theorem w_mono {d e} (hd : (t).High d) (he : (t).High e) (hle : d ≤ e) :
    U.w d ≤ U.w e := by
  rw [← h.val_full hd, ← h.val_full he]
  exact h.val_mono U.full_rectRule hd he hle

theorem diamond (hg : g.RectRule) (ok : (t).OK)
    {a c : HD I K} (ha : 0 ≤ a) (hc : 0 ≤ c) (na : (t).Null a) (nc : (t).Null c)
    {x y} (ne : x ≠ y)
    (contact : ∀ᶠ n in Scale.uf.f, ∀ i,
        (P.space b).Contact x y (reps c n i) (reps a n i)) :
    Envelope.Diamond t U.w (U.sheet I g) a c := by
  intro d hd
  have hE := hd.add ok ha na
  have hF := hd.add ok hc nc
  have hD := hE.add ok hc nc
  apply cover_inf (h.w_mono hE hD (le_add_of_nonneg_right hc))
    (h.w_mono hF hD (add_le_add_left (le_add_of_nonneg_right ha) _))
  rw [h.inf_sheet hg hD]
  refine (Grid.Gauge.sound h.system hg).squares.contact
    (h.good hD) (h.good hE) (h.good hF) (h.good hd) ne ?_
  filter_upwards [contact, ((draw d).add (draw a)).eventually,
      ((draw d).add (draw c)).eventually, ((draw (d+a)).add (draw c)).eventually]
    with n hcon h1 h2 h3 i
  rw [h3 i, h2 i, h1 i]
  constructor
  · rw [add_sub_cancel_left, add_sub_add_right_eq_sub, add_sub_cancel_left]
    exact hcon i
  · abel

theorem diamond_cross (hg : g.RectRule) (ok : (t).OK)
    {x y : ℕ} (hne : x ≠ y) {a : HP I K} {q : HS I K}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (nq : q ∈ (t).null)
    (nd : (t).Null (seam x y q)) :
    Envelope.Diamond t U.w (U.sheet I g) (mark x a) (seam x y q) := by
  apply h.diamond hg ok (mark_nonneg.mpr ha) (seam_nonneg hq) ((t).null_mark _ _) nd hne.symm
  filter_upwards [((draw a).mark x).eventually, ((draw q).seam x y).eventually,
    (draw_zero.le (draw a)).mp ha, (draw_zero.le (draw q)).mp hq,
    ((draw q).hnull P).mp nq] with n em es ha hq nq i
  refine ⟨turn (reps q n i), 0, 0, reps a n i, ⟨turn_nonneg.mpr (hq i), P.flip (nq i)⟩,
    ⟨le_rfl, P.null.zero_mem⟩, fun z ↦ min_le_right .., le_rfl, ha i,
    inf_eq_left.mpr (ha i), ?_, ?_⟩
  · rw [seam_turn, map_zero, add_zero, es i]
  · rw [map_zero, zero_add, em i]

theorem diamond_stitch (hg : g.RectRule) (ok : (t).OK)
    (r : Pair) {p q : HS I K} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (np : p ∈ (t).null) (nq : q ∈ (t).null)
    (hs : ∀ᶠ n in Scale.uf.f, ∀ i, (P.space b).sep (reps p n i) (reps q n i)) :
    Envelope.Diamond t U.w (U.sheet I g) (stitch r p) (stitch r q) := by
  apply h.diamond hg ok (stitch_nonneg.mpr hp) (stitch_nonneg.mpr hq)
    (((t).null_stitch ..).mpr np) (((t).null_stitch ..).mpr nq) r.lt.ne
  filter_upwards [((draw p).stitch r).eventually, ((draw q).stitch r).eventually,
    (draw_zero.le (draw p)).mp hp, (draw_zero.le (draw q)).mp hq,
    ((draw p).hnull P).mp np, ((draw q).hnull P).mp nq, hs] with n e f hp hq np nq hs i
  refine ⟨_, _, 0, 0, ⟨hq i, nq i⟩, ⟨hp i, np i⟩, fun z ↦ ?_, le_rfl, le_rfl,
    inf_idem _, ?_, ?_⟩
  · rw [min_comm]; exact hs i z
  · rw [map_zero, add_zero, seam_of_lt r.lt]; exact f i
  · rw [map_zero, add_zero, seam_of_lt r.lt]; exact e i

theorem prism (hg : g.RectRule) (ok : (t).OK) :
    Envelope.Prism t U.w (U.sheet I g) where
  unary i {a c} ha hc e := by
    apply h.diamond hg ok (mark_nonneg.mpr ha) (mark_nonneg.mpr hc)
      ((t).null_mark _ _) ((t).null_mark _ _) (Nat.succ_ne_self i)
    filter_upwards [((draw a).mark i).eventually, ((draw c).mark i).eventually,
      (draw_zero.le (draw a)).mp ha, (draw_zero.le (draw c)).mp hc,
      (((draw a).inf (draw c)).eq draw_zero).mp e] with n ea ec ha hc e j
    refine ⟨0, 0, _, _, ⟨le_rfl, P.null.zero_mem⟩, ⟨le_rfl, P.null.zero_mem⟩,
      fun z ↦ min_le_right .., hc j, ha j, (inf_comm ..).trans (e j), ?_, ?_⟩
    · rw [map_zero, zero_add, ec j]
    · rw [map_zero, zero_add, ea j]
  arms r {p q} arms := by
    apply h.diamond_stitch hg ok r arms.lp arms.lq arms.np arms.nq
    filter_upwards [arms.sep] with n hn i z
    by_contra! hpos
    obtain ⟨hp,hq⟩ := lt_min_iff.mp hpos
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using hn i hp.ne' hq.ne'
  cross r {a q} ha hq nq := by
    have e := h.diamond_cross hg ok r.lt.ne ha hq nq
    rw [seam_of_lt r.lt] at e
    exact e (((t).null_stitch ..).mpr nq)

end Raw.Clear

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
