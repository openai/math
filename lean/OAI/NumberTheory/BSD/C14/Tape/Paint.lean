module

public import OAI.NumberTheory.BSD.C14.Tape.Carry
public import OAI.NumberTheory.BSD.C14.Tape.Local
public import OAI.NumberTheory.BSD.C14.Box.PlaceLength
public import OAI.NumberTheory.BSD.C14.Box.PlaceSpec
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor

/-!
# Exact joins, and criterion for paint

A graded cut map preserves staircase unions if it preserves the
intersections of the vertical and horizontal generators. And it preserves
joins across blocks if these span after mapping. This lets us check that
all crossings for a painted flag are exact.

We verify that painting a neutral simple flag gives a good flag, and that
early commutes with tensor extension by a neutral register.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

namespace Exact

variable {L M : Type*} [RankLat L] [RankLat M] {f : L → M} {c : ℝ}
  (g : Grade c f)

include g

theorem sup {x y} (h : f x ⊓ f y ≤ f (x ⊓ y)) :
    f (x ⊔ y) = f x ⊔ f y := by
  symm
  apply eq_of_len_eq (sup_le (g.mono le_sup_left) (g.mono le_sup_right))
  have e : f x ⊓ f y = f (x ⊓ y) :=
    le_antisymm h (le_inf (g.mono inf_le_left) (g.mono inf_le_right))
  apply add_left_cancel (a := len (f x ⊓ f y))
  rw [len_val, e, g.len_eq, g.len_eq, g.len_eq, g.len_eq, ← mul_add, ← mul_add, len_val]

variable {ι : Type*}

/-- Join on a staircase indexed by an arbitrary finite list of values.
Vertical and horizontal cuts need only cooperate pairwise across axes,
i.e., `f` respects their intersection. -/
theorem stairs [Finite ι] {α : Type*} [LinearOrder α] (v : ι → α)
    (x y : α → L) (hx : Antitone x) (hy : Monotone y)
    (h : ∀ a b, f (x a) ⊓ f (y b) ≤ f (x a ⊓ y b)) :
    f (⨆ i, x (v i) ⊓ y (v i)) = ⨆ i, f (x (v i) ⊓ y (v i)) := by
  classical
  let := Fintype.ofFinite ι
  let z (i : ι) := x (v i) ⊓ y (v i)
  change f (⨆ i, z i) = ⨆ i, f (z i)
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction_on_max_value v with
  | empty => exact g.bot
  | insert i s _ hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    apply sup g
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp [g.bot]
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image v hne
    have le : s.sup z ≤ y (v j) :=
      Finset.sup_le fun k hk => inf_le_right.trans (hy (hmax k hk))
    refine (inf_le_inf (g.mono inf_le_left) (g.mono le)).trans ((h _ _).trans (g.mono ?_))
    exact le_inf (inf_le_inf le_rfl (hy (hi j hj)))
      ((inf_le_inf (hx (hi j hj)) le_rfl).trans (Finset.le_sup (f := z) hj))

theorem blocks [Fintype ι] (b : Blocks L ι) (hb : (⨆ i, f (b.block i)) = ⊤)
    (x : ι → L) (hx : ∀ i, x i ≤ b.block i) : f (⨆ i, x i) = ⨆ i, f (x i) := by
  let b' : Blocks M ι := {
    block := fun i => f (b.block i)
    cover := hb
    mass := by
      simp_rw [g.len_eq]
      rw [← Finset.mul_sum, b.mass]
      exact ((g.len_eq ⊤).symm.trans (congrArg len g.top))
  }
  symm
  apply eq_of_len_eq (iSup_le fun i => g.mono (le_iSup _ i))
  rw [b'.len_iSup (fun i => g.mono (hx i)), g.len_eq, b.len_iSup hx, Finset.mul_sum]
  simp_rw [g.len_eq]

/-- Join on a finite list of staircases in separate blocks. -/
theorem sectors {U V : Type*} [RankLat U] [RankLat V]
    (R : Rect U V L) (hr : ∀ u v, f (R.left u) ⊓ f (R.right v) ≤ f (R.box u v))
    {κ : Type*} [Fintype κ] (b : Blocks U κ)
    (hb : (⨆ k, f (R.left (b.block k))) = ⊤)
    [Finite ι] (score : ι → ℝ)
    (x : κ → ℝ → U) (y : κ → ℝ → V)
    (hx : ∀ k, Antitone (x k)) (hy : ∀ k, Monotone (y k))
    (h : ∀ k a, x k a ≤ b.block k) :
    f (⨆ k, ⨆ i, R.box (x k (score i)) (y k (score i))) =
      ⨆ k, ⨆ i, f (R.box (x k (score i)) (y k (score i))) := by
  rw [blocks g (Mosaic.blocks R b) hb]
  · refine iSup_congr fun k => ?_
    simp_rw [R.box_eq_inf] at hr ⊢
    exact stairs g score (R.left ∘ x k) (R.right ∘ y k)
      (R.left_mono.comp_antitone (hx k)) (R.right_mono.comp (hy k))
      (fun _ _ => hr _ _)
  · exact fun k => iSup_le fun i => (R.box_le_left ..).trans (R.left_mono (h _ _))

end Exact
variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}

section
variable [A.TorsionComplete] {N : A.Bundle}

theorem OK.grade_bar (ok : X.OK) (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    Grade (max t 0) (X.bar q t B w) where
  nonneg := le_max_right _ _
  top := ok.bar_top ..
  mono := X.bar_mono ..
  len_eq _ := ok.len_bar ..

namespace Sector.OK

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : X.Sector ι κ}
variable (ok : X.OK) (hs : S.OK) (f : κ → F N.DCut)

/-- Index all slices within all keys (rectangular finite index type). -/
def rect (S : X.Sector ι κ) (f : κ → F N.DCut) (s : ℝ) (j : κ × ι) :
    (X.tensor N).Cuts :=
  X.box N (S.slice j.1 (S.score j.2)) (cut (f j.1) (s - S.score j.2))

omit [A.TorsionComplete] in
theorem rect_join (ok : X.OK) (hs : S.OK) (f : κ → F N.DCut) (s : ℝ) :
    (⨆ j, rect S f s j) = (X.tensor N).level (S.paint N f) s := by
  refine le_antisymm (iSup_le fun j => hs.slice_le_paint ok N f _ _ _) ?_
  rw [hs.level_paint ok]
  exact iSup_le fun i => le_iSup (rect S f s) (S.key i, i)

/-- Exact specialization on rectangles and preservation of span
by cylinder extension. -/
structure Cylinder (X : Loom V p r) (N : A.Bundle) (κ : Type*) : Prop where
  box (q : pr) {t : ℝ} (ht : 0 < t) (B : Box) (w : ℝ) (u : X.Core B) (v : N.DCut) :
    (X.tensor N).bar q t B w (u ⊗ᵈ ⊤) ⊓ (X.tensor N).bar q t B w (⊤ ⊗ᵈ v) ≤
    (X.tensor N).bar q t B w (u ⊗ᵈ v)
  span (q : pr) {t : ℝ} (ht : 0 < t) (B : Box) (w : ℝ) (x : κ → X.Core B)
      (h : (⨆ k, X.bar q t B w (x k)) = ⊤) :
    (⨆ k, (X.tensor N).bar q t B w (x k ⊗ᵈ ⊤)) = ⊤

theorem span_bar (hs : S.OK) (q : pr) {t : ℝ} (ht : 0 < t) (B : Box) (w : ℝ) :
    (⨆ k, X.bar q t B w (S.block k B)) = ⊤ := by
  have h := congrArg ((V.place q).dwrapR t _) (hs.span_red q ht B w)
  rw [map_finset_sup, Finset.sup_univ_eq_iSup] at h
  exact h

include ok hs

theorem rect_exact (okN : (X.tensor N).OK) (cy : Cylinder X N κ)
    (s : ℝ) (q : pr) {t : ℝ} (ht : 0 < t) (B : Box) (w : ℝ) :
    (X.tensor N).bar q t B w (⨆ j, rect S f s j B) =
      ⨆ j, (X.tensor N).bar q t B w (rect S f s j B) := by
  rw [iSup_prod, iSup_prod]
  refine Exact.sectors (okN.grade_bar q t B w) (grid (X.slot B 0) N) ?_ (hs.blocks ok B)
    ?_ S.score (fun k a => S.slice k a B) (fun k a => cut (f k) (s - a))
    (fun k _ _ h => S.slice_anti k h B)
    (fun k _ _ h => antitone_cut _ (sub_le_sub_left h s))
    (fun k a => S.slice_le k a B)
  · intro u v
    rw [← Rect.box_top_right, ← Rect.box_top_left]
    exact cy.box q ht B w u v
  · simp_rw [← Rect.box_top_right]
    exact cy.span q ht B w (fun k => S.block k B) (hs.span_bar q ht B w)

theorem good_paint_of [SlotAPI] (okN : (X.tensor N).OK) (hn : 0 < N.rank)
    (cy : Cylinder X N κ)
    (box : ∀ (u : X.Cuts) (σ), X.Good u σ →
      ∀ k t, ∃ r, (X.tensor N).Good (X.box N u (cut (f k) t)) r)
    (hf : ∀ k, Simple (f k)) :
    (X.tensor N).GoodFlag (S.paint N f) where
  simple := hs.simple_paint ok N f hf
  good s := by
    rw [← rect_join ok hs]
    refine ⟨(∑ i, len (cut (f (S.key i)) (s - S.score i))) / Fintype.card ι / N.rank,
      Good.iSup okN ?_ ?_ (fun q _ ht B w => (hs.rect_exact ok f okN cy s q ht B w).le)⟩
    · intro j
      exact box _ _ (hs.good j.1 (S.score j.2)).choose_spec _ _
    · intro B
      rw [← iSup_apply, rect_join ok hs, level_eq, hs.len_cut_paint ok, rho_tensor,
        mul_right_comm _ N.rank, mul_assoc _ N.rank, mul_div_cancel₀ _ hn.ne',
        div_mul_eq_mul_div, mul_div_assoc]

end Sector.OK

end

open AC

section

variable {N : A.Bundle} {U : X.Core B} {Y : N.DCut}

section Fee

variable (ok : X.OK)
include ok

theorem Stable.tensor (h : X.Stable U) (hy : N.DGood Y) :
    (X.tensor N).Stable (B := B) (U ⊗ᵈ Y) :=
  ⟨h.toInvariant.tensor ok Y, h.dgood.tens hy⟩

theorem Split.tensor (h : X.Split U) (hy : N.DGood Y) :
    (X.tensor N).Split (B := B) (U ⊗ᵈ Y) :=
  { h.toFixed.tensor ok Y, h.toStable.tensor ok hy with }

theorem OK.fee_tensor (hu : (X.slot B 0).DGood U) (hy : N.DGood Y) (w : ℝ) :
    (X.tensor N).fee B w (U ⊗ᵈ Y) =
      X.fee B w U * len Y + len U * N.fee Y := by
  rw [fee, ok.read_tensor, ← ok.len_read w U]
  exact Bundle.fee_tens _ _ ((ok.dgood_read_iff U w).mpr hu) hy

theorem OK.rate_tensor (hu : (X.slot B 0).DGood U) (hy : N.DGood Y) :
    (X.tensor N).rate (B := B) (U ⊗ᵈ Y) = X.rate U * len Y := by
  rw [rate, ok.fee_tensor hu hy, ok.fee_tensor hu hy, add_sub_add_right_eq_sub,
    ← sub_mul, rate]

end Fee

theorem stop_tensor (X : Loom V p r) (N : A.Bundle) (t : ℝ) (B : Box) (w s : ℝ) :
    (X.tensor N).stop t B w s =
      (V.place p).dbox t (X.slot B w) N (X.stop t B w s) ⊤ := by
  rcases le_or_gt 0 s with hs|hs
  · rw [stop_eq _ _ _ _ hs, stop_eq _ _ _ _ hs]
    exact (V.place p).dker_red_tens_id t _ N _ (X.srad B p (sub_le_self w hs)).obj
  · rw [stop_neg _ _ _ _ hs, stop_neg _ _ _ _ hs, BarePlace.dbox_bot_left]

namespace OK

variable (ok : X.OK)
include ok

theorem bar_tensor (q : pr) (t : ℝ) (w : ℝ) (U : X.Core B) (Y : N.DCut) :
    (X.tensor N).bar q t B w (U ⊗ᵈ Y) =
      (V.place q).dbox t (X.slot B w) N (X.bar q t B w U) ((V.place q).dspec t N Y) := by
  rw [bar, ok.read_tensor]
  exact Place.dspec_tens (V.place q) t _ N _ _

theorem burst_tensor (t : ℝ) (w : ℝ) (U : X.Core B) (Y : N.DCut) (s : ℝ) :
    (X.tensor N).burst t B w (U ⊗ᵈ Y) s =
      (V.place p).dbox t (X.slot B w) N (X.burst t B w U s) ((V.place p).dspec t N Y) := by
  rw [burst, ok.bar_tensor, stop_tensor, ← BarePlace.dbox_inf, inf_top_eq, burst]

variable [BarePlace.EvalGap]

theorem barOut_tensor (q : pr) (t : ℝ) (w : ℝ) (U : X.Core B) (Y : N.DCut) :
    (X.tensor N).barOut q t B w (U ⊗ᵈ Y) =
      (V.place q).dbox t (X.tape w) N (X.barOut q t B w U) ((V.place q).dspec t N Y) := by
  rw [barOut, ok.bar_tensor]
  exact (V.place q).dmap_red_tens_id_dbox_dspec t _ N _ (X.eval B w).obj _ Y

theorem shout_tensor (t : ℝ) (w : ℝ) (U : X.Core B) (Y : N.DCut) (s : ℝ) :
    (X.tensor N).shout t B w (U ⊗ᵈ Y) s =
      (V.place p).dbox t (X.tape w) N (X.shout t B w U s) ((V.place p).dspec t N Y) := by
  rw [shout, ok.burst_tensor]
  exact (V.place p).dmap_red_tens_id_dbox_dspec t _ N _ (X.eval B w).obj _ Y

end OK

variable [BarePlace.EvalGap]

theorem Good.box (ok : X.OK) (hn : 0 < N.rank) {u : X.Cuts} {σ : ℝ}
    (h : X.Good u σ) (hy : N.DClear Y) :
    (X.tensor N).Good (X.box N u Y) (σ * len Y / N.rank) where
  stable B := (h.stable B).tensor ok hy.dgood
  le_rest e := by
    rw [← incl_le_iff, box_apply, box_apply, incl_tensor]
    exact DCut.tens_mono ((X.incl_le_iff e).mpr (h.le_rest e)) le_rfl
  len_eq B := by
    rw [box_apply, DCut.len_tens, h.len_eq, rho_tensor,
      mul_right_comm X.rho N.rank, mul_assoc _ N.rank, mul_div_cancel₀ _ hn.ne', mul_assoc]
  cheap B := by
    have g := (h.cheap B).mul_const (len Y)
    rw [zero_mul] at g
    refine g.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [box_apply, ok.fee_tensor (h.stable _).dgood hy.dgood, hy.fee_eq_zero, mul_zero, add_zero]
  crossing {C B} q {t} ht hc w := by
    change (X.tensor N).barOut q t C w (u C ⊗ᵈ Y) ≤
      (X.tensor N).barOut q t B w (u B ⊗ᵈ Y)
    rw [ok.barOut_tensor, ok.barOut_tensor]
    exact (V.place q).dbox_mono _ _ _ (h.barOut_crossing q ht hc w) le_rfl

theorem GoodFlag.extend (ok : X.OK) (hN : N.Neutral) (hn : 0 < N.rank)
    {f : X.Flags} (hf : X.GoodFlag f) :
    (X.tensor N).GoodFlag (X.extend N f) where
  simple B := X.simple_extend N f B (hf.simple B)
  good s := by
    rw [level_extend]
    obtain ⟨σ, h⟩ := hf.good s
    exact ⟨_, h.box ok hn ⟨hN, N.deg_bot⟩⟩

section Paint

variable [A.TorsionComplete] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem OK.cylinder (ok : X.OK) (N : A.Bundle) : Sector.OK.Cylinder X N κ where
  box q t _ B w u v := by
    rw [ok.bar_tensor, ok.bar_tensor, ok.bar_tensor,
      ← BarePlace.dbox_inf, ok.bar_top, Place.dspec_top, inf_top_eq, top_inf_eq]
  span q t _ B w x h := by
    have e := Finset.apply_sup_eq_sup_comp (s := Finset.univ)
      (f := fun k => X.bar q t B w (x k))
      (fun u => (V.place q).dbox t (X.slot B w) N u ⊤)
      ((V.place q).stretch_dbox_top_right t (X.slot B w) N).sup
      ((V.place q).dbox_bot_left ..)
    rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup, h, BarePlace.dbox_top] at e
    simp_rw [ok.bar_tensor, Place.dspec_top]
    exact e.symm

/-- Painting simple neutral flags gives a good flag. -/
theorem Sector.OK.good_paint [A.Ntensor] [SlotAPI]
    (ok : X.OK) {S : X.Sector ι κ} (hs : S.OK)
    (hN : N.Neutral) (hn : 0 < N.rank)
    {f : κ → F N.DCut} (hf : ∀ k, Simple (f k))
    (hc : ∀ k t, N.DClear (cut (f k) t)) :
    (X.tensor N).GoodFlag (S.paint N f) :=
  hs.good_paint_of ok f (ok.tensor hN hn) hn (ok.cylinder N)
    (fun _ _ h k t => ⟨_, h.box ok hn (hc k t)⟩) hf

end Paint

variable [A.Ntensor]

theorem Receives.extend (ok : X.OK) (hN : N.Neutral) {f : X.Flags} {w : ℝ}
    {H : (X.tape w).DCut} (h : X.Receives f w H) :
    (X.tensor N).Receives (X.extend N f) w (H ⊗ᵈ ⊤) := by
  rw [recv_iff]
  refine ⟨h.clear.tens (show N.DClear ⊤ from ⟨hN, N.deg_bot⟩), ?_⟩
  intro B s t hs ht
  rw [level_extend, box_apply]
  change (X.tensor N).shout t B w _ s ≤
    (V.place p).dspec t (X.tape w ⊗ᵦ N) (H ⊗ᵈ ⊤)
  rw [ok.shout_tensor, Place.dspec_tens]
  exact (V.place p).dbox_mono _ _ _ ((recv_iff.mp h).2 B hs ht) le_rfl

/-- Early commutes with tensor extension for nonnegative good flags. -/
theorem GoodFlag.early_extend_nn [A.Ambient] [TapeResults]
    (ok : X.OK) (hN : N.Neutral) (hn : 0 < N.rank)
    {f : X.Flags} (hf : X.GoodFlag f) (h0 : 0 ≤ f) (w : ℝ) :
    (X.tensor N).early (X.extend N f) w = X.early f w ⊗ᵈ ⊤ := by
  have ok' := ok.tensor hN hn
  have hf' := hf.extend ok hN hn
  have h0' := extend_nonneg N h0
  obtain ⟨s, hs⟩ := hf.exists_below ok
  let z := max w (max s 0)
  have hz : 0 ≤ z := le_max_of_le_right (le_max_right ..)
  have hw : w ≤ z := le_max_left ..
  have hb : X.Below f z := hs.mono (le_max_of_le_right (le_max_left ..))
  have e : (X.tensor N).early (X.extend N f) z = X.early f z ⊗ᵈ ⊤ := by
    refine eq_of_len_eq ((ok.early_receives f z).extend ok hN).minimal ?_
    rw [hf'.len_early ok' h0' hz (hb.extend N), DCut.len_tens, DCut.len_top,
      hf.len_early ok h0 hz hb, rho_tensor, mean_extend X N hn]
    exact mul_right_comm _ _ _
  rw [← (hf'.song ok' h0').pref hw, e, ← (hf.song ok h0).pref hw]
  exact X.trad_tensor r hw _ _

end

/-! ## Nonpositive scores ignored -/

theorem level_floor_zero (f : X.Flags) (s : ℝ) :
    X.level (f ⊔ 0) s = if s ≤ 0 then ⊤ else X.level f s := by
  funext B
  rw [level_eq, Pi.sup_apply, Pi.zero_apply, cut_sup, cut_zero]
  split
  · rw [sup_top_eq, Pi.top_apply]
  · rw [sup_bot_eq, level_eq]

theorem GoodFlag.floor_zero (ok : X.OK) {f : X.Flags} (hf : X.GoodFlag f) :
    X.GoodFlag (f ⊔ 0) where
  simple B := (hf.simple B).sup simple_zero
  good s := by
    rw [level_floor_zero]
    split
    · obtain ⟨a,h⟩ := hf.exists_above ok
      have e : X.level f a = ⊤ := funext fun B => anchor_le_iff.mp (h B)
      rw [← e]
      exact hf.good a
    · exact hf.good s

theorem early_congr_positive {f g : X.Flags} (h : ∀ s, 0 < s → X.level f s = X.level g s)
    (w : ℝ) : X.early f w = X.early g w := by
  apply le_antisymm
  · refine le_sInf fun H (hg : X.Receives g w H) => Receives.minimal ⟨hg.clear, ?_⟩
    intro B s t hs ht
    rw [h s hs]
    exact hg.recv B hs ht
  · refine le_sInf fun H (hf : X.Receives f w H) => Receives.minimal ⟨hf.clear, ?_⟩
    intro B s t hs ht
    rw [← h s hs]
    exact hf.recv B hs ht

theorem early_floor_zero (f : X.Flags) (w : ℝ) :
    X.early (f ⊔ 0) w = X.early f w :=
  early_congr_positive (fun _ hs => by rw [level_floor_zero, ite_eq_right hs.not_ge]) w

variable [BarePlace.EvalGap] [A.Ntensor] [A.Ambient] [TapeResults]

/-- Early commutes with tensor extension. -/
theorem GoodFlag.early_extend (ok : X.OK) {N : A.Bundle} (hN : N.Neutral) (hn : 0 < N.rank)
    {f : X.Flags} (hf : X.GoodFlag f) (w : ℝ) :
    (X.tensor N).early (X.extend N f) w = X.early f w ⊗ᵈ ⊤ := by
  rw [← early_floor_zero f,
    ← (hf.floor_zero ok).early_extend_nn ok hN hn le_sup_right]
  exact early_congr_positive (fun _ hs => by
    rw [level_extend, level_extend, level_floor_zero, ite_eq_right hs.not_ge]) w

end OAI.NumberTheory.BSD.C14.Loom
