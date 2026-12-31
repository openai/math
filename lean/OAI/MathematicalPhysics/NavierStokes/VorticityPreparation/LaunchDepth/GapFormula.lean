module

public import OAI.Analysis.AsymptoticField.Hyperfinite.TraversalWords
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Word

/-!
# Symmetries of excursions; the gap formula

Combinatorics on ordinary finite words `Word Spot`, preparing the action identities
on hyperfinite schedules (`VorticityPreparation.Weft`). See `Excursion.Weft` for the excursion syntax.

* `Cyclic`, `Sym`: a blocking property at a chunk level (resp. all levels). In particular
  `Sym.series` for the signed samples at variable traversal length. `Sym.seriesGap`:
  variant with a gap of chunk levels muted (and a tunable repetition count where the
  gap was); get cyclicity at levels outside the gap.
* `mute_series`: exactly how to bridge between the two. This is a formula **on the nose**
  for words. Key: at a muted level we remove all traversals of the chunk itself; rotation
  labels disappear too, leaving direct repetition of the same deeper schedule.
* `seriesGap` as a two-parameter family: gap length `g`, repetition count `k`.
  We exhibit the separate dependence on `k` (`Echo.seriesGap`) and on `g`
  (`Family.adapted`). These template identities underlie polynomial interpolation
  and exponential dependence in the rates argument.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField

/-! ## Word operations -/

section Cyclic
variable {α β γ : Type}

namespace Word

/-- A word transformation preserving the signed word algebra; commutes through
the templates `subst`, `Scheme.word`. -/
structure Hom (F : Excursion.Word α → Excursion.Word β) : Prop where
  nil : F [] = []
  append (X Y) : F (X ++ Y) = F X ++ F Y
  back (X) : F X.back = (F X).back
  dil (X d) : F (X.dil d) = (F X).dil d

namespace Hom

variable {F : Excursion.Word α → Excursion.Word β} (H : Hom F)
include H

lemma signed (U : Excursion.Word α) (d) : F (U.signed d) = (F U).signed d := by
  unfold Excursion.Word.signed
  split_ifs
  · exact H.nil
  · exact H.dil ..
  · rw [H.dil, H.back]

lemma repeatN (U : Excursion.Word α) (n) : F (U.repeatN n) = (F U).repeatN n := by
  induction n with
  | zero => exact H.nil
  | succ n ih => simp only [repeatN_add, H.append, ih, repeatN_one]

lemma flatMap (L : List γ) (f : γ → Excursion.Word α) :
    F (L.flatMap f) = L.flatMap (fun t => F (f t)) := by
  induction L with
  | nil => exact H.nil
  | cons a L ih => simp only [List.flatMap_cons, H.append, ih]

lemma subst (P : Excursion.Word γ) (f : γ → Excursion.Word α) :
    F (P.subst f) = P.subst (fun a => F (f a)) := by
  simp only [Excursion.Word.subst, H.flatMap, H.signed]

lemma word (s : Excursion.Scheme) (o X Y) :
    F (s.word o X Y) = s.word o (fun t => F (X t)) (fun t => F (Y t)) := by
  simp only [Excursion.Scheme.word, Excursion.Trip.word, H.flatMap, H.append, H.signed]

end Hom

lemma recolor_hom (f : α → β) : Hom (Excursion.Word.recolor · f) :=
  ⟨rfl, (recolor_append · · f), (recolor_back · f), (recolor_dil · · f)⟩

lemma twist_hom (δ) : Hom (Excursion.Word.twist δ) := recolor_hom _

lemma prepend_hom (a) : Hom (Excursion.Word.prepend a) := recolor_hom _

lemma dil_hom (d) : Hom (α := α) (Excursion.Word.dil · d) := by
  refine ⟨rfl, (dil_append · · d), (dil_back · d), fun U x => ?_⟩
  rw [dil_dil, dil_dil, mul_comm]

lemma recolor_congr (U : Excursion.Word α) {f g : α → β} (h : ∀ e ∈ U, f e.atom = g e.atom) :
    U.recolor f = U.recolor g :=
  List.map_congr_left fun e he => Excursion.Evt.ext (h e he) rfl

variable (U : Excursion.Word Excursion.Spot)

lemma recolor_self {f : Excursion.Spot → Excursion.Spot} (h : ∀ e ∈ U, f e.atom = e.atom) :
    U.recolor f = U := (recolor_congr U (g := id) h).trans (List.map_id U)

lemma twist_zero : U.twist 0 = U := Word.recolor_self U fun _ _ => Excursion.Spot.twist_zero _

lemma prepend_nil : U.prepend [] = U := Word.recolor_self U fun _ _ => rfl

lemma prepend_prepend (a b) : (U.prepend b).prepend a = U.prepend (a ++ b) := by
  simp only [Excursion.Word.prepend, recolor_recolor,
    Function.comp_def, Excursion.Spot.prepend_prepend]

lemma twist_twist (δ₁ δ₂) : (U.twist δ₁).twist δ₂ = U.twist (δ₂ + δ₁) := by
  simp only [Excursion.Word.twist, recolor_recolor, Function.comp_def, Excursion.Spot.twist_twist]

lemma twist_prepend (a δ) :
    (U.prepend a).twist δ = (U.twist (fun i => δ (a.length + i))).prepend
      (a.mapIdx fun i x => δ i + x) := by
  simp only [Excursion.Word.twist, Excursion.Word.prepend,
    recolor_recolor, Function.comp_def, Excursion.Spot.twist_prepend]

variable {p : ℕ → Prop} {U V : Excursion.Word Excursion.Spot}

namespace Depth

lemma nil : Excursion.Word.Depth p [] := by simp [Excursion.Word.Depth]

lemma append (h : Excursion.Word.Depth p U)
    (k : Excursion.Word.Depth p V) : Excursion.Word.Depth p (U ++ V) :=
  fun e he => (List.mem_append.mp he).elim (h e) (k e)

lemma back (h : Excursion.Word.Depth p U) : Excursion.Word.Depth p U.back := by
  simpa [Excursion.Word.Depth, Excursion.Word.back]

lemma dil (h : Excursion.Word.Depth p U) (d) : Excursion.Word.Depth p (U.dil d) := by
  simpa [Excursion.Word.Depth, Excursion.Word.dil]

lemma signed (h : Excursion.Word.Depth p U) (d) : Excursion.Word.Depth p (U.signed d) := by
  unfold Excursion.Word.signed
  split_ifs
  · exact nil
  · exact Depth.dil h _
  · exact Depth.dil (Depth.back h) _

lemma twist (h : Excursion.Word.Depth p U) (δ) : Excursion.Word.Depth p (U.twist δ) := by
  simpa [Excursion.Word.Depth, Excursion.Word.twist, Excursion.Word.recolor]

lemma ring (w : Excursion.Weft) (h : Excursion.Word.Depth p U) (k : Excursion.Word.Depth p V) (a o) :
    Excursion.Word.Depth p (w.ring a U V o) := by
  intro e he
  obtain ⟨_, _, he⟩ := List.mem_flatMap.mp he
  exact Depth.append (Depth.signed (Depth.twist h _) _) (Depth.twist k _) e he

end Depth

lemma Upper.mono {m n} (h : U.Upper m) (le : m ≤ n) : U.Upper n :=
  fun e he => (h e he).trans_le le

end Word

namespace Weft
open Word

variable (w : Excursion.Weft)

/-! ## Rotating and wrapping -/

/-- One of the rotations through which we symmetrize at chunk level a. -/
def spin (a i : ℕ) : Excursion.Word Excursion.Spot →
    Excursion.Word Excursion.Spot := Excursion.Word.twist (w.shift a (i • w.inch))

lemma spin_hom (a i) : Hom (Weft.spin w a i) := twist_hom _

lemma ring_eq (a X Y o) :
    w.ring a X Y o = w.scheme.word o (fun i => Weft.spin w a i X) (fun i => Weft.spin w a i Y) :=
  rfl

lemma shift_zero (a) : w.shift a 0 = 0 := by
  funext i
  simp [Excursion.Weft.shift]

lemma spin_zero (a X) : (Weft.spin w) a 0 X = X := by
  rw [spin, zero_smul, shift_zero, twist_zero]

lemma upper_down (h) : (w.down h).Upper w.d := by simp [Excursion.Word.Upper,
    Excursion.Word.Depth, Excursion.Weft.down, Excursion.Spot.depth]

lemma upper_up (h) : (w.up h).Upper w.d := by simp [Excursion.Word.Upper,
    Excursion.Word.Depth, Excursion.Weft.up, Excursion.Spot.depth]

/-- The shifted stem. -/
def stem (i : ℕ) : List Ang :=
  (List.replicate w.d 0).mapIdx fun j x => w.shift 0 (i • w.inch) j + x

lemma length_stem (i) : (Weft.stem w i).length = w.d := by simp [stem]

/-- In `wrap`, copy the child verbatim under each rotated stem. (In particular,
the rotation doesn't affect the **absolute** longitude phases in the child.) -/
lemma spin_ret (i h U) :
    (Weft.spin w) 0 i (w.ret h U) = U.prepend (Weft.stem w i) ++ (Weft.spin w) 0 i (w.up h) := by
  have van (θ) : (fun j => w.shift 0 θ (w.d + j)) = 0 := by
    funext j
    simp [Excursion.Weft.shift]
  rw [Excursion.Weft.ret, (spin_hom ..).append, spin,
    twist_prepend, List.length_replicate, van, twist_zero]
  rfl

lemma wrap_eq (h U o) :
    w.wrap h U o =
      w.scheme.word o (fun i => Weft.spin w 0 i (w.down h))
        (fun i => U.prepend (Weft.stem w i) ++ (Weft.spin w) 0 i (w.up h)) := by
  simp only [Excursion.Weft.wrap, ring_eq, spin_ret]

variable {w} {a b : ℕ} {U V : Excursion.Word Excursion.Spot}

lemma prepend_spin {p : List Ang} {j} (hlen : p.length = w.d * j) (a i) :
    (Weft.spin w a i U).prepend p = (Weft.spin w) (j + a) i (U.prepend p) := by
  have shift (θ) : (fun k => w.shift (j + a) θ (p.length + k)) = w.shift a θ := by
    funext k
    simp [Excursion.Weft.shift, Nat.mul_add, hlen, Nat.add_assoc, Nat.add_sub_add_left]
  have map (θ) : p.mapIdx (fun k x => w.shift (j + a) θ k + x) = p := by
    apply List.ext_getElem (by simp)
    intro k h h'
    have : ¬ w.d * (j + a) ≤ k :=
      not_le_of_gt (h'.trans_le (by rw [hlen, Nat.mul_add]; exact Nat.le_add_right ..))
    simp [Excursion.Weft.shift, this]
  simp only [spin, twist_prepend, shift, map]

/-! ## Cyclicity

At a chunk level `a`, allowed blocks are shallow stretches and rotation blocks.
A cyclic word is a concatenation of allowed blocks. The append induction principle
lets us easily prove the transformation laws needed to propagate cyclicity through
the samples. -/

lemma Block.cyclic (h : w.Block a U) : w.Cyclic a U :=
  ⟨[U], by simp, by simpa⟩

namespace Cyclic

lemma shallow (h : U.Upper (w.d * a)) : w.Cyclic a U := Block.cyclic (Or.inl h)

lemma nil : w.Cyclic a [] := shallow (Depth.nil (p := (· < _)))

lemma ring (h : U.Lower (w.d * a)) (k : V.Lower (w.d * a)) :
    w.Cyclic a (w.ring a U V false) := Block.cyclic (Or.inr ⟨_, _, h, k, .inl rfl⟩)

lemma append (h : w.Cyclic a U) (k : w.Cyclic a V) : w.Cyclic a (U ++ V) := by
  obtain ⟨X, rfl, h⟩ := h
  obtain ⟨Y, rfl, k⟩ := k
  exact ⟨X ++ Y, (List.flatten_append ..).symm,
    fun p hp => (List.mem_append.mp hp).elim (h p) (k p)⟩

@[elab_as_elim]
lemma induction {motive : Excursion.Word Excursion.Spot → Prop} (h : w.Cyclic a U)
    (block : ∀ X, w.Block a X → motive X)
    (append : ∀ X Y, w.Cyclic a X → w.Cyclic a Y → motive X → motive Y → motive (X ++ Y)) :
    motive U := by
  obtain ⟨L, rfl, h⟩ := h
  induction L with
  | nil => exact block [] (Or.inl (by simp [Excursion.Word.Upper, Excursion.Word.Depth]))
  | cons X L ih =>
    obtain ⟨h, k⟩ := List.forall_mem_cons.mp h
    exact append _ _ (Block.cyclic h) ⟨_, rfl, k⟩ (block X h) (ih k)

lemma back (h : w.Cyclic a U) : w.Cyclic a U.back := by
  refine induction h ?_ ?_
  · rintro X (hx | ⟨Y, Z, hy, hz, rfl | rfl⟩)
    · exact shallow (Depth.back hx)
    · exact Block.cyclic (Or.inr ⟨Y, Z, hy, hz, .inr rfl⟩)
    · rw [back_back]; exact ring hy hz
  · intros; rw [back_append]; exact append ‹_› ‹_›

lemma map (h : w.Cyclic a U)
    {F : Excursion.Word Excursion.Spot → Excursion.Word Excursion.Spot} (hf : Hom F)
    (upper : ∀ X : Excursion.Word Excursion.Spot, X.Upper (w.d * a) → (F X).Upper (w.d * b))
    (lower : ∀ X : Excursion.Word Excursion.Spot, X.Lower (w.d * a) → (F X).Lower (w.d * b))
    (comm : ∀ X i, F (Weft.spin w a i X) = (Weft.spin w) b i (F X)) : w.Cyclic b (F U) := by
  have onRing {X Y : Excursion.Word Excursion.Spot}
    (hx : X.Lower (w.d * a)) (hy : Y.Lower (w.d * a)) :
      w.Cyclic b (F (w.ring a X Y false)) := by
    simp only [ring_eq, hf.word, comm]
    exact ring (lower _ hx) (lower _ hy)
  refine induction h ?_ ?_
  · rintro X (hx | ⟨Y, Z, hy, hz, rfl | rfl⟩)
    · exact shallow (upper _ hx)
    · exact onRing hy hz
    · rw [hf.back]; exact Cyclic.back (onRing hy hz)
  · intros; rw [hf.append]; exact append ‹_› ‹_›

lemma twist (h : w.Cyclic a U) (δ) : w.Cyclic a (U.twist δ) := by
  refine Cyclic.map h (twist_hom _) (fun _ k => Depth.twist k _) (fun _ k => Depth.twist k _) ?_
  intros
  rw [spin, twist_twist, twist_twist, add_comm]

lemma dil (h : w.Cyclic a U) (d) : w.Cyclic a (U.dil d) :=
  Cyclic.map h (dil_hom _) (fun _ k => Depth.dil k _) (fun _ k => Depth.dil k _)
    fun _ _ => ((spin_hom ..).dil ..).symm

lemma prepend (h : w.Cyclic a U) {p : List Ang} {j} (hlen : p.length = w.d * j) :
    w.Cyclic (j + a) (U.prepend p) := by
  refine Cyclic.map h (prepend_hom _) ?_ ?_ (fun _ _ => prepend_spin hlen ..)
  · intro X k
    refine k.prepend (q := (· < _)) _ ?_
    simp [hlen, Nat.mul_add]
  · intro X k
    refine k.prepend (q := (_ ≤ ·)) _ ?_
    simp [hlen, Nat.mul_add]

lemma signed (h : w.Cyclic a U) (d) : w.Cyclic a (U.signed d) := by
  unfold Excursion.Word.signed
  split_ifs
  · exact nil
  · exact Cyclic.dil h _
  · exact Cyclic.dil (Cyclic.back h) _

lemma flatMap (L : List α) {f : α → Excursion.Word Excursion.Spot} (h : ∀ x, w.Cyclic a (f x)) :
    w.Cyclic a (L.flatMap f) := by
  induction L with
  | nil => exact nil
  | cons x L ih => exact Cyclic.append (h x) ih

lemma subst (P : Excursion.Word α)
    {f : α → Excursion.Word Excursion.Spot} (h : ∀ x, w.Cyclic a (f x)) :
    w.Cyclic a (P.subst f) :=
  flatMap _ (fun e => Cyclic.signed (h e.atom) e.dur)

lemma repeatN (h : w.Cyclic a U) (n) : w.Cyclic a (U.repeatN n) := by
  induction n with
  | zero => exact nil
  | succ n ih => rw [repeatN_add, repeatN_one]; exact Cyclic.append ih h

lemma wrap_zero (t) : w.Cyclic 0 (w.wrap t U false) :=
  ring (by simp [Excursion.Word.Lower, Excursion.Word.Depth])
    (by simp [Excursion.Word.Lower, Excursion.Word.Depth])

lemma wrap (h : w.Cyclic a U) (t) : w.Cyclic (a + 1) (w.wrap t U false) := by
  have le : w.d ≤ w.d * (a + 1) := by rw [Nat.mul_succ]; exact Nat.le_add_left ..
  have d := shallow (Upper.mono (Weft.upper_down w t) le)
  have u := shallow (Upper.mono (Weft.upper_up w t) le)
  rw [wrap_eq]
  refine flatMap _ (fun trip => Cyclic.append
    (Cyclic.signed (Cyclic.twist d _) _) (append ?_ (Cyclic.twist u _)))
  rw [Nat.add_comm a]
  exact Cyclic.prepend h (by simp [length_stem])

/-- Automatic at the levels added by wrapping, otherwise inherited from the child. -/
lemma tower (l t) (h : l ≤ a → w.Cyclic (a - l) U) :
    w.Cyclic a (w.tower t U l) := by
  induction l generalizing a with
  | zero => exact h (Nat.zero_le _)
  | succ l ih =>
    cases a with
    | zero => exact wrap_zero t
    | succ a =>
      refine Cyclic.wrap (ih (fun le => ?_)) t
      simpa using h (Nat.succ_le_succ le)

/-- Cutting the word just before a shallow event preserves cyclicity:
this doesn't cut any of the rotation blocks at the level in question. -/
lemma take (h : w.Cyclic a U) (i : ℕ) (hi : i < U.length)
    (hd : U[i].atom.depth < w.d * a) : w.Cyclic a (U.take i) := by
  revert i
  refine induction h ?_ ?_
  · intro X hx i hi hd
    have notLow (k : X.Lower (w.d * a)) := (k _ (List.getElem_mem hi)).not_gt hd
    rcases hx with hx | ⟨Y, Z, hy, hz, rfl | rfl⟩
    · exact shallow (fun e he => hx _ (List.mem_of_mem_take he))
    · exact (notLow (Depth.ring (h := hy) _ hz _ _)).elim
    · exact (notLow (Depth.back (Depth.ring (h := hy) _ hz _ _))).elim
  · intro X Y hx _ ih jh i hi hd
    rcases lt_or_ge i X.length with hlt | hle
    · rw [List.getElem_append_left hlt] at hd
      rw [List.take_append_of_le_length hlt.le]
      exact ih _ _ hd
    · rw [List.getElem_append_right hle] at hd
      rw [List.take_append, List.take_of_length_le hle]
      exact Cyclic.append hx (jh _ _ hd)

end Cyclic

namespace Sym

lemma nil : w.Sym [] := fun _ => Cyclic.nil

lemma append (h : w.Sym U) (k : w.Sym V) : w.Sym (U ++ V) :=
  fun a => Cyclic.append (h a) (k a)

lemma sky (h : w.Sym U) (l) : w.Sym (w.sky U l) :=
  fun _ => Cyclic.tower _ _ (fun _ => h _)

lemma series (h : w.Sym U) (P l) : w.Sym (w.series U P l) :=
  fun _ => Cyclic.subst P (fun _ => sky h _ _)

lemma seriesGap (h : w.Sym U) (P l f k g) (ha : a < f ∨ f + g ≤ a) :
    w.Cyclic a (w.seriesGap U P l f k g) := by
  refine Cyclic.subst P (fun s => Cyclic.tower _ _ (fun le => ?_))
  -- Outside the shallow wrapping (levels < f); now pass through the gap.
  rw [show a - f = g + (a - f - g) by omega]
  apply Cyclic.prepend _ (by simp)
  exact Cyclic.repeatN (Cyclic.tower _ _ (fun _ => h _)) _

end Sym
end Weft
end Cyclic

/-! ## Muting and compressing -/

namespace Word
open Excursion.Gap

variable {α : Type}

lemma repeatN_mul_eq (W : Excursion.Word α) (m n) : W.repeatN (m * n) = (W.repeatN m).repeatN n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.mul_succ, repeatN_add, repeatN_one, ih]

lemma mute_hom (lo hi) : Hom (Excursion.Word.mute · lo hi) where
  nil := rfl
  append X Y := by simp [Excursion.Word.mute, recolor_append]
  back X := by rw [Excursion.Word.mute, Excursion.Word.back, List.filter_reverse,
    List.filter_map, Excursion.Word.mute, ← recolor_back]; rfl
  dil X d := by rw [Excursion.Word.mute, Excursion.Word.dil,
    List.filter_map, Excursion.Word.mute, ← recolor_dil]; rfl

variable {U : Excursion.Word Excursion.Spot} {lo hi : ℕ}

lemma mute_of_kept (h : ∀ e ∈ U, ∀ i ≤ e.atom.depth, keep lo hi i = true) :
    U.mute lo hi = U := by
  rw [Excursion.Word.mute, List.filter_eq_self.mpr (fun e he => h e he _ le_rfl)]
  refine Word.recolor_self U (fun e he => ?_)
  exact (e.atom.alter_congr (g := fun _ => id)
    (fun i le => by funext x; simp [angle, h e he i le])).trans e.atom.alter_id

lemma mute_below (h : U.Upper lo) (hi) : U.mute lo hi = U :=
  mute_of_kept (fun e he _ le => by simp [keep, le.trans_lt (h e he)])

lemma mute_above (h : U.Upper hi) : U.mute 0 hi = [] := by
  rw [Excursion.Word.mute, List.filter_eq_nil_iff.mpr ?_, recolor_nil]
  intro e he
  simp [keep, h e he]

/-- Pass muting through a stem: adjust the muted interval and clear the corresponding
angles of the stem. -/
lemma mute_prepend (U : Excursion.Word Excursion.Spot) (p lo hi) :
    (U.prepend p).mute lo hi =
      (U.mute (lo - p.length) (hi - p.length)).prepend (p.mapIdx (angle lo hi)) := by
  have keep_eq (i) : keep lo hi (p.length + i) = keep (lo - p.length) (hi - p.length) i := by
    rw [Bool.eq_iff_iff]
    simp [keep]
    omega
  have angle_eq (i) : angle lo hi (p.length + i) = angle (lo - p.length) (hi - p.length) i := by
    funext x
    simp [angle, keep_eq]
  simp only [Excursion.Word.prepend, Excursion.Word.mute,
    Excursion.Word.recolor, List.filter_map, List.map_map, Function.comp_def,
    Excursion.Evt.recolor, Excursion.Spot.depth_prepend,
      Excursion.Spot.alter_prepend, angle_eq, keep_eq]

end Word

namespace Weft
open Word Excursion.Gap

variable (w : Excursion.Weft)

lemma mute_wrap (t U lo hi) :
    (w.wrap t U false).mute (lo + w.d) (hi + w.d) = w.wrap t (U.mute lo hi) false := by
  have map (i) : (Weft.stem w i).mapIdx (angle (lo + w.d) (hi + w.d)) = (Weft.stem w) i := by
    refine List.ext_getElem (by simp) ?_
    intro j h k
    rw [List.getElem_mapIdx]
    have : j < lo + w.d := by rw [length_stem] at k; omega
    simp [angle, keep, this]
  have fixed {X : Excursion.Word Excursion.Spot} (i) (h : X.Upper w.d) :
      (Weft.spin w 0 i X).mute (lo + w.d) (hi + w.d) = (Weft.spin w) 0 i X :=
    mute_below (Depth.twist (Upper.mono h (Nat.le_add_left ..)) _) _
  simp only [wrap_eq, (mute_hom ..).word, (mute_hom ..).append,
    fixed _ (upper_down w t), fixed _ (upper_up w t), mute_prepend, map, length_stem,
    Nat.add_sub_cancel]

/-- First chunk muted: all traversals through it are gone, and each copy of the child
now descends through the same zero stem, so we just count trips. -/
lemma mute_wrap_drop (t U hi) :
    (w.wrap t U false).mute 0 (hi + w.d) =
      ((U.mute 0 hi).prepend (List.replicate w.d 0)).repeatN w.scheme.count := by
  have map (i) : (Weft.stem w i).mapIdx (angle 0 (hi + w.d)) = List.replicate w.d 0 := by
    refine List.ext_getElem (by simp [length_stem]) ?_
    intro j h k
    have : ¬ hi + w.d ≤ j := by rw [List.length_replicate] at k; omega
    simp [angle, keep, this]
  have kill {X : Excursion.Word Excursion.Spot} (i) (h : X.Upper w.d) :
      (Weft.spin w 0 i X).mute 0 (hi + w.d) = [] :=
    mute_above (Depth.twist (Upper.mono h (Nat.le_add_left ..)) _)
  simp only [wrap_eq, (mute_hom ..).word, (mute_hom ..).append,
    kill _ (upper_down w t), kill _ (upper_up w t), List.append_nil,
    mute_prepend, map, length_stem, Nat.add_sub_cancel, Nat.zero_sub]
  have empty (d) : Excursion.Word.signed ([] : Excursion.Word Excursion.Spot) d = [] := by
    unfold Excursion.Word.signed
    split_ifs <;> rfl
  simp only [Excursion.Scheme.word, Excursion.Trip.word,
    empty, List.nil_append, List.flatMap, List.map_const',
    Scheme.length_trips, Excursion.Word.repeatN]

lemma mute_tower (t U f hi) :
    (w.tower t U f).mute (w.d * f) (hi + w.d * f) = w.tower t (U.mute 0 hi) f := by
  induction f with
  | zero => simp [Excursion.Weft.tower]
  | succ f ih => rw [Nat.mul_succ, ← Nat.add_assoc,
    Excursion.Weft.tower, mute_wrap, ih, Excursion.Weft.tower]

lemma mute_tower_drop (t U g) :
    (w.tower t U g).mute 0 (w.d * g) =
      (U.repeatN (w.scheme.count ^ g)).prepend (List.replicate (w.d * g) 0) := by
  induction g with
  | zero =>
    rw [Nat.mul_zero, Excursion.Weft.tower, pow_zero, repeatN_one, List.replicate_zero, prepend_nil]
    exact mute_of_kept (by simp [keep])
  | succ g ih =>
    rw [Excursion.Weft.tower, Nat.mul_succ, mute_wrap_drop, ih, prepend_prepend, ← List.replicate_add,
      Nat.add_comm w.d, pow_succ, repeatN_mul_eq, (prepend_hom _).repeatN _ w.scheme.count]

lemma tower_add (t U m n) :
    w.tower t U (m + n) = w.tower t (w.tower t U m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun X => w.wrap t X false) ih

lemma mute_sky (U g) {l f} (hf : f ≤ l) :
    (w.sky U (l + g)).mute (w.d * f) (w.d * (f + g)) =
      w.skyGap U l f (w.scheme.count ^ g) g := by
  unfold Excursion.Weft.sky Excursion.Weft.skyGap
  generalize w.clock (l + g) = t
  rw [show l + g = l - f + g + f by omega, Nat.add_comm f g, Nat.mul_add, tower_add,
    tower_add _ _ _ _ g, mute_tower, mute_tower_drop]

/-- Muting really yields this family, at the repetition count exponential in gap length. -/
lemma mute_series (U P g) {l f} (hf : f ≤ l) :
    (w.series U P (l + g)).mute (w.d * f) (w.d * (f + g)) =
      w.seriesGap U P l f (w.scheme.count ^ g) g := by
  rw [Excursion.Weft.series, Excursion.Weft.seriesGap, (mute_hom ..).subst]
  refine congrArg (Excursion.Word.subst P) (funext fun s => ?_)
  rw [add_right_comm l]
  exact Weft.mute_sky w _ _ (hf.trans (Nat.le_add_right ..))

end Weft

/-! ## Families in the two parameters -/

namespace Gap
open Word

variable {α : Type}

/-- Common closure rules for our two kinds of one-parameter templates. -/
structure Closed (p : (ℕ → Excursion.Word Excursion.Spot) → Prop) : Prop where
  nil : p (fun _ => [])
  append {U V} : p U → p V → p (fun n => U n ++ V n)
  back {U} : p U → p (fun n => (U n).back)
  dil {U} : p U → ∀ d, p (fun n => (U n).dil d)

namespace Closed

variable {p : (ℕ → Excursion.Word Excursion.Spot) → Prop} (c : Closed p)
include c

lemma signed {U} (h : p U) (d) : p (fun n => (U n).signed d) := by
  unfold Excursion.Word.signed
  split_ifs
  · exact c.nil
  · exact c.dil h _
  · exact c.dil (c.back h) _

lemma flatMap (L : List α) {U : ℕ → α → Excursion.Word Excursion.Spot} (h : ∀ x, p (fun n => U n x)) :
    p (fun n => L.flatMap (U n)) := by
  induction L with
  | nil => exact c.nil
  | cons x L ih => exact c.append (h _) ih

lemma subst (P : Excursion.Word α) {U : ℕ → α → Excursion.Word Excursion.Spot}
    (h : ∀ x, p (fun n => U n x)) :
    p (fun n => P.subst (U n)) :=
  c.flatMap _ (fun e => c.signed (h _) e.dur)

lemma repeatN {U} (h : p U) (k) : p (fun n => (U n).repeatN k) := by
  induction k with
  | zero => exact c.nil
  | succ k ih => simp only [repeatN_add, repeatN_one]; exact c.append ih h

lemma wrap {w : Excursion.Weft} {U : ℕ → Excursion.Word Excursion.Spot} {t : ℕ → ℝ}
    (d : ∀ i, p (fun n => Weft.spin w 0 i (w.down (t n))))
    (u : ∀ i, p (fun n => Weft.spin w 0 i (w.up (t n))))
    (h : ∀ i, p (fun n => (U n).prepend (Weft.stem w i))) :
    p (fun n => w.wrap (t n) (U n) false) := by
  simp only [Weft.wrap_eq]
  exact c.flatMap _ (fun r => c.append (c.signed (d _) _) (c.append (h _) (u _)))

end Closed

/-! Gap length fixed; vary repetitions. Need one ambient list of words, with
flags marking where to repeat. -/

def Echo (W : ℕ → Excursion.Word α) : Prop := ∃ L, W = Excursion.Gap.play L

namespace Echo

lemma fixed (U : Excursion.Word α) : Echo (fun _ => U) :=
  ⟨[(U, false)], funext fun k => by simp [Excursion.Gap.play]⟩

lemma repeated (U : Excursion.Word α) : Echo (fun k => U.repeatN k) :=
  ⟨[(U, true)], funext fun k => by simp [Excursion.Gap.play]⟩

lemma append {U V : ℕ → Excursion.Word α} (h : Echo U) (k : Echo V) :
    Echo (fun n => U n ++ V n) := by
  obtain ⟨L, rfl⟩ := h
  obtain ⟨M, rfl⟩ := k
  exact ⟨L ++ M, funext fun n => by simp [Excursion.Gap.play]⟩

@[elab_as_elim]
lemma induction {p : (ℕ → Excursion.Word α) → Prop} {U} (h : Echo U)
    (fixed : ∀ W, p (fun _ => W)) (rep : ∀ W, p (fun n => Excursion.Word.repeatN W n))
    (append : ∀ X Y, p X → p Y → p (fun n => X n ++ Y n)) : p U := by
  obtain ⟨L, rfl⟩ := h
  induction L with
  | nil => exact fixed []
  | cons x L ih =>
    rcases x with ⟨X, _ | _⟩
    · exact append _ _ (fixed X) ih
    · exact append _ _ (rep X) ih

lemma map {U} (h : Echo U) {F : Excursion.Word α → Excursion.Word α} (hf : Hom F) :
    Echo (fun n => F (U n)) := by
  refine induction h (fun _ => fixed _) ?_ ?_
  · intro W; simp only [hf.repeatN]; exact repeated _
  · intro X Y hx hy; simp only [hf.append]; exact hx.append hy

lemma closed : Closed Echo where
  nil := fixed _
  append := Echo.append
  back h := by
    refine induction h (fun _ => fixed _) ?_ ?_
    · intro W
      have eq (k) : (W.repeatN k).back = W.back.repeatN k := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [repeatN_add, repeatN_one, back_append, ih, Nat.add_comm k, repeatN_add, repeatN_one]
      simp only [eq]
      exact repeated _
    · intro X Y hx hy; simp only [back_append]; exact hy.append hx
  dil h d := h.map (dil_hom d)

lemma tower (w : Excursion.Weft) {U} (h : Echo U) (t l) : Echo (fun k => w.tower t (U k) l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    exact closed.wrap (fun _ => fixed _) (fun _ => fixed _) (fun _ => ih.map (prepend_hom _))

lemma seriesGap (w : Excursion.Weft) (U P l f g) : Echo (fun k => w.seriesGap U P l f k g) :=
  closed.subst P (fun _ => tower _ ((repeated _).map (prepend_hom _)) _ _)

end Echo

/-! Fix repetitions and vary gap length. We build the template in parallel
with the family, with a general rule for changing addresses. Under the
gap we use the identity rule until the insertion point itself. -/

/-- Single template witnesses variation with gap length `g` only through the times
(tagged events have their duration scaled by `clock g`) and through the given
address rule; all events shallower than b are tagged. -/
def Family (w : Excursion.Weft) (b : ℕ) (A : ℕ → Excursion.Spot → Excursion.Spot)
    (U : ℕ → Excursion.Word Excursion.Spot) : Prop :=
  ∃ X : Excursion.Word (Excursion.Spot × Bool),
    (∀ e ∈ X, e.atom.1.depth < b → e.atom.2 = true) ∧
    (∀ g, U g = X.map (Excursion.Gap.stamp (A g) (w.clock g)))

namespace Family

variable {w : Excursion.Weft} {b c : ℕ} {A B : ℕ → Excursion.Spot → Excursion.Spot}

lemma closed : Closed (Family w b A) where
  nil := ⟨[], by simp, fun _ => rfl⟩
  append := by
    rintro U V ⟨X, hx, eq⟩ ⟨Y, hy, eq'⟩
    exact ⟨X ++ Y, fun e he => (List.mem_append.mp he).elim (hx e) (hy e), by simp [eq, eq']⟩
  back := by
    rintro U ⟨X, hx, eq⟩
    refine ⟨X.back, by simpa [Excursion.Word.back], fun g => ?_⟩
    simp only [eq, Excursion.Word.back, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left (fun e _ => Excursion.Evt.ext rfl ?_))
    cases hb : e.atom.2 <;> simp [Excursion.Gap.stamp, hb]
  dil := by
    rintro U ⟨X, hx, eq⟩ d
    refine ⟨X.dil d, by simpa [Excursion.Word.dil], fun g => ?_⟩
    simp only [eq, Excursion.Word.dil, List.map_map]
    refine List.map_congr_left (fun e _ => Excursion.Evt.ext rfl ?_)
    cases hb : e.atom.2 <;> simp [Excursion.Gap.stamp, hb, mul_left_comm]

lemma fixed (U) : Family w 0 (fun _ => id) (fun _ => U) := by
  refine ⟨U.recolor (·, false), by simp, fun _ => ?_⟩
  rw [Excursion.Word.recolor, List.map_map]
  exact (List.map_id U).symm

lemma timed (id : ∀ g (s : Excursion.Spot), s.depth < w.d → A g s = s)
    {X : Excursion.Word Excursion.Spot} (hu : X.Upper w.d) :
    Family w b A (fun g => X.dil (w.clock g)) := by
  refine ⟨X.recolor (·, true), by simp [Excursion.Word.recolor], fun g => ?_⟩
  rw [Excursion.Word.recolor, List.map_map]
  exact List.map_congr_left (fun e he => Excursion.Evt.ext (id g _ (hu e he)).symm rfl)

/-- Wrap; final address change is trivial on the first chunk,
on the rest it commutes past that chunk. -/
lemma wrap {U} (h : Family w b A U)
    (id : ∀ g (s : Excursion.Spot), s.depth < w.d → B g s = s)
    (comm : ∀ g (p : List Ang), p.length = w.d → ∀ s,
      B g (s.prepend p) = (A g s).prepend p)
    (bound : c ≤ w.d + b) (l) :
    Family w c B (fun g => w.wrap (w.clock (l + g)) (U g) false) := by
  have clk (g) : w.clock (l + g) = w.clock g * w.clock l := by
    rw [Nat.add_comm]
    exact pow_add ..
  have d (g) : w.down (w.clock (l + g)) = (w.down (w.clock l)).dil (w.clock g) := by
    rw [clk, Excursion.Word.dil, Excursion.Weft.down, Excursion.Weft.down, List.map_map]; rfl
  have u (g) : w.up (w.clock (l + g)) = (w.up (w.clock l)).dil (w.clock g) := by
    rw [clk, Excursion.Word.dil, Excursion.Weft.up, Excursion.Weft.up, List.map_map]; rfl
  refine closed.wrap ?_ ?_ ?_
  · intro i; simp only [d, (Weft.spin_hom ..).dil]
    exact timed id (Depth.twist (Weft.upper_down w _) _)
  · intro i; simp only [u, (Weft.spin_hom ..).dil]
    exact timed id (Depth.twist (Weft.upper_up w _) _)
  · intro i
    obtain ⟨X, hx, eq⟩ := h
    refine ⟨X.recolor (fun x => (x.1.prepend (Weft.stem w i), x.2)), ?_, fun g => ?_⟩
    · simp only [Excursion.Word.recolor, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Evt.recolor_atom, Excursion.Spot.depth_prepend, Weft.length_stem]
      exact fun e he lt => hx e he (Nat.lt_of_add_lt_add_left (lt.trans_le bound))
    · simp only [eq, Excursion.Word.prepend, Excursion.Word.recolor, List.map_map]
      exact List.map_congr_left
        (fun _ _ => Excursion.Evt.ext (comm _ _ (Weft.length_stem w i) _).symm rfl)

lemma deep (X l m) :
    Family w 0 (fun _ => id) (fun g => w.tower (w.clock (l + g)) X m) := by
  induction m with
  | zero => exact fixed _
  | succ m ih =>
    exact ih.wrap (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (Nat.zero_le _) l

lemma insert_zero (n) (s : Excursion.Spot) :
    Excursion.Gap.insert 0 n s = s.prepend (List.replicate n 0) := by
  simp [Excursion.Gap.insert, Excursion.Spot.prepend]

lemma insert_shift (p : List Ang) (m n) (s : Excursion.Spot) :
    Excursion.Gap.insert (p.length + m) n (s.prepend p) = (Excursion.Gap.insert m n s).prepend p := by
  simp only [Excursion.Gap.insert, Excursion.Spot.depth_prepend, Nat.add_le_add_iff_left]
  split
  · simp [Excursion.Spot.prepend, List.take_append]
  · rfl

lemma shallow {U} (h : Family w 0 (fun _ => id) U) (l f) :
    Family w (w.d * f) (fun g => Excursion.Gap.insert (w.d * f) (w.d * g))
      (fun g => w.tower (w.clock (l + g)) ((U g).prepend (List.replicate (w.d * g) 0)) f) := by
  induction f with
  | zero =>
    obtain ⟨X, hx, eq⟩ := h
    rw [Nat.mul_zero]
    refine ⟨X, hx, fun g => ?_⟩
    simp only [Excursion.Weft.tower]
    rw [eq, Excursion.Word.prepend, Excursion.Word.recolor, List.map_map]
    exact List.map_congr_left (fun _ _ => Excursion.Evt.ext (insert_zero _ _).symm rfl)
  | succ f ih =>
    rw [Nat.mul_succ, Nat.add_comm (_ * f)]
    refine ih.wrap ?_ ?_ le_rfl l
    · intro g s lt
      exact ite_eq_right (by omega)
    · intro g p len s
      exact len ▸ insert_shift ..

lemma adapted (w : Excursion.Weft) (X P l f k) :
    Family w (w.d * f) (fun g => Excursion.Gap.insert (w.d * f) (w.d * g))
      (w.seriesGap X P l f k) := by
  refine closed.subst P (fun s => ?_)
  exact (closed.repeatN (deep _ _ _) k).shallow _ f

end Family
end Gap
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
