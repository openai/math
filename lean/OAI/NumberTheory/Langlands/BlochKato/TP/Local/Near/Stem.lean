module

import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Float
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Twin

/-!
# Pin-rooted slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y z : ℕ}
variable {c d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {R : Type} [Ring R] {F : Fabric R (Paint K)}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

/-- A slot that is saturated by inserting the root pole. -/
structure Stem (x : ℕ) (T : Finset ℕ) (C : Set (Paint K)) : Prop where
  mem : x ∈ T
  full {P : Pole K} : 0 ≤ P → Full T (insert (mark x P) C)
  open_tip (c : Paint K) : c ∈ C → c.1 x = 0

lemma Stem.nil (x : ℕ) : Stem x {x} (∅ : Set (Paint K)) where
  mem := by simp
  full h := by simpa using (Spindle.tag (a := shortRoad K) x h)
  open_tip _ := by simp

lemma Leaf.absent (h : Leaf T y c t) (hx : x ∈ T) : c.1 x = 0 := by
  cases h with
  | pole hy => simp [(ne_of_mem_of_not_mem hx hy).symm]
  | edge => simp

lemma Stem.leaf (g : Stem x T C) (h : Leaf T y c t) :
    Stem x (insert y T) (insert c C) where
  mem := Finset.mem_insert_of_mem g.mem
  full hP := by rw [Set.insert_comm]; exact h.full (g.full hP)
  open_tip _ e := e.elim (fun e => e ▸ h.absent g.mem) (g.open_tip _)


lemma Leaf.timer (hy : y ∉ T) (nn : 0 ≤ t) :
    Leaf T y (τ y t) (t * Real.log p) := by
  rw [timer_apply,tack_eq,← Spot.tick_top_width, ← Pole.width_pin (K := K)]
  exact .pole hy _ (by simpa using map_nonneg (Spot.tick (⊤ : Spot p)) nn)

lemma Internal.timer (hx : x ∈ T) : Internal S T (τ x t) := .mark hx _

namespace Stem
variable (g : Stem x T C) (w : Weave S F)
include g

lemma full_timer (nn : 0 ≤ t) : Full T (insert (τ x t) C) :=
  g.full (mark_nonneg.mp (map_nonneg (τ x) nn))

include w

lemma monic {P : Pole K} (nn : 0 ≤ P) : F.Monic C (mark x P) := by
  by_cases z : P = 0
  · rw [z,map_zero,F.monic_iff le_rfl]
    exact fun d => by rw [sub_zero]; exact inf_le_right
  apply (w.loom.reg (g.full nn).forest).monic
  intro e
  simpa [z] using g.open_tip _ e

lemma reg : F.RadReg (τ x) C := by
  rw [Fabric.radReg_iff]
  intro t nn
  exact g.monic w (mark_nonneg.mp (map_nonneg (τ x) nn))

lemma front : Front F (τ x) [τ x] C := .unary (g.reg w)

lemma clean (f : Float S T d) : Clean F (τ x) C d :=
  fun _ _ nn _ => w.upper (g.full_timer nn)
    (f.sub (.timer g.mem)) _ (by decide)


lemma van (f : Float S T d) : (F.cap [τ x] C d).Van 1 :=
  (g.clean w f).cap (g.reg w)

lemma short (h : Leaf T y c t) (f : Float S T (d-c)) :
    SES (Γ (F.capUp [τ x] C (sub_le_self d h.nonneg)))
      (Γ (F.capRes [τ x] (Set.subset_insert c C) d)) :=
  (DC.Short.ofSES (F.capSucc [τ x] (fun _ nn => w.monic h (g.full_timer nn)) d)).ses_cycles
    0 (g.van w f)

/-- Critical spectator -/
lemma activate (h : Leaf T y c t) (f : Float S T d) (fee : S.bed.w d y = t)
    {B} (sub : C ⊆ B) (eq : B = insert c C) :
    Bijective (Γ (F.capRes [τ x] sub d)) := by
  subst B
  refine ⟨fun u v e => Subtype.ext (F.cap_ext _ _ _ (fun a nn => ?_)),
    (g.short w h (f.sub_leaf h fee.ge)).surj⟩
  have iso := w.activate h (g.full_timer nn) f fee (panes_mono [τ x] sub a)
    (Set.insert_comm _ _ _)
  let π := Γ (F.capEval [τ x] C d a nn)
  suffices π u = π v from congrArg Subtype.val this
  apply iso.1
  ext
  change (F.res (panes_mono [τ x] sub a) _).f ((F.capEval [τ x] C d _ nn).f u) =
    (F.res (panes_mono [τ x] sub a) _).f ((F.capEval [τ x] C d _ nn).f v)
  rw [← F.capEval_res _ sub, ← F.capEval_res _ sub]
  exact congrArg _ (congrArg Subtype.val e)


end Stem

namespace Weave
variable (w : Weave S F)
variable {L : List (ℝ →+o Paint K)}
include w

lemma nudgeCap (n : Nudge y d c)
    (h : ∀ t, 0 ≤ t → ∃ u, 0 ≤ u ∧ F.Guard (panes L C t) (τ y u)) :
    Bijective (Γ (F.capUp L C n.le)) := by
  apply cycles_bij
  let P := F.capUpBy L C n.le
  have iso t ht : Bijective (P.stage t ht).f := by
    obtain ⟨_,_,guard⟩ := h t ht
    exact w.nudge n _ guard
  have inj := P.proInj (fun t ht => (iso t ht).1)
  exact ⟨P.inj inj,fun z => P.image inj z (fun t ht => (iso t ht).2 _)⟩

lemma nudgeOne (n : Nudge y d c) (co : F.CoTimer (τ x) (τ y) C) :
    Bijective (Γ (F.capUp [τ x] C n.le)) :=
  w.nudgeCap n co

lemma nudgeLeg (n : Nudge y d c) (hy : τ y ∈ L) :
    Bijective (Γ (F.capUp L C n.le)) :=
  w.nudgeCap n fun t ht => ⟨t,ht,F.guard_mem
    (by rw [mem_panes]; exact Or.inr ⟨_,hy,rfl⟩) (map_nonneg _ ht)⟩


end Weave

/-! ## Two axes -/

lemma Stem.leaf_one (h : Leaf {x} y c t) : Stem x {x,y} {c} := by
  rw [Finset.pair_comm]
  simpa using (Stem.nil x).leaf h

lemma Leaf.second (ne : x ≠ y) (nn : 0 ≤ t) :
    Leaf {x} y (τ y t) (t * Real.log p) :=
  .timer (by simpa using ne.symm) nn

lemma Leaf.seam_one (ne : x ≠ y) {E : Seam K} (nn : 0 ≤ E) (cp : HasCompactSupport E) :
    Leaf {x} y (seam x y E) E.flip.mass :=
  .edge (by simpa using ne.symm) (by simp) E nn cp

lemma Float.flip (f : Float S {x,y} d) : Float S {y,x} d :=
  Finset.pair_comm x y ▸ f

namespace Weave
variable (w : Weave S F) {L : List (ℝ →+o Paint K)}
include w

lemma twin (ne : x ≠ y) : Twin F (τ x) (τ y) where
  reg _ nn := (Stem.leaf_one (.second ne nn)).reg w
  reg' _ nn := (Stem.leaf_one (.second ne.symm nn)).reg w

lemma van (ne : x ≠ y) (plan : Plan (τ x) (τ y) L) (f : Float S {x,y} d) :
    (F.cap L ∅ d).Van 1 :=
  (w.twin ne).van plan
    (fun _ hn => (Stem.leaf_one (.second ne hn)).clean w f)
    (fun _ hn => (Stem.leaf_one (.second ne.symm hn)).clean w f.flip)


lemma pay (h : Leaf {x} y c t) (co : F.CoTimer (τ x) (τ y) {c}) :
    Pay F (τ x) (τ y) c where
  co := co
  monic _ nn := by simpa using w.monic h ((Stem.nil x).full_timer nn)

end Weave

lemma Leaf.internal (h : Leaf T y c t) : Internal S (insert y T) c where
  skirts := h.skirts.mono (Finset.subset_insert _ _)
  shift i hi := by
    simp only [Finset.mem_insert, not_or] at hi
    rw [h.shift _ hi.2, ite_eq_right (Ne.symm hi.1)]

lemma Leaf.inside (h : Leaf {x} y c t) : Internal S {x,y} c :=
  Finset.pair_comm y x ▸ h.internal

lemma Weave.pay_surj (w : Weave S F) {L}
    (plan : Plan (τ x) (τ y) L)
    (h : Leaf {x} y c t) (q : Pay F (τ x) (τ y) c)
    (f : Float S {x,y} d) :
    Surjective (Γ (q.edge (d := d) plan).map) :=
  (q.sections plan (sub_le_self d q.nn)
    (w.van (by simpa [eq_comm] using h.fresh) plan (f.sub h.inside))).surj

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
