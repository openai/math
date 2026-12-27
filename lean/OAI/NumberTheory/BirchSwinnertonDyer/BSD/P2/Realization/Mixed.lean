module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Commute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Nested
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained

/-!
# Proof of mixed rank comparison
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P3 Jets P4 Masks Splice SharedCat Filter

variable (R : Realization) [R.World] (x : ℝ) (n : ℕ) [NeZero n] (s t : PencilSlot)
variable {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J]
variable {A : Table s.P s.a I} {B : Table s.P s.a I'}
variable {EA : I → Table t.P t.a J} {EB : I' → Table t.P t.a J}
variable {v : Place ℚ}

private lemma plates (P : Program Bool) {E : I → Table (P.P true) (P.a true) J}
    (h : ∀ i, (E i).Valid) :
    ∀ᶠ F in atTop, ∃ Y : I → Plate P F true J, E = fun i => (Y i).toTable := by
  filter_upwards [eventually_all.mpr fun i => Plate.eventually_plate P true (h i)] with F g
  choose Y eq using g
  exact ⟨Y,funext eq⟩

private lemma focus_strong (hs : s.P.Fit) (ht : t.P.Fit) (hne : s ≠ t)
    (ha : A.Valid) (hb : B.Valid) (ea : ∀ i, (EA i).Valid) (eb : ∀ i, (EB i).Valid)
    (U : Pane v) {y : PlaceOver v} {σ : Qbar →+* ℂ}
    (he : ∀ w, ‖σ w‖ = y.val.abs w) {sA sB d η}
    (m : A.Moves B atTop σ σ EA EB sA sB d η) :
    ∀ᶠ k in focus U y, let Z := sector U k.2
      (R.deckChart x n s hs A Z).Strong (R.deckChart x n s hs B Z)
        (fun i => R.deckChart x n t ht (EA i) Z)
        (fun i => R.deckChart x n t ht (EB i) Z) sA sB d η := by
  let D : Twin := ⟨s,t,hs,ht,hne⟩
  have l := focus_level U y
  filter_upwards [l.eventually (Plate.eventually_plate D.program false ha),
    l.eventually (Plate.eventually_plate D.program false hb),
    l.eventually (plates D.program ea), l.eventually (plates D.program eb),
    (focus_pt U y).eventually (m.near hs ht he)]
  rintro k ⟨P,rfl⟩ ⟨Q,rfl⟩ ⟨E,rfl⟩ ⟨F,rfl⟩ ⟨e,he,m⟩
  have tr := R.trained x n
  let W := tr.local D.program ((active U).places_below k.2.property)
  exact (P.pairing (P.reg tr) W).strong (Q.pairing (Q.reg tr) W)
    (fun i => (E i).pairing ((E i).reg tr) W) (fun i => (F i).pairing ((F i).reg tr) W)
    (P.positive _ _) (Q.positive _ _) (fun i => (E i).positive _ _) (fun i => (F i).positive _ _)
    (Twin.strong P Q E F (show (pt U k.2).val.res k.1 = k.2.val from mem U k.2) he m)

private lemma focus_nested (hs : s.P.Fit) (ht : t.P.Fit) (hne : s ≠ t)
    (U : Pane v) {y : PlaceOver v} {b c}
    (ha : A.FitsAt y.val b) (ea : ∀ i, (EA i).FitsAt y.val c) :
    ∀ᶠ k in focus U y, let Z := sector U k.2
      Nested (R.deckChart x n s hs A Z) (fun i => R.deckChart x n t ht (EA i) Z) b c
        (fun S => R.testCue x n (R.mask x s A S))
        (fun i S => R.testCue x n (R.mask x t (EA i) S)) := by
  filter_upwards [R.focus_production x n s hs U ha,
    eventually_all.mpr fun i => R.focus_production x n t ht U (ea i)] with k h g
  exact ⟨h,g,fun i j =>
    (R.mask_commute_aux x s t hs ht hne ha.1 (ea i).1 _ _).map (R.testCue x n)⟩

variable {S U : Pane v} {a : LocallyConstant (PlaceOver v) (R.Operator x)}
variable {p q : Pole}

public lemma mask_moves_aux (hs : s.P.Fit) (ht : t.P.Fit) (hne : s ≠ t)
    (hA : A.Admissible p) (hB : B.Admissible p)
    (hmove : S.CanMove (p+q) U) {E : Pole} (hE : 0 ≤ E)
    (h : ∀ y ∈ U.region,
      ∃ (σ : Qbar →+* ℂ) (EA : I → Table t.P t.a J) (EB : I' → Table t.P t.a J),
      ∃ sA sB η,
      (∀ w, ‖σ w‖ = y.val.abs w) ∧
      (∀ i, (EA i).FitsAt y.val (q y.lab)) ∧
      (∀ i, (EB i).FitsAt y.val (q y.lab)) ∧
      A.Moves B atTop σ σ EA EB sA sB (S.depth y.lab) η ∧
      a y = (∑ i, R.mask x s A {i} * R.mask x t (EA i) (sA i)) -
            (∑ i, R.mask x s B {i} * R.mask x t (EB i) (sB i)) ∧
      η * S.depth y.lab + (p y.lab + q y.lab) ≤ E y.lab) :
    S.Allows U a ∧ R.rankA.raw (S.transport U a).raw ≤ E.width / R.b := by
  have ha : S.Allows U a := by
    refine ⟨hmove.sub, fun y hy => ?_⟩
    obtain ⟨_,_,_,_,_,_,_,l,r,_,all,_⟩ := h y hy
    rw [all]
    refine Motion.AtFee.mono (.sub ?_ ?_) (hmove.le_room y hy)
    · exact .sum fun i _ => (R.mask_atFee_aux x s hs (hA.fitsAt _) _).mul
        (R.mask_atFee_aux x t ht (l i) _)
    · exact .sum fun i _ => (R.mask_atFee_aux x s hs (hB.fitsAt _) _).mul
        (R.mask_atFee_aux x t ht (r i) _)
  refine ⟨ha, R.rankA_transport x ha hmove hE ?_⟩
  intro n hn
  apply of_focus
  intro y hy
  obtain ⟨σ,EA,EB,sA,sB,η,he,l,r,m,all,le⟩ := h y hy
  filter_upwards [
    R.focus_nested x n s t hs ht hne U (hA.fitsAt _) l,
    R.focus_nested x n s t hs ht hne U (hB.fitsAt _) r,
    R.focus_strong x n s t hs ht hne hA.valid hB.valid
      (fun i => (l i).1) (fun i => (r i).1) U he m,
    focus_lc U y a, focus_val U y (p+q), focus_val U y S.depth, focus_val U y E]
    with i f g str ea ep ed ee
  rw [ea,all,ep,dep,ed,ee]
  simp only [map_sub,map_sum,map_mul]
  exact (Nested.thin f g (S.depth_nonneg _) str).mono le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
