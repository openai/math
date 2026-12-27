module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stile

/-! # Sharp recentering of step intervals -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rect.Backdrop

open Rec Shore Time P3.Stars

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {s t : Scene} (hs : Here C s.face) (ht : Here C t.face)
variable {u : Set (ℝ → ℝ)} {I J K : Slab} {a b : ℝ}

local notation "F" => cabinAQ C.R
private lemma focus_bound (w : Window) (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    tsupport (w.focus a ε : ℝ → ℝ) ⊆ Set.Icc (a - ε/2) (a + ε/2) :=
  closure_minimal (by
    intro y hy
    obtain ⟨l, r⟩ := abs_lt.mp (w.focus_pos he
      (lt_of_le_of_ne ((w.focus a ε).nonneg y) (Ne.symm hy)))
    constructor <;> linarith) isClosed_Icc

private lemma err_ball {x : ℝ → ℝ} {ε d : ℝ} (h : |d| < ε) :
    (fun i => if i = s.root then x i + d else x i) ∈ ball s.face x ε := by
  obtain ⟨l, r⟩ := abs_lt.mp h
  intro i _ j _
  dsimp only
  rw [abs_lt]
  split <;> split <;> constructor <;> linarith

private lemma focus_pass (h : Pass s t K I)
    (n : s.root ≠ t.root) (k : K ≤ ⟨I.lo-b,I.hi-a⟩)
    {x : ℝ → ℝ} {ε : ℝ} (he : 0 < ε)
    (sector : ∀ y ∈ ball t.face x ε, y s.root - y t.root ∈ Set.Icc a b) :
    Pass s (t.focus t.face x ε) ⟨I.lo-b,I.hi-a⟩ I := by
  refine ⟨h.le.trans (t.le_focus ..), fun e => (n e).elim,
    fun _ => ⟨(h.move n).1.mono k.1,fun i hi y => ?_, ?_⟩⟩
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ((t.wind_focus_le _ _ _ i) () y) (Real.exp_pos y).le)
      ((h.move n).2.1 i hi y)
  · rw [Aster.wind_focus, ite_eq_left (h.le.1 s.root_mem)]
    have l := (sector _ (err_ball (d:=3*ε/4) (abs_lt.mpr ⟨by linarith, by linarith⟩))).1
    have r := (sector _ (err_ball (d:= -(3*ε/4)) (abs_lt.mpr ⟨by linarith, by linarith⟩))).2
    simp only [ite_eq_right n, _root_.ite_true] at l r
    intro y hy
    obtain ⟨yl, yr⟩ := focus_bound _ _ he hy
    constructor <;> dsimp <;> linarith

private lemma yaw_zero (h : Pass s t K I)
    (n : s.root ≠ t.root) (k : K ≤ ⟨I.lo-b,I.hi-a⟩)
    (hu : IsSector t.face u)
    (sector : ∀ y ∈ u, y s.root - y t.root ∈ Set.Icc a b)
    {Z} (g : Z ⟶ (F).obj (D.step Y s K))
    (hg : g ≫ (F).map (D.turn Y (.self s k)) = 0) :
    g ≫ (F).map (D.turn Y h) ≫ (D.stile Y ht _).cut u = 0 := by
  apply (D.stile_tight Y ht I).decided (fun _ v => D.stile_free Y ht I v) le_rfl hu
  rintro x ⟨ε, he, e⟩
  by_cases hx : x ∈ u
  · let r := t.focus t.face x ε
    have d := focus_pass h n k he (fun _ v => sector _ ((e _ v).mpr hx))
    have hr : Here C r.face := ht
    have c := D.clipFocus t x ε
    let m := (shrinkElem c.toShrink).pass (le_refl I)
    have eq : D.turn Y h ≫ D.turn Y m = D.turn Y (.self s k) ≫ D.turn Y d :=
      (D.go_go ..).trans (D.go_go ..).symm
    refine ⟨ε/4, by positivity, ?_⟩
    have sub : ball t.face x (ε/4) ⊆ u := fun _ h => (e _
      (ball_mono le_rfl (by linarith) h)).mpr hx
    rw [Category.assoc, Category.assoc, (D.stile Y ht I).comp_of_superset .ball hu sub,
      ←D.turn_unclip Y ht hr c I, ←Functor.map_comp_assoc, eq,
      Functor.map_comp_assoc, reassoc_of% hg, zero_comp]
  · refine ⟨ε, he, ?_⟩
    have d : Disjoint u (ball t.face x ε) :=
      Set.disjoint_left.mpr (fun _ h h' => hx ((e _ h').mp h))
    rw [Category.assoc, Category.assoc, (D.stile Y ht I).comp_of_disjoint hu .ball d,
      comp_zero, comp_zero]

include hs in
/-- A recentering through old-root window `K`, followed by cut,
only uses the sharp old-root interval read off the sector. -/
lemma yaw (h : Pass s t K I)
    (n : s.root ≠ t.root) (k : K ≤ ⟨I.lo-b,I.hi-a⟩)
    (hu : IsSector t.face u)
    (sector : ∀ y ∈ t.times, y ∈ u → y s.root - y t.root ∈ Set.Icc a b) :
    ∃ f, (F).map (D.turn Y h) ≫ (D.stile Y ht _).cut u =
      (F).map (D.turn Y (.self s k)) ≫ f := by
  have hv := hu.inter (.Icc (h.le.1 s.root_mem) t.root_mem a b)
  let J : Slab := ⟨I.lo-b,I.hi-a⟩
  obtain ⟨g,r⟩ := D.listen_split Y hs J 0
  let e := g ≫ D.listen Y hs K J.hi 0
  have q : e ≫ (F).map (D.turn Y (.self s k)) = 𝟙 _ := by
    unfold e
    rw [assoc, D.listen_narrow Y hs k, r]
  rw [(D.stile_supported Y ht _).congr hu hv (fun y hy =>
    ⟨fun z => ⟨z,sector y hy z⟩, And.left⟩)]
  have w := D.yaw_zero Y ht h n k hv (fun _ v => v.2)
    (𝟙 _ - (F).map (D.turn Y (.self s k)) ≫ e) (by
      rw [sub_comp,id_comp,assoc,q,comp_id,sub_self])
  rw [sub_comp,id_comp,assoc,sub_eq_zero] at w
  exact ⟨_,w⟩

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
