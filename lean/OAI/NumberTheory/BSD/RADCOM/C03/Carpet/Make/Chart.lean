module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.RenderAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Grid
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic

/-!
# The chart carried on a rendering

Frames: links. Regularity and degree exactly as on symbolic cuts.
Structural matches from degree inequalities; see `Integral.move`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Render

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length]
variable (R : P.Render G) {A B C : S.Obj}

def shell : Shell G where
  F := Σ A, R.Link A
  Ok := fun _ => True
  η a := R.ob a.2
  plus a b := ⟨_,R.plus a.2 b.2⟩
  ok_plus _ _ := trivial
  eta_plus a b := R.ob_plus a.2 b.2

def shellBox : R.shell.Box R.shell R.shell where
  box a b := ⟨_,R.mul a.2 b.2⟩
  ok _ _ := trivial
  eta_box a b := R.ob_mul a.2 b.2

def frame (l : R.Link A) : R.shell.F := ⟨_,l⟩

lemma frame_ok (l : R.Link A) : R.shell.Ok (R.frame l) := trivial
lemma frame_eta (l : R.Link A) : R.shell.η (R.frame l) = R.ob l := rfl
lemma frame_plus (l : R.Link A) (m : R.Link B) :
    R.shell.plus (R.frame l) (R.frame m) = R.frame (R.plus l m) := rfl
lemma frame_box (l : R.Link A) (m : R.Link B) :
    R.shellBox.box (R.frame l) (R.frame m) = R.frame (R.mul l m) := rfl
lemma frame_cast {l : R.Link A} {m : R.Link B} {e : A = B} (h : R.castLink l e = m) :
    R.frame l = R.frame m := by
  subst B m; rfl
lemma exists_frame (a : R.shell.F) : ∃ A, ∃ l : R.Link A, R.frame l = a := ⟨_,a.2,rfl⟩

def chart : Chart R.shell ℝ where
  D a := {
    Reg := fun X => X ≤ (R.ob a.2).full ∧ P.Reg (R.back a.2 X)
    deg := fun X => P.deg (R.back a.2 X) }

section
variable (l : R.Link A)

lemma chart_reg (x) : R.chart.Reg (R.frame l) (R.cut l x) ↔ P.Reg x := by
  change (R.cut l x ≤ (R.ob l).full ∧ P.Reg (R.back l (R.cut l x))) ↔ _
  rw [and_iff_right (R.cut_le l x), back_cut]

lemma chart_deg (x) : R.chart.deg (R.frame l) (R.cut l x) = P.deg x := by
  change P.deg (R.back l (R.cut l x)) = _
  rw [back_cut]

lemma chart_d : R.chart.d (R.frame l) = P.total A := by
  rw [Chart.d, frame_eta, ← cut_top, chart_deg]

lemma of_reg {X} (h : R.chart.Reg (R.frame l) X) : ∃ x, P.Reg x ∧ R.cut l x = X :=
  ⟨_, h.2, R.cut_back l h.1⟩

private lemma law : (R.chart.D (R.frame l)).Law := by
  have cr (x) : (R.chart.D (R.frame l)).Reg (R.cut l x) ↔ P.Reg x := R.chart_reg l x
  have cd (x) : (R.chart.D (R.frame l)).deg (R.cut l x) = P.deg x := R.chart_deg l x
  constructor
  · intro _ _ hx hy
    obtain ⟨x,px,rfl⟩ := R.of_reg l hx
    obtain ⟨y,py,rfl⟩ := R.of_reg l hy
    rw [← cut_sup, cr]
    exact P.reg_sup px py
  · intro _ _ hx hy
    obtain ⟨x,px,rfl⟩ := R.of_reg l hx
    obtain ⟨y,py,rfl⟩ := R.of_reg l hy
    rw [← cut_inf, cr]
    exact P.reg_inf px py
  · rw [← R.cut_bot l, cr]; exact P.reg_bot A
  · rw [← R.cut_bot l, cd]; exact P.deg_bot A
  · intro _ _ hx hy
    obtain ⟨x,px,rfl⟩ := R.of_reg l hx
    obtain ⟨y,py,rfl⟩ := R.of_reg l hy
    rw [← cut_sup, ← cut_inf, cd, cd, cd, cd]
    exact P.supermod px py

end

lemma chart_closed [G.Ranked] : R.chart.Closed := by
  intro a _
  obtain ⟨A,l,rfl⟩ := R.exists_frame a
  refine ⟨R.law l, ?_, ?_, ⟨(R.ob l).full, fun _ h => h.1⟩⟩
  · simp only [chart, frame, and_assoc, Set.ofPred_and]
    exact (isClosed_le continuous_fst continuous_const).inter ((P.full A).closed.preimage
      (((R.lipschitz_back l).continuous.comp continuous_fst).prodMk continuous_snd))
  · obtain ⟨c,hc⟩ := (P.full A).bdd
    exact ⟨c,fun _ h => hc h.2⟩

lemma chart_match (l : R.Link A) (m : R.Link B) {f} (h : S.IsIso f) (mv : P.Move f 0) :
    R.chart.Match (R.frame l) (R.frame m) (R.arr l m f) where
  ok_src := R.frame_ok l
  ok_tgt := R.frame_ok m
  on := R.arr_on ..
  iso := R.arr_iso l m h
  iff hu := by
    obtain ⟨x,rfl⟩ := R.cut_surj l hu
    rw [← cut_map, chart_reg, chart_reg, mv.reg]
  eq hu := by
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    rw [← cut_map, chart_deg, chart_deg, mv.deg hx]

@[elab_as_elim] lemma frame_ind {motive : R.shell.F → Prop}
    (h : ∀ (A) (l : R.Link A), motive (R.frame l)) (a) : motive a := h _ a.2

variable (hp : P.Ready)
include hp

lemma chart_integral (l : R.Link A) (m : R.Link B) {f} (h : P.Integral f) :
    R.chart.Integral (R.frame l) (R.frame m) (R.arr l m f) where
  ok_src := R.frame_ok l
  ok_tgt := R.frame_ok m
  on := R.arr_on ..
  reg := by rw [frame_plus, ← cut_graph, chart_reg]; exact h.reg
  pole_eq := by rw [Chart.pole, chart_d, frame_plus, ← cut_graph, chart_deg, hp.deg_graph h, sub_self]

lemma chart_law : R.chart.Law where
  ok _ := trivial
  le h := h.1
  full {a} _ := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_eta, ← cut_top, chart_reg]
    exact P.reg_top A
  law {a} _ := R.law a.2
  reg_box_iff {a b _ _} _ _ hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,rfl⟩ := R.cut_surj l hu
    obtain ⟨y,rfl⟩ := R.cut_surj m hv
    rw [frame_plus, frame_eta, frame_eta, ← cut_plus, chart_reg, chart_reg, chart_reg]
    exact (hp.split A B).reg x y
  deg_box {a b _ _} hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    rw [frame_plus, frame_eta, frame_eta, ← cut_plus, chart_deg, chart_deg, chart_deg]
    exact (hp.split A B).deg hx hy
  match_swap {a b} _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    simp only [frame_plus, frame_eta]
    rw [← arr_flip]
    exact R.chart_match _ _ (S.flip_iso ..) (hp.move_flip ..)
  match_assoc {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_eta]
    rw [← arr_plusAssoc]
    exact R.chart_match _ _ (S.plusAssoc_iso ..) (hp.move_plusAssoc ..)
  match_swap23 {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_eta]
    rw [← arr_tailFlip]
    exact R.chart_match _ _ (S.tailFlip_iso ..) (hp.move_tailFlip ..)
  integral_id {a} _ := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_eta, ← arr_id]
    exact R.chart_integral hp _ _ (hp.id A)

lemma chart_monoidal : R.chart.Monoidal R.shellBox (R.frame R.one) where
  reg_mul {a b _ _} hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    rw [frame_box, ← cut_box, chart_reg]
    exact hp.reg_box hx hy
  deg_mul {a b _ _} hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    rw [frame_box, ← cut_box, chart_deg, chart_deg, chart_deg, len_cut, len_cut]
    exact hp.deg_box hx hy
  strips {a b _ _ _ _} hu hu' i hv hv' j := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨x',hx',rfl⟩ := R.of_reg l hu'
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    obtain ⟨y',hy',rfl⟩ := R.of_reg m hv'
    rw [cut_le_cut] at i j
    rw [← cut_elbow]
    simp only [frame_box, ← cut_box, chart_deg]
    rw [hp.deg_elbow hx hx' i hy hy' j, hp.deg_box hx hy, hp.deg_box hx hy', hp.deg_box hx' hy]
    abel
  plusMul {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_box, frame_eta]
    rw [← arr_disRight_inv]
    exact R.chart_match _ _ (S.disRight_iso ..).inv_iso ((hp.move_disRight ..).inv _)
  mulPlus {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_box, frame_eta]
    rw [← arr_disLeft_inv]
    exact R.chart_match _ _ (S.disLeft_iso ..).inv_iso ((hp.move_disLeft ..).inv _)
  ok := R.frame_ok _
  eta := R.ob_one
  left {a} h := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_box, R.frame_cast (R.cast_one_mul l)]
    exact (R.chart_law hp).isom_id h
  right {a} h := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_box, R.frame_cast (R.cast_mul_one l)]
    exact (R.chart_law hp).isom_id h
  swap {a b} _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    rw [frame_box, frame_box, frame_eta, frame_eta, ← arr_braid]
    refine (R.chart_integral hp _ _ (hp.braid A B)).isom (R.chart_law hp)
      (R.arr_iso _ _ (S.braid_iso ..)) (le_of_eq ?_)
    rw [chart_d, chart_d, hp.total_mul, hp.total_mul]
    ring
  assoc {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_box, frame_eta, ← ob_mul]
    rw [← R.frame_cast (R.cast_mul_assoc l m n)]
    exact (R.chart_law hp).isom_id (R.frame_ok _)

end OAI.NumberTheory.BSD.RADCOM.Carpet.Render
