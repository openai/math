module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull

/-!
# Detection for horizontal packets

At rational depths below width, the packet is a wall image. The wall
acts as a monic natural transformation from the shifted pencil,
so its image is lexical there. Thus column detection, also locally.

Hom argument patterned after `OAI.NumberTheory.BSD.RADCOM.C07.C.Triple.Wall`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint

open Sheet Pen HMat LitMult

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge] [Tower.BaseMultAPI]
  {s : Finset ℕ} {A : HMat ℕ} {i : ℕ} {a b : T.A}

omit [T.Laws] in
private theorem detect {C : Sheet} [C.Linear KB] {F : Pen T C} (pd : F.PD s)
    {act} (law : HorizontalActs T.E F.obj act)
    (eq : ∀ ⦃A B : HMat ℕ⦄ ⦃x⦄, A.PD s → B.PD s → x ∈ T.H (B-A) →
      F.map A B x = act A B (T.baseMult (B-A) x))
    (ha : A.DP s) (hi : i ∈ s) (hp : T.Pencil (diagId {i}) a b)
    {q : ℚ} (hq : 0 ≤ q) (lt : q < A.diagonal i)
    {m} (adm : Adm (q • diagId {i}) m)
    (mono : ∀ ⦃A : HMat ℕ⦄, A.PD s → (act A (A + q • diagId {i}) m).Mono)
    {X : HMat ℕ → C.Cut}
    (im : ∀ ⦃A : HMat ℕ⦄, A.DP s → q < A.diagonal i →
      (act (A - q • diagId {i}) A m).im = X A) :
    F.Detect X A (A + diagId {i}) a b := by
  let d : HMat ℕ := q • diagId {i}
  have wd : d.Width s := ((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _
  let G := F.shift (-d)
  have dom {B : HMat ℕ} : B ∈ G.dom ↔ (B - d).PD s := by
    have w : (-d).Width F.supp := pd.supp.symm ▸ wd.neg
    rw [sub_eq_add_neg, ← pd.mem_iff, ← pd.mem_shift w]
  have sub : G.dom ⊆ F.dom := by
    intro B h
    apply pd.mem
    simpa using (dom.mp h).add_nonneg wd (smul_nonneg hq (diagId_nonneg _))
  let map (B : HMat ℕ) := act (B - d) B m
  have hom : G.HomOn (F.over G.dom) map G.dom := by
    constructor
    · intro B _
      change map B :ₒ F.obj (B + -d) ⟶ F.obj B
      rw [← sub_eq_add_neg]
      exact law.on ..
    · intro B Y x h k hx
      change F.map B Y x ⊚ act (B - d) B m =
        act (Y - d) Y m ⊚ F.map (B + -d) (Y + -d) x
      have pdB := pd.pd (sub h)
      have pdY := pd.pd (sub k)
      have dy : Y - d - (B - d) = Y - B := by abel
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, eq pdB pdY hx,
        eq (dom.mp h) (dom.mp k) (dy.symm ▸ hx), dy]
      exact law.central (dom.mp h) pdB (dom.mp k) pdY dy.symm (by simpa [d] using adm)
        (by rw [dy]; exact T.adm_baseMult (pdY.allowed.sub pdB.allowed) hx)
  have g : G.Lex := pd.lex.shift _
  have hm : ∀ B ∈ G.dom, (map B).Mono := fun B h => by
    simpa [map,d] using mono (dom.mp h)
  have lex := hom.lexCut_im_of_mono hm g (pd.lex.over sub g.toDomain) (fun _ => id)

  have mem {B : HMat ℕ} (h : B.DP s) (hl : q < B.diagonal i) : B ∈ G.dom := by
    have diag := h.diag.sub ((Diagonal.diagId {i}).rat_smul q)
    apply dom.mpr
    refine ⟨h.width.sub wd, diag.posDefOn_iff.mpr ?_⟩
    intro j hj
    by_cases e : j = i
    · simpa [diagonal_sub, diagonal_rat_smul, diagonal_diagId, e]
    · simpa [diagonal_sub, diagonal_rat_smul, diagonal_diagId, e] using h.pos hj
  have hb : (A + diagId {i}).DP s := by simpa using ha.step hi zero_le_one
  have lt' := lt.trans_le (diagonal_mono (le_add_of_nonneg_right (diagId_nonneg {i})) i)
  rw [Detect, ← im hb lt', ← im ha lt]
  exact lex.detect (mem ha lt) (mem hb lt') (.axis i) hp


variable [Coh.MarkerAPI] [Coh.HWallsAPI] [Coh.HJetAPI] [Arithmetic]
  (W : Coh) [W.Coords] {p : Nat.Primes} {d : ℝ} {h : Color}
  (ha : A.DP s) (hi : i ∈ s) (col : color i = h)
  (hp : T.Pencil (diagId {i}) a b)
  {q : ℚ} (hq : 0 ≤ q) (lt : q < A.diagonal i) (g : (h.curve T.E).dyadic)
include ha hi col hp hq lt

theorem horizontal_detect :
    (W.marker T s).gen.Detect (fun D => W.hdy T.E h D i g q)
      A (A + diagId {i}) a b := by
  have H := W.marker_pd T s
  have hv := QMat.HorizontalRay.unitRow hi col
  have tor := (h.curve T.E).dyadic_le_tors g.property
  have adm := hv.adm tor hq
  rw [QMat.sq_unitRow] at adm
  exact detect ⟨H.ex.gen,H.linear.gen,H.supp,H.dom⟩ (W.hActs _)
    (fun _ _ _ => W.eta_mark T) ha hi hp hq lt adm
    (fun _ h => by simpa only [QMat.sq_unitRow] using W.act_wall_mono _ h hv g.property hq)
    (fun _ h => W.act_axis_im T.E h hi col tor hq)

theorem horizontal_detect_red (good : T.E.Good p) (hd : 0 ≤ d) :
    ((W.marker T s).red (W.place p) d).Detect (fun D => W.hdyAt T.E h p d D i g q)
      A (A + diagId {i}) a b := by
  have H := W.marker_pd T s
  have hv := QMat.HorizontalRay.unitRow hi col
  have adm := hv.adm ((h.curve T.E).dyadic_le_tors g.property) hq
  rw [QMat.sq_unitRow] at adm
  have bun : (W.marker T s).Bun := fun _ h => (W.neutral_horiz T.E h).bundle
  refine detect ⟨H.ex.red _ _ bun,H.linear.red ..,H.supp,H.dom⟩
    (W.hActsAt _ _ hd) ?_ ha hi hp hq lt adm
    (fun _ h => by simpa only [QMat.sq_unitRow] using
      W.actAt_wall_mono _ good hd h hv g.property hq)
    (fun _ h => W.actAt_axis_im T.E good hd h hi col g.property hq)
  intro B D x hB hD hx
  rw [Coh.actAt, ← W.eta_mark T hB hD hx]
  exact ((W.place p).specializes_arr hd (bun hB) (bun hD) (W.mark_on T B D x)).shadow.symm

end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
