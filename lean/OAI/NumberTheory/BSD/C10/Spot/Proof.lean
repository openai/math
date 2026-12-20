module
public import OAI.NumberTheory.BSD.C10.Spot.Spec
public import OAI.NumberTheory.BSD.C12.Diag.Spec

import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.C10.Spot.CertF
import OAI.NumberTheory.BSD.C12.Diag.NeutralOps
import OAI.NumberTheory.BSD.Prob.Crop.Subquot
import OAI.NumberTheory.BSD.C10.Seat.Transfer
import OAI.NumberTheory.BSD.Central.Nearest.Subquot
import OAI.NumberTheory.BSD.C09.Chart.SubquotLinkOps

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.C10 OAI.NumberTheory.BSD.C11

namespace OAI.NumberTheory.BSD

/-! ## Restriction on the two-linked objects -/

variable {G : PhaseGroup} {D : Deck G} {K : Type} {E : D.Shop K}

namespace C11.Easel

variable {X Y X' Y' : E.M.Obj}
variable (e : Easel false E X) (f : Easel false E Y)

/-- Composite link (unpadded). -/
def whole : (E.view.comp E.old).Link X e.y := e.allRaw

/-- Subquotient formed on the realized objects. -/
def subquot (q : X.Subquot Y) : e.y.Subquot f.y :=
  e.whole.subquot f.whole q

lemma subquot_eq (q : X.Subquot Y) :
    e.subquot f q =
      e.gen.subquot f.gen
        ((show E.old.Link X _ from e.viaRaw).subquot f.viaRaw q) :=
  AddFun.Link.comp_subquot ..

lemma image_pull (q : X.Subquot Y) (U : Y.Cut) :
    e.image (q.pull U) = (e.subquot f q).pull (f.image U) :=
  (e.whole.subquot_pull f.whole q U).symm

lemma defect_pull (q : X.Subquot Y) (U : f.y.Cut) :
    e.gen.defect ((e.subquot f q).pull U) = f.gen.defect U := by
  rw [subquot_eq, AddFun.Link.defect_subquot_pull]

lemma whole_tens :
    (e.tens f).whole = e.whole.tens f.whole :=
  e.allRaw_tens_false f

lemma whole_sheet (s : Sheet X) :
    (e.sheet s).whole = e.whole.copy s :=
  e.allRaw_sheet_false s

lemma whole_pre (i : X' ≅ₒ X) :
    (e.pre i).whole = e.whole.pre i :=
  e.allRaw_pre i

end C11.Easel

open Deck.Screen.Rep AC.Form

lemma C11.Easel.cert_neut [DiagramAPI]
    {X Y : E.M.Obj} (e : Easel false E X) (f : Easel false E Y)
    (q : X.Subquot Y) (a : Facet) :
    CertR (e.subquot f q) (e.neut a) (f.neut a) 0 := by
  rw [e.subquot_eq]
  exact ⟨_, E.toEnv.restricts_neut a e.gen f.gen _, .refl _⟩

/-!
## Restriction of Sketch to intervals

Strict prefixes in intervals are respected by passage to a strict subquotient,
including a common shift in both facets.
-/

namespace C11.Sketch

variable {L M L' M' : Type*} [RankLat L] [RankLat M] [RankLat L'] [RankLat M']
variable {vis : L → Prop} {i : L → M} {defect : M → ℝ} {H V : Degree M}
variable {vis' : L' → Prop} {i' : L' → M'} {defect' : M' → ℝ} {H' V' : Degree M'}

lemma crop (sk : Sketch vis i defect H V)
    (hh : H.Closed) (hv : V.Closed) (hi : Monotone i)
    (hrh : ∀ a, vis a → H.reg (i a)) (hrv : ∀ a, vis a → V.reg (i a))
    {f : L' → L} {g : M' → M} {c : ℝ}
    (hf : Folio f) (hvis : ∀ x, vis (f x) ↔ vis' x)
    (ch : H.Crops g H' c) (cv : V.Crops g V' c)
    (comm : ∀ x, i (f x) = g (i' x))
    (df : ∀ x, defect (g x) ≤ defect' x) :
    Sketch vis' i' defect' H' V' := by
  intro a b ha hb hab s p q ε hε
  have hfa := (hvis a).mpr ha
  have hfb := (hvis b).mpr hb
  have hfab := hf.mono hab
  have hiab : i' a ≤ i' b := ch.le_iff.mp (by rw [← comm, ← comm]; exact hi hfab)
  have ha₁ : H'.reg (i' a) := ch.reg_iff.mp (by rw [← comm]; exact hrh _ hfa)
  have ha₂ : V'.reg (i' a) := cv.reg_iff.mp (by rw [← comm]; exact hrv _ hfa)
  obtain ⟨x,hx,hxl,hxu,hd⟩ := sk _ _ hfa hfb hfab (s-c) ε hε
  obtain ⟨y,rfl⟩ := hf.surj_of hxl hxu
  refine ⟨y,(hvis y).mp hx,hf.le_iff.mp hxl,hf.le_iff.mp hxu,?_⟩
  rw [comm, comm, comm, ← ch.strictBetween hh ha₁ hiab, ← cv.strictBetween hv ha₂ hiab,
    ch.dist_eq, ch.dist_eq] at hd
  exact hd.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (df q) (by norm_num)) _) _)

end C11.Sketch

/-! ## Operations relative to seats -/

namespace C10.Carrier.Seat

variable {L : Stage} [L.Tensor]
  {P : Carrier L E.M} {π : P.Profile}
  {I J : Idx} {X X' : E.M.Obj}
  (S : P.Seat I X) (S' : P.Seat J X')
  (e : Easel false E (P.cube I S.coeff)) (f : Easel false E X)
  (e' : Easel false E (P.cube J S'.coeff)) (f' : Easel false E X')

lemma sheet_subquot (s : Sheet X) :
    (e.sheet (P.columns I S.coeff s.idx)).subquot (f.sheet s) (S.sheet s).sub =
      .pi (fun _ : s.idx => e.subquot f S.sub) := by
  rw [Easel.subquot, Easel.whole_sheet, Easel.whole_sheet]
  exact (AddFun.Link.pre_subquot_along _ _ (P.piIso I _) s.repr _).trans
    (AddFun.Link.subquot_pi _ _ _)

lemma tens_subquot :
    (P.blockEasel e e').subquot (f.tens f') (S.tens S').sub =
      (e.subquot f S.sub).tens (e'.subquot f' S'.sub) := by
  unfold Carrier.blockEasel
  rw [Easel.subquot, Easel.whole_pre]
  refine Eq.trans ?_ (b :=
    (e.tens e').whole.subquot (f.tens f').whole (S.sub.tens S'.sub)) ?_
  · conv_lhs => rw [← (f.tens f').whole.pre_refl]
    exact AddFun.Link.pre_subquot_along ..
  · rw [Easel.whole_tens, Easel.whole_tens]
    exact AddFun.Link.subquot_tens ..

variable [Nonempty I] [Nonempty J]

section Columns

variable {S e f} {s : Sheet X} {d : QDegree I s.obj.Cut}
  {W : QCol I → ℝ → Penalty s.obj.Cut → ℝ}

lemma Agrees.witness_columns [DiagramAPI]
    (hs : (S.sheet s).Agrees π d W)
    {a : Facet}
    {r : E.toScreen.Rep a e.y} {u : E.toScreen.Rep a f.y} {b : ℝ}
    (lit : π.LitColumns e r)
    (cert : CertR (e.subquot f S.sub) r u b)
    (v : s.obj.Cut) (hv : d.reg v) :
    (Deck.Screen.Rep.pi (fun _ : s.idx => u)).Witness ((f.sheet s).image v) := by
  have h := cert.copies s.idx
  rw [← sheet_subquot S e f s] at h
  apply h.witness
  rw [← Easel.image_pull]
  exact lit _ _ ((hs.reg _).mp hv)

lemma Agrees.horizontal_columns
    (hs : (S.sheet s).Agrees π d W)
    {x : QCol I}
    {F : E.B.Form e.y} {H : E.B.Form f.y}
    (shown : π.ShowsColumns e x F)
    (cert : CertF E.v (e.subquot f S.sub) F H (-S.q.eval x)) :
    Horizontal d W x (f.sheet s).image (H.copies s.idx).D := by
  have h := cert.copies s.idx
  rw [← sheet_subquot S e f s] at h
  exact hs.horizontal (shown _) (f.sheet s).embed_image
    (h.crops E.v_n) (fun _ => (Easel.image_pull ..).symm)

lemma Agrees.sketch_columns
    (hs : (S.sheet s).Agrees π d W)
    {F V : E.B.Form e.y} {H H' : E.B.Form f.y} {b : ℝ} {x y : QCol I}
    (sk :
      let g := e.sheet (P.columns I S.coeff s.idx)
      Sketch (π.D I (L.copies s.idx S.coeff)).reg g.image g.gen.defect
        (F.copies s.idx).D (V.copies s.idx).D)
    (shown : π.ShowsColumns e x F)
    (shown' : π.ShowsColumns e y V)
    (cert : CertF E.v (e.subquot f S.sub) F H b)
    (cert' : CertF E.v (e.subquot f S.sub) V H' b) :
    Sketch d.reg (f.sheet s).image (f.sheet s).gen.defect
      (H.copies s.idx).D (H'.copies s.idx).D := by
  have h := cert.copies s.idx
  have h' := cert'.copies s.idx
  rw [← sheet_subquot S e f s] at h h'
  have hr := shown s.idx
  have hr' := shown' s.idx
  exact Sketch.crop sk hr.closed hr'.closed hr.embed.mono
    (fun _ hx => (hr.agree _ hx).1) (fun _ hx => (hr'.agree _ hx).1)
    (S.sheet s).sub.pull_folio (fun _ => (hs.reg _).symm)
    (h.crops E.v_n) (h'.crops E.v_n)
    (fun _ => Easel.image_pull ..) (fun _ => (Easel.defect_pull ..).le)

end Columns

/-! ## Seat twin with certificate -/

variable (p : π.Display) (t : Twin false E I X)

def shift (x : Option (QCol I)) : ℝ :=
  -S.q.eval (x.getD 0)

structure Snapshot : Prop where
  valid (a x) : ∃ b, (t.rep a x).Valid b
  cert (a x) :
    CertR ((p.t I S.coeff).subquot t.toEasel S.sub)
      ((p.t I S.coeff).rep a x) (t.rep a x) (S.shift x)

variable [DiagramAPI]

lemma exists_snapshot (h : S.Ready π) :
    ∃ t : Twin false E I X, S.Snapshot p t := by
  let u := p.t I S.coeff
  let f := Easel.bare E X
  let q := u.subquot f S.sub
  have hb (a x) : (u.rep a x).Witness (q.pull ⊥) := by
    rw [← f.embed_image.bot]
    rw [← u.image_pull]
    exact p.witness I _ a x _ h.bot
  have ht (a x) : (u.rep a x).Witness (q.pull ⊤) := by
    rw [← f.embed_image.top]
    rw [← u.image_pull]
    exact p.witness I _ a x _ h.top
  choose pic hv hc using fun a x =>
    exists_cert q (p.valid I _ a (some x)) (hb _ _) (ht _ _) (S.shift (some x))
  refine ⟨⟨f,pic⟩, ?_, ?_⟩
  · rintro a (_|x)
    · exact ⟨_, (E.valid_neut a f.n).rebase f.gen.iso⟩
    · exact hv _ _
  · rintro a (_|x)
    · rw [show S.shift none = 0 by simp [shift]]
      exact u.cert_neut f S.sub a
    · exact hc _ _

variable {S p t}

omit [DiagramAPI] in
lemma Snapshot.form (h : S.Snapshot p t) (a x z) :
    CertF E.v ((p.t I S.coeff).subquot t.toEasel S.sub)
      (((p.t I S.coeff).rep a x).form z) ((t.rep a x).form z)
      (-S.q.eval (Twin.probe E.u x z)) := by
  rw [Twin.probe, QHerm.eval_mulRight, Z.norm_mark, Z.rho_sq, mul_comm, ← neg_mul]
  exact (h.cert a x).form z

omit [DiagramAPI] in
lemma Snapshot.form_base (h : S.Snapshot p t) (a x) :
    CertF E.v ((p.t I S.coeff).subquot t.toEasel S.sub)
      (((p.t I S.coeff).pic a x).form 1) ((t.pic a x).form 1)
      (-S.q.eval x) := by
  simpa only [Twin.probe_some_one,Twin.rep] using h.form a (some x) 1

lemma Snapshot.tens_cert {S' : P.Seat J X'} {t' : Twin false E J X'}
    (h : S.Snapshot p t) (h' : S'.Snapshot p t') (a x y) :
    CertR ((P.blockEasel (p.t I S.coeff).toEasel (p.t J S'.coeff).toEasel).subquot
      (t.tens t'.toEasel) (S.tens S').sub)
      (((p.t I S.coeff).rep a x).tens ((p.t J S'.coeff).rep a y))
      ((t.rep a x).tens (t'.rep a y))
      (S.shift x + S'.shift y) := by
  rw [tens_subquot]
  exact (h.cert ..).tens (h'.cert ..)

omit [DiagramAPI] in
lemma Snapshot.tens_form {S' : P.Seat J X'} {t' : Twin false E J X'}
    (h : S.Snapshot p t) (h' : S'.Snapshot p t') (a x z a' y z') :
    CertF E.v ((P.blockEasel (p.t I S.coeff).toEasel (p.t J S'.coeff).toEasel).subquot
      (t.tens t'.toEasel) (S.tens S').sub)
      ((((p.t I S.coeff).rep a x).form z).tens (((p.t J S'.coeff).rep a' y).form z'))
      (((t.rep a x).form z).tens ((t'.rep a' y).form z'))
      (-(S.tens S').q.eval (Matrix.fromRows (Twin.probe E.u x z) (Twin.probe E.u y z'))) := by
  rw [tens_subquot, eval_tens_q, neg_add]
  exact (h.form ..).tens (h'.form ..)

variable {A : Atlas X I} (p) (h : S.Matches π A)
include p h

lemma realize :
    ∃ T : Twins false E I X, T.Good A.toScript ∧ T.Claims A.toScript ∧
      T.Check (fun w s x {_} i g => Horizontal ((A.col w).d s) (A.W w s) x i g) := by
  choose t cert using fun w => (S.word w).exists_snapshot p (h.word w).toReady
  let T : Twins false E I X := ⟨t⟩
  have check : T.Check (fun w s x {_} i g => Horizontal ((A.col w).d s) (A.W w s) x i g) :=
    ⟨fun w s a x z =>
        (h.sheet w s).horizontal_columns (p.shows (.of w.axis) (S.word w).coeff a x z)
          ((cert w).form a x z),
     fun w v s a x z a' y z' =>
        (h.add_sheet w v s).horizontal_columns
          (p.shows₂ (.of w.axis) (.of v.axis) (S.word w).coeff (S.word v).coeff a x z a' y z')
          ((cert w).tens_form (cert v) a x z a' y z')⟩
  refine ⟨T, ?_, ?_, check⟩
  · exact {
      valid := fun w => (cert w).valid
      fit := {
        unary := fun w s a x z => (check.unary w s a x z).agree
        binary := fun w v s a x z a' y z' => (check.binary w v s a x z a' y z').agree
      }
      wit := fun w s a x =>
        (h.sheet w s).witness_columns (p.lit (.of w.axis) (S.word w).coeff a x) ((cert w).cert a x)
      pairWit := fun w v s a x y =>
        (h.add_sheet w v s).witness_columns
          (p.lit₂ (.of w.axis) (.of v.axis) (S.word w).coeff (S.word v).coeff a x y)
          ((cert w).tens_cert (cert v) a x y)
    }
  · intro w s x
    exact (h.sheet w s).sketch_columns
      (p.claims (.of w.axis) (S.word w).coeff s.idx x)
      (p.shows (.of w.axis) (S.word w).coeff .hor (some x) 1)
      (p.shows (.of w.axis) (S.word w).coeff .ver (some x) 1)
      ((cert w).form_base .hor x) ((cert w).form_base .ver x)

end C10.Carrier.Seat

public theorem C10.spotTheorem [DiagramAPI] : SpotTheorem where
  twins p _ _ _ _ _ h := Carrier.Seat.realize p h

end OAI.NumberTheory.BSD
