module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Fits
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Star
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Arrows
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Projecting to a penalty window

A query on a geometric extension computes pressure at every parameter
where it has the correct link and width. Projecting to a designated exit
window gives a template controlling pressure differences as its target moves,
simultaneously in the target and the parameter.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {s : Kit} {ι : Type} [Fintype ι]
  {Ω : Samples} {D C : Type} {a : D → C}

public structure Linked (s : Kit) {G H : Geo Ω a} (e : G.Ext H) (v : Ind H.I)
    (Z : HMat D) (x : QCol D) (t : ℝ) : Prop where
  dom : Z ∈ H.dom
  col (ω) : QMat.select e.pe.anc * ((H.cov Z ω).mat * v.col) = G.B * x
  width (ω) : v.b = s.M (H.cov Z ω) v.col + t

/-- Change-in-pressure plus starting rank term. -/
@[expose] public def Stage.jump (S : Stage s Ω a) (p : Pens ι S.Tpl) (l : ℝ)
    (A B : S.Tpl) (Z : HMat D) (x : QCol D) (t : ℝ) : ℝ :=
  S.W Z x (p.push l B) t - S.W Z x (p.push l A) t + l * S.ρ Z A

variable [s.Law]

lemma image_rank {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
    (v : Ind I) (p : Pens ι (Term s P Y)) (lo : ι → ℝ)
    (l : ℝ) (U : Term s P Y) {X} (hx : P.Legal X) :
    (s.starImage v 0 p lo 0 l ⊓ U.amp (s.window v 0 0 l)).rk X =
      (s.star v 0 (p.push l U) (Sum.elim lo 0)).rk X -
      (s.star v 0 (p.push l ⊥) (Sum.elim lo 0)).rk X := by
  obtain ⟨c, w⟩ := hx.exists_ctx s
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [mul_sub, ← w.len_eval hx, ← w.len_eval hx, ← w.len_eval hx]
  exact s.len_starImage_inf_amp _ _ _ _ _ _ (zero_add _) (s.project_on ..) _ _

namespace Stage

variable (S : Stage s Ω a)

lemma link_star {H : Geo Ω a} (e : S.toGeo.Ext H) {v : Ind H.I} (hf : e.pe.Fresh v.ask)
    {Z x t} (h : Linked s e v Z x t)
    (p : Pens ι S.Tpl) (lo : ι → ℝ) (fit : Fits lo p.w v.h) (ω : Ω) :
    (s.star v 0 (p.map (·.lift e.pe)) lo).rk (H.cov Z ω) =
      s.W (S.cov Z ω) (S.B * x) p t := by
  rw [s.rk_star (H.cov_legal h.dom ω) hf p (h.width ω) fit, h.col, e.cov_eq]

lemma image_exists {p : Pens ι S.Tpl} (hp : p.Nonneg) {l : ℝ} (hl : 0 < l)
    {H : Geo Ω a} (e : S.toGeo.Ext H) {v : Ind H.I}
    (hf : e.pe.Fresh v.ask) (hb : l + p.mass ≤ v.b) :
    ∃ (T : Stage s Ω a) (f : S.Ext T) (I : T.Tpl),
      ∀ Z x t, Linked s e v Z x t → Z ∈ T.dom ∧
        ∀ U : S.Tpl, S.W Z x (p.push l U) t - S.W Z x (p.push l ⊥) t =
          l * T.ρ Z (I ⊓ f.lift U) := by
  obtain ⟨lo, hfit⟩ := Fits.pack_extra hp hl.le (hb.trans v.fits)
  let R := s.window v 0 0 l
  have hb' : l ≤ v.b := le_trans (le_add_of_nonneg_right hp.mass_nonneg) hb
  have rk : R.rk = l := by
    simpa using s.rk_window v 0 hl.le (by simpa using hb')
  have hR : 0 < R.rk := rk.symm ▸ hl
  let T : Stage s Ω a := ⟨H, S.toScale.tensor R hR⟩
  let f : S.Ext T := ⟨e, Scale.Amp.tensor S.toScale R hR⟩
  let I : T.Tpl := s.starImage v 0 (p.map (·.lift e.pe)) lo 0 l
  refine ⟨T, f, I, fun Z x t h => ⟨h.dom, fun U => ?_⟩⟩
  have hz := e.dom_subset h.dom
  have hpw (U) := S.spread_W hz x (hp.push hl.le U) t
  have hs := T.spread_ρ h.dom (I ⊓ f.lift U)
  have he : (l * T.ρ Z (I ⊓ f.lift U)) * S.r = T.ρ Z (I ⊓ f.lift U) * T.r := by
    have htr : T.r = S.r * l := by rw [← rk]; rfl
    rw [htr]; ring
  apply mul_right_cancel₀ S.r_pos.ne'
  rw [((hpw U).sub (hpw ⊥)).eq, he, hs.eq]
  apply congrArg
  funext ω
  have hel : f.lift U = (U.lift e.pe).amp R := Term.fat_tensor _ _
  have hw (U) := S.link_star e hf h (p.push l U) (Sum.elim lo 0) hfit ω
  rw [← hw, ← hw, Pens.map_push, Pens.map_push, hel]
  exact (image_rank v _ _ _ _ (H.cov_legal h.dom ω)).symm

public lemma link_jump {p : Pens ι S.Tpl} (hp : p.Nonneg) {l : ℝ} (hl : 0 < l)
    (A : S.Tpl)
    {H : Geo Ω a} (e : S.toGeo.Ext H) {v : Ind H.I}
    (hf : e.pe.Fresh v.ask) (hb : l + p.mass ≤ v.b) :
    ∃ (T : Stage s Ω a) (f : S.Ext T) (U : S.Tpl → T.Tpl), Monotone U ∧
      (∀ B, A ≤ B → U B ≤ f.lift B) ∧
      ∀ Z x t, Linked s e v Z x t → Z ∈ T.dom ∧
        ∀ B, A ≤ B → S.jump p l A B Z x t = l * T.ρ Z (U B) := by
  obtain ⟨T, f, I, hI⟩ := S.image_exists hp hl e hf hb
  refine ⟨T, f, fun B => (I ⊓ f.lift B) ⊔ f.lift A,
    fun B C h => sup_le_sup (inf_le_inf le_rfl (f.lift_mono h)) le_rfl,
    fun B h => sup_le inf_le_right (f.lift_mono h), fun Z x t h => ?_⟩
  obtain ⟨hz, hr⟩ := hI Z x t h
  refine ⟨hz, fun B hab => ?_⟩
  have he := T.ρ_val hz (I ⊓ f.lift B) (f.lift A)
  rw [inf_assoc, inf_eq_right.mpr (f.lift_mono hab), f.ρ_lift hz] at he
  unfold jump
  linear_combination hr B - hr A - l * he

end Stage

omit [s.Law] in
public lemma Linked.shift {G H : Geo Ω a} {e : G.Ext H} {v : Ind H.I} {Z x t}
    (h : Linked s e v Z x t) {w : QCol D} (hw : H.B.adj * v.col = w)
    {Y : HMat D} (hy : Z + Y ∈ H.dom) :
    Linked s e v (Z + Y) (x + Y.mat * w) (t - s.a * Y.quad w) := by
  have he (ω) : H.cov (Z + Y) ω = H.cov Z ω + Y.push H.B := by
    unfold Geo.cov Geo.base
    rw [HMat.add_push]
    abel
  refine ⟨hy, fun ω => ?_, fun ω => ?_⟩
  · rw [he, HMat.mat_add, QMat.add_mul, QMat.mul_add, h.col, HMat.mat_push]
    simp only [QMat.mul_add, QMat.mul_assoc, hw]
    rw [← QMat.mul_assoc, e.B_eq]
  · rw [h.width ω, he]
    unfold Kit.M
    rw [HMat.add_quad, HMat.push_quad, hw]
    ring

end OAI.NumberTheory.BSD.RADCOM.C10
