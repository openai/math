module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Link
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Row
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Ultraevaluations

For a fixed program and a family of evaluations (natural eventually),
construct a limit via chosen wires. It tracks across *all* good
wires, comparing any two by transport of image along an identity.
That makes it easier to prove naturality: compare via compatible
wires (e.g. mul). No length-completeness hypotheses needed, just
the given target link from UP.

Application to a portfolio with cofinal UL cursor: for each i,
pull back later evaluations to i to apply this construction.
Agreement on lifted templates uses that the step maps are
transitive up to `Sim`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false


open Map UPLink

variable {s : Kit} {Ω : Samples} {C : Type} [Fintype C] [Nonempty C]
  {ι : Type 1} [UPTheory] {U : Ultrafilter ι} {G J : Sheet}
  [G.Reg] [G.Tensor] [G.Rectangle] [G.Length] [G.ProductLength] [J.Tensor] [J.Rectangle]
  {Φ : s.N.Map G} {F : (UP U (fun _ => G)).Map J} {Ψ : s.N.Map J}
  [Φ.PP] [Φ.Sym] [F.Total] [F.PP] [F.Sym] [Ψ.PP] [Ψ.Sym]

namespace Harness

variable (t : Harness Φ F Ψ) (m : F.UPLink) {g : Prog s Ω}
  {y z : Ψ.Link} {w : CoeffWire Φ F y} {v : CoeffWire Φ F z}

/-- Limit via arbitrary wires. -/
def limEval (e : ι → g.Eval Φ) : g.Eval Ψ where
  atWord C _ y T :=
    let w := (t.total y).choose
    (m.env C w.col).cut (fun k => (e k).atWord C w.row T)

theorem col_full (w : CoeffWire Φ F y) :
    w.col.Cut (fun _ => w.row.tgt.full) y.tgt.full :=
  UPLink.Cut.full _

theorem env_full (C : Type) [Fintype C] (w : CoeffWire Φ F y) :
    (m.env C w.col).Cut (fun k => ((m.src k).letter C w.row.tgt).full)
      (m.tgt.letter C y.tgt).full := by
  have h := UPLink.Cut.full (m.env C w.col)
  rw [src_env, tgt_env] at h
  exact h

variable {e : ι → g.Eval Φ}
  (he : ∀ᶠ k in (U : Filter ι), (e k).Natural (m.src k))
include he

/-- Track an image. Will also compare different wires by
    specializing this to an identity map. -/
theorem image_aux (hw : t.Good w) (hv : t.Good v) {f} (hf : f :ₒ y.src ⟶ z.src)
    {T : g.Tpl C y.src} {a : J.Cut}
    (h : (m.env C w.col).Cut (fun k => (e k).atWord C w.row T) a) :
    (m.env C v.col).Cut (fun k => (e k).atWord C v.row (g.image z.src f T))
      ((m.tgt.withCoeff C (y.arr z f)).map a) :=
  (((t.arr hw hv hf).withCoeff m C).map h).congr
    (he.mono fun _ hk => (hk.image w.row v.row hf T).symm)

theorem tracks_lim (hw : t.Good w) (T : g.Tpl C y.src) :
    (m.env C w.col).Cut (fun k => (e k).atWord C w.row T)
      ((t.limEval m e).atWord C y T) := by
  let v := (t.total y).choose

  have hv : (m.env C v.col).Cut (fun k => (e k).atWord C v.row T)
      ((t.limEval m e).atWord C y T) := by
    refine ⟨?_, rfl⟩
    rw [src_env]
    filter_upwards [he] with k hk
    change _ ≤ ((m.src k).letter C v.row.tgt).full
    rw [← hk.top, ← inf_eq_left, ← hk.inf, inf_top_eq]
  have hle := hv.le_full
  rw [tgt_env, CoeffWire.tgt_col] at hle
  have h := t.image_aux m he (w := v) (t.total y).choose_spec hw (f := y.src.id) (by wt) hv
  have heq : g.image y.src y.src.id T = T := by rw [Prog.image, Ob.withCoeff_id, Term.map_id]
  rw [heq, Link.arr_id, Ob.withCoeff_id, Ob.map_id, inf_eq_left.mpr hle] at h
  exact h

theorem natural_lim : (t.limEval m e).Natural m.tgt where
  bot C _ _ y := by
    obtain ⟨w, hw⟩ := t.total y
    exact (t.tracks_lim m he hw _).unique
      ((UPLink.Cut.bot _).congr (he.mono fun _ hk => (hk.bot C w.row).symm))
  top C _ _ y := by
    obtain ⟨w, hw⟩ := t.total y
    exact (t.tracks_lim m he hw _).unique
      ((env_full m C w).congr (he.mono fun _ hk => (hk.top C w.row).symm))

  sup y T V := by
    obtain ⟨w, hw⟩ := t.total y
    exact (t.tracks_lim m he hw _).unique
      (((t.tracks_lim m he hw T).sup (t.tracks_lim m he hw V)).congr
        (he.mono fun _ hk => (hk.sup w.row T V).symm))
  inf y T V := by
    obtain ⟨w, hw⟩ := t.total y
    exact (t.tracks_lim m he hw _).unique
      (((t.tracks_lim m he hw T).inf (t.tracks_lim m he hw V)).congr
        (he.mono fun _ hk => (hk.inf w.row T V).symm))
  exterior C _ _ y _ h := by
    obtain ⟨w, hw⟩ := t.total y
    have hm := UPLink.Cut.full (Finset.univ.ten fun _ : C => m)
    rw [src_ten, tgt_ten] at hm
    exact (t.tracks_lim m he hw _).unique
      ((hm.mul (t.cut hw h)).congr (he.mono fun _ hk => (hk.exterior C w.row h).symm))
  image y z _ hf T := by
    obtain ⟨w, hw⟩ := t.total y
    obtain ⟨v, hv⟩ := t.total z
    exact (t.tracks_lim m he hv _).unique
      (t.image_aux m he hw hv hf (t.tracks_lim m he hw T))
  preimage {C} _ _ y z _ hf T := by
    obtain ⟨w, hw⟩ := t.total y
    obtain ⟨v, hv⟩ := t.total z
    exact (t.tracks_lim m he hw _).unique
      ((((t.arr hw hv hf).withCoeff m C).comap (t.tracks_lim m he hv T)).congr
        (he.mono fun _ hk => (hk.preimage w.row v.row hf T).symm))

  amp y z T := by
    obtain ⟨w, hw⟩ := t.total y
    obtain ⟨v, hv⟩ := t.total z
    have h := (t.tracks_lim m he hw T).mul (col_full v)
    rw [← env_mul] at h
    exact (t.tracks_lim m he (t.mul hw hv) _).unique
      (h.congr (he.mono fun _ hk => (hk.amp w.row v.row T).symm))
  rename r y T := by
    obtain ⟨w, hw⟩ := t.total y
    exact (t.tracks_lim m he hw _).unique
      (((UPLink.Arr.rename m r w.col).comap (t.tracks_lim m he hw T)).congr
        (he.mono fun _ hk => (hk.rename r w.row T).symm))
  peel {C C' _} _ _ _ _ _ r y z T := by
    obtain ⟨w, hw⟩ := t.total y
    obtain ⟨v, hv⟩ := t.total z
    exact (t.tracks_lim m he (t.mul hw hv) _).unique
      (((UPLink.Arr.peel m r w.col v.col).comap
        ((t.tracks_lim m he hw T).mul (env_full m C' v))).congr
        (he.mono fun _ hk => (hk.peel r w.row v.row T).symm))

end Harness

namespace Portfolio

variable {I : Type 1} [Preorder I] {p : Portfolio s Ω I}

def back (i) {j} (e : (p.prog j).Eval Φ) : (p.prog i).Eval Φ where
  atWord C _ y T := e.atWord C y (p.later T j)

section
variable (hp : p.Law) {i j} (h : i ≤ j)
  {e : (p.prog j).Eval Φ} {M : G.Ob} (he : e.Natural M)
include h

theorem back_eq (y : Φ.Link) (T : (p.prog i).Tpl C y.src) :
    (back i e).atWord C y T = e.atWord C y ((p.step h).lift T) :=
  congrArg _ (p.later_of_le h T)

include hp he

theorem natural_back : (back i e).Natural M where
  bot C _ _ y := by
    rw [back_eq h, ← Prog.Step.ext_lift _ (.refl C), Stage.Ext.lift_bot, he.bot]
  top C _ _ y := by
    rw [back_eq h, ← Prog.Step.ext_lift _ (.refl C), Stage.Ext.lift_top, he.top]
  sup {C} _ _ y T V := by
    rw [back_eq h, back_eq h, back_eq h, ← Prog.Step.ext_lift _ (.refl C), Stage.Ext.lift_sup,
      he.sup, Prog.Step.ext_lift, Prog.Step.ext_lift]
  inf {C} _ _ y T V := by
    rw [back_eq h, back_eq h, back_eq h, ← Prog.Step.ext_lift _ (.refl C), Stage.Ext.lift_inf,
      he.inf, Prog.Step.ext_lift, Prog.Step.ext_lift]

  exterior C _ _ y _ hX := by
    rw [back_eq h, (hp.natural h).exterior _ _ hX, he.exterior _ _ hX]
  image y z _ hf T := by
    rw [back_eq h, back_eq h, (hp.natural h).image hf, he.image _ _ hf]
  preimage y z _ hf T := by
    rw [back_eq h, back_eq h, (hp.natural h).preimage hf, he.preimage _ _ hf]
  amp y z T := by
    rw [back_eq h, back_eq h]
    -- lift_amp template target has index `y.src * z.src`, defeq `(y*z).src`.
    exact (congrArg (e.atWord _ (y*z)) ((hp.natural h).amp z.src T)).trans (he.amp ..)
  rename r y T := by
    rw [back_eq h, back_eq h, (hp.natural h).rename, he.rename]
  peel r y z T := by
    rw [back_eq h, back_eq h]
    exact (congrArg (e.atWord _ (y*z)) ((hp.natural h).peel r z.src T)).trans (he.peel ..)
end

theorem intoRecord (hp : p.Law)
    (t : Harness Φ F Ψ) (m : F.UPLink)
    {cursor : ι → I} (hc : Tendsto cursor U atTop)
    (e : ∀ k, (p.prog (cursor k)).Eval Φ)
    (he : ∀ k, (e k).Natural (m.src k)) :
    ∃ r : p.Record Ψ,
      r.Coherent m.tgt ∧ p.Tracks t m cursor e r := by
  have hb (i) : ∀ᶠ k in (U : Filter ι), (back i (e k)).Natural (m.src k) :=
    (hc.eventually (eventually_ge_atTop i)).mono fun k h => natural_back hp h (he k)

  refine ⟨⟨fun i => t.limEval m (fun k => back i (e k))⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun i => t.natural_lim m (hb i)
  · intro i j h C _ _ y T
    obtain ⟨w, hw⟩ := t.total y
    refine (t.tracks_lim m (hb j) hw _).unique ((t.tracks_lim m (hb i) hw T).congr ?_)
    filter_upwards [hc.eventually (eventually_ge_atTop j)] with k hk
    replace hk : j ≤ cursor k := hk
    have hl := (hp.trans (.refl C) y.src h hk).lift_eq T
    rw [Stage.Ext.trans_lift] at hl
    exact (back_eq (h.trans hk) w.row T).trans
      ((congrArg ((e k).atWord C w.row) hl.symm).trans (back_eq hk w.row _).symm)
  · intro C _ _ i y w hw T
    exact t.tracks_lim m (hb i) hw T

end Portfolio

public theorem inking : Inking where
  row := by
    intro s Ω g q u α _ A d hd G _ _ _ _ _ _ _ Φ _ _ _ m hm
    exact Prog.ink_natural u hd m hm
  limit := by
    intro s Ω I _ p hp ι _ U G J _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Φ _ _ _ F _ _ _ _ Ψ _ _ _ t m cursor hc e he
    exact Portfolio.intoRecord hp t m hc e he
