module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Theater
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Plays

/-! Laws for theta, including step and stack on slots. -/

@[expose] public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable (h : C.Covers G s)


lemma theta_step (r : J → I) (hr : Lin v (u ∘ r))
    {x : (h.wx u).Tray} {y : (h.wx v).Tray} (hx : x.Blank) (hy : y.Blank)
    (e : (h.step r hr).MatchTray x y) (sx : h.TrayOK x) :
    (h.panelTxn r hr hx hy e).Matches (h.pull r hr)
      (h.theta u x.w x.ps) (h.theta v y.w y.ps) :=
  (h.theta_step_model r hr hx.valid sx.word e.w).desc
    (h.theta_π _ sx.cuts) (h.theta_π _ (sx.step_mk e).cuts)
    (((h.inkAlong r hr).natRel_π hx hy e).trunc (h.tm u) (h.tm v) (reindexNT s r hr) (h.step_tm r hr))
    (h.epi_π _ hx)
    (h.panelPM_nil hx.valid) (h.panelPM hx) (h.panelPM hy)
    (rays_reindexNT s r hr)

lemma theta_join (hz : C.Covers G z) (d : SplitZone s t z)
    {x : ((hz.left d).wx u).Tray} {y : ((hz.right d).wx u).Tray} {w : (hz.wx u).Tray}
    (p : WX.Limb.QWeft (hz.limbL d u) (hz.limbR d u) (.clear _) x y w)
    (hp : hz.FixedPair d p.toWeft)
    (sx : (hz.left d).TrayOK x) (sy : (hz.right d).TrayOK y) (sw : hz.TrayOK w) :
    (hz.panelStack d p).Matches (hz.tensor d u)
      ((hz.left d).theta u x.w x.ps) ((hz.right d).theta u y.w y.ps)
      (hz.theta u w.w w.ps) :=
  (hz.theta_join_model d _ hp sx.word sy.word sw.word).desc
    ((hz.left d).theta_π _ sx.cuts) ((hz.right d).theta_π _ sy.cuts) (hz.theta_π _ sw.cuts)
    (((hz.inkPair d u).natRel_π p).trunc _ _ _ (d.stackNT u) (hz.join_tm d))
    ((hz.left d).epi_π _ p.left_blank) ((hz.right d).epi_π _ p.right_blank)
    ((hz.left d).panelPM_nil p.left_blank.valid) ((hz.left d).panelPM p.left_blank)
    ((hz.right d).panelPM_nil p.right_blank.valid) ((hz.right d).panelPM p.right_blank)
    (hz.panelPM p.final_blank)
    d.rays_stackNT_left d.rays_stackNT_right

open QSlot

lemma theta_res (x) {ps qs} (hp : h.CutsOK ps) (hq : h.CutsOK qs)
    (f : Restr ((h.ink u).pa x) ps qs) :
    (h.theta u x ps).Natural (h.theta u x qs) (h.onMap (res ((h.ink u).pa x) ps qs f)) := by
  let g := π ((h.ink u).pa x) ps
  have : Epi (h.onMap g) :=
    inferInstanceAs (Epi (((Functor.whiskeringLeft _ _ _).obj _).map g))
  apply Theta.natural_desc (π := h.onMap g) (h.theta_π x hp)
  unfold g
  rw [onMap,onMap,← Functor.whiskerLeft_comp,π_res]
  exact h.theta_π x hq


variable {x y : I × Cab k → Wrd ↥s} {ps qs : List (Cut (h.wx u).T)}
  {d : (h.wx u).T} {d₀ : NT u s}

/-- Playing with the placement action, paying a nominal fee. -/
abbrev Plays (d₀ : NT u s)
    (f : Sat ((h.ink u).slot x ps) ((h.ink u).slot y qs) d) :=
  Theta.Plays (h.tm u) (h.theta u x ps) (h.theta u y qs) d₀ f

lemma plays_eval (a : Gate (h.wx u).b ↥s) (ha : a.WF)
    (e : ps = a.cuts (h.wx u).dial) (hp : h.CutsOK ps)
    (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
    (hf : (h.wx u).station.Has ps d f)
    (sg : ∀ i, (f i).Single (a.key i)) (mf : FixedMat f)
    (le : d ≤ (h.tm u).lin d₀) :
    h.Plays d₀ ((h.ink u).push ((h.wx u).station.eval ps d f)) :=
  ⟨le,h.theta_eval a ha e hp sx sy hf sg mf le⟩

lemma plays_works (a : Gate (h.wx u).b ↥s)
    (hp : h.CutsOK (a.cuts (h.wx u).dial))
    (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
    (hf : (h.wx u).station.Works a d f) (mf : FixedMat f)
    (le : d ≤ (h.tm u).lin d₀) :
    h.Plays d₀ ((h.ink u).push ((h.wx u).station.eval (a.cuts (h.wx u).dial) d f)) :=
  h.plays_eval a hf.wf rfl hp sx sy hf.has hf.single mf le

variable {h}

lemma Plays.after_descend (hp : h.CutsOK ps) (hq : h.CutsOK qs)
    {f : Sat ((h.ink u).slot x ps) ((h.ink u).slot y ps) d}
    (hf : h.Plays d₀ f)
    (hx : Restr ((h.ink u).pa x) ps qs) (hy : Restr ((h.ink u).pa y) ps qs) :
    h.Plays d₀ (f.descend hx hy) :=
  hf.descend hx hy (h.theta_res _ hp hq hx) (h.theta_res _ hp hq hy)

lemma Plays.push_descend (hp : h.CutsOK ps) (hq : h.CutsOK qs)
    {f : Sat ((h.wx u).station.slot x ps) ((h.wx u).station.slot y ps) d}
    (hf : h.Plays d₀ ((h.ink u).push f))
    (hx : Restr ((h.wx u).station.X x) ps qs) (hy : Restr ((h.wx u).station.X y) ps qs) :
    h.Plays d₀ ((h.ink u).push (f.descend hx hy)) :=
  (h.ink u).push_descend f hx hy ▸ hf.after_descend hp hq _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
