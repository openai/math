module

public import OAI.NumberTheory.BSD.C07.Persistence.Transfer
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C07.Payload.MosaicAPI
public import OAI.NumberTheory.BSD.C12.Test.API
import OAI.NumberTheory.BSD.C07.Pair.Plus.Detector
import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap
import OAI.NumberTheory.BSD.C07.Payload.Images
import OAI.NumberTheory.BSD.C12.Test.GenAPI
import OAI.NumberTheory.BSD.C12.Test.NeutralMore
import OAI.NumberTheory.BSD.Cat.LinkPre

/-!
# Calibration transfer proof

We identify both the paired Lex module at a portrait and its
through-cut submodule, using board identification on a tail
and lifting that connection via the chorus detector.
Then apply the invariance of H under paired transport.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C07

private theorem via {A B : Stage} {r : AddFun A B}
    {X Y : A.Obj} {x y : B.Obj} (l : r.Link Y y)
    (e : X ≅ₒ Y) (d : x ≅ₒ y) :
    ∃ k : r.Link X x, k.relIso l e d :=
  ⟨(l.pre e).relink d.symm, by
    simpa using ((l.pre e).rel_relink d.symm).symm.trans (l.rel_pre e)⟩

private theorem square {A B : Stage} {r : AddFun A B}
    {X X' Y Y' : A.Obj} {x x' y y' : B.Obj}
    {k : r.Link X x} {k' : r.Link X' x'} {l : r.Link Y y} {l' : r.Link Y' y'}
    {e : X ≅ₒ Y} {e' : X' ≅ₒ Y'} {d : x ≅ₒ y} {d' : x' ≅ₒ y'}
    {f : X ⟶ₒ X'} {g : x ⟶ₒ x'} {s : Y ⟶ₒ Y'} {t : y ⟶ₒ y'}
    (hk : k.relIso l e d) (hk' : k'.relIso l' e' d')
    (hf : e'.hom ∘ₒ f = s ∘ₒ e.hom) (hg : d'.hom ∘ₒ g = t ∘ₒ d.hom)
    (h : l.relHom l' s t) : k.relHom k' f g := by
  apply hk'.hom.cancel_left d'.injective
  rw [hf, hg]
  exact h.comp hk.hom

private theorem cuts {A B : Stage} {r : AddFun A B} [r.Exact]
    {X Y : A.Obj} {x y : B.Obj}
    {k : r.Link X x} {l : r.Link Y y} {e : X ≅ₒ Y} {d : x ≅ₒ y}
    {S : X.Cut} {T : x.Cut} {U : Y.Cut} {V : y.Cut}
    (hk : k.relIso l e d) (hs : e.hom.comap U = S) (ht : d.hom.comap V = T)
    (h : l.relCut U V) : k.relCut S T := by
  rw [← hs, ← ht]
  exact hk.hom.comap h

namespace Coupled

variable [RFClosed] {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)
variable (p : (κ → ℚ) → (η → ℚ) → Prop)
variable {A B : Stage} (r : AddFun A B)
variable (F : LexMod (widthChart E J) A) (H : LexMod (widthChart E J) B)

/-- Axial tail linkage on section functors. -/
structure OnTail where
  l {a c} : p a c → r.Link (F.eval (C.wt a c)) (H.eval (C.wt a c))
  vert {a b c} (ha : p a c) (hb : p b c) {y : Y}
    (hab : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    (l ha).relHom (l hb) (F.act _ _ s) (H.act _ _ s)
  horiz {a c d} (hc : p a c) (hd : p a d) {j : η}
    (hcd : AxisStep j c d)
    {s} (hs : s ∈ BSD.marks E ((C.z j).val.w (d j - c j))) :
    (l hc).relHom (l hd) (F.act _ _ s) (H.act _ _ s)

variable {C p r F H} (t : C.OnTail p r F H) [r.LExact]

include t in
theorem OnTail.lift [ChorusAPI] (h : C.Valid) (hp : C.IsTail p) (hj : J ≠ ∅) :
    Nonempty (LexMod.Link r F H) := by
  have hi : C.Intertwines p (F.push r) H (fun _ _ ha => (t.l ha).iso.hom) :=
    { vert ha hb _ step _ hs := (AddFun.Link.relHom_iff ..).mp (t.vert ha hb step hs)
      horiz hc hd _ step _ hs := (AddFun.Link.relHom_iff ..).mp (t.horiz hc hd step hs) }
  obtain ⟨k, _⟩ := hi.iso h hp (fun e => (hj e).elim) (fun _ _ ha => (t.l ha).iso.bijective)
  exact ⟨k⟩

def OnTail.sub [r.RExact] {U : F.Cut} {V : H.Cut}
    (hx : ∀ {a c} (ha : p a c), (t.l ha).relCut (U.eval _) (V.eval _)) :
    C.OnTail p r U.sub V.sub where
  l ha := (t.l ha).sub (hx ha)
  vert ha hb _ step _ hs := (t.vert ha hb step hs).subMap (hx ha) (hx hb) (U.act_map_le ..)
  horiz hc hd _ step _ hs := (t.horiz hc hd step hs).subMap (hx hc) (hx hd) (U.act_map_le ..)

end Coupled
end OAI.NumberTheory.BSD.C07

namespace OAI.NumberTheory.BSD.C07.Kit

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.ChorusAPI]
  [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI] [_root_.OAI.NumberTheory.BSD.C07.CoupledActAPI]
  [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI] [_root_.OAI.NumberTheory.BSD.Probes.API]
  [_root_.OAI.NumberTheory.BSD.C07.MosaicAPI] [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI]
  [_root_.OAI.NumberTheory.BSD.Horiz.UnaryAPI] [_root_.OAI.NumberTheory.BSD.Horiz.OKAPI]
variable {S T : ArithSys} {E : Geo} {G : PhaseGroup} {κ : Type} [Finite κ]
variable {D : Kit S E G κ} {D' : Kit T E G κ}
variable {P : Probes E S.A.N} {Q : Probes E T.A.N}
variable {K : ℝ} {f : S.Plus T} {R : Portrait κ}

omit [Probes.API] in
/-- Compare both modules in the H-difference. -/
private theorem Link.modules (l : Link f D D')
    (h : D.Valid K) (h' : D'.Valid K) (hr : R.Valid) (s) :
    Nonempty (LexMod.Link f.F.G (R.pair D).F.gen (R.pair D').F.gen) ∧
    Nonempty (LexMod.Link f.F.G (R.studio.through D s (R.diag D)).sub
      (R.studio.through D' s (R.diag D')).sub) := by
  let C := R.pair D
  let C' := R.pair D'
  have hc : C.Valid := hr.pair h
  have hc' : C'.Valid := hr.pair h'
  let p a c := C.Fit a c ∧ R.e ≤ C.cap a c R.i ()
  have hp : C.IsTail p := hc.cap_isTail R.i_range () R.e
  have fit {a c} (ha : p a c) : C'.Fit a c := ⟨ha.1.vert, ha.1.horiz⟩
  have hj : Portrait.J ≠ ∅ := by simp [Portrait.J]
  -- Choose tail evaluation links matching the board links.
  choose lk sp using fun a c (ha : p a c) =>
    via (l.board R.B R.w (.diag a) c)
      (hc.split ha.1).fiber (hc'.split (fit ha)).fiber
  let t : C.OnTail p f.F.G C.F.gen C'.F.gen := {
    l ha := lk _ _ ha
    vert {a b c} ha hb {y} step {v} hv := by
      refine square (sp _ _ ha) (sp _ _ hb)
        (congrArg AC.Bundle.Hom.fiber (hc.acts.y ha.1 hb.1 step hv))
        (congrArg AC.Bundle.Hom.fiber (hc'.acts.y (fit ha) (fit hb) step hv)) ?_
      exact l.pkt.board_vertical _ _ _ _ _
        (l.act R.i (keyOut E .E y (b R.i - a R.i) v) (.diag a) (.diag b) R.B R.w)
    horiz {a c d} hc0 hd {j} step {v} hv := by
      exact square (sp _ _ hc0) (sp _ _ hd)
        (congrArg AC.Bundle.Hom.fiber (hc.acts.z hc0.1 hd.1 step hv))
        (congrArg AC.Bundle.Hom.fiber (hc'.acts.z (fit hc0) (fit hd) step hv))
        (l.pkt.rel_horiz _ _ _ (hc.uni.2 (C.z j).property) c d hv)
  }
  -- To restrict to through, relate projector and single-diagonal cut.
  refine ⟨t.lift hc hp hj, (t.sub ?_).lift hc hp hj⟩
  intro a c ha
  apply AddFun.Link.relHom.comap
  · exact square (sp _ _ ha) (sp _ _ ha)
      ((hr.mosaic h).reads s ha.1)
      ((hr.mosaic h').reads s (fit ha))
      (l.rel_mask R.B R.w (.diag a) c s)
  · exact cuts (sp _ _ ha)
      ((hc.cuts ha.1).diag R.i () R.τ hr.slope ha.2).comap
      ((hc'.cuts (fit ha)).diag R.i () R.τ hr.slope ha.2).comap
      (l.pkt.rel_diag _ _ _ _ (.axis R.i) () (ha.1.horiz ()) R.τ R.l R.e)

omit [ChorusAPI] [CoupledActAPI] [Probes.API] [Horiz.PktAPI] [Horiz.UnaryAPI] [Horiz.OKAPI] in
private theorem reg
    (h : D.Valid K) (hr : R.Valid) (s) :
    (R.pair D).F.gen.Regular S.k.G ∧
    (R.studio.through D s (R.diag D)).sub.Regular S.k.G := by
  obtain ⟨_, hf⟩ := R.exists_fit
  have pic := hr.picture h hf
  have lin := (hr.pair h).linear.gen
  exact ⟨⟨lin, pic.good_gen.hasGood⟩,
    ⟨LexMod.Cut.isLinear _ lin, (pic.good_through s).sub.hasGood⟩⟩

private theorem Link.form (l : Link f D D')
    (hf : f.factor = 1) (h : D.Valid K) (h' : D'.Valid K)
    (hp : P.Good S.k.N) (hq : Q.Good T.k.N)
    (lk : Probes.Link f.base.F.N P Q) (hr : R.Valid) (s) (W) :
    R.form D' Q s W = R.form D P s W := by
  have H {X : LexMod (widthChart E Portrait.J) S.A.G}
      {Y : LexMod (widthChart E Portrait.J) T.A.G}
      (hx : X.Regular S.k.G) (hy : Y.Regular T.k.G)
      (k : Nonempty (LexMod.Link f.F.G X Y)) :
      Q.gen.H Y W = P.gen.H X W := by
    rw [hp.gen.api.H_pairing hq.gen hx hy f.pairing lk.gen k.some
      (f.scales_one hf).vol_obj W, one_smul]
  obtain ⟨k, k'⟩ := l.modules h h' hr s
  exact congrArg₂ (· - ·)
    (H (reg h hr s).1 (reg h' hr s).1 k)
    (H (reg h hr s).2 (reg h' hr s).2 k')

public theorem calTransfer : CalTransfer where
  transfer hc l hf h h' hp hq lk := {
    meas := hc.meas
    mix R hr {s} hs := by
      rw [l.form hf h h' hp hq lk hr s, hc.mix R hr hs, l.law]
  }

end OAI.NumberTheory.BSD.C07.Kit
