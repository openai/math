module
public import OAI.NumberTheory.BSD.C13.Joint.API
public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VerticalPacket
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.RF.Closure
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.C13.Joint.Platform
import OAI.NumberTheory.BSD.C08.Ext.VerticalRed
import OAI.NumberTheory.BSD.C06.Decor.Short

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C13.Joint.Assembly
open AC

variable {A : AC} {U V W U' V' W' : A.Bundle}
variable (d : U ≅ᵦ W) (k : V ≅ᵦ W) (d' : U' ≅ᵦ W') (k' : V' ≅ᵦ W')

theorem cancel :
    d.hom = k.hom ∘ᵦ (d.trans k.symm).hom := by
  apply Bundle.Hom.ext_fiber
  change d.fiber.hom = k.fiber.hom ∘ₒ k.fiber.symm.hom ∘ₒ d.fiber.hom
  rw [← Obj.Hom.assoc]; simp

theorem through {f : U ⟶ᵦ U'} {g : V ⟶ᵦ V'} {t : W ⟶ᵦ W'}
    (hf : d'.hom ∘ᵦ f = t ∘ᵦ d.hom) (hg : k'.hom ∘ᵦ g = t ∘ᵦ k.hom) :
    (d'.trans k'.symm).hom ∘ᵦ f = g ∘ᵦ (d.trans k.symm).hom := by
  have sq : Sq k.fiber.hom k'.fiber.hom g.fiber t.fiber := ⟨congrArg Bundle.Hom.fiber hg⟩
  have sf : Sq d.fiber.hom d'.fiber.hom f.fiber t.fiber := ⟨congrArg Bundle.Hom.fiber hf⟩
  exact Bundle.Hom.ext_fiber (sf.vert sq.vinv).w

end OAI.NumberTheory.BSD.C13.Joint.Assembly

namespace OAI.NumberTheory.BSD.C13.Joint
open C07 AG

variable [RFClosed] [BagAPI]
variable {X : Case} {S T : ArithSys} {G : PhaseGroup} {e : S.Ext T}
variable {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
variable (v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k)
variable {d : ℕ} (D : Kit S X.E G (Fin d)) {K K' : ℝ} (h : D.Good K R)

variable (h' : (D.reborn h v.renew).Good K' R')

namespace Assembly

variable [VerticalAPI]
variable {v D h h'}
variable (p : ∀ B w, Platform v D h h' B w)
variable (hd : 0 < d)

variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [MarkAPI] [LexCogenAPI]

theorem restrict_box {B C : Box} (le : C ≤ B) (w : ℝ) :
    ∃ f : (p B w).F.Hom (p C w).F, ∀ a,
      ((p C w).diag a).hom ∘ᵦ f.eval _ =
        Spine.res _ le w a ∘ᵦ ((p B w).diag a).hom :=
  (p B w).lift (p C w).toMount v.hasLines _
    (fun a b s _ => Spine.act_res _ h' w a b le s)
    (fun a => ⟨_, genArrow_sq v D h (((D.rebornLink h v.renew).r a.degree).res le w)⟩)

theorem radix (B : Box) (q : goodPrimes X.E) {w w' : ℝ} (le : w ≤ w') :
    ∃ f : (p B w).F.Hom (p B w').F, ∀ a,
      ((p B w').diag a).hom ∘ᵦ f.eval _ =
        Spine.srad _ B q le a ∘ᵦ ((p B w).diag a).hom :=
  (p B w).lift (p B w').toMount v.hasLines _
    (fun a b s _ => Spine.act_srad _ h' B a b q le s)
    (fun a => ⟨_, genArrow_sq v D h (((D.rebornLink h v.renew).r a.degree).srad B q le)⟩)

include hd in
theorem mask [MarkRR] (B : Box) (w : ℝ) (u : Set (Z G)) :
    ∃ f : (p B w).F.gen.Hom (p B w).F.gen, ∀ a,
      Sq ((p B w).diag a).fiber.hom ((p B w).diag a).fiber.hom
        (f.eval (vWidth X a.val 0)) (Spine.projection (D.reborn h v.renew) B w u a) := by
  have : ((e.plus.map X.E).tensorRight (v.J.eval 0)).F.G.Scaling := by
    change ((v.J.eval 0).fiber.tensRight.comp e.F.G).Scaling
    infer_instance
  exact (p B w).lift_gen (p B w).toMount v.hasLines _
    (fun a b => Spine.act_projection _ h' B w a b hd u)
    (fun a => ⟨_, genArrow_sq v D h (Spine.rel_projection D h v.renew B w u a)⟩)

variable [LexRedAPI] [SlotAPI]

theorem cross [AC.BarePlace.EvalGap]
    (q : goodPrimes X.E) {t : ℝ} (ht : 0 < t)
    {B C : Box} (hc : CrossSpec q t B C) (w : ℝ) :
    let z := (T.goodEnv X.E).place q
    let P := z.point t ht
    let cmp (B) (a : Tooth X d) :=
      (p B w).F.compareEval P _ ∘ₒ P.map ((p B w).diag a).symm.hom
    ∃ f : ((p B w).F.red P).Hom ((p C w).F.red P), ∀ a,
      Sq (cmp B a) (cmp C a)
        (z.wrapRKHom t _ _ (Spine.cross (D.reborn h v.renew) q t B C w a))
        (f.eval (vWidth X a.val 0)) := by
  intro z P cmp
  refine (p B w).lift_red (p C w).toMount P v.hasLines _
    (fun a b s _ => Spine.act_cross _ h' w a b q ht hc s) ?_
  intro a
  refine ⟨_, v.redHom_sq q t ht (toothSlot D h B w a.val) (toothSlot D h C w a.val)
    (Spine.cross D q t B C w a) ?_⟩
  rw [toothLink, toothLink]
  exact ((D.rebornLink h v.renew).r a.degree).cross q hc w

variable [MarkRR]

def build : Joint X (D.reborn h v.renew) where
  V B w := (p B w).F
  linear B w := (p B w).linear
  rate B w := (p B w).speed
  weighed B w := (p B w).weighed
  rate_le B w := (p B w).speed_le
  diag B w {_} ha := (p B w).diag ⟨_,ha⟩
  res le w := (restrict_box p le w).choose
  srad B q {_ _} le := (radix p B q le).choose
  mask B w u := (mask p hd B w u).choose
  packet B w := (p B w).packet
  diag_res {_ _} le w {_} ha := (restrict_box p le w).choose_spec ⟨_,ha⟩
  diag_srad B q {_ _} le {_} ha := (radix p B q le).choose_spec ⟨_,ha⟩
  diag_mask B w {_} ha {u} _ := ((mask p hd B w u).choose_spec ⟨_,ha⟩).w
  diag_packet B w {_} ha := (p B w).reads ⟨_,ha⟩
  cross_lift _ q {_} ht {_ _} hc w := by
    obtain ⟨f,hf⟩ := cross p q ht hc w
    exact ⟨f, fun ha => (hf ⟨_,ha⟩).w.symm⟩

theorem aligns : (build p hd).Aligns := by
  intro B w
  let k := Spine.knot _ h' B w
  refine ⟨{
    iso := fun ha => ((p B w).diag ⟨_,ha⟩).trans (k ⟨_,ha⟩).symm
    naturality := ?_
    diag_eq := fun ha => cancel ((p B w).diag ⟨_,ha⟩) (k ⟨_,ha⟩)
  }⟩
  intro _ _ ha hb s hs
  let a : Tooth X d := ⟨_,ha⟩
  let b : Tooth X d := ⟨_,hb⟩
  exact through _ (k a) _ (k b)
    ((p B w).spine a b (by rw [a.wt_eq, b.wt_eq]; exact hs))
    (Spine.knot_act _ h' B w a b s)

theorem connected : (build p hd).Connected v D h := by
  intro B w a ha
  let i : Tooth X d := ⟨a,ha⟩
  have notch {U W} (hu : GoodWidthIn {lam X} U) (hw : W = vWidth X a 0 + U) :
      Notch i U W := ⟨hu, by rw [i.wt_eq]; exact hw⟩
  refine ⟨{
    iso := fun {U W} hu hw => (p B w).sound.iso (a := i) (T := U) (W := W) (notch hu hw)
    naturality := ?_
    diag_eq := ?_ }⟩
  · exact fun hu hu' hw hw' _ hs =>
      (p B w).sound.tooth (notch hu hw) (notch hu' hw') hs
  rfl

end Assembly
end OAI.NumberTheory.BSD.C13.Joint

namespace OAI.NumberTheory.BSD.C13.Joint
open C07 AG

theorem transfer [stage.GradeAPI] [stage.SetupAPI] (X : Case) (A : AC) : Rack.Transfer X A :=
  fun _ _ _ e₁ _ e₃ f g h m p U _ =>
    BLex.short_of_balance f g e₁ e₃ h m .zero p (.ofTag U)

public theorem jointAPI [RFClosed] [VerticalAPI] [VerticalPacketAPI] [SlotAPI] [RFUnique]
    [BLex.ScoreAPI] [stage.GradeAPI] [stage.SetupAPI] [stage.PDDAPI]
    [EncodeAPI] [MarkAPI] [MarkRR]
    [LexMod.XPStageAPI] [LexMod.XPAPI] [LexCutXP] [LexRedAPI]
    [LexSiteAPI] [LexCogenAPI] [LexLength] [SplitRank] [DecorGridAPI] :
    JointAPI := by
  constructor
  intro _ _ X _ _ _ _ _ _ v _ hd D _ _ h h'
  let p (B) (w) := (exists_platform v D h h' B w hd (transfer X _)).some
  exact ⟨Assembly.build p hd, Assembly.aligns p hd, Assembly.connected p hd⟩

end OAI.NumberTheory.BSD.C13.Joint
