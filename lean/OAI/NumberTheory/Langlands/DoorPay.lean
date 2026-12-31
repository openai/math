module

public import OAI.NumberTheory.Langlands.DoorWindow
import OAI.NumberTheory.Langlands.Low.Door.Step

/-!
# A door can pay for cuts

Incidence, scalar and rectangle laws use that salability is itself a
cylindrical subsystem. To show cuts, follow the partial dictionary
then narrow to the aperture; length picks up the width factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

set_option autoImplicit false

namespace LatticeModifications.PIT.Lamp

theorem wr_eq_fitted {B : Bench} (p : Lamp B)
    (fit : p.eye.Fitted) (h : p.eye.Rich) {X} (U : p.Cut X) (Y) :
    p.wr U Y = fit.port.cyl Y U := by
  classical
  have r : ∃ f : B.Arr X X, (p.eye.map f).range = U := by
    obtain ⟨g,hg⟩ := h.columns U U.incl
    obtain ⟨f,hf⟩ := h.onto (g ≫ₐ U.incl)
    exact ⟨f, by rw [hf, hg, U.range_incl]⟩
  rw [wr, dite_eq_left r, p.eye.map_wr, ← fit.wr]
  have k := fit.port.ten.cyl_push (p.eye.map r.choose) Y ⊤
  have top : fit.port.ten.cylSb Y (⊤ : p.Cut X) = ⊤ := fit.port.ten.cyl_top Y
  rw [Mor.push_top, top, Mor.push_top] at k
  exact k.symm.trans (congrArg _ r.choose_spec)

end LatticeModifications.PIT.Lamp

namespace Cloud

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}]
  (e : {x : ℝ // 0 < x})

abbrev narrow : (A.wideSocket e).port.Emb (A.armor.port e) :=
  (A.widen e).symm (A.widen_surjective e)

theorem narrow_len {X} (a : Sb ((A.wideSocket e).eye.eval X)) :
    (len _).sb ((A.narrow e).sb a) = (len _).sb a / e := by
  have k :
      (len _).sb ((A.narrow e).sb a) / (A.armor.port e).W =
        (len _).sb a / e :=
    (A.narrow e).asSpec.size a
  rwa [A.armor.w, div_one] at k

lemma narrow_map_tau [A.Central] (s : ℝ) (X) :
    (A.narrow e).map (tau (C := A.C) s ((A.wideSocket e).eye.eval X)) =
      (A.scalar e s).app ((A.armor.eye e).eval X) := by
  apply (A.widen e).map_injective
  rw [narrow, Porthole.Emb.map_symm, widen_map]
  rfl

end Cloud

namespace Low.Door

open CategoryTheory.Langlands

open LatticeModifications Lander

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  (L : Door A.center F)
  (d e : {x : ℝ // 0 < x})

lemma pay_showCut {X : A.center.N} {u : Sb (win e (F X))} {a}
    (h : L.Pair e.property u a) :
    (L.pay d e).holder.showCut u = (A.narrow e).sb a :=
  congrArg (A.narrow e).sb h.cut

lemma locker_rank (X : A.armor.B.N) :
    (L.locker e).c.rank X = A.armor.B.rank X :=
  L.rank_eq X

theorem pay_valid : (L.pay d e).holder.Valid where
  rank := L.locker_rank e
  compat := A.lamp_compat d e
  top X := (L.pay_showCut d e (L.top _ X)).trans (A.narrow e).app_top
  bot X := (L.pay_showCut d e (L.bot _ X)).trans (A.narrow e).app_bot
  inf h k :=
    (L.pay_showCut d e (L.inf (On.pair h) (On.pair k))).trans ((A.narrow e).app_inf _ _)
  sup h k :=
    (L.pay_showCut d e (L.sup (On.pair h) (On.pair k))).trans ((A.narrow e).app_sup _ _)
  sal_push _ {_ _} h := On.tau_push h _
  sal_pull _ {_ _} h := On.tau_pull h _
  map {_ _} f {_} h :=
    (L.pay_showCut d e (L.push f (On.pair h))).trans <|
      ((A.narrow e).push _ _).trans <| congrArg (fun g => Mor.push g _) ((A.narrow e).map_map f)
  comap {_ _} f {_} h :=
    (L.pay_showCut d e (L.pull f (On.pair h))).trans <|
      ((A.narrow e).pull _ _).trans <| congrArg (fun g => Mor.pull g _) ((A.narrow e).map_map f)
  push s {_ _} h :=
    (L.pay_showCut d e ((L.scalar _ s _).push (On.pair h))).trans <|
      ((A.narrow e).push _ _).trans <| congrArg (fun g => Mor.push g _) (A.narrow_map_tau e s _)
  pull s {_ _} h :=
    (L.pay_showCut d e ((L.scalar _ s _).pull (On.pair h))).trans <|
      ((A.narrow e).pull _ _).trans <| congrArg (fun g => Mor.pull g _) (A.narrow_map_tau e s _)
  wr Y h :=
    (L.pay_showCut d e (L.cyl Y (On.pair h))).trans <|
      ((A.narrow e).cyl _ _).trans <|
        ((A.lamp d e).wr_eq_fitted (A.armor.socket e).fit (A.armor.rich e) _ _).symm
  length {X u} hu := by
    change e.val / d.val * (len _).sb ((A.narrow e).sb (L.cut e.property u)) =
      (len C).sb u / d.val
    erw [Cloud.narrow_len, div_mul_eq_mul_div, mul_div_cancel₀ _ e.property.ne']
    exact congrArg (· / d.val) (L.size (On.pair hu))

end Low.Door
end OAI.NumberTheory.Langlands
