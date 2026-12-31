module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reception
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Sounding

/-!
# Sounding the vertical end

One fixed duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX
variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Filter _root_.Topology

namespace RX

/-- A Pace path providing the widths and ends, up to an ignored set. -/
def VSpan {p : Nat.Primes} {J I : Type} [Finite J] (U : UFrame I) (x : J)
    (ls : I → J → ℤ) (z : I → Cyc.Pt p) (n : I → Mark p) (u : ℝ) : Prop :=
  0 < u ∧ ∃ Q, (∀ i, 0 < Q i) ∧ VTraj.Pace U x ls Q z ∧
    ∀ᶠ i in U.f, (n i).w.val = Q i * u ∧ (n i).z.1 = z i

section
variable {K : Ac} [Tensor K] {P H T : WireSys K}
  {I R Z : Type} {β : Filter Z} {U : UFrame I}

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] in
private theorem evEcho (e : H.Echo T β) (σ : R → P.Spec H)
    (r : I → R) (z : I → Z)
    (picks : ∀ v : R → Z → Prop, (∀ k, ∀ᶠ t in β, v k t) → ∀ᶠ i in U.f, v (r i) (z i)) :
    EvSpec (S := P) (D := fun _ => T) U.f
      (fun i _ x => e.rep ((σ (r i)).sp x) (z i)) where
  top X := by
    simp only [show ∀ k, ((σ k).sp (⊤ : P.pred X)) = ⊤ from fun k => (σ k).sp_top]
    exact picks (fun _ t => e.rep (⊤ : H.pred X) t = ⊤) (fun _ => (e.cut X).top)
  bot X := by
    simp only [show ∀ k, ((σ k).sp (⊥ : P.pred X)) = ⊥ from fun k => (σ k).sp_bot]
    exact picks (fun _ t => e.rep (⊥ : H.pred X) t = ⊥) (fun _ => (e.cut X).bot)
  inc f x y h := by
    refine picks (fun k t => T.map f (e.rep ((σ k).sp x) t) ≤ e.rep ((σ k).sp y) t) (fun k => ?_)
    have h0 := (σ k).inc f h
    filter_upwards [e.map f ((σ k).sp x), (e.cut _).le_iff
      (H.map f ((σ k).sp x)) ((σ k).sp y)] with t hmap hle
    exact hmap.symm.trans_le (hle.mpr h0)
  cyl Y _ x := by
    simp only [Spec.sp_cyl]
    exact picks (fun k t => e.rep (H.ten.cyl Y ((σ k).sp x)) t =
      T.ten.cyl Y (e.rep ((σ k).sp x) t)) (fun k => e.cyl Y _)
  rank x := picks (fun k t => rk (e.rep ((σ k).sp x) t) = rk x) (fun k =>
    ((e.cut _).rank ((σ k).sp x)).mono (fun _ h => h.trans ((σ k).rk_sp x)))

end
end RX

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable {A : Stock W.bg.N.op W.store}
variable {J : Type} [Finite J]
variable {AH : Stock W.bg.N.op W.store}
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)
variable (g : Console W.M ((W.T.levelLock S).prod (Option J)).op A)
variable {B : Cloud} {Fcast : TFun W.bg.N.op B.N}
variable (w : Weather A AH B Fcast) (x y : J)
variable [(W.T.levelLock S).CanFold]

local notation "G" => Tower.Lock.prod (W.T.levelLock S) (Option J)

theorem answerV_blank_dist (ℓ : J → ℤ) (z : Cyc.Pt d.p) (n : Mark d.p)
    {X} (a b : (G).pred X) :
    dist (W.answerV d h S hs g y ℓ z n.w (blank g a))
      (W.answerV d h S hs g y ℓ z n.w (blank g b)) =
      separation (d := W.act d h) («G» := G) n (W.pickupV d h S hs y ℓ z) a b := by
  rw [answerV, answerV, output_blank (W.act d h).toPodium _ (W.bright d h).full,
    output_blank (W.act d h).toPodium _ (W.bright d h).full, Emb.dist_app, dist_toOp]
  rfl

variable {W d h S hs g w x y}
theorem Forecast.sounding {I : Type} {U : UFrame I}
    (hF : W.Forecast d h S hs g w x y)
    {ls z n u} (span : VSpan (p := d.p) U x ls z n u) :
    Sounding (k := W.rxKit) (d := W.act d h)
      g w (W.tunerRX d h S hs) y U n ls
      (fun i => W.pickupV d h S hs y (ls i) (z i)) u := by
  obtain ⟨hu,Q,pos,pace,ae⟩ := span
  refine ⟨hu, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact evEcho (W.tunerRX d h S hs).echo ((W.mic d h S hs).r.solo y)
      ls z (pace.sound y).picks
  · intro j hj _ a
    exact (pace.sound y).picks
      (fun ℓ z => (W.mic d h S hs).r.demo y ℓ ((W.T.levelLock S).axis j a) z =
        (W.mic d h S hs).r.still
          ((W.T.levelLock S).shift ((W.mic d h S hs).r.turn 1 ℓ j) a))
      (fun ℓ => (W.mic d h S hs).r.demo_quiet y ℓ j hj a)
  · intro _ a
    filter_upwards [ae, (pace.sound y).picks
      (fun ℓ z => (W.mic d h S hs).r.demo y ℓ ((W.T.levelLock S).axis (some y) a) z =
        (W.mic d h S hs).r.swing z a)
      (fun ℓ => (W.mic d h S hs).r.demo_loud y ℓ a)] with i hi e
    rw [hi.2]
    exact e
  · intro _ a b
    refine (hF pos pace hu (blank g a) (blank g b)).congr' (ae.mono ?_)
    intro i hi
    refine Eq.trans ?_ (W.answerV_blank_dist d h S hs g y (ls i) (z i) (n i) a b)
    exact congrArg (fun v => dist (W.answerV d h S hs g y (ls i) (z i) v (blank g a))
      (W.answerV d h S hs g y (ls i) (z i) v (blank g b))) (Subtype.ext hi.1.symm)

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
