module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Nibble

/-! # Coloring path components by roots of unity: algebraicity -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

variable {k L R : Type} [Field k] [Field L] [CommRing R]
variable {X : QP k} {s : k →+* ℂ}
variable {N : ℕ} [NeZero N]

open ZMod (stdAddChar)

private lemma color [IsAlgClosed k] {f : X.space.pt s → ZMod N} (hf : Steady f) :
    ∃ v : X.space.Func, ∀ x : X.space.pt s, X.space.eval x v = stdAddChar (f x) := by
  have := s.charZero
  have hc : (gmPower k N).hom.IsEtCover :=
    ⟨(gmPower_etale_finite k N).2, (gmPower_etale_finite k N).1⟩
  let p (x : X.space.pt s) : (QP.gm k).space.pt s :=
    show ℂˣ from Units.mk0 (stdAddChar (f x)) (by
      intro h
      have := stdAddChar_pow_eq_one (f x)
      rw [h, zero_pow (NeZero.ne _)] at this
      exact zero_ne_one this)
  let e : X.space ⟶ (QP.gm k).space :=
    ⟨fun _ _ => show _ˣ from 1, by
      intro _ _ _ _ _ _ g _ _
      change (1 : _ˣ) = Units.map g.toMonoidHom 1
      rw [map_one]⟩
  have hp : IsLocallyConstant p := by
    have := X.space.locallyPathConnected_pt s
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (Joined.refl x)]
      with y (hy : Joined x y)
    exact Units.ext (congrArg stdAddChar (hf hy.symm))
  obtain ⟨w,-,hw⟩ := hc.full s e p hp.continuous (fun x => by
    exact Units.ext (stdAddChar_pow_eq_one (f x)))
  obtain ⟨v,hv⟩ := X.space.exists_func (fun x => Units.val (w.app _ x)) fun g he x =>
    congrArg Units.val (w.naturality g he x)
  refine ⟨v, fun x => ?_⟩
  rw [hv, hw]
  rfl

lemma color_bc [IsAlgClosed L] {f : X.space.pt s → ZMod N} (hf : Steady f)
    (j : k →+* L) (σ : L →+* ℂ) (hs : σ.comp j = s)
    (η : L →+* R) (i : k →+* R) (hi : η.comp j = i) :
    ∃ v : (X.space.bc i).Func, ∀ (ρ : R →+* ℂ) (_ : ρ.comp η = σ)
      (x : (X.space.bc i).pt ρ) (h : ρ.comp i = s),
      (X.space.bc i).eval x v = stdAddChar (f (X.space.map (.id _) h x)) := by
  subst s i
  obtain ⟨v,hv⟩ := color (X := X.bc j) (s := σ) (f := f) hf
  refine ⟨(X.bc j).space.funcBc η v, fun ρ hρ x h => ?_⟩
  subst σ
  exact (Sch.eval_funcBc (X := (X.bc j).space) η x v).trans ((hv x).trans (congrArg _
    (congrArg _ (X.space.map_id x).symm)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
