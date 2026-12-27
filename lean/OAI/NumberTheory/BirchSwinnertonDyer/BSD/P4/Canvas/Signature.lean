module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TunnelUnit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Packet.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.TermSES
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas

open SharedCat Rect Env
open scoped ZeroObject

universe u v
variable {p : Cfg} [fl : Flooring p] {M : Type} {s : Set ℝ} [Finite M]
  {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {σ : ExactData E}
  (X : Canvas p M s σ)

local notation "↑ₕ" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "κ" => ↑ₕPIP.const

structure Signature (K : CochainComplex E ℤ) where
  sign : X.native.chain ⟶ (κ).obj ((↑ₕ(inc σ)).obj K)
  quasi : QuasiIso sign

/-! ## The test -/

private lemma ge (b : ℤ) (hb : b ≤ 0) : X.native.chain.IsGE b := by
  have : X.native.chain.IsStrictlyGE b := (CochainComplex.isStrictlyGE_iff ..).mpr
    (fun n hn => (X.native.sketch.marked s).neg n (hn.trans_le hb))
  infer_instance

private lemma passes (n : ℤ) : Packet.Pass σ X.native.chain n := by
  intro t ht
  apply t.tower.pass_of_terms
  have h := X.native.chain_test (Tunnel.stdHom t.f) (Tunnel.stdHom t.g) (fun _ => ht _)
  exact fun i => h.f i

theorem signature_exists (X : Canvas p M s (empty E))
    (hs : s.Infinite)
    {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]
    (J : D ⥤ E) [J.PreservesZeroMorphisms] [J.Full] [J.Faithful]
    (hb : ∀ e, ∃ (d : D) (i : e ⟶ J.obj d), Mono ((free E).map i)) :
    ∃ K : CochainComplex D ℤ, (∀ n, n < 0 → IsZero (K.X n)) ∧
      Nonempty (X.Signature ((↑ₕJ).obj K)) := by
  obtain ⟨K,hK,f,hf⟩ := Packet.free_resolution (X.ge 0 le_rfl) X.native.pp
    (fun n => X.native.constant n (large_all hs n)) X.passes J (fun e => by
      obtain ⟨d,i,hi⟩ := hb e
      exact ⟨_, ⟨d,⟨Iso.refl _⟩⟩,i,hi⟩)
  exact ⟨K,hK,⟨⟨f,hf⟩⟩⟩

variable {C D : Type*} [Category.{max u v} C] [Category.{max u v} D]
  [Abelian C] [Abelian D]
  {K : CochainComplex E ℤ} (W : Wash σ C)

namespace Wash

def tunnel : Tunnel (Envelope σ) C := Tunnel.std (Env.lift σ _ W.ses)

def unit : Env.inc σ ⋙ W.tunnel.base ⟶ W.functor :=
  (Env.liftIso σ _ W.ses).hom

instance : IsIso W.unit :=
  inferInstanceAs (IsIso (Env.liftIso σ _ W.ses).hom)

def unitK (K : CochainComplex E ℤ) :
    (↑ₕW.tunnel.base).obj ((↑ₕ(Env.inc σ)).obj K) ⟶ (↑ₕW.functor).obj K :=
  (W.unit.mapHomologicalComplex _).app K

instance : IsIso (W.unitK K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro i
  exact inferInstanceAs (IsIso (W.unit.app _))

end Wash

def leave :
    (↑ₕW.tunnel.pip).obj X.native.chain ⟶ (X.paint W).chain :=
  X.native.over (X.paint W) W.tunnel (X.ink.whisker W.unit) (Set.Subset.refl s)

instance : IsIso (X.leave W) :=
  X.native.iso_over (X.paint W) W.tunnel _ (Clear.of_isIso s (X.ink.whisker W.unit))

open StdD _root_.HomologicalComplex HomologicalComplex in
theorem finite_packet (j : ℤ) (hj : Large s (j+1)) (balanced : E → Prop)
    (hb : ∀ e, ∃ d, balanced d ∧ ∃ i : e ⟶ d, Mono ((inc σ).map i)) :
    ∃ K : CochainComplex E ℤ, (∀ i, j-1 ≤ i → i ≤ j+1 → balanced (K.X i)) ∧
      ∀ W : Wash σ C, Nonempty ((X.paint W).chain.homology j ≅
        ((κ).obj ((↑ₕW.functor).obj K)).homology j) := by
  obtain ⟨K,hK,x,hx⟩ := Packet.exists_packet
    (X.ge (min 0 (j-1)) (by omega)) (n := j+1) (by omega)
    (fun i hi => X.native.constant i (hj.mono (by omega))) (X.passes _) (P := balanced) hb
  refine ⟨K,fun i hi => hK.terms i (by omega),fun W => ?_⟩
  -- Transport the comparison via tunnel:
  -- chain at wash ≅ native chain ← truncation → packet ≅ packet at wash,
  -- where the arrows are transported in D; now read degree j.
  have := (hx.pushed W.tunnel.pip).iso j (by omega)
  have := (Packet.through_lower (j+1) X.native.chain).pushed W.tunnel.pip j (by omega)
  exact ⟨(asIso (homologyMap (X.leave W) j)).symm ≪≫
    (asIso (coh (push W.tunnel.pip (lower (j+1) _)) j)).symm ≪≫
    asIso (coh (push W.tunnel.pip x) j) ≪≫
    asIso (homologyMap (W.tunnel.putChain (W.unitK K)) j)⟩

namespace Signature
variable {X} (a : X.Signature K) (W : Wash σ C)

/-- Signature evaluated at any wash. -/
def dispatch : (X.paint W).chain ⟶ (κ).obj ((↑ₕW.functor).obj K) :=
  inv (X.leave W) ≫ (↑ₕW.tunnel.pip).map a.sign ≫ W.tunnel.putChain (W.unitK K)

instance : QuasiIso (a.dispatch W) := by
  have := a.quasi
  unfold dispatch
  infer_instance

@[reassoc]
lemma leave_dispatch :
    X.leave W ≫ a.dispatch W =
      (↑ₕW.tunnel.pip).map a.sign ≫ W.tunnel.putChain (W.unitK K) :=
  IsIso.hom_inv_id_assoc _ _

variable (W' : Wash σ D) (F : Tunnel C D)
    (τ : W.functor ⋙ F.base ⟶ W'.functor)

private lemma leave_lift :
    ∃ α : W.tunnel.comp F ⟶ W'.tunnel, ∀ e,
      F.base.map (W.unit.app e) ≫ τ.app e =
        α.base.app ((inc σ).obj e) ≫ W'.unit.app e := by
  let β : inc σ ⋙ (W.tunnel.comp F).base ⟶ inc σ ⋙ W'.tunnel.base :=
    Functor.whiskerRight W.unit F.base ≫ τ ≫ inv W'.unit
  refine ⟨Tunnel.liftHom _ _ (Env.liftHom β), fun e => ?_⟩
  erw [Tunnel.liftHom_base, Env.liftHom_app β e]
  dsimp only [β, NatTrans.comp_app, Functor.whiskerRight_app]
  erw [Category.assoc, Category.assoc, ← NatTrans.comp_app (inv W'.unit) W'.unit,
    IsIso.inv_hom_id, NatTrans.id_app, Category.comp_id]

private lemma paste
    {A B R : Type*} [Category* A] [Category* B] [Category* R]
    (U : A ⥤ B) (V : A ⥤ R) (G : B ⥤ R) (α : U ⋙ G ⟶ V)
    {X K : A} {Y L : B} {Z M : R}
    (s : X ⟶ K) (d : Y ⟶ L) (e : Z ⟶ M)
    (f : U.obj X ⟶ Y) [IsIso f] (j : U.obj K ⟶ L)
    (g : V.obj X ⟶ Z) (k : V.obj K ⟶ M)
    (h : G.obj Y ⟶ Z) (l : G.obj L ⟶ M)
    (hf : f ≫ d = U.map s ≫ j) (hg : g ≫ e = V.map s ≫ k)
    (hh : G.map f ≫ h = α.app X ≫ g) (hl : G.map j ≫ l = α.app K ≫ k) :
    h ≫ e = G.map d ≫ l := by
  erw [← cancel_epi (G.map f), ← Category.assoc, hh, Category.assoc, hg,
    ← α.naturality_assoc, Functor.comp_map, ← hl, ← G.map_comp_assoc f, hf,
    G.map_comp_assoc]

/-- Naturality, over a tunnel. The front map on Paint is induced by
whiskering with τ; the back map is τ applied to the packet. -/
lemma dispatch_over :
    (X.paint W).over (X.paint W') F (X.ink.whisker τ) (Set.Subset.refl s) ≫
      a.dispatch W' =
    (↑ₕF.pip).map (a.dispatch W) ≫
      F.putChain (K := (↑ₕW.functor).obj K) ((τ.mapHomologicalComplex _).app K) := by
  obtain ⟨α, h⟩ := leave_lift W W' F τ
  have front :
      (↑ₕF.pip).map (X.leave W) ≫
        (X.paint W).over (X.paint W') F (X.ink.whisker τ) (Set.Subset.refl s) =
      (α.pip.mapHomologicalComplex _).app X.native.chain ≫ X.leave W' :=
    X.native.over_paste (X.paint W) (X.paint W') W.tunnel F α (X.ink.whisker W.unit)
      (X.ink.whisker τ) (X.ink.whisker W'.unit) (Set.Subset.refl s) (Set.Subset.refl s)
      (fun _ => h _)
  let e : (↑ₕF.base).obj ((↑ₕW.functor).obj K) ⟶ (↑ₕW'.functor).obj K :=
    (τ.mapHomologicalComplex _).app K
  have he : (↑ₕF.base).map (W.unitK K) ≫ e =
      (α.base.mapHomologicalComplex _).app ((↑ₕ(inc σ)).obj K) ≫ W'.unitK K :=
    HomologicalComplex.hom_ext _ _ fun i => h (K.X i)
  refine paste (↑ₕW.tunnel.pip) (↑ₕW'.tunnel.pip) (↑ₕF.pip) (α.pip.mapHomologicalComplex _)
    a.sign (a.dispatch W) (a.dispatch W')
    (X.leave W) (W.tunnel.putChain (W.unitK K))
    (X.leave W') (W'.tunnel.putChain (W'.unitK K))
    _ (F.putChain e) (a.leave_dispatch W) (a.leave_dispatch W') front ?_
  exact (W.tunnel.putChain_comp F (W.unitK K) e).trans
    ((congrArg ((W.tunnel.comp F).putChain (K := (↑ₕ(inc σ)).obj K)) he).trans
      (Tunnel.putChain_nat α (W'.unitK K)).symm)

@[reassoc]
lemma dispatch_map (U : Wash σ C) (τ : W.functor ⟶ U.functor) :
    (X.paint W).map (X.paint U) (X.ink.whisker τ) (Set.Subset.refl s) ≫ a.dispatch U =
      a.dispatch W ≫ (κ).map ((τ.mapHomologicalComplex _).app K) :=
  (a.dispatch_over W U (Tunnel.id C) τ).trans
    (congrArg (fun f => a.dispatch W ≫ f) (Tunnel.putChain_id _))

end Signature
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
