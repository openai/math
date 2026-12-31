module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongTestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CoreDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TilePrice
import OAI.NumberTheory.Langlands.TI.Relabel
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CoreEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Building a spectator model
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Elim

variable {O R S : Arith}

private theorem tiltSup_nil_le (A : O.Bundle) (B : R.Bundle)
    (h : ∀ p : A.Cut, ∃ q : B.Cut, (A.d p ≠ ⊥ → B.d q = A.d p) ∧ rk q = rk p) (t : ℝ) :
    A.tiltSup [] t ≤ B.tiltSup [] t := by
  simp only [Bundle.tiltSup, List.map_nil, List.sum_nil, EReal.coe_zero, add_zero]
  apply iSup_le
  intro p
  obtain ⟨q, hd, hr⟩ := h p
  apply le_iSup_of_le q
  change A.d p - ↑(t * rk p) ≤ B.d q - ↑(t * rk q)
  rw [hr]
  by_cases hp : A.d p = ⊥
  · rw [hp, EReal.bot_sub]
    exact bot_le
  · rw [hd hp]

-- Local factoring lemma to limit dependencies.
private theorem factors {C : Ac} [Tensor C] {U V W : WireSys C}
    (f : U.Emb W) (g : V.Emb W) (hg : g.Surjective) :
    ∃ e : U.Emb V, ∀ {A} (p : U.pred A), g (e p) = f p := by
  let i := f.toHom.liftThrough g.toHom (fun {_} => g.injective) (fun {_ _} _ => hg _)
  have hi {A} (p : U.pred A) : g (i p) = f p :=
    f.toHom.app_liftThrough ..
  refine ⟨⟨i, ?_, ?_⟩, hi⟩
  · intro B A p
    apply g.injective
    rw [hi, f.app_cyl, g.app_cyl, hi]
  · intro A p
    rw [← g.rk_app, hi, f.rk_app]

namespace Spectator

theorem buildModel [PriceAPI] [WireLiftAPI] [StrongTestAPI] [WrapAPI]
    [Full O] [Trimmed O] [Full R]
    (v : ℕ → O.Place) (hv : Pairwise fun i j => (v i).Coprime (v j))
    (H : Spectator R) (F : TFun O.B R.B)
    (U : (H.wire F).Sub) [U.sys.Complete]
    (hu : ((H.price _).restrict U.incl).Full)
    (e : (O.wireOver (TFun.id O.B)).Emb (H.wire F))
    (hd : ∀ (A : O.B) (p : Bundle.Cut A), Bundle.d A p ≠ ⊥ →
      (H.obj.tensor (F A)).d (e (X := A) p) = Bundle.d A p)
    (ht : ∀ (A : O.B) (t : ℝ),
      (H.obj.tensor (F A)).tiltSup [] t = Bundle.tiltSup A [] t) :
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S)
      (n : Map O S) (M : H.Model F U n),
        ∀ (A : O.B) (p : Bundle.Cut A),
          M.e (X := A) (n.g.sub p) = e (X := A) p := by
  obtain ⟨S, _, _, ⟨w⟩⟩ := WrapAPI.realize _ hu
  have hw (A : O.B) (p : U.sys.pred A) :
      Bundle.d (w.F A) (w.e p) = (H.obj.tensor (F A)).d (U.incl p) :=
    w.d_base A p
  let a := U.lift e (core_mem e U)
  let b := w.e.comp a
  have hb (A : O.B) (p : Bundle.Cut A) (hp : Bundle.d A p ≠ ⊥) :
      Bundle.d (w.F A) (b (X := A) p) = Bundle.d A p :=
    (hw A _).trans (hd A p hp)

  have hi : (TFun.id O.B).EssSurj := fun A => ⟨A, ⟨IsoA.refl A⟩⟩
  obtain ⟨s⟩ := WireLiftAPI.lift _ _ b hi (hb _)
  have hs : s.m.Strong := by
    apply StrongTestAPI.strong _ v hv
    rw [WireLiftAPI.zero_iff s hi]
    intro A t
    apply le_antisymm
    · refine le_trans ?_ (ht A t).le
      refine tiltSup_nil_le _ _ (fun q => ?_) t
      obtain ⟨p, rfl⟩ := w.surj (X := A) q
      exact ⟨U.incl p, fun _ => (hw A p).symm, (U.incl.rk_app p).trans (w.e.rk_app p).symm⟩
    · exact tiltSup_nil_le _ _ (fun p => ⟨b (X := A) p, hb A p, b.rk_app (X := A) p⟩) t

  let i := s.cmp.copyEnds (TFun.id_seq _) rfl
  let j := i.post S.genT
  obtain ⟨g, hg⟩ := factors j.relabel w.e w.surj
  refine ⟨S, ‹_›, ‹_›, s.m, ⟨hs, U.incl.comp g, ?_, ?_⟩, ?_⟩
  · intro A q
    constructor
    · rintro ⟨p, rfl⟩
      exact U.incl_mem _
    intro hq
    let q' : U.sys.pred A := ⟨q, hq⟩
    refine ⟨j.symm.relabel (w.e q'), ?_⟩
    change U.incl _ = U.incl q'
    congr 1
    apply w.e.injective
    rw [hg, TI.relabel_symm_app]
  · intro A p
    rw [WireSys.Emb.comp_app, ← hw, hg]
    exact (d_gen_iso (i.app A) p).symm
  · intro A p
    change U.incl (g _) = U.incl (a _)
    congr 1
    apply w.e.injective
    rw [hg]
    exact (s.app_eq (X := A) p).symm

end Spectator
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
end
end

/-!
# Spectator pricing models
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator

open Elim
open scoped Ac

variable {R : Arith} [Compatible R]

theorem slope (H : Spectator R) (A : R.Bundle) :
    (H.obj.tensor A).slope = A.slope := by
  rw [Bundle.slope_tensor_left_neutral _ _ H.neutral, H.rank,
    Real.toNNReal_one, one_smul]

theorem tiltSup_nil (H : Spectator R) (A : R.Bundle) (t : ℝ) :
    (H.obj.tensor A).tiltSup [] t = A.tiltSup [] t := by
  simp only [Bundle.tiltSup_nil, Bundle.dPlus_eq_profit, Degree.profit_eq_callPayoff]
  rw [show (H.obj.tensor A).degree.hn.law = A.degree.hn.law from H.slope A]

theorem modelAPI_of_lifting [WireLiftAPI] [StrongTestAPI] [WrapAPI] : ModelAPI := by
  constructor
  · intro _ O _ _ v hv H U _ hu
    exact H.buildModel v hv (TFun.id O.B) U hu (H.broadcast (TFun.id O.B))
      (fun A p hp => H.d_broadcast (TFun.id O.B) (A := A) p ((Bundle.d_ne_bot ..).mp hp))
      (fun A => H.tiltSup_nil A)
  · intro _ O R _ _ _ v hv m hm H U _ hu
    obtain ⟨S, hS, ht, n, M, hl⟩ := H.buildModel v hv m.bundleT U hu
      ((H.broadcast m.bundleT).comp m.coreEmb)
      (fun A p hp => by
        rw [WireSys.Emb.comp_app, Map.coreEmb_app, ← hm.d A p]
        apply H.d_broadcast
        exact (Bundle.d_ne_bot ..).mp ((hm.d A p).trans_ne hp))
      (fun A t => (H.tiltSup_nil (m.bundle A) t).trans (hm A [] t))
    refine ⟨S, hS, ht, n, M, fun A p => ?_⟩
    rw [hl, WireSys.Emb.comp_app, Map.coreEmb_app]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
