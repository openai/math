module

public import OAI.NumberTheory.Langlands.BUP.Summable.BUPArrow
public import OAI.NumberTheory.Langlands.PaymentCollect
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.BUP.UltraAPI

/-!
# Collect along a BUP
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open CategoryTheory DG Filter Topology

variable {I J : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {V : UFrame J} {D : J → DGCat.{0}} [∀ j, Stable (D j)]
  {L : BUP V D}
  {p : ∀ i, (C i).Obj → ℂ} {q : ∀ j, (D j).Obj → ℂ}

theorem Via.collect {r : J → I} {f : ∀ j, C (r j) ⟶ D j} {F}
    (t : K.Via L r f F) (k : K.Valid) (l : L.Valid)
    (h : K.Summable p) (g : L.Summable q) (hr : Tendsto r V.f U.f)
    {s : ℝ} (hs : s ≠ 0) {u} (lim : Tendsto u V.f (𝓝 s))
    (c : ∀ᶠ j in V.f, (f j).pull (q j) = u j • p (r j)) :
    F.collect s (L.take q) = K.take p := by
  apply (F.collect_eq_iff_forall _ _ hs).mpr
  intro X
  obtain ⟨x,⟨i⟩⟩ := k.exists_rep X
  rw [← (h.isCharge k).iso i, ← (g.isCharge l).iso (F.h.mapIso i)]
  apply tendsto_nhds_unique (g.via l t x)
  exact (lim.smul ((h.tendsto k x).comp hr)).congr'
    (c.mono fun _ e => congrFun e.symm _)

end OAI.NumberTheory.Langlands.BUP
