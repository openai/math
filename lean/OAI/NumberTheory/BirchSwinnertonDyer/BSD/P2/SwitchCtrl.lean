module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ControlMore

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Controlled switch pairs

For controlled families, construct switch pairs pointwise. In particular one can
require any positive budget in μ (with at most exponential inverse).
-/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u T d : I → ℝ} {p : I → Seam}

namespace Seam.WeakCtrl

lemma switchPanel (hp : WeakCtrl u p) (hT : Lin u T) (v : I → Bool) :
    SwitchPair.Controlled u (fun i => (p i).switchPanel (T i) (v i)) where
  plus b := hp.panel hT (fun _ => swIndex b) v
  minus b := hp.neg.panel hT (fun _ => swIndex b) v

lemma allow (hp : WeakCtrl u p) (hd : ExpLin u (fun i => (d i)⁻¹)) :
    SwitchPair.Controlled u (fun i => (p i).allow (d i)) :=
  hp.switchPanel (hp.padBound hd (Lin.const u 0)) (fun _ => true)

end Seam.WeakCtrl

namespace Ctrl

instance : SeamSite (Ctrl u Seam) where
  rev_mem_nulls _ h i := Seam.rev_mem_nulls.mpr (h i)
  apart_rev _ _ h i := Seam.apart_rev (h i)
  switch p := by
    have h := p.controlled.weakCtrl.switchPanel (Lin.const u 0) (fun _ => false)
    exact ⟨_, h.fits (fun i => (p i).switchPanel_fits ..)⟩

lemma exists_allowance_le (p : Ctrl u Seam) (hd : ∀ i, 0 < d i)
    (hd' : ExpLin u (fun i => (d i)⁻¹)) :
    ∃ a b, Allowance p a b ∧ ∀ i, a i ≤ d i := by
  have h := p.controlled.weakCtrl.allow hd'
  exact ⟨_, _, ⟨_, h.fits (fun i => (p i).allow_fits _), rfl, rfl⟩,
    fun i => (p i).allow_mu (hd i)⟩

end Ctrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
