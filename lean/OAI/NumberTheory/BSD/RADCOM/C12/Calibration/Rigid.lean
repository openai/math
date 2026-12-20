module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Profile
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Binary
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Tuning
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-! # Unary slope rigidity -/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

open Filter Set
variable [CubeLaw] [D.Core] [D.C.Linear KB]

private theorem profile (hd : d.Good L) (hg : g.Sound s) (ha : Accounts L d g)
    {R σ} (hf : g.FineBound s R) (hs : g.Score s R σ)
    (ρ : Setting Z) (x : I → ℤ) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    Profile (fun J => D.slope ((d.unary ρ J).obj (k • c.unaryLine x)))
      (fun p => k * σ (c.reading s ρ x p) ^ 2) where
  continuous := continuous_const.mul ((hs.continuous.comp
    (c.S.continuous_read continuous_const continuous_id continuous_const)).pow 2)
  add u v w := hd.add ρ u v w _
  concentrated p ε hε := by
    obtain ⟨n,τ,b,hn,hb,U,hU,u⟩ := hf.tune hg.ne ρ (fun i => x i) p (half_pos hε)
    obtain ⟨V,hV,v⟩ := hs.local_unary ρ (fun i => x i) p k (half_pos hε)
    refine ⟨U ∩ V, inter_mem hU hV, fun J sub meas => ?_⟩
    rw [((hd.unary ρ J).ex.bundle _).slope_mass, ha.rank hd]
    intro pos
    have thick : g.Thick J := ⟨meas,pos⟩
    obtain ⟨h₁,h₂⟩ := u J (sub.trans inter_subset_left) thick
    exact (ha.binary hd hg ρ τ x thick hk _ hn h₁ h₂).trans
      (mul_le_mul_of_nonneg_left
        ((add_le_add hb (v J (sub.trans inter_subset_right) thick)).trans_eq (add_halves ε))
        pos.le)

public theorem rigidity : RigidityThm where
  rigid hd hg ha hf hs := {
    call := fun ρ x _ hk _ => (profile hd hg ha hf hs ρ x hk).call
    put := fun ρ x _ hk _ => (profile hd hg ha hf hs ρ x hk).put
  }

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
