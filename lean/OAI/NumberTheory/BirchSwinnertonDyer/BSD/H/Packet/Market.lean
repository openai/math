module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Harvest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Caps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Width

@[expose] public section
noncomputable section

/-!
Concrete quote surface.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

variable {F K : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
  [Field K] [NumberField K]

/-- Harvest. -/
lemma Possible.X_nonneg {b : Basis K} {g : K →ₐ[ℚ] F} {r q} (h : Possible b g r q) :
    0 ≤ r.X (Module.finrank ℚ K) q := by
  obtain ⟨p,hp,rfl⟩ := h
  have hh := Stock.harvest_band (X := p.stock) (x := fun l a => a l)
    (fun _ _ _ _ t => t) hp.tagged
  simp only [Request.X, Stamp.mass, val, sub_nonneg]
  exact (mul_div_assoc ..).symm.trans_le (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _))

def market (b : Basis K) (g : K →ₐ[ℚ] F) : Surface where
  d := Module.finrank ℚ K
  feasible := Possible b g
  one_le_d := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  zero := by exact Possible.zero
  E_nonneg := by exact Possible.E_nonneg
  E_le := by exact Possible.E_le
  X_nonneg := by exact Possible.X_nonneg
  D_nonneg := by exact Possible.D_nonneg
  restamp := by exact Possible.restamp
  enlarge := by exact Possible.enlarge
  restrict_wide := by exact Possible.restrict_wide
  cut := by exact Possible.cut
  merge_cut := by exact Possible.merge_cut
  descend := by exact Possible.descend (fun _ _ => Possible.X_nonneg)
  merge_band := by exact Possible.merge_band
  turn := by exact Possible.turn

open NumberField

/-- Pass between markets for different bases. Costs a bounded additive
change in width, allowed to depend arbitrarily on the two bases. -/
lemma cross_market (b b' : Basis K) (g : K →ₐ[ℚ] F) :
    ∃ c : ℕ, 0 < c ∧ ∀ {r q}, (market b g).feasible r q → 0 < r.side →
      ∃ q', (market b' g).feasible (r.resize (c*r.side)) q' ∧ q'.E = q.E ∧ q'.h ≤ q.h := by
  obtain ⟨C,hC⟩ := InCube.bound b b'.equivFun.toLinearMap.toAddMonoidHom
  refine ⟨2*C.toNat + 1,by omega,?_⟩
  rintro r q ⟨p,hp,rfl⟩ hr
  let w := b'.equivFun.symm (fun _ => C.toNat * (r.side : ℤ))
  let f (a : p.Lane → 𝓞 K) := a + (fun _ => w)
  have s : Shows b' g (r.resize ((2*C.toNat+1)*r.side)) p.stock f := {
    free d hd := p.stock.free_mapped (hp.free d hd) f
    tag i := (hp.tagged i).add (.const w)
    cube a ha i j := by
      change b'.equivFun (a i + b'.equivFun.symm _) j ∈ Set.Ico 0
        (((2*C.toNat+1)*r.side : ℕ) : ℤ)
      rw [map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
      have h : |b'.equivFun (a i) j| ≤ C*r.side := hC _ _ (hp.cube a ha i) j
      rw [abs_le] at h
      push_cast
      have hs : (0:ℤ) < r.side := by exact_mod_cast hr
      have hs' := mul_le_mul_of_nonneg_right (show C ≤ C.toNat by omega) hs.le
      constructor <;> linarith only [h,hs,hs']
  }
  have inj : Set.InjOn f p.stock.values := fun _ _ _ _ h => add_right_cancel h
  obtain ⟨q,hq,hE,hH⟩ := s.possible
  rw [p.stock.entropy_map_eq _ inj] at hE
  refine ⟨q,hq, mul_left_cancel₀ (size_pos p.Lane).ne' ?_,
    le_of_mul_le_mul_left ?_ (size_pos p.Lane)⟩
  · rw [size_mul_E]; exact hE
  · rw [size_mul_h]; exact hH

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
