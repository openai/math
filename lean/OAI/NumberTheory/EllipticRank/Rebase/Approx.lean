module
public import OAI.NumberTheory.EllipticRank.Rebase.Worlds
public import OAI.NumberTheory.RankCircuits.Place.Weak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

theorem approximate_digit {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1) (e : ℕ) :
    ∃ y z : K, IsIntegral ℤ y ∧ ‖v z‖ ≤ 1 ∧ x = y + (p.val : K)^e*z := by
  have nz : (p.val : Cp p) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
  obtain ⟨y,a,-⟩ := weak_single v x hx (fun _ => ‖(p.val : Cp p)^e‖)
    (fun _ => norm_pos_iff.mpr nz)
  refine ⟨y, (x-y) / (p.val : K)^e, y.2, ?_, ?_⟩
  · rw [map_div₀,map_sub,map_pow,map_natCast,norm_div,
      div_le_one (norm_pos_iff.mpr nz),norm_sub_rev]
    exact (a v rfl).le
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))]
    ring

namespace Params
variable (z : Params)

theorem approximate {p} {a : z.localMat p} (h : z.OkLocal a) (e : ℕˢ) :
    ∃ b c, z.OKs b ∧ z.OkLocal c ∧ a = b + z.vertical p (z.powMat p e)*c := by
  zstd z with h
  choose y c g using fun (v : FinEmb fld.K p) (σ : fld.K ≃ₐ[ℚ] fld.K) i j =>
    approximate_digit (v.comp σ.toRingEquiv.toRingHom) (a v σ i j) (h v σ i j) e
  refine ⟨fun v σ => Matrix.of (y v σ), fun v σ => Matrix.of (c v σ),
    fun v σ i j => (g v σ i j).1,
    fun v σ i j => (g v σ i j).2.1, ?_⟩
  classical
  ext v σ i j
  simpa using (g v σ i j).2.2

end Params

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem cleared {g} (h : z.OkLocal g) :
    (z.cleared s p g).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  obtain ⟨k,-,stop⟩ := z.exists_stop hs hp
  obtain ⟨a,b,x,y,rfl⟩ := z.approximate h (k*z.n)
  rw [z.cleared_line hs hp x.okLocal y (z.flies_pow ..),
    z.air_power hs hp,stop]
  rw [show (0 : z.Y₂ s p ⟶ₕ _).comp (z.cleared s p b) = 0 by ext; simp, add_zero]
  exact u.cleared_worlds hs hp x

end Sync

end OAI.NumberTheory.RankCircuits.Square
