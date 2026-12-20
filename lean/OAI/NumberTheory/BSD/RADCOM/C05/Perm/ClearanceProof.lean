module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Clearance
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Dispersion
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.OrbitSign
import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/-!
# Clearance via grade onto permutation bit labels
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open Sheet PermCharge
open scoped BigOperators

variable {C : Sheet} [C.Length] [C.Complete]
variable {ι : Type} [Fintype ι]

private theorem gradeNear (s : C.Stack ι) (x y : s.total.Flag)
    (S : Sublattice (Set.Iic s.total.full))
    (h : ∀ i, s.blocks.block i ∈ S)
    (sx : Simple x) (hx : ∀ t, cut x t ∈ S)
    {κ : Type} [Fintype κ] (p : ι → κ) (c : κ → ℝ)
    (hy : (s.blocks.coarsen p).Fits y) :
    ∃ z : s.total.Flag, Simple z ∧ (∀ t, cut z t ∈ S) ∧
      dist x z ≤ 2 * dist x y ∧ s.width z (fun i => c (p i)) ≤ 0 := by
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  let b := s.blocks.coarsen p
  have lat : IsBasisLattice (S : Set (Set.Iic s.total.full)) := by
    obtain ⟨a, ha⟩ := sx.bot_mem
    obtain ⟨d, hd⟩ := sx.top_mem
    exact ⟨S.isSublattice, ha ▸ hx a, hd ▸ hx d⟩
  have block (i) : b.block i ∈ S := s.blocks.mask_mem lat h _
  have hz := b.simpleOn_grF lat block (x := x) ⟨sx, hx⟩

  refine ⟨b.grF x, hz.simple, hz.mem, ?_, ?_⟩
  · have d := le_of_sq_le_sq (b.dist_sq_grF y x) dist_nonneg
    rw [show b.grF y = y from hy.grF, dist_comm y x] at d
    exact (dist_triangle _ y _).trans (by linarith)
  · rw [Stack.width_eq]
    change s.blocks.width _ (c ∘ p) ≤ 0
    rw [← Blocks.width_coarsen]
    exact (b.width_of_split _ c (b.fits_grF x)).le

public theorem clearanceProof : Clearance := by
  constructor
  intro C _ _ _ ι I _ _ _ P K γ n h2 hK hw
  refine ⟨P.X.blocks,
    fun i => (P.X.coe_block i).trans (P.X.mask_singleton i),
    P.X.width_eq, fun z S hb hf => ?_⟩
  let p : ι → I → ZMod 2 := fun i j => z.2 (P.π i j)
  let c (w : I → ZMod 2) : ℝ :=
    (∑ j, signVal (z.1 j) * signVal (w j)) / Real.sqrt (Fintype.card I)
  obtain ⟨y, d, h⟩ := P.X.exists_signFixed_bits P.F p
  have fit := P.X.coarsen_split_of_separates h2 y p h
  obtain ⟨Y, hY, m, D, W⟩ := gradeNear P.X P.F y S hb hw.simple hf p c fit
  refine ⟨Y, hY, m, D.trans ?_, W⟩
  have k : 0 ≤ K := by linarith
  have dy : dist P.F y ≤ 4 * K * Real.sqrt P.X.total.rk := by
    apply le_of_sq_le_sq (d.trans ?_) (by positivity)
    apply Finset.expect_le
    · exact Finset.univ_nonempty
    · intro u _
      refine (P.parity_sq_le (u, z.2)).trans ?_
      rw [mul_pow, Real.sq_sqrt P.X.total.rk_nonneg]
      linarith [hw.dispersion_le]
  nlinarith [Real.sqrt_nonneg P.X.total.rk]


end OAI.NumberTheory.BSD.RADCOM
