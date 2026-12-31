module

public import OAI.NumberTheory.Langlands.PeriodPairings
public import OAI.NumberTheory.Langlands.PeriodGrade

/-!
# Duality in de Rham periods

With the pairing constructed as for semistable periods, Fil⁰ and Fil⁰
are orthogonal subspaces. They are exact orthogonals: a period orthogonal
to all integral periods pairs integrally with the entire integral lattice,
by filtered generation, so is itself integral.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module Function

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {i : G →* Gp p} {X Y : FRep ℚ_[p] G}
    {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]}
    {x : PT ℚ_[p] ℚ_[p] X (BdR p)} {y : PT ℚ_[p] ℚ_[p] Y (BdR p)}

local notation "k" => ℚ_[p]
local notation "t" => BdR.t p

namespace PT

variable (b) in
public theorem pair_mem_fil [PeriodRingModel] {m n : ℤ}
    (hx : x ∈ fil p k X m) (hy : y ∈ fil p k Y n) :
    pair b x y ∈ BdR.fil p (m + n) := by
  refine fil_induction ?_ ?_ ?_ x hx
  · simp
  · intro v a ha
    refine fil_induction ?_ ?_ ?_ y hy
    · simp
    · intro w c hc; rw [pair_tmul]; exact Submodule.smul_mem _ _ (BdR.mul_mem_fil ha hc)
    · intro _ _ _ _ ih ih'; rw [map_add]; exact Submodule.add_mem _ ih ih'
  · intro _ _ _ _ ih ih'; rw [map_add]; exact Submodule.add_mem _ ih ih'

private theorem mem_fil_of_pair (hb : Surjective b.flip)
    (h : ∀ y ∈ fil p k Y 0, pair b x y ∈ BdR.fil p 0) :
    x ∈ fil p k X 0 := by
  let c := finBasis k X
  choose d hd using fun j => hb (c.coord j)
  have hd' (v : X) j : b v (d j) = c.repr v j := LinearMap.congr_fun (hd j) v
  have he (v : PT k k X (BdR p)) :
      ∑ j, tmul k k (c j) (pair b v (tmul k k (d j) 1)) = v := by
    induction v using induction_on with
    | zero => simp
    | add _ _ ih ih' => simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, ih, ih']
    | tmul v a =>
      calc
        _ = ∑ j, tmul k k (c.repr v j • c j) a :=
          Finset.sum_congr rfl fun j _ => by
            rw [pair_tmul, hd', mul_one, map_smul, map_smul]; rfl
        _ = _ := by rw [← LinearMap.sum_apply, ← map_sum, c.sum_repr]
  rw [← he x]
  exact Submodule.sum_mem _ fun _ _ =>
    tmul_mem_fil _ (h _ (tmul_mem_fil _ BdR.one_mem_fil))

end PT

namespace CyclotomicDuality

variable [PeriodRingFacts] (hb : CyclotomicDuality i b) (hi : IsOpen (Set.range i))

include hb hi

private theorem const (hx : x ∈ X.DdR i) (hy : y ∈ Y.DdR i) :
    ∃ c, BdR.base i c = t * PT.pair b x y :=
  hb.pair_const (BdR.regular hi) (fun _ => BdR.smul_t _) hx hy

private theorem orth (hx : x ∈ X.DdRFil i 0) (hy : y ∈ Y.DdRFil i 0) :
    t * PT.pair b x y = 0 := by
  obtain ⟨c, hc⟩ := hb.const hi hx.1 hy.1
  have ht : t ∈ BdR.fil p 1 := by simpa using BdR.t_zpow_mem_fil (p := p) 1
  have hm : algebraMap _ (BdR p) c.val ∈ BdR.fil p 1 := by
    rw [← BdR.base_apply, hc]
    simpa only [add_zero] using BdR.mul_mem_fil ht (PT.pair_mem_fil b hx.2 hy.2)
  have he := (BdR.coeff_eq_zero (BdR.bar_mem_fil c.val)).mpr hm
  rw [BdR.coeff_bar, map_eq_zero] at he
  rw [← hc, BdR.base_apply, he, map_zero]

variable [Sen.TateH0]

private theorem orth_iff {L : BdR p →ₗ[k] k} (hL : L 1 = 1) (hy : Y.DRAdmissible i)
    (hx : x ∈ X.DdR i) :
    (∀ y ∈ Y.DdRFil i 0, L (t * PT.pair b x y) = 0) ↔ x ∈ X.DdRFil i 0 := by
  refine ⟨fun h => ?_, fun h y hm => by rw [hb.orth hi h hm, map_zero]⟩
  refine ⟨hx, PT.mem_fil_of_pair hb.right.2 fun y hm =>
    hy.gen_fil hi (C := fun y => PT.pair b x y ∈ BdR.fil p 0) hm (by simp) ?_
      (fun v w hv hw => by rw [map_add]; exact Submodule.add_mem _ hv hw)⟩
  intro m v hv a ha
  rw [PT.pair_rmul]
  obtain ⟨c, hc⟩ := hb.const hi hx hv.1
  rcases lt_or_ge m 0 with hneg | hpos
  · -- The scalar clears a pole of order at most one.
    have hp : PT.pair b x v ∈ BdR.fil p (-1) := by
      rw [← BdR.t_zpow_mul_mem_fil 1, zpow_one, ← hc, add_neg_cancel]
      exact BdR.bar_mem_fil _
    exact BdR.fil_anti p (show 0 ≤ 0 - m + -1 by omega) (BdR.mul_mem_fil ha hp)
  · -- Orthogonality precludes any nonzero pairing.
    have he : c = 0 := by
      by_contra hne
      have hv' : v ∈ Y.DdRFil i 0 := ⟨hv.1, PT.fil_anti hpos hv.2⟩
      have eq := h _ (FRep.base_mul_mem_DdRFil c⁻¹ hv')
      rw [PT.pair_rmul, mul_left_comm, ← hc, ← map_mul, inv_mul_cancel₀ hne,
        map_one, hL] at eq
      exact one_ne_zero eq
    rw [he, map_zero] at hc
    rw [(mul_eq_zero.mp hc.symm).resolve_left (BdR.t_ne_zero p), mul_zero]
    exact Submodule.zero_mem _

private theorem dimension (hx : X.DRAdmissible i) (hy : Y.DRAdmissible i) :
    finrank k (Y.DdRFil i 0) + finrank k (X.DdRFil i 0) = finrank k (X.DdR i) := by
  have := hx.finiteDdR hi
  obtain ⟨L, hL⟩ := PeriodAux.exists_linear_one k (BdR p)
  let B : X.DdR i →ₗ[k] Y.DdRFil i 0 →ₗ[k] k :=
    (FRep.periodsPair (BdR.rep i) b t L).compl₁₂ LinearMap.id
      (Submodule.inclusion inf_le_left)
  have hs : Surjective B := by
    rw [← LinearMap.flip_injective_iff₁, injective_iff_map_eq_zero]
    rintro ⟨y, hym⟩ he
    suffices y = 0 from Subtype.ext this
    by_contra hn
    obtain ⟨x, hxm, eq⟩ := hb.flip.exists_pair_one (BdR.regular hi)
      (isUnit_iff_ne_zero.mpr (BdR.t_ne_zero p)) (fun _ => BdR.smul_t _) hx hym.1 hn
    rw [PT.pair_flip] at eq
    have : L (t * PT.pair b x y) = 0 := LinearMap.congr_fun he ⟨x, hxm⟩
    rw [eq, hL] at this
    exact one_ne_zero this
  let f : X.DdRFil i 0 →ₗ[k] X.DdR i := Submodule.inclusion inf_le_left
  have hk : B.ker = f.range := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro e
      have hv := (hb.orth_iff hi hL hy v.prop).mp (fun y hy' => LinearMap.congr_fun e ⟨y, hy'⟩)
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact LinearMap.ext fun y => (hb.orth_iff hi hL hy x.prop.1).mpr x.prop y y.prop
  have hf : Injective f := Submodule.inclusion_injective _
  have eq := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hk, LinearMap.finrank_range_of_inj hf] at eq
  exact (congrArg (· + _) (Subspace.dual_finrank_eq (K := k) (V := Y.DdRFil i 0)).symm).trans eq

end CyclotomicDuality

public theorem drDuality [PeriodRingFacts] [Sen.TateH0] : DRDuality :=
  ⟨fun hi _ _ _ hb hx hy => hb.flip.dimension hi hy hx⟩

end OAI.NumberTheory.Langlands
