module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.FixedMod

/-!
# Averaging and polar readout of primitives
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology Periods

variable {p : Nat.Primes} {K L : Base p} {V : CRep ℚ_[p] (GalAbs K)}

attribute [local instance] D.drFinite

lemma IsDR.fixed_mod_fil (h : IsDR K V) {i : ℤ} {x : Periods p V}
    (hx : ∀ g, Periods.gal K V g x - x ∈ Periods.fil p V i) :
    ∃ d : DR K V, x - d.val ∈ Periods.fil p V i := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  replace hx (j) (g) := (hb.comparison_mem_fil h i _).mp (hx g) j
  simp only [map_sub, Finsupp.sub_apply, h.comparison_repr_gal] at hx
  choose c hc using fun j => BDR.fixed_mod_fil K (hx j)
  refine ⟨∑ j, c j • b j, ?_⟩
  rw [← (h.comparison b).sum_repr x, D.val_sum, ← Finset.sum_sub_distrib]
  simpa only [sub_smul, D.val_smul, IsScalarTower.algebraMap_smul, h.comparison_apply]
    using (hb.mem_fil_sum i _).mpr hc

lemma Primitive.reads {k} {c b} (hb : Primitive k K V c b) (h : IsDR K V) :
    ∃ t, ReadsLog K V b t := by
  obtain ⟨d,hd⟩ := h.fixed_mod_fil (i := 0) (x := b) (by
    intro g
    rw [hb.coboundary]
    exact Periods.pure_mem_fil p (c g))
  exact ⟨_, -d, rfl, by rw [D.val_neg, ← sub_eq_add_neg]; exact hd⟩

private lemma average_cocycle {G R M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Field R] [CharZero R]
    [AddCommGroup M] [Module R M]
    (ρ : G → M →ₗ[R] M) (c : G → M) (h : ∀ g b, c (g*b) = ρ g (c b) + c g)
    (h0 : ∀ᶠ g in 𝓝 1, c g = 0) :
    ∃ y ∈ Submodule.span R (Set.range c), ∀ g, ρ g y + c g = y := by
  have hl : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => ?_)
    have ht : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) :=
      inv_mul_cancel g ▸ (continuous_const.mul continuous_id).continuousAt
    filter_upwards [ht.eventually h0] with b hb
    simpa only [hb, map_zero, zero_add, mul_inv_cancel_left] using h g (g⁻¹ * b)
  let := hl.range_finite.fintype
  let n : R := Fintype.card (Set.range c)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨n⁻¹ • ∑ x : Set.range c, x.val, Submodule.smul_mem _ _ (Submodule.sum_mem _
    (fun x _ => Submodule.subset_span x.prop)), fun g => ?_⟩
  let f (x : Set.range c) : Set.range c :=
    ⟨ρ g x.val + c g, by rcases x with ⟨_,b,rfl⟩; exact ⟨_, h g b⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,b,rfl⟩
    refine ⟨⟨_,g⁻¹ * b,rfl⟩, Subtype.ext ?_⟩
    exact (h g (g⁻¹ * b)).symm.trans (congrArg c (mul_inv_cancel_left g b))
  have hs := Fintype.sum_equiv (Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf))
    (fun x => ρ g x.val + c g) Subtype.val (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R] at hs
  rw [map_smul, map_sum, ← inv_smul_smul₀ hn (c g), ← smul_add, hs]

lemma descent (hL : K ≤ L) (c : GalAbs K → V)
    (hc : ∀ g j, c (g*j) = V.ρ g (c j) + c g)
    (S : Submodule ℚ_[p] (Periods p V))
    (hgal : ∀ g x, x ∈ S → Periods.gal K V g x ∈ S)
    (hp : ∀ v, Periods.pure p V v ∈ S)
    {b} (hb : b ∈ S)
    (h0 : ∀ g : GalAbs L, Periods.gal K V (K.res L hL g) b - b =
      Periods.pure p V (c (K.res L hL g))) :
    ∃ x ∈ S, ∀ g, Periods.gal K V g x - x = Periods.pure p V (c g) := by
  have h0 : ∀ᶠ g in 𝓝 1, Periods.gal K V g b - b = Periods.pure p V (c g) := by
    filter_upwards [(K.isOpen_range_res L hL).mem_nhds ⟨_,map_one _⟩]
    rintro _ ⟨g,rfl⟩
    exact h0 g
  let d g := Periods.gal K V g b - b - Periods.pure p V (c g)
  have hd (g j) : d (g*j) = Periods.gal K V g (d j) + d g := by
    unfold d
    rw [Periods.gal_mul, hc, map_add, map_sub, map_sub, Periods.gal_pure]
    abel
  obtain ⟨y,hy,he⟩ := average_cocycle
    (fun g => (Periods.gal K V g).restrictScalars ℚ_[p]) d hd (h0.mono fun _ => sub_eq_zero.mpr)
  have hym : y ∈ S := by
    refine Submodule.span_le.mpr ?_ hy
    rintro _ ⟨g,rfl⟩
    exact S.sub_mem (S.sub_mem (hgal g b hb) hb) (hp _)
  refine ⟨_, S.add_mem hb hym, fun g => ?_⟩
  have : Periods.gal K V g y + d g = y := he g
  rw [map_add, eq_sub_of_add_eq this]
  unfold d
  abel

lemma descent_log (h : IsDR K V) (hL : K ≤ L) (c : GalAbs K → V)
    (hc : ∀ g j, c (g*j) = V.ρ g (c j) + c g)
    (h0 : ∃ t, HasLog L (V.res (K.res L hL)) (fun g => c (K.res L hL g)) t) :
    ∃ t, HasLog K V c t := by
  obtain ⟨_,b,hb,hf,-⟩ := h0
  obtain ⟨x,hx,he⟩ := descent hL c hc _ (fun g _ => gal_be K V g)
    (pure_mem_be p V) ((mem_be K V b).mpr ⟨hb.coeff,hf⟩)
    (fun g => by rw [← gal_res]; exact hb.coboundary g)
  rw [mem_be K V] at hx
  have hp : Primitive .cris K V c x := ⟨hx.1,he⟩
  obtain ⟨t,ht⟩ := hp.reads h
  exact ⟨_,_,hp,hx.2,ht⟩

lemma descent_st (hL : K ≤ L) (c : GalAbs K → V)
    (hc : ∀ g j, c (g*j) = V.ρ g (c j) + c g)
    (h : HasPrimitive .st L (V.res (K.res L hL)) (fun g => c (K.res L hL g))) :
    HasPrimitive .st K V c := by
  obtain ⟨b,hb⟩ := h
  let S : Submodule ℚ_[p] (Periods p V) := {
    carrier := {x | ∀ l, x l ∈ BDR.st p}
    zero_mem' := fun _ => (BDR.st p).zero_mem
    add_mem' := fun hx hy l => (BDR.st p).add_mem (hx l) (hy l)
    smul_mem' := fun a _ hx l => (BDR.st p).smul_mem (hx l) _ }
  obtain ⟨x,hx,he⟩ := descent hL c hc S
    (fun _ _ hx _ => BDR.smul_mem_st _ (hx _))
    (fun _ _ => (BDR.st p).algebraMap_mem _) hb.coeff
    (fun g => by rw [← gal_res]; exact hb.coboundary g)
  exact ⟨_,hx,he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
