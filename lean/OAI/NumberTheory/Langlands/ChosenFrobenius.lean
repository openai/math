module

public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.LocalFieldFinite
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Chosen Frobenius

Given a positive-degree Weil element, find small extensions with this
element as a Frobenius lift. The local fields part of P7 lem:chosen.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma ClosureHom.exists_local_range (H : OpenSubgroup (AbsGal K)) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (f : ClosureHom K L), Isometry f.base ∧ f.range = H := by
  obtain ⟨L, _, f, hf, he⟩ := ClosureHom.exists_range H
  let := f.base.toAlgebra
  have : FiniteDimensional K L := hf
  let := spectralNorm.nontriviallyNormedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  exact ⟨L, inferInstance, .of_finiteDimensional K L, .of_normedAlgebra K, f,
    isometry_algebraMap K L, he⟩

namespace LocalWeil

open WeilDegree

/-- Extension where the given element is a Frobenius lift. -/
structure Extension (g : LocalWeil K) where
  L : Type
  [field : NontriviallyNormedField L]
  [lf : LocalFld L]
  [ultra : IsUltrametricDist L]
  i : ClosureHom K L
  iso : Isometry i.base
  w : LocalWeil L
  mw : map i iso.continuous w = g
  dw : deg w = 1

attribute [instance] Extension.field Extension.lf Extension.ultra

private lemma small {P : LocalWeil K → Prop} (h : ∀ᶠ w in 𝓝 1, P w) :
    ∃ U : OpenNormalSubgroup (AbsGal K),
      ∀ w, deg w = 0 → toGalois K w ∈ U → P w := by
  rw [(isClosedEmbedding_toGalois_degree K).isInducing.nhds_eq_comap] at h
  simp only [map_one] at h
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨x, hx, y, hy, he⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨u, hux, huo, hu⟩ := mem_nhds_iff.mp hx
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one huo hu
  refine ⟨U, fun w hd hw => h (he ⟨hux (hU hw), ?_⟩)⟩
  have : degree K w = 1 := Multiplicative.toAdd.injective hd
  change degree K w ∈ y
  exact this.symm ▸ mem_of_mem_nhds hy

/-- Shrink inertia, while keeping the given element in the group. -/
lemma shrink {g : LocalWeil K} (hp : 0 < deg g)
    {P : LocalWeil K → Prop} (h : ∀ᶠ w in 𝓝 1, P w) :
    ∃ U : OpenSubgroup (AbsGal K), toGalois K g ∈ U ∧
      ∀ w, toGalois K w ∈ U → deg g ∣ deg w ∧ (deg w = 0 → P w) := by
  -- Force the degree congruence simultaneously with the finite condition,
  -- as in lem:chosen.
  obtain ⟨U, hU⟩ := small h
  let j := QuotientGroup.mk' U.toSubgroup
  let m := Nat.card (AbsGal K ⧸ U.toSubgroup)
  have hm : 0 < m := Nat.card_pos
  let n := (deg g).toNat * m
  have : NeZero n := ⟨(Nat.mul_pos (by omega) hm).ne'⟩
  let d := (AddMonoidHom.toMultiplicative (ZHat.toZMod n).toAddMonoidHom).comp
    (AbsGal.degree K).toMonoidHom
  have hd (w) : (d (toGalois K w)).toAdd = (deg w : ZMod n) := by
    change ZHat.toZMod n (AbsGal.degree K (toGalois K w)).toAdd = _
    rw [degree_toGalois, map_intCast, deg_eq]
  let J := j.prod d
  have cd : Continuous d :=
    Continuous.comp (g := AddMonoidHom.toMultiplicative (ZHat.toZMod n).toAddMonoidHom)
      (ZHat.continuous_toZMod n)
      (AbsGal.degree K).continuous
  have cJ : Continuous J := QuotientGroup.continuous_mk.prodMk cd
  let C := Subgroup.zpowers (J (toGalois K g))
  have hC : IsOpen (C : Set ((AbsGal K ⧸ U.toSubgroup) × Multiplicative (ZMod n))) :=
    isOpen_discrete _
  refine ⟨⟨C.comap J, hC.preimage cJ⟩,
    Subgroup.mem_zpowers _, ?_⟩
  rintro w ⟨z, hz⟩
  dsimp only at hz
  rw [← map_zpow, ← map_zpow] at hz
  have hzj : j (toGalois K (g ^ z)) = j (toGalois K w) := congrArg Prod.fst hz
  have hzd : (d (toGalois K (g ^ z))).toAdd = (d (toGalois K w)).toAdd :=
    congrArg (fun x => x.2.toAdd) hz
  rw [hd, hd, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (n : ℤ) = deg g * m by simp [n, hp.le], deg_zpow, mul_comm z] at hzd
  refine ⟨?_, fun hw => hU _ hw ?_⟩
  · exact (dvd_sub_right (dvd_mul_right _ z)).mp ((dvd_mul_right ..).trans hzd)
  rw [hw, sub_zero, mul_dvd_mul_iff_left hp.ne'] at hzd
  obtain ⟨z, rfl⟩ := hzd
  apply (QuotientGroup.eq_one_iff _).mp
  change j _ = 1
  rw [← hzj, map_zpow, map_zpow, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]

variable {g : LocalWeil K}

abbrev Extension.map (E : Extension g) := LocalWeil.map E.i E.iso.continuous

lemma Extension.resDegree_eq (E : Extension g) :
    (resDegree K E.L : ℤ) = deg g := by
  have h := deg_map E.i E.iso.continuous E.w
  rwa [E.mw, E.dw, mul_one, eq_comm] at h

lemma exists_extension (hp : 0 < deg g) (H : OpenSubgroup (AbsGal K))
    (hm : toGalois K g ∈ H)
    {P : LocalWeil K → Prop} (h : ∀ᶠ w in 𝓝 1, P w) :
    ∃ E : Extension g, E.i.range ≤ H ∧ ∀ w, deg w = 0 → P (E.map w) := by
  obtain ⟨U, hg, hU⟩ := shrink hp h
  obtain ⟨L, _, _, _, i, hi, hr⟩ := ClosureHom.exists_local_range (U ⊓ H)
  have hc := hi.continuous
  have : g ∈ (map i hc).toMonoidHom.range := by
    rw [range_map, hr]
    exact ⟨hg, hm⟩
  obtain ⟨w, hw⟩ := this
  change map i hc w = g at hw
  have hu (x) : toGalois K (map i hc x) ∈ U := by
    have he : toGalois K (map i hc x) ∈ i.range :=
      ⟨_, (toGalois_map i hc x).symm⟩
    rw [hr] at he
    exact he.1
  have hd : deg w = 1 := by
    have e := deg_map i hc w
    rw [hw] at e
    have a := (hU _ (hu (frob (LocalWeil L)))).1
    rw [deg_map, deg_frob, mul_one] at a
    have eq := Int.dvd_antisymm hp.le (Int.natCast_nonneg _) a ⟨_, e⟩
    rw [← eq] at e
    exact mul_left_cancel₀ hp.ne' (by rw [mul_one]; exact e.symm)
  refine ⟨⟨_, i, hi, w, hw, hd⟩, ?_, ?_⟩
  · exact hr.le.trans inf_le_right
  · exact fun x hx => (hU _ (hu x)).2 (by rw [deg_map, hx, mul_zero])

/-- Filter of sufficiently large extensions admitting a given Frobenius. -/
def chosen (g : LocalWeil K) : Filter (Extension g) :=
  ⨅ H : {H : OpenSubgroup (AbsGal K) // toGalois K g ∈ H},
    𝓟 {E | E.i.range ≤ H.val}

omit [IsUltrametricDist K] in
private lemma chosen_basis :
    (chosen g).HasBasis (fun _ => True)
      (fun H : {H : OpenSubgroup (AbsGal K) // toGalois K g ∈ H} =>
        {E | E.i.range ≤ H.val}) := by
  have : Nonempty {H : OpenSubgroup (AbsGal K) // toGalois K g ∈ H} := ⟨⟨⊤, trivial⟩⟩
  exact hasBasis_iInf_principal fun H J =>
    ⟨⟨H.val ⊓ J.val, H.property, J.property⟩,
      fun _ h _ hx => (h hx).1, fun _ h _ hx => (h hx).2⟩

lemma chosen_neBot (hp : 0 < deg g) : (chosen g).NeBot := by
  apply chosen_basis.neBot_iff.mpr
  rintro ⟨H, hm⟩ -
  obtain ⟨E, he, -⟩ := exists_extension hp H hm (eventually_true _)
  exact ⟨E, he⟩

omit [IsUltrametricDist K] in
lemma chosen_range (H : OpenSubgroup (AbsGal K)) (hm : toGalois K g ∈ H) :
    ∀ᶠ E in chosen g, E.i.range ≤ H.toSubgroup :=
  chosen_basis.eventually_iff.mpr ⟨⟨H, hm⟩, trivial, fun _ h => h⟩

lemma chosen_inertia (hp : 0 < deg g)
    {P : LocalWeil K → Prop} (h : ∀ᶠ w in 𝓝 1, P w) :
    ∀ᶠ E in chosen g, ∀ w, deg w = 0 → P (E.map w) := by
  obtain ⟨U, hg, hU⟩ := shrink hp h
  filter_upwards [chosen_range U hg] with E hE w hw
  apply (hU _ (hE ⟨_, (toGalois_map _ _ w).symm⟩)).2
  rw [deg_map, hw, mul_zero]

end LocalWeil

end OAI.NumberTheory.Langlands
