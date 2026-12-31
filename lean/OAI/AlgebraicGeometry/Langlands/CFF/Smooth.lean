module

public import OAI.AlgebraicGeometry.Langlands.CFF.Tangent
public import OAI.AlgebraicGeometry.Langlands.CFF.Frame.Spec
import OAI.AlgebraicGeometry.Langlands.CFF.Cyclic
import OAI.AlgebraicGeometry.Langlands.CFF.Sites
import OAI.AlgebraicGeometry.Langlands.CFF.Place.Specialize
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients

/-! # Smoothness of a star model from dense algebra and local p-coordinate generation -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

local notation "O" => affine (S : Set (Place k F))

namespace Frame.Model

variable {Γ : Frame K S A} (m : Γ.Model R)

include m in
omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem points_nontrivial : Nontrivial (A →ₐ[K] K) := by
  classical
  have lift w (hw : w ∉ S) : ∃ z, (Γ.branch z).w = w := by
    obtain ⟨z, hz⟩ := m.lift_branch (Branch.center m.rep w)
      ⟨fun h => (hw h).elim, fun h => (hw h).elim⟩
    exact ⟨z, by rw [hz]; rfl⟩
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset S
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (insert w S)
  rw [Finset.mem_insert, not_or] at hv
  obtain ⟨z, rfl⟩ := lift w hw
  obtain ⟨z', rfl⟩ := lift v hv.2
  exact ⟨⟨z', z, fun h => hv.1 (by rw [h])⟩⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]

include p m

theorem tangent (z : A →ₐ[K] K) : ∃ t ∈ RingHom.ker z,
    RingHom.ker z ≤ Ideal.span {t} ⊔ RingHom.ker z ^ 2 := by
  have hs : (S : Set (Place k F)).Nonempty := m.nonempty
  let I := RingHom.ker (z.toRingHom.comp Γ.eval)
  obtain ⟨w, hw, hI⟩ : ∃ (w : Place k F) (hw : w ∉ (S : Set (Place k F))), I ≤ ideal hw := by
    by_cases h : I = ⊥
    · obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset S
      exact ⟨w, hw, h ▸ bot_le⟩
    obtain ⟨w, hw, he⟩ := exists_site (RingHom.ker_isPrime _) h
    exact ⟨w, hw, he.le⟩
  have := dedekind_affine hs
  have := finiteType_affine S.finite_toSet
  obtain ⟨t, ht, hn⟩ := mem_diff_sq (ideal hw) (ideal_ne_bot hs hw)
    (pt_ker_isMaximal (site hw)).ne_top
  have diff x : x - algebraMap K A (z x) ∈ RingHom.ker z := by simp
  refine ⟨_, diff (Γ.eval t), ?_⟩
  let u := Γ.eval t - algebraMap K A (z (Γ.eval t))
  let J := Ideal.span {u} ⊔ RingHom.ker z ^ 2
  let f := Ideal.Quotient.mkₐ K J
  let g := (Algebra.ofId K (A ⧸ J)).comp z
  let L := f.equalizer g
  have mem x : x ∈ L ↔ x - algebraMap K A (z x) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change f x = algebraMap K _ (z x) ↔ f _ = _
    rw [map_sub, sub_eq_zero, f.commutes]
  let P : Subalgebra k O :=
    { L.toSubring.comap Γ.eval with
      algebraMap_mem' := fun x => by
        change Γ.eval (algebraMap k _ x) ∈ L
        rw [Γ.commutes]
        exact L.algebraMap_mem _ }
  have htP : t ∈ P := (mem _).mpr
    (Submodule.mem_sup_left (Ideal.mem_span_singleton_self u))
  have hp : p.Prime := Fact.out
  have : Nontrivial A := z.toRingHom.domain_nontrivial
  have : CharP A p := charP_of_injective_ringHom
    (Γ.eval.comp (algebraMap k _)).injective p
  have hpP x : x ^ p ∈ P := by
    apply (mem _).mpr
    rw [map_pow, map_pow, map_pow, ← sub_pow_char]
    exact Submodule.mem_sup_right (Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (diff _) p))
  obtain ⟨d, hd, hdx⟩ := (pwFinite_of_fp k hp.pos).cyclic hp.pos (site hw)
    P hpP htP ht hn
  have fd : f (Γ.eval d) = g (Γ.eval d) := show d ∈ P from (mul_one d ▸ hdx 1)
  have zd : z (Γ.eval d) ≠ 0 := by
    intro hz
    have : site hw d = 0 := hI (show d ∈ I from hz)
    exact zero_ne_one (this.symm.trans hd)
  have hL : Γ.alg ≤ L := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    have he : f (Γ.eval (d * x)) = g (Γ.eval (d * x)) := hdx x
    rw [map_mul, map_mul, map_mul, fd] at he
    exact ((isUnit_iff_ne_zero.mpr zd).map (algebraMap K (A ⧸ J))).mul_right_inj.mp he
  have := Affinoid.isClosed K J
  intro x (hx : z x = 0)
  have : x ∈ L :=
    closure_minimal (fun _ hy => show f _ = g _ from hL hy)
      (isClosed_eq (Affinoid.continuous f) (Affinoid.continuous g)) (m.dense x)
  simpa [hx] using (mem x).mp this

theorem full [IsAlgClosed K] (hc : PreconnectedSpace (Berk A)) : Γ.Full R :=
  ⟨tangent_criterion hc m.points_nontrivial (m.tangent p), m.star, m.inside, m.lift_branch⟩

end Frame.Model

end OAI.AlgebraicGeometry.Langlands.CFF
