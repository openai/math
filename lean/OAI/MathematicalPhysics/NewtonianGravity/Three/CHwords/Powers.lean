module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Group
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Powers in rational BCH groups (§CHwords)

Suppose Γ is a subgroup of a rational nilpotent BCH group, and that its
logarithms Lie-generate.
We show the classical fact that Γ contains a positive power of each element.
We also show the variant needed for the “pure powers” step of Lemma CH:linear.

No finite generation or finite dimension of the algebra is needed.

* `Full.exists_pow`: the isolator theorem. We induct modulo the last central
  layer. Once a multiple is available modulo that layer, actual multiples of
  its central brackets are available (`Hit.bracket`), allowing us also to
  clear the central discrepancies.
* `Full.pure_power`: a locally-finite action twisted by a correction.
  We iterate until two iterates lie in the same coset. By induction we can
  do this modulo the last central layer; then we work there, where each
  potential discrepancy is torsion modulo Γ, and use a pigeonhole lemma.
* `Clears` and `Padded`: basics for positive words (Ore property etc.).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
open LieModule (lowerCentralSeries)

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]

private def lc (L : Type*) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) : LieIdeal ℚ L :=
  lowerCentralSeries ℚ L L k

variable {B : Type*} [LieRing B] [LieAlgebra ℚ B] [LieRing.IsNilpotent B]
  {k : ℕ}

omit [LieRing.IsNilpotent L] [LieRing.IsNilpotent B] in
private theorem lc_mem_map (π : L →ₗ⁅ℚ⁆ B) {x : L} (hx : x ∈ lc L k) :
    π x ∈ lc B k :=
  LieIdeal.map_le_iff_le_comap.mp (LieIdeal.map_lowerCentralSeries_le (f := π) k) hx

omit [LieRing.IsNilpotent L] in
private theorem lc_central (hk : ClassLE L (k + 1)) {x : L} (hx : x ∈ lc L k) (y : L) :
    ⁅y, x⁆ = 0 := by
  have h : ⁅y, x⁆ ∈ lowerCentralSeries ℚ L L (k + 1) := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hx
  rwa [hk] at h

private theorem exists_quotient (L : Type u) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) :
    ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra ℚ B) (π : L →ₗ⁅ℚ⁆ B),
      Function.Surjective π ∧ (∀ x, π x = 0 ↔ x ∈ lc L k) ∧ ClassLE B k := by
  let I := lc L k
  let π : L →ₗ⁅ℚ⁆ L ⧸ I :=
    { (LieSubmodule.Quotient.mk' I).toLinearMap with map_lie' := fun {_ _} => rfl }
  have hs : Function.Surjective π := LieSubmodule.Quotient.surjective_mk' _
  have hk (x) : π x = 0 ↔ x ∈ lc L k := LieSubmodule.Quotient.mk_eq_zero I
  refine ⟨_, inferInstance, inferInstance, π, hs, hk, ?_⟩
  rw [ClassLE, ← LieIdeal.lowerCentralSeries_map_eq k hs]
  exact le_bot_iff.mp (LieIdeal.map_le_iff_le_comap.mpr (fun x h => (hk x).mpr h))

private theorem conj_central {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0) :
    (exp x * exp y * (exp x)⁻¹).log = ⁅x, y⁆ + y := by
  have h : ((LieAlgebra.ad ℚ L (exp x).log) ^ 2) y = 0 := by
    rw [log_exp, pow_two]
    exact hx
  rw [log_conj, log_exp, (finExp_ad _).eq h]
  simp [cut_apply, Finset.sum_range_succ, add_comm]

/-! ## Full subgroups and their isolators -/

/-- The logs of Γ Lie-generate. -/
@[expose] public def Full (Γ : Subgroup (G L)) : Prop :=
  LieSubalgebra.lieSpan ℚ L {x | exp x ∈ Γ} = ⊤

/-- A multiple is available. -/
private def Hit (Γ : Subgroup (G L)) (x : L) : Prop :=
  ∃ n : ℕ, 0 < n ∧ exp ((n : ℚ) • x) ∈ Γ

variable {Γ : Subgroup (G L)}

private theorem Hit.int_smul {x : L} (hx : exp x ∈ Γ) (a : ℤ) :
    exp ((a : ℚ) • x) ∈ Γ := by
  rw [Int.cast_smul_eq_zsmul, exp_zsmul]
  exact Γ.zpow_mem hx _

private theorem Hit.mul {x : L} (hx : exp x ∈ Γ) (n : ℕ) :
    exp ((n : ℚ) • x) ∈ Γ := by
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul]
  exact Γ.pow_mem hx _

private theorem Hit.of {x : L} (hx : exp x ∈ Γ) : Hit Γ x :=
  ⟨1, Nat.zero_lt_one, by rwa [Nat.cast_one, one_smul]⟩

private theorem Hit.zero (Γ : Subgroup (G L)) : Hit Γ 0 :=
  Hit.of (by rw [exp_zero]; exact Γ.one_mem)

private theorem Hit.smul {x : L} (hx : Hit Γ x) (q : ℚ) : Hit Γ (q • x) := by
  obtain ⟨n, hn, hx⟩ := hx
  refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
  rw [Nat.cast_mul, smul_smul, mul_assoc, Rat.den_mul_eq_num, mul_comm, mul_smul]
  exact Hit.int_smul hx _

private theorem Hit.add {x y : L} (hx : Hit Γ x) (hy : Hit Γ y)
    (h : ⁅x, y⁆ = 0) : Hit Γ (x + y) := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [Nat.cast_mul, smul_add, exp_add_of_comm]
  · refine Γ.mul_mem ?_ ?_
    · rw [mul_smul]
      exact Hit.mul hx _
    · rw [mul_comm, mul_smul]
      exact Hit.mul hy _
  · rw [smul_lie, lie_smul, h, smul_zero, smul_zero]

private theorem Hit.bracket {x y : L} (hx : Hit Γ x) (hy : Hit Γ y)
    (h : ∀ z : L, ⁅z, ⁅x, y⁆⁆ = 0) : Hit Γ ⁅x, y⁆ := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  let a := (n : ℚ) • x
  let b := (m : ℚ) • y
  have e : ((n * m : ℕ) : ℚ) • ⁅x, y⁆ = ⁅a, b⁆ := by
    rw [smul_lie, lie_smul, Nat.cast_mul, mul_smul]
  have hc (z : L) : ⁅z, ⁅a, b⁆⁆ = 0 := by rw [← e, lie_smul, h, smul_zero]
  refine ⟨_, Nat.mul_pos hn hm, ?_⟩
  have he := log_injective ((conj_central (hc a)).trans (log_exp _).symm)
  have hc' : ⁅⁅a, b⁆, b⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
  rw [exp_add_of_comm hc'] at he
  rw [e, ← mul_inv_cancel_right (exp ⁅a, b⁆) (exp b), ← he]
  exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx hy) (Γ.inv_mem hx)) (Γ.inv_mem hy)

private theorem Full.mem (h : Full Γ) (U : LieSubalgebra ℚ L)
    (inc : ∀ x, exp x ∈ Γ → x ∈ U) (x : L) : x ∈ U := by
  have hu : ⊤ ≤ U := h ▸ LieSubalgebra.lieSpan_le.mpr inc
  exact hu trivial

private theorem Full.map_of_surjective (h : Full Γ) (π : L →ₗ⁅ℚ⁆ B)
    (hs : Function.Surjective π) : Full (Γ.map (map π)) := by
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hs y
  let U := LieSubalgebra.lieSpan ℚ B {z | exp z ∈ Γ.map (map π)}
  refine h.mem (U.comap π) ?_ x
  intro z hz
  exact LieSubalgebra.subset_lieSpan (show exp (π z) ∈ Γ.map (map π) from ⟨_, hz, rfl⟩)

private theorem Hit.lift (π : L →ₗ⁅ℚ⁆ B) {x : B} (h : Hit (Γ.map (map π)) x) :
    ∃ y, Hit Γ y ∧ π y = x := by
  obtain ⟨n, hn, g, hg, e⟩ := h
  refine ⟨_, (Hit.of (x := g.log) hg).smul (n : ℚ)⁻¹, ?_⟩
  rw [map_smul, ← log_map, e, log_exp, inv_smul_smul₀]
  exact (Nat.cast_pos.mpr hn).ne'

/-- Lift through the last lower-central term: all central brackets are hit,
so this term is hit, letting us correct central discrepancies. -/
private theorem finish_lift (hf : Full Γ) (hk : ClassLE L (k + 1))
    (lift : ∀ x : L, ∃ y, Hit Γ y ∧ x - y ∈ lc L k) (x : L) : Hit Γ x := by
  have comm {x y : L} (h : x - y ∈ lc L k) (z : L) : ⁅z, x⁆ = ⁅z, y⁆ :=
    sub_eq_zero.mp (by rw [← lie_sub]; exact lc_central hk h z)
  have bracket (a b : L) (h : ⁅a, b⁆ ∈ lc L k) : Hit Γ ⁅a, b⁆ := by
    obtain ⟨c, hc, e⟩ := lift a
    obtain ⟨d, hd, f⟩ := lift b
    have : ⁅a, b⁆ = ⁅c, d⁆ := by rw [comm f, ← lie_skew, comm e, lie_skew]
    rw [this] at h ⊢
    exact hc.bracket hd (lc_central hk h)
  let U : LieSubalgebra ℚ L := {
    carrier := {x | Hit Γ x ∧ x ∈ lc L k}
    zero_mem' := ⟨Hit.zero Γ, (lc L k).zero_mem⟩
    add_mem' := fun {a _} ha hb =>
      ⟨ha.1.add hb.1 (lc_central hk hb.2 a), (lc L k).add_mem ha.2 hb.2⟩
    smul_mem' := fun q _ ha => ⟨ha.1.smul q, (lc L k).smul_mem _ ha.2⟩
    lie_mem' := fun {a _} _ hb => by
      rw [lc_central hk hb.2 a]
      exact ⟨Hit.zero Γ, (lc L k).zero_mem⟩ }
  have h : (lc L k).toSubmodule ≤ U.toSubmodule := by
    cases k with
    | zero =>
      exact fun _ _ => hf.mem U (fun _ ha => ⟨Hit.of ha, trivial⟩) _
    | succ k =>
      rw [lc, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨a, _, b, hb, rfl⟩
      have e : ⁅a, b⁆ ∈ lc L (k + 1) := by
        rw [lc, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial hb
      exact ⟨bracket a b e, e⟩
  obtain ⟨y, hy, e⟩ := lift x
  simpa only [add_sub_cancel] using hy.add (h e).1 (lc_central hk e y)

private theorem Full.hit (hf : Full Γ) (hk : ClassLE L k) (x : L) : Hit Γ x := by
  induction k generalizing L with
  | zero =>
    have h : x ∈ lowerCentralSeries ℚ L L 0 := trivial
    rw [hk, LieSubmodule.mem_bot] at h
    exact h ▸ Hit.zero Γ
  | succ k ih =>
    refine finish_lift hf hk ?_ x
    obtain ⟨B, _, _, π, hs, hker, hb⟩ := exists_quotient L k
    let := hb.nil
    intro a
    obtain ⟨b, h, e⟩ := Hit.lift π (ih (hf.map_of_surjective π hs) hb (π a))
    exact ⟨b, h, (hker _).mp (by rw [map_sub, e, sub_self])⟩

public theorem Full.exists_pow (hf : Full Γ) (x : G L) : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Γ := by
  obtain ⟨n, hn, h⟩ := hf.hit (classLE_bound L) x.log
  exact ⟨n, hn, by rwa [Nat.cast_smul_eq_nsmul, exp_nsmul, exp_log] at h⟩

/-! ## Pigeonhole in finite-dimensional rational space -/

open Module in
private theorem pigeon {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (u : ℕ → V) {n : ℕ} (hn : 0 < n) :
    ∃ i j : ℕ, i ≠ j ∧ ∃ y ∈ Submodule.span ℤ (Set.range u), u i - u j = n • y := by
  let N := n ^ finrank ℚ V
  let f : Fin (N + 1) → V := fun i => u i
  let M := Submodule.span ℤ (Set.range f)
  have hfin : Module.Finite ℤ M :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have : IsTorsionFree ℤ V := IsTorsionFree.trans ℚ
  have hd : finrank ℤ M ≤ finrank ℚ V := by
    have h := (Module.finBasis ℤ M).linearIndependent.map' M.subtype (Submodule.ker_subtype _)
    have h' := ((LinearIndependent.iff_fractionRing ℤ ℚ).mp h).fintype_card_le_finrank
    rwa [Fintype.card_fin] at h'
  let S := (nsmulAddMonoidHom (α := M) n).range
  have hcard : Nat.card (M ⧸ S) = n ^ finrank ℤ M := AddSubgroup.index_range_nsmul M n
  have : _root_.Finite (M ⧸ S) :=
    (Nat.card_pos_iff.mp (by rw [hcard]; exact pow_pos hn _)).2
  let v (i) : M := ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩
  have h : ¬ Function.Injective (fun i => (v i : M ⧸ S)) := by
    intro hi
    have h := Nat.card_le_card_of_injective _ hi
    rw [hcard, Nat.card_fin] at h
    exact Nat.not_succ_le_self N (h.trans (Nat.pow_le_pow_right hn hd))
  obtain ⟨i, j, h, ne⟩ := Function.not_injective_iff.mp h
  obtain ⟨y, hy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hm : M ≤ Submodule.span ℤ (Set.range u) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  exact ⟨i, j, Fin.val_injective.ne ne, y, hm y.property, congrArg Subtype.val hy.symm⟩

/-! ## Powers with an automorphism -/

/-- Each forward orbit spans a finite-dimensional space. -/
@[expose] public def OrbitFinite {V : Type*} [AddCommGroup V] [Module ℚ V] (f : V → V) : Prop :=
  ∀ x, ∃ S : Submodule ℚ V, Module.Finite ℚ S ∧ ∀ n, f^[n] x ∈ S

public theorem OrbitFinite.descend {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {f : V → V} {g : W → W} (h : OrbitFinite f) (π : V →ₗ[ℚ] W)
    (hs : Function.Surjective π) (he : Function.Semiconj π f g) : OrbitFinite g := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨S, _, hx⟩ := h x
  exact ⟨S.map π, Module.Finite.map S π, fun n => ⟨_, hx n, he.iterate_right n x⟩⟩

omit [LieRing.IsNilpotent L] [LieRing.IsNilpotent B] in
private theorem descend (π : L →ₗ⁅ℚ⁆ B) (hs : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ x ∈ lc L k) (f : L →ₗ⁅ℚ⁆ L) :
    ∃ g : B →ₗ⁅ℚ⁆ B, Function.Semiconj π f g := by
  obtain ⟨s, hs'⟩ := LinearMap.exists_rightInverse_of_surjective π.toLinearMap
    (LinearMap.range_eq_top.mpr hs)
  let g := (π.comp f).toLinearMap.comp s
  have he (x : L) : π (f x) = g (π x) := by
    change _ = π (f _)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hker]
    apply lc_mem_map f
    rw [← hker, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hs' _).symm
  refine ⟨⟨g, ?_⟩, he⟩
  intro x y
  change g _ = ⁅g _, g _⁆
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  rw [← he, ← he, ← π.map_lie, ← he, f.map_lie, π.map_lie]

private def cent (Γ : Subgroup (G L)) (k : ℕ) (hk : ClassLE L (k + 1)) :
    AddSubgroup L where
  carrier := {x | x ∈ lc L k ∧ exp x ∈ Γ}
  zero_mem' := ⟨(lc L k).zero_mem, by rw [exp_zero]; exact Γ.one_mem⟩
  add_mem' := fun {x y} hx hy =>
    ⟨(lc L k).add_mem hx.1 hy.1, by
      rw [exp_add_of_comm (lc_central hk hy.1 x)]; exact Γ.mul_mem hx.2 hy.2⟩
  neg_mem' := fun h =>
    ⟨(lc L k).neg_mem h.1, by rw [exp_neg]; exact Γ.inv_mem h.2⟩

/-- A finite-dimensional central family whose uniform multiple is available
takes the same coset twice. -/
private theorem rep (hk : ClassLE L (k + 1))
    (u : ℕ → G L) (z : ℕ → L) (cz : ∀ i, z i ∈ lc L k)
    (eq : ∀ i, ∃ γ ∈ Γ, u i = γ * (exp (z i) * u 0))
    {m : ℕ} (hm : 0 < m) (hz : ∀ i, m • z i ∈ cent Γ k hk)
    (S : Submodule ℚ L) [Module.Finite ℚ S] (hzS : ∀ i, z i ∈ S) :
    ∃ i j, i < j ∧ u j * (u i)⁻¹ ∈ Γ := by
  obtain ⟨i, j, h, y, hy, e⟩ := pigeon (fun i => (⟨_, hzS i⟩ : S)) hm
  have d : z i - z j ∈ cent Γ k hk := by
    let hsub := (cent Γ k hk).comap ((nsmulAddMonoidHom m).comp S.subtype.toAddMonoidHom)
    have : Submodule.span ℤ (Set.range fun i => (⟨_, hzS i⟩ : S)) ≤ hsub.toIntSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hz i)
    have e' : z i - z j = m • (y : L) := congrArg Subtype.val e
    rw [e']
    exact this hy
  have hc : u i * (u j)⁻¹ ∈ Γ := by
    obtain ⟨a, ha, ea⟩ := eq i
    obtain ⟨b, hb, eb⟩ := eq j
    have h : u i * (u j)⁻¹ = a * exp (z i - z j) * b⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, ea, eb, mul_assoc _ b⁻¹, inv_mul_cancel_left, mul_assoc]
      rw [← mul_assoc (exp _), ← exp_add_of_comm (lc_central hk (cz j) _), sub_add_cancel]
    rw [h]
    exact Γ.mul_mem (Γ.mul_mem ha d.2) (Γ.inv_mem hb)
  rcases lt_or_gt_of_ne h with hij | hji
  · refine ⟨_, _, hij, ?_⟩
    rw [← Γ.inv_mem_iff, mul_inv_rev, inv_inv]
    exact hc
  · exact ⟨_, _, hji, hc⟩

private theorem commute_central (hk : ClassLE L (k + 1))
    {x : L} (hx : x ∈ lc L k) (a : G L) :
    a * exp x = exp x * a :=
  (commute (lc_central hk hx a.log)).eq

/-- If two iterates agree modulo Γ up to a central error in the last
lower-central term, then some two agree modulo Γ. -/
private theorem clean (hk : ClassLE L (k + 1)) (hf : Full Γ)
    (f : L →ₗ⁅ℚ⁆ L) (lf : OrbitFinite f) (a : G L)
    (norm : ∀ x ∈ Γ, a * map f x * a⁻¹ ∈ Γ)
    (u : ℕ → G L) (hu : ∀ i, u (i + 1) = a * map f (u i))
    {i p : ℕ} (hp : 0 < p) (z : L) (hz : z ∈ lc L k)
    (e : ∃ γ ∈ Γ, u (i + p) = γ * (exp z * u i)) :
    ∃ i j, i < j ∧ u j * (u i)⁻¹ ∈ Γ := by
  let w n := f^[n] z
  have ws (n) : w (n + 1) = f (w n) := Function.iterate_succ_apply' _ _ _
  have cw (n) : w n ∈ lc L k := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [ws]; exact lc_mem_map f ih
  have step (n) : ∃ γ ∈ Γ, u (i + p + n) = γ * (exp (w n) * u (i + n)) := by
    induction n with
    | zero => exact e
    | succ n ih =>
      obtain ⟨b, hb, e⟩ := ih
      refine ⟨_, norm b hb, ?_⟩
      rw [← add_assoc, ← add_assoc i n, hu, hu (i + n), e, map_mul, map_mul, map_exp,
        ← ws, ← mul_assoc (exp _), ← commute_central hk (cw _) a, mul_assoc a (exp _),
        mul_assoc _ a⁻¹, inv_mul_cancel_left, ← mul_assoc]
  obtain ⟨m, hm, h⟩ := hf.exists_pow (exp z)
  have mw (n) : m • w n ∈ cent Γ k hk := by
    refine ⟨nsmul_mem (cw n) _, ?_⟩
    induction n with
    | zero => rw [exp_nsmul]; exact h
    | succ n ih =>
      have e := norm _ ih
      rw [map_exp, map_nsmul, ← ws, commute_central hk (nsmul_mem (cw _) _),
        mul_inv_cancel_right] at e
      exact e
  obtain ⟨S, hfin, hs⟩ := lf z
  let U (n) := u (i + p * n)
  let Z (n) := ∑ j ∈ Finset.range n, w (p * j)
  have e' (n) : ∃ γ ∈ Γ, U n = γ * (exp (Z n) * U 0) := by
    induction n with
    | zero =>
      refine ⟨1, Γ.one_mem, ?_⟩
      simp only [Z, Finset.range_zero, Finset.sum_empty, exp_zero, one_mul]
    | succ n ih =>
      obtain ⟨b, hb, eb⟩ := step (p * n)
      obtain ⟨c, hc, ec⟩ := ih
      rw [← show U n = u (i + p * n) from rfl, ec] at eb
      refine ⟨b * c, Γ.mul_mem hb hc, ?_⟩
      have eu : U (n + 1) = u (i + p + p * n) :=
        congrArg u (by rw [Nat.mul_succ, add_comm _ p, add_assoc])
      have ez : exp (Z (n + 1)) = exp (w (p * n)) * exp (Z n) := by
        unfold Z
        rw [Finset.sum_range_succ, exp_add_of_comm (lc_central hk (cw _) _),
          commute_central hk (cw _)]
      rw [eu, eb, ez, ← mul_assoc (exp _) c, ← commute_central hk (cw _) c,
        mul_assoc c, mul_assoc (exp _), mul_assoc]
  have cz (n) : Z n ∈ lc L k := sum_mem fun _ _ => cw _
  have mz (n) : m • Z n ∈ cent Γ k hk := by
    unfold Z
    rw [Finset.smul_sum]
    exact sum_mem fun _ _ => mw _
  have sz (n) : Z n ∈ S := sum_mem fun _ _ => hs _
  obtain ⟨s, t, hst, h⟩ := rep hk U Z cz e' hm mz S sz
  exact ⟨_, _, Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hst hp) i, h⟩

private theorem collision (hk : ClassLE L k) (hf : Full Γ)
    (f : L →ₗ⁅ℚ⁆ L) (lf : OrbitFinite f) (a : G L)
    (norm : ∀ x ∈ Γ, a * map f x * a⁻¹ ∈ Γ)
    (u : ℕ → G L) (hu : ∀ i, u (i + 1) = a * map f (u i)) :
    ∃ i j, i < j ∧ u j * (u i)⁻¹ ∈ Γ := by
  induction k generalizing L with
  | zero =>
    refine ⟨0, 1, Nat.zero_lt_one, ?_⟩
    suffices e : u 1 * (u 0)⁻¹ = 1 from e ▸ Γ.one_mem
    apply log_injective
    have h : (u 1 * (u 0)⁻¹).log ∈ lowerCentralSeries ℚ L L 0 := trivial
    rwa [hk] at h
  | succ k ih =>
    obtain ⟨B, _, _, π, hs, hker, hb⟩ := exists_quotient L k
    let := hb.nil
    obtain ⟨g, he⟩ := descend π hs hker f
    have he' (x) : map π (map f x) = map g (map π x) :=
      log_injective (he x.log)
    have gn : ∀ x ∈ Γ.map (map π), map π a * map g x * (map π a)⁻¹ ∈ Γ.map (map π) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, norm x hx, by rw [map_mul, map_mul, map_inv, he']⟩
    obtain ⟨i, j, hij, w, hw, ew⟩ := ih hb (hf.map_of_surjective π hs) g
      (lf.descend π.toLinearMap hs he) (map π a) gn (fun i => map π (u i))
      (fun i => by rw [hu, map_mul, he'])
    let z := (w⁻¹ * (u j * (u i)⁻¹)).log
    have hz : z ∈ lc L k := by
      unfold z
      rw [← hker, ← log_map, map_mul, map_inv, ew, map_mul, map_inv, inv_mul_cancel, log_one]
    refine clean hk hf f lf a norm u hu (i := i) (Nat.sub_pos_of_lt hij) z hz ⟨w, hw, ?_⟩
    unfold z
    rw [Nat.add_sub_of_le hij.le, exp_log, ← mul_assoc, mul_inv_cancel_left, inv_mul_cancel_right]

/-- *Pure powers.* If `a` is a correction to a formal operation acting by
`f`, and conjugation by the corrected operation normalizes Γ, then after
taking a positive integer power, the total correction belongs to Γ.

This packages the layer-by-layer argument of Lemma CH:linear §“Pure powers
by signed words”. It handles shears and dilations together: on a finite-dimensional
orbit span in a layer, finitely many corrections with a fixed denominator
relative to Γ give a pigeonhole argument without tracking prime factors.
It also applies to the cubic shear (cf. Proposition common-base-drift). -/
public theorem Full.pure_power (hf : Full Γ)
    (f : L →ₗ⁅ℚ⁆ L) (lf : OrbitFinite f) (a : G L)
    (norm : ∀ x, a * map f x * a⁻¹ ∈ Γ ↔ x ∈ Γ)
    (u : ℕ → G L) (h₀ : u 0 = 1)
    (hu : ∀ i, u (i + 1) = a * map f (u i)) :
    ∃ n, 0 < n ∧ u n ∈ Γ := by
  have step {i j} (h : u (j + 1) * (u (i + 1))⁻¹ ∈ Γ) : u j * (u i)⁻¹ ∈ Γ := by
    rw [← norm, map_mul, map_inv, ← mul_assoc, mul_assoc _ _ a⁻¹, ← mul_inv_rev, ← hu, ← hu]
    exact h
  obtain ⟨i, j, hij, h⟩ := collision (classLE_bound L) hf f lf a (fun x => (norm x).mpr) u hu
  induction i generalizing j with
  | zero =>
    rw [h₀, inv_one, mul_one] at h
    exact ⟨j, hij, h⟩
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ hij)
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hij) (step h)

/-! ## Clearing finitely many errors positively -/

variable (P : Submonoid (G L))

private theorem commute_of_eq (hk : ClassLE L (k + 1))
    (π : L →ₗ⁅ℚ⁆ B) (hker : ∀ x, π x = 0 ↔ x ∈ lc L k)
    (x y : G L) (e : map π x = map π y) : x * y = y * x := by
  have h : (x⁻¹ * y).log ∈ lc L k := by
    rw [← hker, ← log_map, map_mul, map_inv, e, inv_mul_cancel, log_one]
  have h' := commute_central hk h x
  rw [exp_log, mul_inv_cancel_left] at h'
  exact (congrArg (x * ·) h').trans (by rw [← mul_assoc, mul_inv_cancel_left])

/-- Ore intersections in any submonoid. This is the standard positive-law
argument in nilpotent groups: if two elements agree modulo the last central
layer then they commute. -/
private theorem ore (hk : ClassLE L k) {x y : G L} (hx : x ∈ P) (hy : y ∈ P) :
    (∃ a ∈ P, ∃ b ∈ P, a * x = b * y) ∧ (∃ a ∈ P, ∃ b ∈ P, x * a = y * b) := by
  induction k generalizing L with
  | zero =>
    have e : x = y := log_injective (sub_eq_zero.mp (by
      have h : x.log - y.log ∈ lowerCentralSeries ℚ L L 0 := trivial
      rwa [hk] at h))
    subst x
    exact ⟨⟨_, hy, _, hy, rfl⟩, ⟨_, hy, _, hy, rfl⟩⟩
  | succ k ih =>
    obtain ⟨B, _, _, π, _, hker, hb⟩ := exists_quotient L k
    let := hb.nil
    obtain ⟨hl, hr⟩ := ih (P.map (map π)) hb ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
    constructor
    · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, e⟩ := hl
      refine ⟨_, P.mul_mem (P.mul_mem hb hy) ha, _, P.mul_mem (P.mul_mem ha hx) hb, ?_⟩
      rw [mul_assoc _ a x, mul_assoc _ b y]
      exact commute_of_eq hk π hker _ _ (by rw [map_mul, map_mul, e])
    · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, e⟩ := hr
      refine ⟨_, P.mul_mem ha (P.mul_mem hy hb), _, P.mul_mem hb (P.mul_mem hx ha), ?_⟩
      rw [← mul_assoc x a, ← mul_assoc y b]
      exact commute_of_eq hk π hker _ _ (by rw [map_mul, map_mul, e])

/-- The signed subgroup generated by the positives. -/
public abbrev signed : Subgroup (G L) := Subgroup.closure (P : Set (G L))

/-- Every signed right (left) factor can be cleared by a positive left
(right) multiplier whose log lies in `U`. See `Clears.finite` below. -/
public structure Clears (U : Submodule ℚ L) : Prop where
  left : ∀ x ∈ signed P, ∃ a ∈ P, a.log ∈ U ∧ a * x ∈ P
  right : ∀ x ∈ signed P, ∃ a ∈ P, a.log ∈ U ∧ x * a ∈ P

public theorem clears_top : Clears P ⊤ where
  left x hx := by
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨1, P.one_mem, trivial, P.mul_mem P.one_mem P.one_mem⟩
    | mul_right _ _ _ h ih =>
      obtain ⟨a, ha, _, hx⟩ := ih
      exact ⟨a, ha, trivial, by rw [← mul_assoc]; exact P.mul_mem hx h⟩
    | mul_inv_cancel x _ y h ih =>
      obtain ⟨a, ha, _, hx⟩ := ih
      obtain ⟨b, hb, c, hc, e⟩ := (ore P (classLE_bound L) hx h).1
      exact ⟨_, P.mul_mem hb ha, trivial, by
        rw [← mul_assoc, mul_assoc _ a x, e, mul_inv_cancel_right]
        exact hc⟩
  right x hx := by
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨1, P.one_mem, trivial, P.mul_mem P.one_mem P.one_mem⟩
    | mul_left _ h _ _ ih =>
      obtain ⟨a, ha, _, hx⟩ := ih
      exact ⟨a, ha, trivial, by rw [mul_assoc]; exact P.mul_mem h hx⟩
    | inv_mul_cancel y h x _ ih =>
      obtain ⟨a, ha, _, hx⟩ := ih
      obtain ⟨b, hb, c, hc, e⟩ := (ore P (classLE_bound L) hx h).2
      exact ⟨_, P.mul_mem ha hb, trivial, by
        rw [mul_assoc, ← mul_assoc x, e, inv_mul_cancel_left]
        exact hc⟩

private theorem clears_finite_top (s : Set (G L)) (hs : s.Finite) (h : s ⊆ signed P) :
    ∃ a ∈ P, ∀ x ∈ s, a * x ∈ P := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_, P.one_mem, fun _ hx => hx.elim⟩
  | @insert x s _ _ ih =>
    obtain ⟨a, ha, e⟩ := ih (Set.Subset.trans (Set.subset_insert x s) h)
    obtain ⟨b, hb, _, he⟩ := (clears_top P).left _
      ((signed P).mul_mem (Subgroup.subset_closure ha) (h (Set.mem_insert x s)))
    refine ⟨_, P.mul_mem hb ha, fun y hy => ?_⟩
    rw [mul_assoc]
    rcases hy with rfl | hy
    · exact he
    · exact P.mul_mem hb (e y hy)

variable {P} {U V : Submodule ℚ L}

public theorem Clears.finite (h : Clears P U) {s : Set (G L)}
    (hs : s.Finite) (hs' : s ⊆ signed P) :
    ∃ a ∈ P, a.log ∈ U ∧ ∀ x ∈ s, a * x ∈ P := by
  obtain ⟨a, ha, e⟩ := clears_finite_top P s hs hs'
  obtain ⟨b, hb, hb', eb⟩ := h.left _ ((signed P).inv_mem (Subgroup.subset_closure ha))
  exact ⟨b, hb, hb', fun x hx => by
    have hy := P.mul_mem eb (e x hx)
    rwa [mul_assoc, inv_mul_cancel_left] at hy⟩

public theorem Clears.mono (h : Clears P U) (le : U ≤ V) : Clears P V where
  left x hx := let ⟨_, ha, m, e⟩ := h.left x hx; ⟨_, ha, le m, e⟩
  right x hx := let ⟨_, ha, m, e⟩ := h.right x hx; ⟨_, ha, le m, e⟩

variable (P) {f g : L ≃ₗ⁅ℚ⁆ L}

/-- The symmetry acts on positives up to fixed prefixes/suffixes. -/
@[expose] public def Padded (f : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∃ a ∈ signed P, ∃ b ∈ signed P, ∀ x ∈ P, a * mapEquiv f x * b ∈ P

public theorem padded_refl : Padded P LieEquiv.refl := by
  refine ⟨_, (signed P).one_mem, _, (signed P).one_mem, fun x hx => ?_⟩
  rw [one_mul, mul_one]
  exact hx

variable {P}

public theorem Padded.adjust (h : Padded P f) (c : Clears P U) :
    ∃ a ∈ P, ∃ b ∈ P, a.log ∈ U ∧ b.log ∈ U ∧ ∀ x ∈ P, a * mapEquiv f x * b ∈ P := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  obtain ⟨a', ha', ma, ea⟩ := c.left _ ((signed P).inv_mem ha)
  obtain ⟨b', hb', mb, eb⟩ := c.right _ ((signed P).inv_mem hb)
  refine ⟨_, ha', _, hb', ma, mb, fun x hx => ?_⟩
  have t := P.mul_mem (P.mul_mem ea (e x hx)) eb
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using t

private theorem Padded.signed_mem (h : Padded P f) {x} (hx : x ∈ signed P) :
    mapEquiv f x ∈ signed P := by
  suffices signed P ≤ (signed P).comap (mapEquiv f) from this hx
  refine (Subgroup.closure_le _).mpr ?_
  intro x hx
  change mapEquiv f x ∈ signed P
  obtain ⟨a, ha, b, hb, e⟩ := h
  have hm := (signed P).mul_mem ((signed P).inv_mem ha)
    ((signed P).mul_mem (Subgroup.subset_closure (e x hx)) ((signed P).inv_mem hb))
  rwa [mul_inv_cancel_right, inv_mul_cancel_left] at hm

public theorem Padded.trans (h : Padded P f) (j : Padded P g) : Padded P (f.trans g) := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  have ha' := j.signed_mem ha
  have hb' := j.signed_mem hb
  obtain ⟨c, hc, d, hd, t⟩ := j
  refine ⟨_, (signed P).mul_mem hc ha', _, (signed P).mul_mem hb' hd, fun x hx => ?_⟩
  have hm := t _ (e _ hx)
  rw [map_mul, map_mul] at hm
  simp only [mul_assoc] at hm ⊢
  exact hm

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords
