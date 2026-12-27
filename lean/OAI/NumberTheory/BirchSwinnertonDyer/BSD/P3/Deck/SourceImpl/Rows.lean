module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Tower.Means
public import OAI.NumberTheory.BirchSwinnertonDyer.Classes
import OAI.NumberTheory.BirchSwinnertonDyer.Level

/-!
# The two-term calculation for the tame tower

The tuples are ambient; we do the calculation directly on the
equivariant complexes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Function

open _root_.CategoryTheory CategoryTheory Limits Common

variable {R K G : Type} [CommRing R] [Group K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] (M : CRep R K) (ι : K →ₜ* G)

local notation "Cₐ" n:max => C(Fin n → G, M)
local notation "X" => M.ambient ι

variable {M} {n : ℕ}

def δ : Cₐ n →+ Cₐ (n+1) where
  toFun x := ⟨Simplex.δ x, by unfold Simplex.δ; fun_prop⟩
  map_add' x y := ContinuousMap.ext <| congrFun (Simplex.δ_add x y)
  map_zero' := ContinuousMap.ext <| congrFun Simplex.δ_zero

omit [Group G] in
lemma δ_sq (x : Cₐ n) : δ (δ x) = 0 :=
  ContinuousMap.ext <| congrFun (Simplex.δ_sq x)

private lemma δ_exact (x : Cₐ (n+1)) (hx : δ x = 0) :
    ∃ y : Cₐ n, δ y = x := by
  refine ⟨⟨fun t => x (Fin.cons 1 t), ?_⟩, ContinuousMap.ext fun t => ?_⟩
  · apply x.continuous.comp
    apply continuous_pi
    intro i; cases i using Fin.cases <;> simp <;> fun_prop
  · symm
    apply sub_eq_zero.mp
    exact (Simplex.δ_cons x 1 t).symm.trans (DFunLike.congr_fun hx _)

omit [Group G] in
lemma δ_pair (x : Cₐ 1) (t : Fin 2 → G) :
    δ x t = x (fun _ => t 1) - x (fun _ => t 0) := by
  change Simplex.δ x t = _
  simp [Simplex.δ, Fin.sum_univ_succ, sub_eq_add_neg]
  have h (f : Fin 1 → G) : f = fun _ => f 0 := funext fun i => congrArg f (Subsingleton.elim ..)
  rw [h (t ∘ Fin.succ), h (t ∘ Fin.succAbove 1)]
  rfl

lemma δ_d (x : (X).X n) : δ x.1 = ((X).d n ↑(n+1) x).1 := by
  rw [CRep.ambient_d]; rfl

variable [IsTopologicalGroup G]

lemma δ_ρ (k : K) (x : Cₐ n) :
    δ (ρ M ι k x) = ρ M ι k (δ x) :=
  ContinuousMap.ext <| Simplex.δ_map (M.ρ k) (fun t => x (fun i => t i * ι k))

private lemma mem (x : Cₐ (n+1)) :
    x ∈ M.ambModule ι n ↔ ∀ k, ρ M ι k x = x := by
  simp_rw [fixed_iff]
  exact forall_comm

private lemma zero_iff (x : (X).X ↑(n+1)) (hx) :
    (X).cls _ x hx = 0 ↔ ∃ y : Cₐ (n+1), δ y = x.1 ∧ ∀ k, ρ M ι k y = y := by
  rw [CochainComplex.cls_eq_zero_iff' _ _ ↑n (by simp)]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, δ_d ι y, (mem ι _).mp y.2⟩
  · rintro ⟨y, h, hy⟩
    refine ⟨⟨y, (mem ι _).mpr hy⟩, Subtype.ext ?_⟩
    rw [← δ_d]; exact h

variable (M)

private lemma zero (n : ℕ)
    (h : ∀ x : Cₐ (n+2), δ x = 0 → (∀ k, ρ M ι k x = x) →
      ∃ y : Cₐ (n+1), δ y = x ∧ ∀ k, ρ M ι k y = y) :
    IsZero ((X).homology ↑(n+1)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro c
  obtain ⟨x, hx, rfl⟩ := (X).exists_cls _ c
  rw [zero_iff]
  exact h x.1 ((δ_d ι x).trans (congrArg Subtype.val hx)) ((mem ι _).mp x.2)

lemma disc_zero [Subsingleton K] (n : ℕ) :
    IsZero ((X).homology ↑(n+1)) :=
  zero M ι n fun x hx _ =>
    let ⟨_, h⟩ := δ_exact x hx
    ⟨_, h, fun k => by simp [Subsingleton.elim k 1]⟩

variable [CompactSpace G] [IsTopologicalGroup K] [DiscreteTopology M]
    (t : Tower (Nat.card M) K)

local notation "r" => ρ M ι

private def Inv (x : Cₐ n) : Prop :=
  ∀ a ∈ t.A, r a x = x

private lemma descent {x : Cₐ n} (h : Inv M ι t x) (e : r t.τ x - x = 0) :
    ∀ k, r k x = x := by
  obtain ⟨U, hu⟩ := exists_stabilizer M ι x
  have he := t.gen U.toSubgroup U.isClosed ((hu _).mpr (sub_eq_zero.mp e))
    (fun a ha => (hu _).mpr (h a ha))
  exact fun k => (hu _).mp (show k ∈ U.toSubgroup by rw [he]; trivial)

variable [CompactSpace K]

-- Acyclicity by averaging an unrestricted primitive.
private lemma average (x : Cₐ (n+1)) (hx : δ x = 0) (h : Inv M ι t x) :
    ∃ y : Cₐ n, δ y = x ∧ Inv M ι t y := by
  obtain ⟨y, hy⟩ := δ_exact x hx
  obtain ⟨U, hu⟩ := exists_stabilizer M ι y
  have : U.toSubgroup.FiniteIndex := ⟨(Nat.card_pos (α := K ⧸ U.toSubgroup)).ne'⟩
  obtain ⟨V, hv⟩ : ∃ V : OpenNormalSubgroup K, V.toSubgroup ≤ U.toSubgroup :=
    ⟨{ toSubgroup := U.toSubgroup.normalCore
       isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
         (U.toSubgroup.normalCore_isClosed U.isClosed) }, U.normalCore_le⟩
  obtain ⟨P, hP, hval⟩ := t.averaging (ρ M ι (A := Fin n)) V
  refine ⟨P y, ?_, fun a ha => ?_⟩
  · rw [hval, hy]
    · ext; simp
    · intro a ha; rw [δ_ρ, hy, h a ha]
  · rw [hP y (fun _ hx => (hu _).mp (hv hx)) a 1 (by simpa), map_one]
    rfl

variable [Finite M] (hi : HasSlice ι)

include hi

-- Generator minus identity is onto, in all unaugmented degrees.
private lemma onto (x : Cₐ (n+1)) (h : Inv M ι t x) :
    ∃ y : Cₐ (n+1), Inv M ι t y ∧ r t.τ y - y = x := by
  have := t.normal
  have : NeZero (Nat.card M) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨U, hu⟩ := exists_stabilizer M ι x
  obtain ⟨k, hk⟩ := t.period U (fun a ha => (hu a).mpr (h a ha))
  obtain ⟨y, -, hy⟩ := integrate M ι hi 0 t.τ x h
    ((hu _).mp (by rw [inv_pow]; exact U.inv_mem hk)) (pow_succ _ k)
    (t.χ (k+1)) (t.step _) (fun a ha => (t.kern a).mp ha _)
  exact ⟨y, hy⟩

omit hi [Finite M] in
private lemma obstruction (x : Cₐ (n+2)) (hx : δ x = 0) (h : ∀ k, r k x = x) :
    ∃ (y : Cₐ (n+1)) (z : Cₐ n),
      Inv M ι t y ∧ Inv M ι t z ∧ δ y = x ∧ r t.τ y - y = δ z := by
  obtain ⟨y, hy, hy'⟩ := average M ι t x hx (fun a _ => h a)
  have h₀ : δ (r t.τ y - y) = 0 := by rw [map_sub, δ_ρ, hy, h, sub_self]
  have h₁ : Inv M ι t (r t.τ y - y) := by
    intro a ha
    rw [map_sub, hy' a ha, ← Module.End.mul_apply, ← map_mul,
      show a * t.τ = t.τ * (t.τ⁻¹ * a * t.τ) by simp [mul_assoc], map_mul, Module.End.mul_apply,
      hy' _ (t.normal.conj_mem' _ ha _)]
  obtain ⟨z, hz, hz'⟩ := average M ι t _ h₀ h₁
  exact ⟨y, z, hy', hz', hy, hz.symm⟩

omit hi [Finite M]
  [CompactSpace K] in
private lemma clear (y : Cₐ (n+1)) (w : Cₐ n)
    (hy : Inv M ι t y) (hw : Inv M ι t w) (e : r t.τ y - y = δ (r t.τ w - w)) :
    ∃ u : Cₐ (n+1), δ u = δ y ∧ ∀ k, r k u = u := by
  refine ⟨y - δ w, by rw [map_sub, δ_sq, sub_zero], descent M ι t ?_ ?_⟩
  · intro a ha; rw [map_sub, hy a ha, ← δ_ρ, hw a ha]
  · rw [map_sub, sub_sub_sub_comm, e, map_sub, δ_ρ, sub_self]

include t in
lemma high (n : ℕ) : IsZero ((X).homology ↑(n+2)) := by
  apply zero M ι (n+1)
  intro x hx h
  obtain ⟨y, z, hy, hz, rfl, e⟩ := obstruction M ι t x hx h
  obtain ⟨w, hw, rfl⟩ := onto M ι t hi z hz
  exact clear M ι t y w hy hw e

variable {Y : Type} [AddCommGroup Y] [Module R Y] {π : M →ₗ[R] Y}

lemma low (h : Tower.Coinvariants M.ρ π) (s : Fin 2 → G) (hs : s 1 = s 0 * ι t.τ) :
    ∃ e : (X).homology 1 ≃ₗ[R] Y, ∀ x hx, e ((X).cls 1 x hx) = π (x.1 s) := by
  obtain ⟨lift, ker⟩ := t.fixed_coinvariants M.ρ M.isOpen_ker (by simp) h
  let C (x : M) : Cₐ 0 := ContinuousMap.const _ x
  have hC (a : K) (x : M) : r a (C x) = C (M.ρ a x) := rfl
  have iC (x : M) (hx : ∀ a ∈ t.A, M.ρ a x = x) : Inv M ι t (C x) :=
    fun a ha => by rw [hC, hx a ha]
  have eval (y : Cₐ 1) :
      π (δ y s) = π ((r t.τ y - y) (fun _ => s 0)) := by
    rw [δ_pair, hs, ContinuousMap.sub_apply, map_sub, map_sub]
    exact congrArg (· - _) (h.invariant t.τ _).symm
  have h0 (z : Cₐ 0) (g) : δ z g = z Fin.elim0 := Simplex.δ_base ..
  let f : LinearMap.ker ((X).d 1 2).hom →ₗ[R] Y := {
    toFun x := π (x.1.1 s)
    map_add' _ _ := map_add π _ _
    map_smul' _ _ := map_smul π _ _
  }
  -- Factor evaluation through classes.
  have kerf : LinearMap.ker ((X).clsMap 1) ≤ LinearMap.ker f := by
    rintro ⟨x, hx⟩ e
    obtain ⟨y, hy, h⟩ := (zero_iff (n := 0) ι x hx).mp e
    change π (x.1 s) = 0
    rw [← hy, eval, h, sub_self, ContinuousMap.zero_apply, map_zero]
  let e := (((X).clsMap 1).ker.liftQ f kerf).comp
    (((X).clsMap 1).quotKerEquivOfSurjective ((X).clsMap_surjective 1)).symm.toLinearMap
  have he (x) (hx) : e ((X).cls _ x hx) = π (x.1 s) := by
    rw [show (X).cls 1 x hx = _ from ((X).clsMap_apply 1 ⟨x, hx⟩).symm]
    unfold e
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨LinearEquiv.ofBijective e ⟨?_, ?_⟩, he⟩
  · refine (injective_iff_map_eq_zero e).mpr fun c hc => ?_
    obtain ⟨x, hx, rfl⟩ := (X).exists_cls _ c
    obtain ⟨y, z, hy, hz, dx, dy⟩ := obstruction (n := 0) M ι t x.1
      ((δ_d (n := 1) ι x).trans (congrArg Subtype.val hx)) ((mem ι _).mp x.2)
    obtain ⟨b, rfl⟩ : ∃ b, z = C b :=
      ⟨z Fin.elim0, ContinuousMap.ext (fun _ => congrArg z (Subsingleton.elim ..))⟩
    rw [he, ← dx, eval, dy, h0] at hc
    obtain ⟨a, rfl, ha⟩ := ker b hc (fun a ha => DFunLike.congr_fun (hz a ha) Fin.elim0)
    apply (zero_iff (n := 0) ι x hx).mpr
    rw [← dx]
    exact clear M ι t y (C a) hy (iC a ha) dy
  · intro c
    obtain ⟨b, rfl, hb⟩ := lift c
    obtain ⟨y, hy, dy⟩ := onto M ι t hi (δ (C b))
      (fun a ha => by rw [← δ_ρ, iC b hb a ha])
    have hx : δ y ∈ M.ambModule ι 1 := by
      apply (mem ι _).mpr
      apply descent M ι t
      · intro a ha; rw [← δ_ρ, hy a ha]
      · rw [← δ_ρ, ← map_sub, dy, δ_sq]
    let x : (X).X 1 := ⟨δ y, hx⟩
    refine ⟨(X).cls 1 x (Subtype.ext ((δ_d (n := 1) ι x).symm.trans (δ_sq y))), ?_⟩
    rw [he]
    change π (δ y s) = _
    rw [eval, dy, h0]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
