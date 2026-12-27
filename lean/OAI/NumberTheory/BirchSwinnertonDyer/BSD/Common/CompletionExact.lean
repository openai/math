module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import Mathlib.Algebra.Exact.Basic

/-!
# Completion under a bounded-torsion hypothesis

We use `BoundedPTorsion p A`, meaning that the p-primary torsion of A is
killed by a fixed power of p. Under this condition on the cokernel,
completion preserves short exact sequences. We give a lifting argument
using representatives in finite quotients.

We also show preservation of saturation, and the finite-order comparison
under bounded p-torsion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function

/-- The p-primary torsion is killed by a fixed power of p. -/
def BoundedPTorsion (p : Nat.Primes) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, ∀ x : A, p.val ^ n • x = 0 → p.val ^ k • x = 0

variable (p : Nat.Primes) {A B C : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

namespace ModPow

variable (n : ℕ)

/-- Modulo p-powers is right exact. -/
theorem map_exact {f : A →+ B} {g : B →+ C}
    (h : Exact f g) (hg : Surjective g) :
    Exact (map p n f) (map p n g) := by
  intro y
  constructor
  · induction y with | _ y =>
    intro hy
    rw [map_mk, mk_eq_zero] at hy
    obtain ⟨c,hc⟩ := hy
    obtain ⟨b,rfl⟩ := hg c
    obtain ⟨x,hx⟩ := (h (y - p.val ^ n • b)).mp (by
      rw [map_sub, map_nsmul, hc, sub_self])
    exact ⟨mk p n x, by rw [map_mk, hx, map_sub, map_nsmul, nsmul_eq_zero, sub_zero]⟩
  · rintro ⟨x,rfl⟩
    induction x with | _ x =>
    rw [map_mk, map_mk, h.apply_apply_eq_zero, map_zero]

theorem map_injective_of_sat (f : A →+ B) (hf : Injective f)
    (hs : ∀ y : B, p.val ^ n • y ∈ f.range → y ∈ f.range) :
    Injective (map p n f) := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x with | _ x =>
  rw [map_mk, mk_eq_zero, mk_eq_zero]
  rintro ⟨y,h⟩
  obtain ⟨a,rfl⟩ := hs y ⟨x,h.symm⟩
  exact ⟨a,hf ((map_nsmul ..).trans h)⟩

theorem kernel_proZero {f : A →+ B} {g : B →+ C}
    (h : Exact f g) (hf : Injective f) (hc : BoundedPTorsion p C) :
    ∃ k : ℕ, ∀ m : ℕ, ∀ x y : ModPow p (m+k) A, map p (m+k) f x = map p (m+k) f y →
      desc (Nat.le_add_right m k) x = desc (Nat.le_add_right m k) y := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k, fun m x y => ?_⟩
  induction x with | _ x =>
  induction y with | _ y =>
  rw [map_mk, map_mk, mk_eq_mk, desc_mk, desc_mk, mk_eq_mk, ← map_sub]
  rintro ⟨b,hb⟩
  have hb' : g (p.val ^ k • b) = 0 := by
    rw [map_nsmul]
    apply hk (m+k)
    rw [← map_nsmul, hb, h.apply_apply_eq_zero]
  obtain ⟨a,ha⟩ := (h _).mp hb'
  exact ⟨a,hf (by rw [map_nsmul, ha, ← mul_smul, ← pow_add, hb])⟩

end ModPow

namespace PadicCompletion

theorem map_injective_of_boundedPTorsion {f : A →+ B} {g : B →+ C}
    (h : Exact f g) (hf : Injective f) (hc : BoundedPTorsion p C) :
    Injective (map p f) := by
  obtain ⟨k,hk⟩ := ModPow.kernel_proZero p h hf hc
  intro x y hxy
  refine ext fun n => ?_
  simpa using hk n (eval _ x) (eval _ y) (by rw [← eval_map, ← eval_map, hxy])

private theorem map_exact_aux {f : A →+ B} {g : B →+ C}
    (h : Exact f g) (hf : Injective f) (hg : Surjective g) (hc : BoundedPTorsion p C) :
    Exact (map p f) (map p g) := by
  intro y
  constructor
  · intro hy
    choose a ha using fun n => (ModPow.map_exact p n h hg (eval n y)).mp
      (by rw [← eval_map, hy, map_zero])
    obtain ⟨k,hk⟩ := ModPow.kernel_proZero p h hf hc
    refine ⟨mk (fun n => ModPow.desc (Nat.le_add_right n k) (a _)) ?_, ?_⟩
    · intro m n hmn
      simpa [ModPow.desc_desc] using hk m
        (ModPow.desc (Nat.add_le_add_right hmn k) (a _)) (a _) (by
          rw [← ModPow.desc_map, ha, ha, desc_eval])
    · ext n
      rw [eval_map, eval_mk, ← ModPow.desc_map, ha, desc_eval]
  · rintro ⟨x,rfl⟩
    ext n
    rw [eval_map, eval_map, map_zero, (ModPow.map_exact p n h hg).apply_apply_eq_zero]

theorem map_exact {f : A →+ B} {g : B →+ C}
    (h : Exact f g) (hg : Surjective g) (hc : BoundedPTorsion p C) :
    Exact (map p f) (map p g) := by
  have h' : Exact f.range.subtype g := by
    intro y
    rw [h y]
    exact (Subtype.range_val ▸ Iff.rfl)
  rw [show f = f.range.subtype.comp f.rangeRestrict from rfl, map_comp]
  intro y
  rw [map_exact_aux p h' Subtype.val_injective hg hc y]
  simp [Set.range_comp, (map_surjective p f.rangeRestrict (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)).range_eq]

theorem map_injective_of_sat (f : A →+ B) (hf : Injective f)
    (hs : ∀ n : ℕ, ∀ y : B, p.val ^ n • y ∈ f.range → y ∈ f.range) :
    Injective (map p f) := by
  intro x y h
  exact ext fun n =>
    ModPow.map_injective_of_sat p n f hf (hs n) (by rw [← eval_map, ← eval_map, h])

private theorem exists_torsion_lift (m n : ℕ) (x : PadicCompletion p A)
    (hx : p.val ^ n • x = 0) :
    ∃ a : A, p.val ^ n • a = 0 ∧ ModPow.mk p m a = eval m x := by
  obtain ⟨a,ha⟩ := ModPow.mk_surjective p (n+m) (eval _ x)
  have h : ModPow.mk p (n+m) (p.val ^ n • a) = 0 := by
    rw [map_nsmul, ha, ← map_nsmul, hx, map_zero]
  obtain ⟨b,hb⟩ := (ModPow.mk_eq_zero ..).mp h
  exact ⟨a - p.val ^ m • b, by rw [smul_sub, ← mul_smul, ← pow_add, hb, sub_self],
    by rw [map_sub, map_nsmul, ModPow.nsmul_eq_zero, sub_zero,
      ← ModPow.desc_mk (Nat.le_add_left m n), ha, desc_eval]⟩

theorem map_sat (f : A →+ B)
    (hs : ∀ n : ℕ, ∀ y : B, p.val ^ n • y ∈ f.range → y ∈ f.range)
    (n : ℕ) (y : PadicCompletion p B) :
    p.val ^ n • y ∈ (map p f).range → y ∈ (map p f).range := by
  let g := QuotientAddGroup.mk' f.range
  have hg : Surjective g := QuotientAddGroup.mk'_surjective f.range
  have e : Exact f g := fun z => QuotientAddGroup.eq_zero_iff _
  have ht (m : ℕ) (z : B ⧸ f.range) (h : p.val ^ m • z = 0) : z = 0 := by
    obtain ⟨b,rfl⟩ := hg z
    exact (e _).mpr (hs m b ((e _).mp (by rw [map_nsmul,h])))
  have e' := map_exact p e hg ⟨0,fun m x h => by rw [ht m x h, smul_zero]⟩
  intro hy
  have hx := (e' _).mpr hy
  rw [map_nsmul] at hx
  refine (e' _).mp ?_
  ext m
  obtain ⟨z,hz,hz'⟩ := exists_torsion_lift p m n _ hx
  rw [← hz', ht n z hz, map_zero, map_zero]

theorem ntors_map_of_bijective (n : ℕ) (h : BoundedPTorsion p A) :
    Bijective (ntors.map (p.val ^ n) (of (A:=A) p)) := by
  obtain ⟨k,hk⟩ := h
  have inj (a b : A) (ha : p.val ^ n • a = 0) (hb : p.val ^ n • b = 0)
      (he : ModPow.mk p k a = ModPow.mk p k b) : a = b := by
    obtain ⟨c,hc⟩ := (ModPow.mk_eq_mk ..).mp he
    rw [← sub_eq_zero, ← hc]
    exact hk (n+k) c (by rw [pow_add, mul_smul, hc, smul_sub, ha, hb, sub_self])
  constructor
  · intro a b h
    exact Subtype.ext (inj _ _ a.2 b.2 (congrArg (fun z => eval k z.val) h))
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,ha'⟩ := exists_torsion_lift p k n x hx
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    change of p a = x
    ext m
    obtain ⟨b,hb,hb'⟩ := exists_torsion_lift p (m+k) n x hx
    have : a = b := inj a b ha hb (by
      rw [ha', ← ModPow.desc_mk (show k ≤ m+k by omega), hb', desc_eval])
    rw [eval_of, this, ← ModPow.desc_mk (show m ≤ m+k by omega), hb', desc_eval]

section Compact

variable [TopologicalSpace A] [T2Space A] [IsTopologicalAddGroup A] [CompactSpace A]

private theorem modPow_isClosed_fiber (n : ℕ) (x : ModPow p n A) :
    IsClosed {a : A | ModPow.mk p n a = x} := by
  obtain ⟨b,rfl⟩ := ModPow.mk_surjective p n x
  have h : IsClosed (Set.range fun a : A => p.val ^ n • a) :=
    (isCompact_range (by fun_prop)).isClosed
  simp_rw [ModPow.mk_eq_mk]
  exact h.preimage (continuous_id'.sub continuous_const)

theorem of_surjective_of_compact :
    Surjective (of (A:=A) p) := by
  intro x
  let t := fun n => {a : A | ModPow.mk p n a = eval n x}
  have hc n : IsClosed (t n) := modPow_isClosed_fiber p n _
  have hn n : (t n).Nonempty := ModPow.mk_surjective p n _
  have hs n : t (n+1) ⊆ t n := by
    intro a
    change _ = _ → _ = _
    intro h
    rw [← ModPow.desc_mk (Nat.le_succ n),h,desc_eval]
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hs hn (hc 0).isCompact hc
  exact ⟨a,ext (Set.mem_iInter.mp ha)⟩

theorem modPow_continuous_mk_of_compact (n : ℕ) [Finite (ModPow p n A)] :
    Continuous (ModPow.mk (A:=A) p n) := by
  rw [continuous_iff_isClosed]
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact (Set.toFinite s).isClosed_biUnion (fun _ _ => modPow_isClosed_fiber p n _)

theorem continuous_of_of_compact [∀ n, Finite (ModPow p n A)] :
    Continuous (of (A:=A) p) :=
  (continuous_iff _).mpr fun n => modPow_continuous_mk_of_compact p n

end Compact

def mapEquiv (e : A ≃+ B) :
    PadicCompletion p A ≃ₗ[ℤ_[p]] PadicCompletion p B where
  __ := map p e.toAddMonoidHom
  invFun := map p e.symm.toAddMonoidHom
  left_inv x := by
    change map p e.symm.toAddMonoidHom (map p e.toAddMonoidHom x) = x
    rw [← LinearMap.comp_apply, ← map_comp,
      show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id _ by ext; simp, map_id]
    rfl
  right_inv x := by
    change map p e.toAddMonoidHom (map p e.symm.toAddMonoidHom x) = x
    rw [← LinearMap.comp_apply, ← map_comp,
      show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id _ by ext; simp, map_id]
    rfl

@[simp] theorem mapEquiv_apply (e : A ≃+ B) (x : PadicCompletion p A) :
    mapEquiv p e x = map p e.toAddMonoidHom x := rfl

@[simp] theorem mapEquiv_symm (e : A ≃+ B) :
    (mapEquiv p e).symm = mapEquiv p e.symm := rfl

end PadicCompletion

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
