module

public import OAI.NumberTheory.Langlands.Duality.RationalLattice
public import OAI.NumberTheory.Langlands.LocalConditions
public import OAI.NumberTheory.Langlands.ZHatBasic
public import OAI.NumberTheory.Langlands.FRep.H0
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.Z1.Continuous
import OAI.NumberTheory.Langlands.FRep.Extension
import OAI.NumberTheory.Langlands.ZHat.Pow

/-!
# Unramified cocycles via the free procyclic quotient
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Multiplicative GroupTheory.Langlands.GC
open scoped Space

variable {G : Type} [Group G] [TopologicalSpace G]

section
variable (M : GMod G)

private def Semi : Type := M × G

private instance : TopologicalSpace (Semi M) := inferInstanceAs (TopologicalSpace (M × G))

private instance : Group (Semi M) where
  mul x y := (x.1 + M.ρ x.2 y.1, x.2 * y.2)
  one := (0, 1)
  inv x := (- M.ρ x.2⁻¹ x.1, x.2⁻¹)
  mul_assoc x y z := Prod.ext (show x.1 + M.ρ x.2 y.1 + M.ρ (x.2*y.2) z.1 =
      x.1 + M.ρ x.2 (y.1 + M.ρ y.2 z.1) by rw [M.act_mul, map_add, add_assoc]) (mul_assoc ..)
  one_mul x := Prod.ext ((zero_add _).trans (M.act_one _)) (one_mul _)
  mul_one x := Prod.ext ((congrArg (x.1 + ·) (map_zero _)).trans (add_zero _)) (mul_one _)
  inv_mul_cancel x := Prod.ext (neg_add_cancel _) (inv_mul_cancel _)

variable [IsTopologicalGroup G]

private instance : IsTopologicalGroup (Semi M) where
  continuous_mul := ((continuous_fst.fst).add
    (M.continuous_act.comp ((continuous_fst.snd).prodMk continuous_snd.fst))).prodMk
    (continuous_fst.snd.mul continuous_snd.snd)
  continuous_inv := (M.continuous_act.comp (continuous_snd.inv.prodMk continuous_fst)).neg.prodMk
    continuous_snd.inv

private theorem pow_cocycle
    [CompactSpace G] [TotallyDisconnectedSpace G]
    [CompactSpace M] [TotallyDisconnectedSpace M]
    (τ : G) (x : M) :
    ∃ c : Multiplicative ZHat → M, Continuous c ∧ c (ofAdd 1) = x ∧
      ∀ a b, c (a*b) = c a + M.ρ (ZHat.pow τ a) (c b) := by
  have : CompactSpace (Semi M) := inferInstanceAs (CompactSpace (M × G))
  have : TotallyDisconnectedSpace (Semi M) := inferInstanceAs (TotallyDisconnectedSpace (M × G))
  let s : Semi M := (x, τ)
  let t : Semi M →ₜ* G := ⟨⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩, continuous_snd⟩
  refine ⟨fun a => (ZHat.pow s a).1, continuous_fst.comp (ZHat.pow s).continuous,
    by beta_reduce; rw [ZHat.pow_one], ?_⟩
  intro a b
  beta_reduce
  rw [map_mul, ← show _ = ZHat.pow τ a from ZHat.map_pow t s a]
  rfl
end

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {p : ℕ} [Fact p.Prime]
variable {X : FRep ℚ_[p] G}

private theorem pow_cocycle_rat (hX : X.IsContinuous) (τ : G) (x : X) :
    ∃ c : Multiplicative ZHat → X, Continuous c ∧ c (ofAdd 1) = x ∧
      ∀ a b, c (a*b) = c a + X.ρ (ZHat.pow τ a) (c b) := by
  obtain ⟨L⟩ := Lat.exists_lat hX
  obtain ⟨n, y, hy⟩ := L.scale_into (show Continuous (fun _ : Unit => x) from continuous_const)
  have : CompactSpace L.full := inferInstanceAs (CompactSpace (Fin X.dim → ℤ_[p]))
  have : TotallyDisconnectedSpace L.full :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin X.dim → ℤ_[p]))
  obtain ⟨c, cc, c1, ch⟩ := pow_cocycle L.full τ (y ())
  let t := ((p^n : ℕ) : ℚ_[p])
  have ht : t ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  refine ⟨fun a => t⁻¹ • L.inc (c a),
    ?_, ?_, ?_⟩
  · exact (IsModuleTopology.continuous_of_linearMap (t⁻¹ • LinearMap.id : Module.End ℚ_[p] X)).comp
        (L.inc_embedding.continuous.comp cc)
  · beta_reduce
    rw [c1, hy, ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ ht]
  · intro a b
    beta_reduce
    rw [ch, map_add, smul_add, map_smul, ← L.inc_act]
    rfl

namespace Unram

private theorem induction (P : Multiplicative ZHat → Prop)
    (hc : IsClosed {x | P x}) (z : P 1) (s : ∀ x, P x → P (x * ofAdd 1))
    (x : Multiplicative ZHat) : P x := by
  refine ZHat.denseRange_natCast.induction_on (p := fun t => P (ofAdd t)) x.toAdd hc ?_
  intro n
  induction n with
  | zero => rw [Nat.cast_zero]; exact z
  | succ n ih => rw [Nat.cast_succ]; exact s _ ih

variable (d : G →ₜ* Multiplicative ZHat) {τ : G}

section
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] in
private lemma sep : T2Space X :=
  let e := (Module.finBasis ℚ_[p] X).equivFun
  .of_injective_continuous e.injective (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

public theorem z_cont (z : X.Z1) : Continuous (z : G → X) := by
  refine z.continuous_additive (AddMonoidHom.id X) fun x => ?_
  exact IsModuleTopology.continuous_of_linearMap (LinearMap.toSpanSingleton ℚ_[p] X x)

private theorem same {g h : G} (e : d g = d h) {x : X} (hx : ∀ i, d i = 1 → X.ρ i x = x) :
    X.ρ g x = X.ρ h x := by
  calc
    _ = X.ρ (h * (h⁻¹*g)) x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, Module.End.mul_apply, hx _ (by simp [e])]

end

private theorem sec (hτ : d τ = ofAdd 1) (t) : d (ZHat.pow τ t) = t := by
  have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
  refine induction (fun t => d (ZHat.pow τ t) = t)
    (isClosed_eq (d.continuous.comp (ZHat.pow τ).continuous) continuous_id)
    (by simp) (fun x hx => ?_) t
  rw [map_mul, map_mul, ZHat.pow_one, hτ, hx]

public theorem exists_cocycle (hX : X.IsContinuous) (hτ : d τ = ofAdd 1)
    (x : X) (hx : ∀ g, d g = 1 → X.ρ g x = x) :
    ∃ c : X.Z1, c τ = x ∧ ∀ g, d g = 1 → c g = 0 := by
  obtain ⟨c, cc, c1, ch⟩ := pow_cocycle_rat hX τ x
  have cz : c 1 = 0 := by simpa using ch 1 1
  have : T2Space X := sep
  have fix t g (hg : d g = 1) : X.ρ g (c t) = c t := by
    refine induction (fun t => X.ρ g (c t) = c t)
      (isClosed_eq ((IsModuleTopology.continuous_of_linearMap (X.ρ g)).comp cc) cc)
      (by rw [cz, map_zero]) ?_ t
    intro t ht
    rw [ch, c1, map_add, ht, ← Module.End.mul_apply, ← map_mul]
    congr 1
    exact same d (by rw [map_mul, hg, one_mul]) hx
  refine ⟨.mk (fun g => c (d g)) ?_ (fun f =>
    (IsModuleTopology.continuous_of_linearMap f).comp (cc.comp d.continuous)), (congrArg c hτ).trans c1,
    fun g hg => (congrArg c hg).trans cz⟩
  intro g h
  rw [map_mul, ch, same d (sec d hτ (d g)) (fix (d h))]

section
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

private theorem z_same {c : X.Z1} (hc : ∀ g, d g = 1 → c g = 0)
    {g h : G} (e : d g = d h) : c g = c h := by
  have := c.map_mul h (h⁻¹*g)
  rwa [mul_inv_cancel_left, hc (h⁻¹*g) (by simp [e]), map_zero, add_zero] at this

public theorem z_fixed {c : X.Z1} (hc : ∀ g, d g = 1 → c g = 0)
    (τ i : G) (hi : d i = 1) : X.ρ i (c τ) = c τ := by
  have := c.map_mul i τ
  rw [hc i hi, zero_add] at this
  rw [← this]
  exact z_same d hc (by rw [map_mul, hi, one_mul])

end

public theorem z_ext (hτ : d τ = ofAdd 1) {c b : X.Z1}
    (hc : ∀ g, d g = 1 → c g = 0) (hb : ∀ g, d g = 1 → b g = 0)
    (e : c τ = b τ) : c = b := by
  ext g
  have : T2Space X := sep
  rw [← z_same d hc (sec d hτ (d g)), ← z_same d hb (sec d hτ (d g))]
  refine induction (fun t => c (ZHat.pow τ t) = b (ZHat.pow τ t))
    (isClosed_eq ((z_cont _).comp (ZHat.pow τ).continuous)
      ((z_cont _).comp (ZHat.pow τ).continuous)) (by simp) ?_ (d g)
  intro t ht
  rw [map_mul, ZHat.pow_one, c.map_mul, b.map_mul, ht, e]

open Module

private theorem count {k : Type} [Field k] {A B C : Type}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [FiniteDimensional k A]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : Function.Exact f g)
    (m : Submodule k B) [FiniteDimensional k m]
    (e : finrank k m = finrank k (m.comap f)) :
    finrank k (m.map g) = finrank k f.ker := by
  let l : m.comap f →ₗ[k] m := f.restrict fun _ hx => hx
  have hl : Function.Exact l (g.domRestrict m) := by
    intro x
    change g x = 0 ↔ _
    rw [h]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, show f y ∈ m from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
  have le : f.ker ≤ m.comap f := by
    intro x hx
    rw [Submodule.mem_comap, show f x = 0 from hx]
    exact zero_mem _
  have r := (g.domRestrict m).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hl.linearMap_ker_eq, e,
    ← l.finrank_range_add_finrank_ker] at r
  rw [show l.ker = _ from LinearMap.ker_restrict _, (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at r
  omega

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
public theorem mem_unram (hX : X.IsContinuous) (x) :
    x ∈ X.unramH1 d.ker ↔ ∃ c : X.Z1, (∀ g, d g = 1 → c g = 0) ∧ X.mkH1 c = x := by
  constructor
  · obtain ⟨c, rfl⟩ := X.mkH1_surjective x
    rw [FRep.mkH1_mem_unramH1]
    rintro ⟨y, hy⟩
    refine ⟨c - FRep.coboundary hX y, fun g hg => sub_eq_zero.mpr (hy g hg), ?_⟩
    rw [map_sub, show X.mkH1 (FRep.coboundary hX y) = 0 from
      (FRep.exact_coboundary_mkH1 hX _).mpr ⟨_, rfl⟩, sub_zero]
  · rintro ⟨c, hc, rfl⟩
    rw [FRep.mkH1_mem_unramH1]
    exact ⟨0, fun g hg => by rw [hc g hg, map_zero, sub_zero]⟩

public theorem dim_unram (hX : X.IsContinuous) (hτ : d τ = ofAdd 1) :
    finrank ℚ_[p] (X.unramH1 d.ker) = X.h0 := by
  let m : Submodule ℚ_[p] X.Z1 :=
    { carrier := { c | ∀ g, d g = 1 → c g = 0 }
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy g hg => by rw [FRep.Z1.add_apply, hx g hg, hy g hg, add_zero]
      smul_mem' := fun a _ hx g hg => by rw [FRep.Z1.smul_apply, hx g hg, smul_zero] }
  let f := FRep.coboundary hX
  let l := (FRep.Z1.eval τ).domRestrict m
  have hi : Function.Injective l := fun x y h =>
    Subtype.ext (z_ext d hτ x.property y.property h)
  have hr : m.comap f = l.range := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hz⟩ := exists_cocycle d hX hτ x (fun g hg => sub_eq_zero.mp (hx g hg))
      exact ⟨⟨c, hz⟩, hc⟩
    · rintro ⟨c, rfl⟩
      exact fun g hg => sub_eq_zero.mpr (z_fixed d c.property τ g hg)
  have := FiniteDimensional.of_injective l hi
  have hm : X.unramH1 d.ker = m.map X.mkH1 := Submodule.ext (mem_unram d hX)
  have hf : f.ker = X.ρ.invariants := by
    ext x
    change f x = 0 ↔ ∀ g, _
    rw [FRep.Z1.ext_iff]
    exact forall_congr' fun _ => sub_eq_zero
  rw [hm, FRep.h0, X.homDim_one, ← hf]
  apply count _ _ (FRep.exact_coboundary_mkH1 hX)
  rw [hr, LinearMap.finrank_range_of_inj hi]

end Unram
end OAI.NumberTheory.Langlands.Duality
