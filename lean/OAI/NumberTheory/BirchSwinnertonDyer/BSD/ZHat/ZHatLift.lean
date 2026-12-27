module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Universal property of the profinite integers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
open Function Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma evalMul_gen (n : ℕ+) :
    evalMul n gen = Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (map_one (eval n))

lemma evalMul_pow (n : ℕ+) (k : ℕ) :
    evalMul n (gen ^ k) = Multiplicative.ofAdd (k : ZMod n) := by
  rw [map_pow, evalMul_gen, ← ofAdd_nsmul, nsmul_one]

/-- Evaluation detects the kernel whenever the generator's image has the
indicated order. -/
lemma map_eq_one_iff [T2Space G] (f : Multiplicative ZHat →ₜ* G)
    (n : ℕ+) (h : orderOf (f gen) = n) (x : Multiplicative ZHat) :
    f x = 1 ↔ evalMul n x = 1 := by
  have he : f x = f gen ^ (evalMul n x).toAdd.val := by
    refine denseRange_pow_gen.induction_on x (isClosed_eq f.continuous
      ((continuous_of_discreteTopology (f := fun z : Multiplicative (ZMod n) => f gen ^ z.toAdd.val)).comp
        (evalMul n).continuous)) ?_
    intro k
    rw [map_pow, evalMul_pow, toAdd_ofAdd, ZMod.val_natCast, ← h, pow_mod_orderOf]
  rw [he, ← orderOf_dvd_iff_pow_eq_one, h, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  exact Iff.rfl

private lemma extend_finite [Finite G] (g : G) :
    ∃ f : Multiplicative ZHat → G, Continuous f ∧ ∀ k : ℕ, f (gen^k) = g^k := by
  let n : ℕ+ := ⟨orderOf g, orderOf_pos g⟩
  refine ⟨fun x => g ^ (evalMul n x).toAdd.val,
    (continuous_of_discreteTopology (f := fun z : Multiplicative (ZMod n) => g ^ z.toAdd.val)).comp
      (evalMul n).continuous, ?_⟩
  intro k
  dsimp only
  rw [evalMul_pow, toAdd_ofAdd, ZMod.val_natCast]
  exact pow_mod_orderOf g k

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

private lemma extend (g : G) :
    ∃ f : Multiplicative ZHat → G, Continuous f ∧ ∀ k : ℕ, f (gen^k) = g^k := by
  let i : G → ∀ N : OpenNormalSubgroup G, G ⧸ N.toSubgroup := fun x N => x
  have hi : IsClosedEmbedding i := by
    apply Continuous.isClosedEmbedding (continuous_pi (fun _ => QuotientGroup.continuous_mk))
    intro x y h
    by_contra hxy
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      isOpen_compl_singleton (show (1:G) ∈ ({x⁻¹ * y} : Set G)ᶜ from
        Ne.symm (mt inv_mul_eq_one.mp hxy))
    exact hN (QuotientGroup.eq.mp (congrFun h N)) rfl
  choose φ hc he using fun N => extend_finite (i g N)
  let j := fun x N => φ N x
  have hj : Continuous j := continuous_pi hc
  have hjg (k : ℕ) : j (gen ^ k) = i (g^k) :=
    funext (fun N => (he N k).trans (map_pow (QuotientGroup.mk' _) g k).symm)
  have this (x) : j x ∈ Set.range i := denseRange_pow_gen.induction_on x
    (hi.isClosed_range.preimage hj) (fun k => ⟨_,(hjg k).symm⟩)
  choose f hf using this
  refine ⟨f, hi.isEmbedding.continuous_iff.mpr (hj.congr (fun x => (hf x).symm)), ?_⟩
  intro k; exact hi.injective ((hf _).trans (hjg k))

lemma exists_lift (g : G) :
    ∃ f : Multiplicative ZHat →ₜ* G, f gen = g := by
  obtain ⟨f,hc,he⟩ := extend g
  have hm : ∀ x y, f (x*y) = f x * f y := by
    intro x y
    refine denseRange_pow_gen.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun k => ?_)
    refine denseRange_pow_gen.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) (fun l => ?_)
    rw [← pow_add, he, he, he, pow_add]
  exact ⟨⟨⟨⟨f, by simpa using he 0⟩, hm⟩, hc⟩, by change f gen = g; simpa using he 1⟩

/-- The unique continuous homomorphism with given value on `gen`. -/
def lift (g : G) : Multiplicative ZHat →ₜ* G :=
  (exists_lift g).choose

@[simp] lemma lift_gen (g : G) : lift g gen = g := (exists_lift g).choose_spec

lemma lift_comp {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (g : G) :
    lift (f g) = f.comp (lift g) :=
  hom_ext (by simp)

lemma lift_unique (f : Multiplicative ZHat →ₜ* G) :
    lift (f gen) = f :=
  hom_ext (lift_gen _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
