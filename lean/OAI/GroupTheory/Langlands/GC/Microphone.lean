module

public import OAI.GroupTheory.Langlands.GC.Detect
public import OAI.GroupTheory.Langlands.GC.Symbol

/-!
# Listening to a cyclotomic action
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Filter Topology

private theorem hear_element {X : Type} [CommGroup X] [Finite X]
    {n m : ℕ} [NeZero n] (card : Nat.card X = n * m)
    (x : X) (ne : x ^ m ≠ 1) :
    ∃ φ : Additive X →+ ZMod n, φ (.ofMul x) ≠ 0 := by
  let y := Additive.ofMul x
  have h : m • y ≠ 0 := ne
  obtain ⟨t,ht⟩ := not_forall.mp (mt (zero_of_QZ _) h)
  have ex (z) : ∃ k, fracMap n k = t (m • z) := by
    have : n • t (m • z) = 0 := by
      rw [← map_nsmul,← mul_smul,← card,
        show Nat.card X • z = 0 from (show z.toMul ^ Nat.card X = 1 from pow_card_eq_one'),map_zero]
    obtain ⟨i,e⟩ := QZ.eq_zsmul_frac (NeZero.ne n) this
    exact ⟨i • (1 : ZMod n),by rw [map_zsmul,fracMap_one,← e]⟩
  choose φ e using ex
  have add (z w) : φ (z+w) = φ z + φ w :=
    fracMap_inj (by rw [map_add,e,e,e,smul_add,map_add])
  refine ⟨AddMonoidHom.mk' φ add,show φ y ≠ 0 from fun h ↦ ht ?_⟩
  rw [← e,h,map_zero]

variable {G : Type} [Group G] [TopologicalSpace G]

private def run (A : GMod G) : G →* MulAut (Multiplicative A) where
  toFun g := AddEquiv.toMultiplicative {
    toFun := A.ρ g
    map_add' := map_add _
    invFun := A.ρ g⁻¹
    left_inv x := by rw [← A.act_mul,inv_mul_cancel,A.act_one]
    right_inv x := by rw [← A.act_mul,mul_inv_cancel,A.act_one]
  }
  map_one' := by apply DFunLike.ext; intro x; exact congrArg Multiplicative.ofAdd (A.act_one x.toAdd)
  map_mul' g h := by apply DFunLike.ext; intro x; exact congrArg Multiplicative.ofAdd (A.act_mul g h x.toAdd)

abbrev hear {n : ℕ} (x : G) := (cyclicLine G n).triv.ev x

variable [IsTopologicalGroup G] {p : ℕ} [hp : Fact p.Prime]

private theorem heard (A : GMod G) [DiscreteTopology A]
    [IsCyclic (Multiplicative A)] {k : ℕ} (c : Nat.card A = p^(k+1))
    (g : G) (x : A) (h : A.ρ (g ^ (p-1)) x ≠ x) :
    ∃ y : (cyclic G (p^k)).H 1, hear g y ≠ 0 ∧ ∀ t, (∀ z, A.ρ t z = z) → hear t y = 0 := by
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [c]; exact NeZero.ne _)
  obtain ⟨e⟩ : Nonempty (MulAut (Multiplicative A) ≃* (ZMod (p^(k+1)))ˣ) := by
    rw [← c]; exact ⟨IsCyclic.mulAutMulEquiv _⟩
  let q := e.toMonoidHom.comp (run A)
  have card : Nat.card (ZMod (p^(k+1)))ˣ = p^k * (p-1) := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ hp.out]
  have spec (t) : q t = 1 ↔ ∀ z, A.ρ t z = z := by
    change e _ = 1 ↔ _
    rw [map_eq_one_iff e e.injective]
    exact ⟨fun h z ↦ DFunLike.congr_fun h (.ofAdd z),
      fun h ↦ DFunLike.ext _ _ (fun z ↦ h z.toAdd)⟩
  obtain ⟨φ,hφ⟩ := hear_element card (q g) (by rw [← map_pow]; exact fun e ↦ h ((spec _).mp e x))
  let f (t) : cyclic G (p^k) := φ (.ofMul (q t))
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ by
    have ht : Tendsto (fun z ↦ t⁻¹*z) (𝓝 t) (𝓝 1) := by
      rw [← inv_mul_cancel t]
      exact (continuous_const.mul continuous_id').tendsto _
    apply tendsto_const_nhds.congr'
    refine (ht.eventually (GMod.uniform_fixed (A := A) continuous_id)).mono fun z hz ↦ ?_
    have hq := (spec _).mpr hz
    rw [map_mul,map_inv,inv_mul_eq_one] at hq
    exact congrArg (fun s ↦ φ (.ofMul s)) hq
  obtain ⟨y,hy⟩ := (cyclicLine G (p^k)).triv.exists_ev f cf
    (fun _ _ ↦ by unfold f; rw [map_mul,ofMul_mul,map_add])
  exact ⟨y, (hy g).trans_ne hφ, fun t ht ↦
    (hy t).trans (by unfold f; rw [(spec _).mpr ht,ofMul_one,map_zero])⟩

theorem microphone {D : GMod G} (d : Dualizing p D) (g : G) {k : ℕ}
    (x : D) (hx : p^k • x = 0) (moves : D.ρ (g ^ (p-1)) x ≠ x) :
    ∃ y : (cyclic G (p^k)).H 1, hear g y ≠ 0 ∧ ∀ t, (∀ z, D.ρ t z = z) → hear t y = 0 := by
  let n := p^(k+1)
  obtain ⟨z,hz,h⟩ := d.good (show n ∣ p^(k+1) from dvd_refl _)
  have he : (D.times n).ker.W = AddSubgroup.zmultiples z := by
    ext t
    refine ⟨h t, ?_⟩
    rintro ⟨i,rfl⟩
    change n • i • z = 0
    rw [smul_comm,← hz,addOrderOf_nsmul_eq_zero,smul_zero]
  let A := D.tor n
  have : IsCyclic (Multiplicative A) := by
    change IsCyclic (Multiplicative (D.times n).ker.W)
    rw [he]
    infer_instance
  have card : Nat.card A = p^(k+1) := by
    change Nat.card (D.times n).ker.W = n
    rw [he,Nat.card_zmultiples,hz]
  have hx' : n • x = 0 := by unfold n; rw [pow_succ',mul_smul,hx,smul_zero]
  have := d.discrete
  obtain ⟨y,a,b⟩ := heard A card g ⟨x,hx'⟩ (fun e ↦ moves (congrArg Subtype.val e))
  exact ⟨y,a,fun t ht ↦ b t (fun _ ↦ Subtype.ext (ht _))⟩

end OAI.GroupTheory.Langlands.GC
