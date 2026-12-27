module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air

/-!
# Descending inertia invariants

Recover `Cris` over the base by first taking inertia invariants in
`Air`, then the fixed vectors for arithmetic Frobenius. By unramified
descent, `Cris` tensored to Snow thus identifies with inertia invariants.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Function Module Filter Topology

variable (p : Nat.Primes) (V : CRep ℚ_[p] (Gp p))

namespace Air

variable {p V}

lemma periodic (g : Gp p) (x : Air p V) :
    ∃ n : ℕ, 0 < n ∧ (gal p V g ^ n) x = x := by
  obtain ⟨K,x,rfl⟩ := exists_lift x
  let S := K.iota.range
  have : Finite (Gp p ⧸ S) :=
    S.quotient_finite_of_isOpen K.openEmbedding_iota.isOpen_range
  have hs : S.index ≠ 0 := Nat.card_pos.ne'
  obtain ⟨n,hn,_,u,hu⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hs g
  refine ⟨n,hn,?_⟩
  change K.iota u = _ at hu
  rw [← map_pow, ← hu, ofCris_gal]

lemma gal_closed (x : Air p V) : IsClosed {g | gal p V g x = x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hc : Tendsto (fun h => g⁻¹*h) (𝓝 g) (𝓝 1) :=
    inv_mul_cancel g ▸ (continuous_const.mul continuous_id').tendsto g
  refine mem_of_superset (hc.eventually x.smooth) fun h e hh => hg ?_
  change gal p V h x = x at hh
  change gal p V g x = x
  calc
    _ = gal p V (g*(g⁻¹*h)) x := by rw [map_mul, End.mul_apply, e]
    _ = x := by rw [mul_inv_cancel_left, hh]

variable (p V)

def inertia : Submodule (Snow p) (Air p V) where
  carrier := {x | ∀ g ∈ localInertia ℚ_[p], gal p V g x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' _ _ hx g hg := by rw [gal_smul, hx g hg, Snow.gal_inertia p _ hg]; rfl

variable {p V}

lemma mem_inertia (x : Air p V) :
    x ∈ inertia p V ↔ ∀ g ∈ localInertia ℚ_[p], gal p V g x = x := Iff.rfl

lemma gal_mem_inertia (g : Gp p) {x : Air p V} (hx : x ∈ inertia p V) :
    gal p V g x ∈ inertia p V := by
  intro h hh
  rw [← End.mul_apply, ← map_mul, show h*g = g*(g⁻¹*h*g) by group, map_mul, End.mul_apply,
    hx _ ((inferInstance : (localInertia ℚ_[p]).Normal).conj_mem' _ hh g)]

open TensorProduct

variable (p V)

/-- Scalar extension of `ofCris` over the base. -/
def includeCris :
    Snow p ⊗[ℚ_[p]] Cris (base p) V →ₗ[Snow p] Air p V :=
  (ofCris V (base p)).liftBaseChange (Snow p)

lemma includeCris_tmul (a : Snow p) (x : Cris (base p) V) :
    includeCris p V (a ⊗ₜ x) = a • ofCris V (base p) x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

lemma injective_includeCris : Injective (includeCris p V) := by
  let b := Module.Free.chooseBasis ℚ_[p] (Cris (base p) V)
  apply LinearMap.injective_of_linearIndependent (b.baseChange (Snow p)).span_eq
  have e (i) :
      includeCris p V ((b.baseChange (Snow p)) i) = ofCris V (base p) (b i) := by
    rw [Basis.baseChange_apply, includeCris_tmul, one_smul]
  rw [comp_def, funext e]
  exact (linearIndependent_ofCris_iff (base p) (V := V) b).mpr b.linearIndependent

lemma range_includeCris : LinearMap.range (includeCris p V) = inertia p V := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a x =>
      rw [includeCris_tmul]
      exact Submodule.smul_mem _ _ (fun g _ => ofCris_gal (base p) g x)
  let I := inertia p V
  let F := localFrob ℚ_[p]
  let f : End ℚ_[p] I :=
    { toFun := fun x => ⟨gal p V F x, gal_mem_inertia F x.property⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  have hs : Submodule.span (Snow p) {y | f y = y} ≤
      (LinearMap.range (includeCris p V)).comap I.subtype := by
    refine Submodule.span_le.mpr fun y hy => ?_
    have he (g : Gp p) : gal p V g y = y :=
      GalAbs.local_induction g y.property (congrArg Subtype.val hy)
        (fun u v hu hv => by rw [map_mul, End.mul_apply, hv, hu]) (gal_closed y.val)
    obtain ⟨z,hz⟩ := (range_ofCris (base p) y.val).mpr he
    exact ⟨1 ⊗ₜ z, (includeCris_tmul p V 1 z).trans ((one_smul _ _).trans hz)⟩
  intro x hx
  obtain ⟨n,hn,he⟩ := periodic F x
  have hv (m : ℕ) : ((f ^ m) ⟨x,hx⟩).val = (gal p V F ^ m) x := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m h =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← h]; rfl
  exact hs (Snow.mem_span_fixed f (fun a y => Subtype.ext (gal_smul F a y.val))
    ⟨x,hx⟩ n hn (Subtype.ext ((hv n).trans he)))

variable [Module.Finite ℚ_[p] V]

lemma weil_geo_ofCris (x : Cris (base p) V) :
    weil p V (WeilP.frob p)⁻¹ (ofCris V (base p) x) =
      ofCris V (base p) (Cris.phi (base p) V x) := by
  rw [weil_apply, WeilP.deg_inv, WeilP.deg_frob, neg_neg, zpow_one, phi_ofCris]
  exact ofCris_gal (base p) _ _

lemma weil_geo_includeCris (x) :
    weil p V (WeilP.frob p)⁻¹ (includeCris p V x) =
      includeCris p V ((Cris.phi (base p) V).baseChange (Snow p) x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [includeCris_tmul, map_smul, weil_geo_ofCris, LinearMap.baseChange_tmul,
      includeCris_tmul]

lemma smooth_weil :
    ∀ᶠ g in 𝓝 (1 : localInertia ℚ_[p]), weil p V (WeilP.inertia p g) = 1 := by
  let b := finBasis (Snow p) (Air p V)
  have h : ∀ᶠ g in 𝓝 (1 : Gp p), ∀ i, gal p V g (b i) = b i :=
    eventually_all.mpr fun i => smooth (b i)
  refine ((continuous_subtype_val.tendsto (1 : localInertia ℚ_[p])).eventually h).mono
    fun g hg => b.ext fun i => ?_
  rw [weil_inertia, hg, End.one_apply]

end Air
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
