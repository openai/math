module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Source

/-!
# Locating the contributing cosets and reading the twist
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

variable {ℓ : Nat.Primes} {m : Mode} {H : Type} [Group H]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {ζ : ℂ}
variable {D : Type} [Group D] {φ : H →* D} {ρ : Representation ℂ H V} {π : Representation ℂ D W}
variable {τ : D} {C : Color ℓ m H}

/-- Suitable for activation arguments (on every coset). -/
def Contest (τ : D) (φ : H →* D) (C : Color ℓ m H) (ρ : Representation ℂ H V) : Prop :=
  ∀ c t, shift φ c t = τ → C.Suitable ρ t

lemma Contest.move (k : Contest τ φ C ρ) (c) : Contest τ (shift φ c) C ρ :=
  fun d t h => k (d*c) t (by rwa [shift_shift] at h)

/-- Identity coset contributes to the motion. -/
def Contributes (τ : D) (e : Chart π φ (C.amp ρ)) : Prop :=
  ∃ x ∈ motion (π τ), e.proj x ≠ 0

lemma Chart.in_block [FiniteDimensional ℂ V] [Nontrivial V] [FiniteDimensional ℂ W]
    (e : Chart π φ ρ) (lim : Limit ℓ m ζ (π τ)) (size : degree ℓ m ≤ finrank ℂ V) :
    τ ∈ φ.range := by
  have := e.index
  have h : Limit ℓ m ζ (coind φ ρ τ) :=
    lim.sub (f := e.iso.symm.toLinearEquiv.toLinearMap)
      e.iso.symm.toLinearEquiv.injective (e.iso.symm.comm τ)
  exact Limit.in_block e.inj h size

namespace Target

variable {S : Subgroup D} (L : Locator ℓ m ζ π τ S)
  (k : Contest τ φ C ρ) (e : Chart π φ (C.amp ρ))

include L

lemma align : ∃ c, Contributes τ (e.move c) := by
  obtain ⟨x,hx⟩ := L.eigen.exists_hasEigenvector
  by_contra! none
  apply hx.2
  refine e.ext fun g => ?_
  rw [map_zero, map_zero]
  by_contra h
  exact none g⁻¹ ⟨x, eigen_motion (L.prim.ne_one ℓ.prop.one_lt) hx.1,
    by rw [Chart.proj_move, inv_inv]; exact h⟩

variable [FiniteDimensional ℂ V] [Nontrivial V] [FiniteDimensional ℂ W]

include k

/-- Fixed coset, trivial Tate action, and activity if contributing. -/
lemma read_slot :
    ∃ t, φ t = τ ∧ ρ t = 1 ∧ (Contributes τ e → C.Live ρ t ζ) := by
  have size : degree ℓ m ≤ finrank ℂ (C.Arr V) := by
    rw [Color.finrank_arr]
    simpa using Nat.mul_le_mul_left (degree ℓ m) (show 1 ≤ finrank ℂ V from finrank_pos)
  obtain ⟨t, ht⟩ := e.in_block L.toLimit size
  have small : Limit ℓ m ζ (C.amp ρ t) :=
    L.toLimit.sub e.slot_one (fun x => by rw [e.slot_act, ht])
  have ok := k 1 t (by rw [shift_apply, one_mul, inv_one, mul_one, ht])
  refine ⟨t, ht, Color.Activate.trivial small ok, fun a => Color.Activate.live small ok ?_⟩
  obtain ⟨x,hx,n⟩ := a
  rw [← ht] at hx
  have p := e.proj_motion hx
  intro h; apply n
  rw [h] at p
  obtain ⟨v,hv⟩ := p
  exact hv.symm.trans (sub_self v)

variable (a : Contributes τ e)
include a

lemma active : ∃ t, φ t = τ ∧ C.Live ρ t ζ := by
  obtain ⟨t,h,-,l⟩ := read_slot L k e
  exact ⟨t,h,l a⟩

lemma slot {v} (hv : v ∈ C.accent V) : e.slot v ∈ motion (π τ) := by
  obtain ⟨t,h,l⟩ := active L k e a
  rw [← h]
  apply e.slot_motion
  rw [motion, l.accent]
  exact hv

lemma exists_v : ∃ v ∈ C.accent V, e.slot v ≠ 0 := by
  obtain ⟨t,h,l⟩ := active L k e a
  obtain ⟨x,hx,n⟩ := a
  rw [← h] at hx
  have p := e.proj_motion hx
  rw [motion, l.accent] at p
  exact ⟨_, p, fun z => n (e.slot_one (z.trans (map_zero _).symm))⟩

lemma subgroup : φ.range ≤ S := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨v,hv,n⟩ := exists_v L k e a
  apply L.separate _ n (slot L k e a hv)
  rw [← e.slot_act]
  exact slot L k e a (Color.accent_amp g hv)

lemma occupied {c} (b : Contributes τ (e.move c)) : c ∈ S := by
  obtain ⟨v,hv,n⟩ := exists_v L k e a
  apply L.separate _ n (slot L k e a hv)
  rw [← e.slot_move]
  exact slot L (k.move c) _ b hv

/-- Eigenvectors detected by key and translates within S. -/
lemma detect {x} (hx : x ∈ End.eigenspace (π τ) ζ)
    (z : ∀ d ∈ S, e.key (π d x) = 0) : x = 0 := by
  obtain ⟨t,ht,l⟩ := active L k e a
  refine e.ext fun d => ?_
  rw [map_zero, map_zero]
  by_cases h : d ∈ S
  · have r : π d x ∈ End.eigenspace (π (φ t)) ζ := by
      rw [ht, End.mem_eigenspace_iff, ← End.mul_apply, ← (L.comm d h).eq,
        End.mul_apply, End.mem_eigenspace_iff.mp hx, map_smul]
    exact l.det (e.proj_eigen r) (z d h)
  · by_contra n
    have b : Contributes τ (e.move d⁻¹) :=
      ⟨x, eigen_motion (L.prim.ne_one ℓ.prop.one_lt) hx, by rw [Chart.proj_move, inv_inv]; exact n⟩
    exact h (by simpa using occupied L k e a b)

lemma recover :
    ∃ t, φ t = τ ∧ C.Live ρ t ζ ∧ ∃ χ, C.Realizes χ ∧ χ t = ζ := by
  obtain ⟨t,h,l⟩ := active L k e a
  refine ⟨t,h,l,l.recover fun g => e.slot_comm ?_⟩
  rw [h]
  exact L.comm _ (subgroup L k e a ⟨g,rfl⟩)

end Target

lemma Chart.dim [FiniteDimensional ℂ V] (e : Chart π φ ρ) :
    finrank ℂ W = φ.range.index * finrank ℂ V := by
  have := e.index
  exact e.iso.toLinearEquiv.finrank_eq.trans (finrank_coindV φ ρ e.inj)

variable {H' V' : Type} [Group H'] [AddCommGroup V'] [Module ℂ V']
  {C' : Color ℓ m H'} {ρ' : Representation ℂ H' V'}
  {φ' : H' →* D}

/-- Source and competitor with identity contribution. -/
structure Reads (φ : H →* D) (ρ : Representation ℂ H V) (χ : H →* ℂ) (t : H)
    (φ' : H' →* D) (C' : Color ℓ m H') (ρ' : Representation ℂ H' V') : Prop where
  le : φ'.range ≤ φ.range
  data : ∃ t' ψ, φ' t' = φ t ∧ C'.Realizes ψ ∧ ψ t' = χ t ∧
    (m ≠ .line → ∀ g, ψ g ^ ℓ.val = 1) ∧
    ∀ r : H' →* H, φ.comp r = φ' →
      Nonempty (ρ.twist χ ≃ᵣ coind r (ρ'.twist ψ))

lemma isCoind [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [φ.range.FiniteIndex]
    (i : Injective φ) (d : finrank ℂ W = φ.range.index * finrank ℂ V)
    (f : W →ₗ[ℂ] V) (h : ∀ g x, f (π (φ g) x) = ρ g (f x))
    (detect : ∀ x, (∀ g, f (π g x) = 0) → x = 0) :
    Nonempty (π ≃ᵣ coind φ ρ) := by
  let F := (coindReciprocity φ ρ π).symm (.ofLinearMap f h)
  have inj : Injective F.toLinearMap := (injective_iff_map_eq_zero _).mpr fun x n =>
    detect x (fun g => congrFun (congrArg Subtype.val n) g)
  exact ⟨.ofLinearEquiv (.ofBijective F.toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (d.trans (finrank_coindV φ ρ i).symm)).mp inj⟩) F.comm⟩

namespace Compare

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
  [Nontrivial V] [Nontrivial V']
variable {χ : H →* ℂ} {t : H} (s : Source φ C ρ χ t)
  (e : Chart π φ (C.amp ρ)) (k : Contest (φ t) φ' C' ρ') (e' : Chart π φ' (C'.amp ρ'))

include s e k

lemma reads (a : Contributes (φ t) e') :
    Reads φ ρ χ t φ' C' ρ' := by
  have L := s.locate e
  obtain ⟨t',h,l,ψ,mark,z⟩ := Target.recover L k e' a
  refine ⟨Target.subgroup L k e' a, t', ψ, h, mark, z, (fun hp => l.toActive.exponent hp mark z),
    fun r hr => ?_⟩
  have ir : Injective r := fun g k eq => e'.inj (by rw [← hr]; exact congrArg φ eq)
  have ix : φ'.range.index = r.range.index * φ.range.index := by
    rw [← hr, MonoidHom.range_comp, Subgroup.index_map_of_injective _ e.inj]

  have : r.range.FiniteIndex := ⟨fun h0 => e'.index.1 (by rw [ix, h0, zero_mul])⟩
  obtain ⟨u⟩ := s.rep e L
  let E := End.eigenspace (π (φ t)) (χ t)
  have dim : finrank ℂ E = r.range.index * finrank ℂ V' := by
    refine u.toLinearEquiv.finrank_eq.trans ?_
    apply mul_left_cancel₀ (degree_pos ℓ m).ne'
    apply mul_left_cancel₀ e.index.1
    have d := e.dim.symm.trans e'.dim
    rw [ix, Color.finrank_arr, Color.finrank_arr] at d
    rw [d]; ac_rfl
  refine Nonempty.map (fun w : L.rep ≃ᵣ coind r (ρ'.twist ψ) => u.symm.trans w) ?_
  apply isCoind ir dim (e'.key ∘ₗ E.subtype)
  · intro g x
    change e'.key (π (φ (r g)) x) = _
    rw [show φ (r g) = φ' g from DFunLike.congr_fun hr g]
    exact e'.key_act l mark z (by rw [h]; exact x.property) g
  · intro x n
    refine Subtype.ext (Target.detect L k e' a x.property ?_)
    rintro _ ⟨g,rfl⟩
    exact n g

include e'
lemma after_shift : ∃ c, Reads φ ρ χ t (shift φ' c) C' ρ' := by
  obtain ⟨c, a⟩ := Target.align (s.locate e) e'
  exact ⟨c, reads s e (k.move c) (e'.move c) a⟩

end Compare

theorem recognize [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [Nontrivial V] [Nontrivial V']
    [φ.range.FiniteIndex] [φ'.range.FiniteIndex] {t χ}
    (s : Source φ C ρ χ t) (i : Injective φ)
    (k : Contest (φ t) φ' C' ρ') (i' : Injective φ')
    (e : coind φ (C.amp ρ) ≃ᵣ coind φ' (C'.amp ρ')) :
    ∃ c, Reads φ ρ χ t (shift φ' c) C' ρ' :=
  Compare.after_shift (W := coindV φ (C.amp ρ)) (π := coind φ (C.amp ρ)) s
    ⟨.refl _, i, inferInstance⟩ k ⟨e, i', inferInstance⟩

/-! ### Untwisting and the converse -/

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
  {r : H' →* H} [r.range.FiniteIndex] {χ : H →* ℂ}

lemma cancel (i : Injective r)
    (u : ρ.twist χ ≃ᵣ coind r (ρ'.twist (χ.comp r))) :
    Nonempty (ρ ≃ᵣ coind r ρ') := by
  let e : Chart (ρ.twist χ) r (ρ'.twist (χ.comp r)) := ⟨u, i, inferInstance⟩
  apply isCoind i e.dim e.proj
  · intro g x
    have h := e.proj_act g x
    simp only [twist_apply, LinearMap.smul_apply, map_smul, MonoidHom.comp_apply] at h
    exact smul_right_injective _ (Color.nz χ _) h
  · intro x z
    refine e.ext fun g => ?_
    rw [map_zero, map_zero, twist_apply, LinearMap.smul_apply, map_smul, z, smul_zero]

lemma amplify (i : Injective r) (u : ρ ≃ᵣ coind r ρ')
    (a : C.Realizes χ) (b : C'.Realizes (χ.comp r)) :
    Nonempty (C.amp ρ ≃ᵣ coind r (C'.amp ρ')) := by
  obtain ⟨w,p,h⟩ := a.slots b
  let e : Chart ρ r ρ' := ⟨u, i, inferInstance⟩
  let f := LinearMap.pi (fun j => e.proj ∘ₗ C.eval (p j))
  have ok (x) : f x ∈ C'.Arr V' := by
    intro ha
    rw [Color.total_apply]
    change ∑ j, e.proj (x.val (p j)) = 0
    rw [← map_sum, Equiv.sum_comp, ← Color.total_apply, x.property ha, map_zero]

  refine isCoind i ?_ (f.codRestrict _ ok) ?_ ?_
  · rw [Color.finrank_arr, Color.finrank_arr, e.dim]; ac_rfl
  · intro g x
    refine C'.ext_arr fun j => ?_
    obtain ⟨j,rfl⟩ := (C'.perm g).surjective j
    rw [Color.at_amp]
    change e.proj (C.eval (p (C'.perm g j)) _) =
      C'.weight g • ρ' g (e.proj (C.eval (p j) x))
    rw [h, Color.at_amp, map_smul, e.proj_act, w]
  · intro x z
    refine C.ext_arr fun j => e.ext fun g => ?_
    rw [map_zero, map_zero, map_zero]
    obtain ⟨l,hl⟩ := p.surjective (C.perm g j)
    have y := congrArg (C'.eval l) (z g)
    rw [map_zero] at y
    change e.proj (C.eval (p l) _) = _ at y
    rw [hl, Color.at_amp, map_smul, smul_eq_zero] at y
    exact y.resolve_left (Color.nz _ _)

lemma roundtrip (i : Injective r) (u : ρ ≃ᵣ coind r ρ')
    (a : C.Realizes χ) (b : C'.Realizes (χ.comp r))
    (c : D) (h : φ.comp r = shift φ' c) :
    Nonempty (coind φ (C.amp ρ) ≃ᵣ coind φ' (C'.amp ρ')) := by
  obtain ⟨v⟩ := amplify i u a b
  refine ⟨(v.coindEquiv φ).trans ((coindTrans _ _ _).trans ?_)⟩
  rw [h]
  exact (coindShift c).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
