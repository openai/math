module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Activation

/-!
# The marked coset gives a locator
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

/-- A decomposition of W. -/
structure Chart (π : Representation ℂ D W) (φ : H →* D) (ρ : Representation ℂ H V) where
  iso : π ≃ᵣ coind φ ρ
  inj : Injective φ
  index : φ.range.FiniteIndex

def shift (φ : H →* D) (c : D) : H →* D :=
  (MulAut.conj c).toMonoidHom.comp φ

lemma shift_apply (c : D) (g) : shift φ c g = c * φ g * c⁻¹ := rfl

lemma shift_shift (c d : D) : shift (shift φ c) d = shift φ (d*c) := by
  ext
  simp only [shift_apply, mul_inv_rev, mul_assoc]

def coindShift (c : D) :
    coind φ ρ ≃ᵣ coind (shift φ c) ρ :=
  coindConj φ ρ (shift φ c) c⁻¹ (fun _ => by rw [shift_apply]; group)

namespace Chart

variable (e : Chart π φ ρ)

def move (c : D) : Chart π (shift φ c) ρ where
  iso := e.iso.trans (coindShift c)
  inj := (MulAut.conj c).injective.comp e.inj
  index := by
    constructor
    have k : (shift φ c).range.index = φ.range.index := by
      rw [shift, MonoidHom.range_comp]
      exact φ.range.index_map_equiv (MulAut.conj c)
    rw [k]
    exact e.index.1

def proj : W →ₗ[ℂ] V := read φ ρ ∘ₗ e.iso.toLinearEquiv.toLinearMap
def slot : V →ₗ[ℂ] W := e.iso.symm.toLinearEquiv.toLinearMap ∘ₗ single ρ e.inj

lemma proj_act (g x) : e.proj (π (φ g) x) = ρ g (e.proj x) := by
  change read φ ρ (e.iso _) = _
  rw [e.iso.comm, read_act]; rfl

lemma slot_act (g v) : e.slot (ρ g v) = π (φ g) (e.slot v) := by
  change e.iso.symm (single _ _ _) = _
  rw [single_act, e.iso.symm.comm]; rfl

lemma at_proj (d x) : e.proj (π d x) = (e.iso x).val d := by
  change (e.iso _).val 1 = _
  rw [e.iso.comm, coind_apply_apply, one_mul]

lemma ext {x y} (h : ∀ g, e.proj (π g x) = e.proj (π g y)) : x = y :=
  e.iso.toLinearEquiv.injective (Subtype.ext (funext fun g =>
    (e.at_proj g _).symm.trans ((h g).trans (e.at_proj g _))))

lemma proj_move (c x) : (e.move c).proj x = e.proj (π c⁻¹ x) := by
  rw [at_proj]
  change (e.iso x).val (c⁻¹ * 1) = _
  rw [mul_one]

lemma iso_slot (v) : e.iso (e.slot v) = single ρ e.inj v :=
  e.iso.apply_symm_apply _

lemma proj_slot (v) : e.proj (e.slot v) = v := by
  change read φ ρ (e.iso _) = _
  rw [iso_slot, read_single]

lemma slot_one : Injective e.slot := (show LeftInverse e.proj _ from e.proj_slot).injective

lemma slot_move (c v) : (e.move c).slot v = π c (e.slot v) := by
  let k := e.move c
  have h : Here (k.iso (π c (e.slot v))) := by
    intro g hg
    rw [← k.at_proj]
    change (e.move c).proj _ = _
    rw [proj_move, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, at_proj, iso_slot]

    apply single_here
    rintro ⟨x,hx⟩
    exact hg ⟨x, by rw [shift_apply, hx]; group⟩
  apply k.iso.toLinearEquiv.injective
  change k.iso (k.slot v) = k.iso _
  rw [iso_slot]
  refine (single_here _ _ _).eq_of h ?_
  rw [read_single]
  change v = (e.move c).proj _
  rw [proj_move, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply, proj_slot]

end Chart

def motion (T : End ℂ V) := LinearMap.range (1 - T)

lemma eigen_motion {T : End ℂ V} (hz : ζ ≠ 1) : T.eigenspace ζ ≤ motion T := by
  intro x hx
  refine ⟨(1-ζ)⁻¹ • x, ?_⟩
  rw [map_smul, LinearMap.sub_apply, End.one_apply, End.mem_eigenspace_iff.mp hx]
  exact (by rw [sub_smul, one_smul] : (1-ζ) • x = x - ζ • x) ▸
    inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hz)) x

namespace Chart

variable (e : Chart π φ ρ)

lemma slot_motion {t} {x} (hx : x ∈ motion (ρ t)) : e.slot x ∈ motion (π (φ t)) := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨e.slot x, (by rw [map_sub, slot_act]; rfl : e.slot (x - ρ t x) = _).symm⟩

lemma proj_motion {t} {x} (hx : x ∈ motion (π (φ t))) : e.proj x ∈ motion (ρ t) := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨e.proj x, (by rw [map_sub, proj_act]; rfl : e.proj (x - π _ x) = _).symm⟩

lemma proj_eigen {t} {x} (hx : x ∈ End.eigenspace (π (φ t)) ζ) :
    e.proj x ∈ End.eigenspace (ρ t) ζ := by
  rw [End.mem_eigenspace_iff] at hx ⊢
  rw [← proj_act, hx, map_smul]

lemma slot_eigen {t} {x} (hx : x ∈ End.eigenspace (ρ t) ζ) :
    e.slot x ∈ End.eigenspace (π (φ t)) ζ := by
  rw [End.mem_eigenspace_iff] at hx ⊢
  rw [← slot_act, hx, map_smul]

lemma commute_iff_at (g k : D) :
    Commute (π g) (π k) ↔ ∀ x, π g (π k x) = π k (π g x) :=
  ⟨fun h x => LinearMap.congr_fun h.eq x, fun h => LinearMap.ext h⟩

include e in
lemma slot_comm {g k} (h : Commute (π (φ g)) (π (φ k))) :
    Commute (ρ g) (ρ k) := by
  refine LinearMap.ext fun x => e.slot_one ?_
  rw [End.mul_apply, End.mul_apply, slot_act, slot_act, slot_act, slot_act]
  exact (commute_iff_at _ _).mp h _

end Chart

structure Locator (ℓ : Nat.Primes) (m : Mode) (ζ : ℂ)
    (π : Representation ℂ D W) (τ : D) (S : Subgroup D) : Prop
    extends Limit ℓ m ζ (π τ) where
  eigen : End.HasEigenvalue (π τ) ζ
  separate (g) {x} : x ≠ 0 → x ∈ motion (π τ) → π g x ∈ motion (π τ) → g ∈ S
  comm : ∀ g ∈ S, Commute (π g) (π τ)

/-- The source conditions. -/
structure Source (φ : H →* D) (C : Color ℓ m H) (ρ : Representation ℂ H V)
    (χ : H →* ℂ) (t : H) : Prop where
  mark : C.Realizes χ
  prime : 2 < ℓ.val
  prim : IsPrimitiveRoot (χ t) ℓ.val
  fixed : ρ t = 1
  outside (d : D) : d ∉ φ.range →
    ∃ k, φ k * d = d * φ t ∧ ρ k = 1 ∧ χ k = 1
  size : m ≠ .line → finrank ℂ V < ℓ.val - 2

namespace Source

variable {χ : H →* ℂ} {t : H} (s : Source φ C ρ χ t)
  (e : Chart π φ (C.amp ρ))

include s

lemma live : C.Live ρ t (χ t) := ⟨s.mark.active rfl s.prim, s.fixed⟩

lemma out (x : W) {d} (n : d ∉ φ.range) :
    e.proj (π d (π (φ t) x)) = e.proj (π d x) := by
  obtain ⟨k, eq, hv, hz⟩ := s.outside d n
  obtain ⟨a,b⟩ := s.mark.of_trivial hz
  have h : C.amp ρ k = 1 := by
    rw [← map_one (C.amp ρ)]
    exact C.amp_eq ρ (by rw [a,map_one]) (by rw [b,map_one]) (by rw [hv,map_one])
  rw [← End.mul_apply, ← map_mul, ← eq, map_mul, End.mul_apply, Chart.proj_act, h]
  rfl

lemma here {x} (hx : x ∈ motion (π (φ t))) : Here (e.iso x) := by
  obtain ⟨x, rfl⟩ := hx
  intro d n
  rw [← e.at_proj, LinearMap.sub_apply, End.one_apply, map_sub, map_sub, s.out e x n, sub_self]

lemma proj_det {x} (hx : x ∈ motion (π (φ t))) (z : e.proj x = 0) : x = 0 := by
  apply e.iso.toLinearEquiv.injective
  rw [map_zero]
  exact (s.here e hx).zero z

include e
lemma separate (d) {x} (n : x ≠ 0) (hx : x ∈ motion (π (φ t))) (hd : π d x ∈ motion (π (φ t))) :
    d ∈ φ.range :=
  (s.here e hx).separate
    (fun h => n (e.iso.toLinearEquiv.injective ((show e.iso x = 0 from h).trans
      (map_zero e.iso.toLinearEquiv).symm)))
    (by rw [← e.iso.comm]; exact s.here e hd)

lemma comm (g) : Commute (π (φ g)) (π (φ t)) := by
  rw [Chart.commute_iff_at]
  intro x
  refine e.ext fun d => ?_
  by_cases h : d ∈ φ.range
  · obtain ⟨k,rfl⟩ := h
    simp only [Chart.proj_act]
    rw [← End.mul_apply (C.amp ρ g), (s.live.comm s.mark).eq]; rfl
  rw [s.out e (π _ x) h, ← End.mul_apply, ← End.mul_apply (π d), ← map_mul]
  apply s.out
  intro n
  exact h (by simpa using φ.range.mul_mem n (φ.range.inv_mem ⟨g,rfl⟩))

lemma pow : π (φ t) ^ ℓ.val = 1 := by
  refine LinearMap.ext fun x => e.ext fun d => ?_
  by_cases h : d ∈ φ.range
  · obtain ⟨k,rfl⟩ := h
    rw [← map_pow, ← map_pow, End.one_apply, Chart.proj_act, Chart.proj_act, s.live.pow, End.one_apply,
      Chart.proj_act]
  · rw [End.one_apply]
    generalize ℓ.val = j
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih => rw [pow_succ', End.mul_apply, s.out e _ h, ih]

end Source

namespace Chart

variable {χ : H →* ℂ} {t : H}
  (e : Chart π φ (C.amp ρ))

def key : W →ₗ[ℂ] V := C.eval C.base ∘ₗ e.proj

lemma key_act (h : C.Live ρ t ζ) (r : C.Realizes χ) (hz : χ t = ζ)
    {x} (hx : x ∈ End.eigenspace (π (φ t)) ζ) (g) :
    e.key (π (φ g) x) = ρ.twist χ g (e.key x) := by
  change C.eval _ (e.proj _) = _
  rw [proj_act]; exact h.transport r hz g (e.proj_eigen hx)

lemma sur (h : C.Live ρ t ζ) :
    Surjective (e.key ∘ₗ (End.eigenspace (π (φ t)) ζ).subtype) := by
  intro v
  obtain ⟨x,hx,hv⟩ := h.onto v
  refine ⟨⟨e.slot x, e.slot_eigen hx⟩, ?_⟩
  change C.eval _ (e.proj (e.slot x)) = _
  rw [proj_slot, hv]

end Chart

namespace Source

variable {χ : H →* ℂ} {t : H} (s : Source φ C ρ χ t)
  (e : Chart π φ (C.amp ρ))

include s

lemma inj {a} (na : a ≠ 1) :
    Injective (e.key ∘ₗ (End.eigenspace (π (φ t)) a).subtype) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => Subtype.ext
    (s.proj_det e (eigen_motion na x.property) ?_)
  exact s.live.det (e.proj_eigen x.property) h

include e

lemma locate [FiniteDimensional ℂ V] [Nontrivial V] :
    Locator ℓ m (χ t) π (φ t) φ.range where
  prime := s.prime
  prim := s.prim
  pow := s.pow e
  two hl a ha := by
    obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
    refine or_iff_not_imp_left.mpr fun ne => ?_
    have nz : e.proj x ≠ 0 := fun z => hx.2 (s.proj_det e (eigen_motion ne hx.1) z)
    exact (smul_left_inj nz).mp
      ((End.mem_eigenspace_iff.mp (e.proj_eigen hx.1)).symm.trans (s.live.scalar hl _))
  low hp _ na := lt_of_le_of_lt (LinearMap.finrank_le_finrank_of_injective (s.inj e na)) (s.size hp)
  eigen := by
    obtain ⟨v,nv⟩ := exists_ne (0 : V)
    obtain ⟨⟨x,hx⟩,hv⟩ := e.sur s.live v
    exact hasEV hx (fun z => nv (by
      change e.key x = v at hv
      rw [← hv, z, map_zero]))
  separate g _ := s.separate e g
  comm := by rintro g ⟨k,rfl⟩; exact s.comm e k

end Source

namespace Locator

variable (L : Locator ℓ m ζ π τ φ.range)

include L in
lemma stable (g) {x} (hx : x ∈ End.eigenspace (π τ) ζ) :
    π (φ g) x ∈ End.eigenspace (π τ) ζ := by
  rw [End.mem_eigenspace_iff] at hx ⊢
  rw [← End.mul_apply, ← (L.comm _ ⟨g,rfl⟩).eq, End.mul_apply, hx, map_smul]

def rep : Representation ℂ H (End.eigenspace (π τ) ζ) where
  toFun g := (π (φ g)).restrict (fun _ => L.stable g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    change π (φ 1) x = x; rw [map_one, map_one]; rfl)
  map_mul' g k := LinearMap.ext fun x => Subtype.ext (by
    change π (φ _) x = π (φ g) (π (φ k) x)
    rw [map_mul, map_mul, End.mul_apply])

end Locator

lemma Source.rep {χ} {t} (s : Source φ C ρ χ t) (e : Chart π φ (C.amp ρ))
    (L : Locator ℓ m (χ t) π (φ t) φ.range) :
    Nonempty (L.rep ≃ᵣ ρ.twist χ) :=
  ⟨.ofLinearEquiv
    (.ofBijective _ ⟨s.inj e (L.prim.ne_one ℓ.prop.one_lt), e.sur s.live⟩)
    (fun g x => e.key_act s.live s.mark rfl x.property g)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
