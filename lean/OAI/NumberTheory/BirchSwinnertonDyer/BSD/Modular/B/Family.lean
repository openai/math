module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Adjoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Setup

/-!
# Families of representations and behavior on coefficient change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Common Function

variable {p q : Primes} {G : Type*} [TopologicalSpace G] [Monoid G]
    {R T : Type*} [CommRing R] [TopologicalSpace R] [CommRing T] [TopologicalSpace T]

section Map
variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] T]

/-- Compatible along a ring map. -/
def Along (ρ : GRep G R) (σ : GRep G T) (f : R →ₐ[ℤ_[p]] T) : Prop :=
  ∀ g, f.mapMatrix (ρ g) = σ g

variable {ρ : GRep G R} {σ : GRep G T} {f : R →ₐ[ℤ_[p]] T}

lemma Along.tr (h : Along ρ σ f) (g) : f (ρ.tr g) = σ.tr g := by
  simp [GRep.tr, ← h g, Matrix.trace_fin_two]

lemma Along.loc {ρ : GRep Gℚ R} {σ : GRep Gℚ T} (h : Along ρ σ f) (q : Primes) :
    Along (ρ.loc q) (σ.loc q) f :=
  fun _ => h _

lemma Along.trans {S : Type*} [CommRing S] [TopologicalSpace S] [Algebra ℤ_[p] S]
    {τ : GRep G S} {g : T →ₐ[ℤ_[p]] S}
    (h : Along ρ σ f) (h' : Along σ τ g) : Along ρ τ (g.comp f) := by
  intro x; rw [← h', ← h]; rfl


lemma Along.allows {ρ : GRep (Gq q) R} {σ : GRep (Gq q) T} {c : Mode p q}
    (h : Along ρ σ f) (a : c.Allows ρ) : c.Allows σ := by
  cases c with
  | free => trivial
  | tone τ t =>
    change _ = _; rw [← h.tr,a,f.commutes]
  | ur =>
    intro g hg; rw [← h,a g hg,map_one]
  | st τ n =>
    obtain ⟨e,t,l,r⟩ := a
    constructor
    · rw [← h.tr,e,map_ofNat]
    · simp [← h.tr,t]
    · apply_fun f.mapMatrix at l
      simpa only [map_mul,map_sub,map_zero,map_intCast,map_natCast,map_one,h _] using l
    · apply_fun f.mapMatrix at r
      simpa only [map_mul,map_sub,map_zero,map_intCast,map_natCast,map_one,h _] using r

lemma allows_frame [IsTopologicalRing R] {ρ : GRep (Gq q) R} {c : Mode p q}
    (u : (Mat R)ˣ) (a : c.Allows ρ) : c.Allows (frame ρ u) := by
  cases c with
  | free => trivial
  | tone τ t => exact (frame_tr ..).trans a
  | ur => intro g hg; rw [frame_apply,a g hg,map_one]
  | st τ n =>
    obtain ⟨e,t,l,r⟩ := a
    constructor
    · exact (frame_tr ..).trans e
    · exact (frame_tr ..).trans t
    · apply_fun conjugate u at l
      simpa [frame_apply] using l
    · apply_fun conjugate u at r
      simpa [frame_apply] using r


lemma allows_of_family {ρ : GRep (Gq q) R} {c : Mode p q}
    (sep : ∀ x y : R, (∀ {S : Type} [CommRing S] [TopologicalSpace S] [Algebra ℤ_[p] S]
      (r : GRep (Gq q) S) (f : R →ₐ[ℤ_[p]] S),
      Along ρ r f → c.Allows r → f x = f y) → x = y) :
    c.Allows ρ := by
  have mat (x y : Mat R)
      (he : ∀ {S : Type} [CommRing S] [TopologicalSpace S] [Algebra ℤ_[p] S]
        (r : GRep (Gq q) S) (f : R →ₐ[ℤ_[p]] S),
        Along ρ r f → c.Allows r → f.mapMatrix x = f.mapMatrix y) : x = y := by
    ext i j
    exact sep _ _ (fun r f h a => congrArg (fun z : Mat _ => z i j) (he r f h a))
  cases c with
  | free => trivial
  | tone τ t => exact sep _ _ (fun _ _ h a => by rw [h.tr,a,AlgHom.commutes])
  | ur => exact fun g hg => mat _ _ (fun _ _ h a => by rw [h,a g hg,map_one])
  | st τ n =>
    constructor
    · exact sep _ _ (fun _ _ h a => by obtain ⟨u,_⟩ := a; rw [h.tr,u,map_ofNat])
    · exact sep _ _ (fun _ _ h a => by obtain ⟨_,t,_⟩ := a; simp [h.tr,t])
    · exact mat _ _ (fun _ _ h a => by
        obtain ⟨_,_,l,_⟩ := a
        rw [map_mul,map_sub,map_mul,map_sub,map_intCast,map_natCast,h,h,map_one,l,map_zero])
    · exact mat _ _ (fun _ _ h a => by
        obtain ⟨_,_,_,r⟩ := a
        rw [map_mul,map_sub,map_sub,map_intCast,h,h,map_one,r,map_zero])

end Map

def product (ρ : GRep G R) (σ : GRep G T) : GRep G (R × T) where
  toFun g := Matrix.of (fun i j => (ρ g i j, σ g i j))
  map_one' := by ext i j <;> simp [Matrix.one_apply] <;> split <;> rfl
  map_mul' g h := by ext i j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  continuous_toFun := by apply continuous_matrix; intros; simp only [Matrix.of_apply]; fun_prop

def family {ι : Type*} (ρ : ι → GRep G R) : GRep G (ι → R) where
  toFun g := Matrix.of (fun i j x => ρ x g i j)
  map_one' := by ext i j x; simp [Matrix.one_apply]; split <;> rfl
  map_mul' g h := by ext i j x; simp [Matrix.mul_apply,Fin.sum_univ_two]
  continuous_toFun := by apply continuous_matrix; intros; simp only [Matrix.of_apply]; fun_prop

variable [Algebra ℤ_[p] R]

def sub (ρ : GRep G R) (A : Subalgebra ℤ_[p] R) (h : ∀ g i j, ρ g i j ∈ A) : GRep G A where
  toFun g := Matrix.of (fun i j => ⟨_,h g i j⟩)
  map_one' := by ext i j; simp [Matrix.one_apply]; split <;> rfl
  map_mul' _ _ := by ext i j; simp [Matrix.mul_apply,Fin.sum_univ_two]
  continuous_toFun := by apply continuous_matrix; intros; simp only [Matrix.of_apply]; fun_prop


section Normalize

variable (X : Start p)

/-- Once an upper-right is normalized, entries are in the trace ring. -/
lemma entries (ρ : GRep Gℚ R) (A : Subalgebra ℤ_[p] R)
    (k : Residue p R) (red : Along ρ X.r k)
    (cc : ρ qbarConj = signMat _)
    (t : ∀ g, ρ.tr g ∈ A)
    (u : Gℚ) (hu : X.r u 0 1 ≠ 0) (h : ρ u 0 1 ∈ A)
    (hk : Residue.Local (k.comp A.val)) :
    ∀ g i j, ρ g i j ∈ A := by
  have cancel {x y : R} (hx : x ∈ A) (ex : k x ≠ 0) (hy : x*y ∈ A) : y ∈ A := by
    have e : IsUnit (⟨x,hx⟩ : A) := hk ex
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp e
    have ez : x * z.val = 1 := congrArg Subtype.val hz
    exact (show z.val * (x*y) = y by rw [← mul_assoc,mul_comm _ x,ez,one_mul]) ▸
      (A.mul_mem z.prop hy)
  have d₀ g : ρ g 0 0 ∈ A := by
    apply cancel (show (2 : R) ∈ A by simp) (by rw [map_ofNat]; exact X.two_ne)
    have e : 2*ρ g 0 0 = ρ.tr g + ρ.tr (qbarConj*g) := by
      simp only [GRep.tr,map_mul,cc,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
      simp [signMat]
      ring
    exact e ▸ A.add_mem (t _) (t _)
  have d₁ g : ρ g 1 1 ∈ A := by
    simpa [GRep.tr,Matrix.trace_fin_two] using sub_mem (t g) (d₀ g)
  have off g h : ρ g 0 1 * ρ h 1 0 ∈ A := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using sub_mem (d₀ (g*h)) (mul_mem (d₀ g) (d₀ h))
  have dₗ g : ρ g 1 0 ∈ A :=
    cancel h (by rw [← red] at hu; exact hu) (off _ _)
  obtain ⟨v,hv⟩ := X.lower
  intro g i j
  fin_cases i <;> fin_cases j
  · exact d₀ g
  · apply cancel (dₗ v) (by rw [← red] at hv; exact hv)
    rw [mul_comm]; exact off _ _
  · exact dₗ g
  · exact d₁ g

lemma normalize (ρ : GRep Gℚ (Cp p)) (lift : X.Lift ρ)
    (u : Gℚ) (hu : X.r u 0 1 ≠ 0) :
    ∃ v, frame ρ v qbarConj = signMat _ ∧
      frame ρ v u 0 1 = (X.r u 0 1).val := by
  let c : Cp p := (X.r u 0 1).val / ρ u 0 1
  have b := (lift.red u 0 1).ne_zero hu
  have ne : c ≠ 0 := div_ne_zero ((Reduces.natCast _).ne_zero (by simpa)) b
  have h : IsUnit (!![c,0;0,1]) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    simpa [Matrix.det_fin_two]
  refine ⟨h.unit, ?_, ?_⟩
  · apply h.unit.isUnit.mul_right_cancel
    rw [frame_move,lift.conj,h.unit_spec]
    simp [signMat]
  · have e := congrArg (fun z : Mat (Cp p) => z 0 1) (frame_move ρ h.unit u)
    simp only [Matrix.mul_apply,h.unit_spec,Fin.sum_univ_two] at e
    simpa [c,b] using e

end Normalize
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
