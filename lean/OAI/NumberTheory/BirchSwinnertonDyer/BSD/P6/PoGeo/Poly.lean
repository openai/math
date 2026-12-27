module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

/-- Polynomials with strict base change, by storing support finiteness only as a property. -/
@[ext]
structure Poly (ι : Type) (R : Type) [CommRing R] where
  coeff : (ι →₀ ℕ) → R
  finite : (Function.support coeff).Finite

namespace Poly

variable {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def val (p : Poly ι R) : MvPolynomial ι R := ⟨Finsupp.ofSupportFinite _ p.finite⟩

def of (p : MvPolynomial ι R) : Poly ι R where
  coeff m := AddMonoidAlgebra.coeff p m
  finite := p.support.finite_toSet.subset (fun _ h => MvPolynomial.mem_support_iff.mpr h)

@[simp]
theorem val_of (p : MvPolynomial ι R) : (of p).val = p := by ext; rfl

@[simp]
theorem of_val (p : Poly ι R) : of p.val = p := rfl

@[simp]
theorem coeff_of (p : MvPolynomial ι R) (m : ι →₀ ℕ) :
    (of p).coeff m = AddMonoidAlgebra.coeff p m := rfl

@[simp]
theorem coeff_val (p : Poly ι R) (m : ι →₀ ℕ) :
    AddMonoidAlgebra.coeff p.val m = p.coeff m := rfl

@[simp]
theorem val_inj {p q : Poly ι R} : p.val = q.val ↔ p = q :=
  ⟨fun h => congrArg of h, congrArg val⟩

@[simp]
theorem of_inj {p q : MvPolynomial ι R} : of p = of q ↔ p = q := by rw [← val_inj, val_of, val_of]

/-- Strict base change. -/
@[instance_reducible]
def bc (p : Poly ι R) (f : R →+* S) : Poly ι S where
  coeff m := f (p.coeff m)
  finite := p.finite.subset fun m h h₀ => h (by dsimp; rw [h₀, map_zero])

@[simp]
theorem bc_id (p : Poly ι R) : p.bc (.id R) = p := rfl

@[simp]
theorem bc_bc (p : Poly ι R) (f : R →+* S) (g : S →+* T) :
    (p.bc f).bc g = p.bc (g.comp f) := rfl

@[simp]
theorem coeff_bc (p : Poly ι R) (f : R →+* S) (m : ι →₀ ℕ) :
    (p.bc f).coeff m = f (p.coeff m) := rfl

@[simp]
theorem val_bc (p : Poly ι R) (f : R →+* S) :
    (p.bc f).val = MvPolynomial.map f p.val := by ext; simp [MvPolynomial.coeff_map]

theorem bc_of (p : MvPolynomial ι R) (f : R →+* S) :
    (of p).bc f = of (MvPolynomial.map f p) := by rw [← val_inj, val_bc, val_of, val_of]

theorem bc_inj {f : R →+* S} (hf : Function.Injective f) {p q : Poly ι R}
    (h : p.bc f = q.bc f) : p = q := by
  ext m
  exact hf (congr($(h).coeff m))

def eval (p : Poly ι R) (x : ι → R) : R := MvPolynomial.eval x p.val

@[simp]
theorem eval_of (p : MvPolynomial ι R) (x : ι → R) :
    (of p).eval x = MvPolynomial.eval x p := by rw [eval, val_of]

theorem eval_bc (p : Poly ι R) (f : R →+* S) (x : ι → S) :
    (p.bc f).eval x = MvPolynomial.eval₂ f x p.val := by
  rw [eval, val_bc, MvPolynomial.eval_map]

theorem map_eval (p : Poly ι R) (f : R →+* S) (x : ι → R) :
    f (p.eval x) = (p.bc f).eval (fun i => f (x i)) := by
  rw [eval_bc]
  exact MvPolynomial.eval₂_comp f x p.val

theorem map_eval_bc (p : Poly ι R) {a : R →+* S} {b : R →+* T} (f : S →+* T)
    (h : f.comp a = b) (x : ι → S) :
    f ((p.bc a).eval x) = (p.bc b).eval (fun i => f (x i)) := by rw [map_eval, bc_bc, h]

abbrev degree (p : Poly ι R) : ℕ := p.val.totalDegree

theorem degree_bc_le (p : Poly ι R) (f : R →+* S) :
    (p.bc f).degree ≤ p.degree := by
  rw [degree, val_bc]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p.val)

theorem degree_bc (p : Poly ι R) {f : R →+* S} (hf : Function.Injective f) :
    (p.bc f).degree = p.degree := by
  unfold degree MvPolynomial.totalDegree
  rw [val_bc, MvPolynomial.support_map_of_injective _ hf]

/-- Coefficients including zero if realized. -/
def coefficients (p : Poly ι R) : Finset R :=
  (show (Set.range p.coeff).Finite from Finsupp.finite_range
    (Finsupp.ofSupportFinite _ p.finite)).toFinset

theorem coeff_mem (p : Poly ι R) (m : ι →₀ ℕ) : p.coeff m ∈ p.coefficients :=
  (Set.Finite.mem_toFinset _).mpr ⟨m,rfl⟩

theorem descend (p : Poly ι S) {f : R →+* S} (hf : Function.Injective f)
    (h : ∀ x ∈ p.coefficients, x ∈ Set.range f) :
    ∃ q : Poly ι R, q.bc f = p := by
  choose c hc using fun m => h _ (p.coeff_mem m)
  refine ⟨⟨c, p.finite.subset ?_⟩, ?_⟩
  · intro m hm hzero
    apply hm
    apply hf
    rw [hc, hzero, map_zero]
  · ext m; exact hc m

end Poly
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
