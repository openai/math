module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Spectral.Functional
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Homology
public import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Stable primitives and polynomial representations

Each finite-rank primitive acts like a tangent vector on polynomial
representations: send a representation to the induced stable primitive.
This depends linearly on characters by semisimplicity over ℚ and
additivity under direct sums by primitivity. The character calculus
gives an Adams operation on the stable group and controls its spectrum.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Stable

open Slat

variable (R : Type) [CommRing R] (d : ℕ)

abbrev Stage (n : ℕ) : Type := Prim (SquareGL R n) d

def system (n m : ℕ) (h : n ≤ m) :
    Stage R d n →ₗ[ℚ] Stage R d m :=
  pfwd d (SquareGL.pad R h)

def K : Type := Module.DirectLimit (Stage R d) (system R d)

instance : AddCommGroup (K R d) :=
  @Module.DirectLimit.addCommGroup ℚ _ ℕ _ _ (Stage R d)
    (fun n => inferInstanceAs (AddCommGroup (Stage R d n))) _ (system R d)
instance : Module ℚ (K R d) := Module.DirectLimit.module (Stage R d) (system R d)

instance : DirectedSystem (Stage R d) (fun i j h => system R d i j h) where
  map_self _ x := by rw [system, SquareGL.pad_refl, pfwd_id]
  map_map _ _ _ _ _ x := by simp only [system, pfwd_pfwd, SquareGL.pad_comp_pad]

variable {R d} {n m k : ℕ}

def ι (n : ℕ) : Stage R d n →ₗ[ℚ] K R d :=
  Module.DirectLimit.of ℚ ℕ (Stage R d) (system R d) n

theorem compat (h : n ≤ m) (x : Stage R d n) :
    ι m (pfwd d (SquareGL.pad R h) x) = ι n x :=
  Module.DirectLimit.of_f (f := system R d) (hij := h) (x := x)

theorem ker (x : Stage R d n) :
    ι n x = 0 ↔ ∃ (m : ℕ) (h : n ≤ m), pfwd d (SquareGL.pad R h) x = 0 := by
  refine ⟨fun h => Module.DirectLimit.of.zero_exact h, ?_⟩
  rintro ⟨m, h, e⟩
  rw [← compat h, e, map_zero]

theorem cover (r : ℕ) (z : K R d) :
    ∃ n, r ≤ n ∧ ∃ x, ι n x = z := by
  obtain ⟨n,x,rfl⟩ := Module.DirectLimit.exists_of z
  exact ⟨max r n, le_max_left .., _, compat (le_max_right ..) x⟩

theorem lift {T : Type*} [AddCommMonoid T] [Module ℚ T]
    (g : ∀ n, Stage R d n →ₗ[ℚ] T)
    (h : ∀ n m (hn : n ≤ m) x, g m (pfwd d (SquareGL.pad R hn) x) = g n x) :
    ∃ f : K R d →ₗ[ℚ] T, ∀ n x, f (ι n x) = g n x :=
  ⟨Module.DirectLimit.lift ℚ ℕ (Stage R d) (system R d) g h, fun _ x => Module.DirectLimit.lift_of g h x⟩

open PolyRep

def test (ρ : PolyRep n m) : Stage R d n →ₗ[ℚ] K R d :=
  ι m ∘ₗ pfwd d (ρ.gl R)

theorem test_comp (σ : PolyRep m k) (ρ : PolyRep n m) (x : Stage R d n) :
    test (σ.comp ρ) x = test σ (pfwd d (ρ.gl R) x) := by
  simp only [test, LinearMap.comp_apply, pfwd_pfwd, gl_comp]

theorem test_std (x : Stage R d n) :
    test (std n) x = ι n x := by
  rw [test, LinearMap.comp_apply, gl_std, pfwd_id]

variable [Algebra ℚ R]

theorem test_char {ρ : PolyRep n m} {σ : PolyRep n k} (h : ρ.char = σ.char) (x : Stage R d n) :
    test ρ x = test σ x := by
  have := congrFun h 1
  rw [char_one, char_one, Nat.cast_inj] at this
  subst k
  obtain ⟨b, hb⟩ := conjugate R h
  exact congrArg (ι m) (Subtype.ext (DFunLike.congr_fun (fwd_conj _ _ b hb) x.val))

omit [Algebra ℚ R] in
private theorem test_pair {l : ℕ}
    (op : PolyRep n m → PolyRep n k → PolyRep n l)
    (p : SquareGL R m × SquareGL R k →* SquareGL R l)
    (h : ∀ ρ σ g, (op ρ σ).gl R g = p (ρ.gl R g, σ.gl R g))
    (ρ : PolyRep n m) (σ : PolyRep n k) (x : Stage R d n) :
    test (op ρ σ) x =
      test (op ρ (PolyRep.const n k)) x + test (op (PolyRep.const n m) σ) x := by
  let f := p.comp ((ρ.gl R).prodMap (σ.gl R))
  have he : (op ρ σ).gl R = f.comp (diag _) :=
    MonoidHom.ext fun g => h ρ σ g
  have hl : (op ρ (PolyRep.const n k)).gl R = f.comp (MonoidHom.inl _ _) :=
    MonoidHom.ext fun g => by simp [h, gl_const, f]
  have hr : (op (PolyRep.const n m) σ).gl R = f.comp (MonoidHom.inr _ _) :=
    MonoidHom.ext fun g => by simp [h, gl_const, f]
  simp only [test, he, hl, hr, LinearMap.comp_apply, pfwd_pair, map_add]

private theorem test_pad (ρ : PolyRep n m) (σ : PolyRep n k) (h : m ≤ k)
    (e : ∀ g, σ.char g = ρ.char g + ((k:ℚ)-m)) (x : Stage R d n) :
    test σ x = test ρ x := by
  have he : σ.char = ((pad h).comp ρ).char :=
    funext fun g => by rw [e, char_comp, char_pad]; rfl
  rw [test_char he, test_comp, test, LinearMap.comp_apply, gl_pad, compat]
  rfl

theorem test_sum (ρ : PolyRep n m) (σ : PolyRep n k) (x : Stage R d n) :
    test (ρ.sum σ) x = test ρ x + test σ x := by
  rw [test_pair PolyRep.sum (SquareGL.block R m k) (fun _ _ _ => gl_sum ..)]
  exact congrArg₂ (· + ·)
    (test_pad _ _ (Nat.le_add_right m k)
      (fun g => by rw [char_sum, char_const, Pi.add_apply, Nat.cast_add, add_sub_cancel_left]) x)
    (test_pad _ _ (Nat.le_add_left k m)
      (fun g => by rw [char_sum, char_const, Pi.add_apply, Nat.cast_add, add_sub_cancel_right, add_comm]) x)

private theorem extend {A B : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (S : Set (A × B)) (nonempty : S.Nonempty)
    (closed : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (graph : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2) :
    ∃ E : A →ₗ[ℚ] B, ∀ u ∈ S, E u.1 = u.2 := by
  obtain ⟨x, hx⟩ := nonempty
  let H : AddSubgroup (A × B) := {
    carrier := {z | ∃ u ∈ S, ∃ v ∈ S, u - v = z}
    zero_mem' := ⟨x,hx,x,hx,sub_self x⟩
    add_mem' := by
      rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨a,ha,b,hb,rfl⟩
      exact ⟨_, closed _ hu _ ha, _, closed _ hv _ hb, add_sub_add_comm ..⟩
    neg_mem' := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      exact ⟨v,hv,u,hu,(neg_sub ..).symm⟩ }
  let f := H.subtype.toIntLinearMap
  let p := LinearMap.fst ℤ A B ∘ₗ f
  have hinj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, u,hu,v,hv,rfl⟩ h
    have e : u.1 = v.1 := sub_eq_zero.mp h
    exact Subtype.ext (sub_eq_zero.mpr (Prod.ext e (graph u hu v hv e)))
  let : DivisibleBy B ℤ :=
    { div := fun a n => (n:ℚ)⁻¹ • a
      div_zero := by simp
      div_cancel := fun {n} a hn => by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀]
        exact_mod_cast hn }
  have := (Module.Baer.of_divisible B).injective
  obtain ⟨E, hE⟩ := Module.Injective.out p hinj (LinearMap.snd ℤ A B ∘ₗ f)
  refine ⟨{ E with map_smul' := map_rat_smul E }, ?_⟩
  exact fun u hu => hE ⟨u, _, closed u hu x hx, x, hx, add_sub_cancel_right ..⟩

def Linearizes (x : Stage R d n) (E : Fun n →ₗ[ℚ] K R d) : Prop :=
  ∀ {m} (ρ : PolyRep n m), E ρ.char = test ρ x

theorem linearize (x : Stage R d n) : ∃ E, Linearizes x E := by
  let S : Set (Fun n × K R d) :=
    {u | ∃ m, ∃ ρ : PolyRep n m, u = (ρ.char, test ρ x)}
  have h₁ : S.Nonempty := ⟨_, n, std n, rfl⟩
  have h₂ : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro _ ⟨_,ρ,rfl⟩ _ ⟨_,σ,rfl⟩
    exact ⟨_, ρ.sum σ, by rw [char_sum, test_sum]; rfl⟩
  obtain ⟨E,hE⟩ := extend S h₁ h₂ (by
    rintro _ ⟨_,ρ,rfl⟩ _ ⟨_,σ,rfl⟩ h
    exact test_char h x)
  exact ⟨E, fun ρ => hE _ ⟨_,ρ,rfl⟩⟩

omit [Algebra ℚ R] in
theorem Linearizes.leib {x : Stage R d n} {E : Fun n →ₗ[ℚ] K R d}
    (h : Linearizes x E) (ρ : PolyRep n m) (σ : PolyRep n k) :
    E (ρ.char * σ.char) = (m : ℚ) • E σ.char + (k : ℚ) • E ρ.char := by
  have l : (ρ.prod (PolyRep.const n k)).char = (k:ℚ) • ρ.char := by
    rw [char_prod, char_const]
    funext g
    exact mul_comm _ _
  have r : ((PolyRep.const n m).prod σ).char = (m:ℚ) • σ.char := by
    rw [char_prod, char_const]; rfl
  rw [← char_prod, h, test_pair PolyRep.prod (kronGL R m k) (fun _ _ _ => gl_prod ..),
    ← h, ← h, l, r, map_smul, map_smul, add_comm]

def square (n : ℕ) : Stage R d n →ₗ[ℚ] K R d :=
  test (tensor n) - (2:ℚ) • test (wedge n)

omit [Algebra ℚ R] in
theorem Linearizes.adams {x : Stage R d n} {E : Fun n →ₗ[ℚ] K R d}
    (h : Linearizes x E) (ρ : PolyRep n m) :
    square m (pfwd d (ρ.gl R) x) = E (PolyRep.sq n ρ.char) := by
  rw [sq_char, map_sub, map_smul, h, h, test_comp, test_comp]
  rfl

theorem square_compat (h : n ≤ m) (x : Stage R d n) :
    square m (pfwd d (SquareGL.pad R h) x) = square n x := by
  obtain ⟨E, hE⟩ := linearize x
  have hc : E 1 = 0 := Spectral.e_one E hE.leib
  have hs : PolyRep.sq n (pad h).char =
      PolyRep.sq n (std n).char + ((m:ℚ)-n) • 1 := by
    funext g
    change (pad h).char (g*g) = _ + ((m:ℚ)-n) * 1
    rw [char_pad, mul_one]
    rfl
  rw [← gl_pad, hE.adams, hs, map_add, map_smul, hc, smul_zero, add_zero,
    ← hE.adams, gl_std, pfwd_id]


variable (R d)

theorem adams_exists :
    ∃ f : K R d →ₗ[ℚ] K R d, ∀ n x, f (ι n x) = square n x :=
  lift _ (fun _ _ => square_compat)

def adams : K R d →ₗ[ℚ] K R d := (adams_exists R d).choose

variable {R d}

theorem adams_ι (x : Stage R d n) :
    adams R d (ι n x) = square n x :=
  (adams_exists R d).choose_spec n x

theorem law (x : Stage R d n) :
    Spectral.Law (adams R d) n (ι n x) := by
  obtain ⟨E,hE⟩ := linearize x
  rw [← test_std, ← hE]
  exact Spectral.tangent E hE.leib fun ρ => by
    rw [hE, test, LinearMap.comp_apply, adams_ι, hE.adams]

end Stable
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
