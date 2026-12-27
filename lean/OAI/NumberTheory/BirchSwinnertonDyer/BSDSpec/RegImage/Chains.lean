module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Slat

/-!
Bar chains, functoriality, and projection interface.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Slat

variable {G H I : Type}

/-! ### Chains before right coinvariants -/

def one (s : Slat G) : Chain G := Finsupp.single s 1

theorem expand (x : Chain G) :
    x = ∑ s ∈ x.support, x s • one s := by
  simpa [one, Finsupp.smul_single, Finsupp.sum] using (Finsupp.sum_single x).symm

theorem by_support {S : Set (Slat G)} {x : Chain G}
    {T : Type*} [AddCommMonoid T] [Module ℚ T] {A : Submodule ℚ T} (φ : Chain G →ₗ[ℚ] T)
    (hx : x ∈ Finsupp.supported ℚ ℚ S)
    (h : ∀ s ∈ S, φ (one s) ∈ A) : φ x ∈ A := by
  rw [expand x, map_sum]
  simp only [map_smul]
  exact A.sum_mem fun s hs => A.smul_mem _ (h s ((Finsupp.mem_supported _ _).mp hx hs))

def Degree (G : Type) (d : ℕ) : Submodule ℚ (Chain G) :=
  Finsupp.supported ℚ ℚ {s | s.len = d}

def send (f : G → H) : Chain G →ₗ[ℚ] Chain H :=
  Finsupp.lmapDomain ℚ ℚ (map f)

theorem send_one (f : G → H) (s : Slat G) :
    send f (one s) = one (s.map f) :=
  Finsupp.mapDomain_single

def ofIntegral : (Slat G →₀ ℤ) →ₗ[ℤ] Chain G :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)

theorem ofIntegral_apply (x : Slat G →₀ ℤ) (s : Slat G) : ofIntegral x s = x s := rfl

theorem ofIntegral_single (s : Slat G) (n : ℤ) :
    ofIntegral (Finsupp.single s n) = (n : ℚ) • one s := by
  simp only [one, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.mapRange_single (hf := Int.cast_zero ..)

theorem ofIntegral_mapDomain (x : Slat G →₀ ℤ) (f : Slat G → Slat H) :
    ofIntegral (x.mapDomain f) = (ofIntegral x).mapDomain f :=
  (Finsupp.mapDomain_mapRange f x Int.cast (Int.cast_zero ..) Int.cast_add).symm

def raw : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.linearCombination ℚ (fun s => ofIntegral s.bord)

theorem raw_one (s : Slat G) : raw (one s) = ofIntegral s.bord := by
  rw [raw, one, Finsupp.linearCombination_single, one_smul]

theorem raw_ofIntegral (x : Slat G →₀ ℤ) :
    raw (ofIntegral x) = ofIntegral (Finsupp.linearCombination ℤ bord x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s n =>
    rw [ofIntegral_single, map_smul, raw_one, Finsupp.linearCombination_single,
      map_smul, Int.cast_smul_eq_zsmul]

variable {d : ℕ}

theorem send_id (x : Chain G) : send id x = x := by
  rw [expand x]
  simp only [map_sum, map_smul, send_one, map_id]

theorem send_send (g : H → I) (f : G → H) (x : Chain G) :
    send g (send f x) = send (g ∘ f) x := by
  rw [expand x]
  simp only [map_sum, map_smul, send_one, map_map]

theorem send_degree (f : G → H) {x : Chain G} (hx : x ∈ Degree G d) :
    send f x ∈ Degree H d :=
  by_support _ hx fun s (hs : s.len = d) => by
    rw [send_one]
    exact Finsupp.single_mem_supported _ _ ((len_map ..).trans hs)

theorem raw_degree {x : Chain G} (hx : x ∈ Degree G d) :
    raw x ∈ Degree G (d-1) :=
  by_support _ hx fun s (hs : s.len = d) => by
    rw [raw_one]
    refine (Finsupp.mem_supported _ _).mpr fun t ht => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ofIntegral_apply, Int.cast_ne_zero] at ht
    have := len_bord ht
    change t.len = d - 1
    omega

theorem raw_zero {x : Chain G} (hx : x ∈ Degree G 0) : raw x = 0 := by
  rw [expand x, map_sum]
  exact Finset.sum_eq_zero fun s hs => by
    have hs' : s.len = 0 := (Finsupp.mem_supported _ _).mp hx hs
    rw [map_smul, raw_one]
    cases s with
    | tip v => simp [bord]
    | add v t => contradiction

theorem raw_raw (x : Chain G) : raw (raw x) = 0 := by
  rw [expand x]
  simp only [map_sum, map_smul, raw_one, raw_ofIntegral, bord_bord, map_zero, smul_zero,
    Finset.sum_const_zero]

theorem raw_send (f : G → H) (x : Chain G) :
    raw (send f x) = send f (raw x) := by
  rw [expand x]
  simp only [map_sum, map_smul, send_one, raw_one, bord_map, ofIntegral_mapDomain]
  rfl

/-! ### Coinvariants -/

variable [Group G] [Group H] [Group I]

/-- Right coinvariants, via core representatives. -/
def N : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.lmapDomain ℚ ℚ core

theorem N_one (s : Slat G) : N (one s) = one s.core := Finsupp.mapDomain_single

theorem N_send (x : Chain G) (a : G) :
    N (send (· * a) x) = N x := by
  rw [expand x]
  simp only [map_sum, map_smul, send_one, N_one, show map (· * a) = tag a from rfl, core_tag]

theorem N_graded {x : Chain G} (hx : x ∈ Degree G d) :
    N x ∈ Graded G d :=
  by_support _ hx fun s (hs : s.len = d) => by
    rw [N_one]
    exact Finsupp.single_mem_supported _ _ ⟨(len_core ..).trans hs, head_core ..⟩

theorem N_eq {x : Chain G} (hx : x ∈ Graded G d) : N x = x := by
  rw [expand x, map_sum]
  exact Finset.sum_congr rfl fun s hs => by
    rw [map_smul, N_one, core_of_head ((Finsupp.mem_supported _ _).mp hx hs).2]

theorem graded_le : Graded G d ≤ Degree G d :=
  Finsupp.supported_mono fun _ h => h.1

/-- Equivariant maps respect coinvariants. -/
theorem through_N (φ : Chain G →ₗ[ℚ] Chain H)
    (hφ : ∀ a : G, ∃ b : H, ∀ x, φ (send (· * a) x) = send (· * b) (φ x)) (x : Chain G) :
    N (φ (N x)) = N (φ x) := by
  rw [expand x]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨b, hb⟩ := hφ s.head⁻¹
  rw [N_one, core, tag, ← send_one, hb, N_send]

theorem bd_one (s : Slat G) : bd (one s) = ofIntegral s.delta := by
  rw [bd, one, Finsupp.linearCombination_single, one_smul]
  rfl

theorem bd_eq (x : Chain G) : bd x = N (raw x) := by
  rw [expand x]
  simp only [map_sum, map_smul, bd_one, delta, ofIntegral_mapDomain, raw_one]
  rfl

theorem bd_N (x : Chain G) : bd (N x) = bd x := by
  rw [bd_eq, bd_eq]
  exact through_N raw (fun a => ⟨a, raw_send (· * a)⟩) x

theorem bd_bd (x : Chain G) : bd (bd x) = 0 := by
  rw [bd_eq x, bd_N, bd_eq, raw_raw, map_zero]

theorem bd_graded {x : Chain G} (hx : x ∈ Graded G (d+1)) :
    bd x ∈ Graded G d := by
  rw [bd_eq]
  exact N_graded (raw_degree (graded_le hx))

theorem push_one (f : G →* H) (s : Slat G) :
    push f (one s) = one (s.map f) := send_one f s

theorem push_id (x : Chain G) : push (.id G) x = x := send_id x

theorem push_push (g : H →* I) (f : G →* H) (x : Chain G) :
    push g (push f x) = push (g.comp f) x := send_send g f x

theorem push_graded (f : G →* H) {x : Chain G} (hx : x ∈ Graded G d) :
    push f x ∈ Graded H d :=
  by_support _ hx fun s hs => by
    rw [push_one]
    exact Finsupp.single_mem_supported _ _ ⟨(len_map ..).trans hs.1,
      by rw [head_map, hs.2, map_one]⟩

theorem raw_push (f : G →* H) (x : Chain G) :
    raw (push f x) = push f (raw x) := raw_send f x

theorem N_push (f : G →* H) (x : Chain G) :
    N (push f x) = push f (N x) := by
  rw [expand x]
  simp only [map_sum, map_smul, push_one, N_one, map_core]

theorem bd_push (f : G →* H) (x : Chain G) :
    bd (push f x) = push f (bd x) := by
  rw [bd_eq, raw_push, N_push, ← bd_eq]

theorem boundary_le : Boundary G d ≤ Cycle G d := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨bd_graded hx, bd_bd x⟩

theorem push_cycle (f : G →* H) {x : Chain G} (hx : x ∈ Cycle G d) :
    push f x ∈ Cycle H d :=
  ⟨push_graded f hx.1, LinearMap.mem_ker.mpr <|
    by rw [bd_push, LinearMap.mem_ker.mp hx.2, map_zero]⟩

theorem push_boundary (f : G →* H) {x : Chain G} (hx : x ∈ Boundary G d) :
    push f x ∈ Boundary H d := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨push f y, push_graded f hy, bd_push f y⟩

def diag (G : Type) [Group G] : G →* G × G :=
  (MonoidHom.id G).prod (.id G)

theorem mem_primitive {x : Chain G} :
    x ∈ Primitive G d ↔ x ∈ Cycle G d ∧
      push (diag G) x - push (MonoidHom.inl G G) x - push (MonoidHom.inr G G) x ∈
        Boundary (G × G) d := Iff.rfl

theorem push_primitive (f : G →* H) {x : Chain G} (hx : x ∈ Primitive G d) :
    push f x ∈ Primitive H d := by
  rw [mem_primitive] at *
  refine ⟨push_cycle f hx.1, ?_⟩
  let g := f.prodMap f
  have l : g.comp (MonoidHom.inl G G) = (MonoidHom.inl H H).comp f :=
    MonoidHom.ext fun _ => Prod.ext rfl (map_one f)
  have r : g.comp (MonoidHom.inr G G) = (MonoidHom.inr H H).comp f :=
    MonoidHom.ext fun _ => Prod.ext (map_one f) rfl
  have h := push_boundary g hx.2
  simp only [map_sub, push_push, l, r] at h
  simp only [push_push]
  exact h

variable (d)

def pushCycle (f : G →* H) : Cycle G d →ₗ[ℚ] Cycle H d :=
  (push f).restrict fun _ => push_cycle f

theorem coe_pushCycle (f : G →* H) (x : Cycle G d) :
    (pushCycle d f x : Chain H) = push f x := rfl

def pushBoundary (f : G →* H) : Boundary G d →ₗ[ℚ] Boundary H d :=
  (push f).restrict fun _ => push_boundary f

theorem coe_pushBoundary (f : G →* H) (x : Boundary G d) :
    (pushBoundary d f x : Chain H) = push f x := rfl

def pushPrimitive (f : G →* H) : Primitive G d →ₗ[ℚ] Primitive H d :=
  (push f).restrict fun _ => push_primitive f

theorem coe_pushPrimitive (f : G →* H) (x : Primitive G d) :
    (pushPrimitive d f x : Chain H) = push f x := rfl

def primitiveCycle : Primitive G d →ₗ[ℚ] Cycle G d :=
  Submodule.inclusion inf_le_left

end Slat

open Slat

universe u

variable {R : Type} [CommRing R] {d : ℕ}

/-- For the projection theorem, a compatible family of tests on finite-rank
cycles: stable under padding, linear under block doubling, and of pure Adams
weight on primitive inputs. -/
structure Detector (M : RationalK R d) (m : ℕ) (T : Type u) [AddCommGroup T] [Module ℚ T] where
  eval (r : ℕ) : Cycle (SquareGL R r) d →ₗ[ℚ] T
  boundary {r : ℕ} (z : Cycle (SquareGL R r) d) : z.val ∈ Boundary _ d → eval r z = 0
  pad {r s : ℕ} (h : r ≤ s) (z : Cycle (SquareGL R r) d) :
    eval s (pushCycle d (M.pad h) z) = eval r z
  double {r : ℕ} (z : Cycle (SquareGL R r) d) :
    eval _ (pushCycle d (SquareGL.twice R r) z) = (2 : ℚ) • eval r z
  adams {r : ℕ} (z : Cycle (SquareGL R r) d) : z.val ∈ Primitive _ d →
    eval _ (pushCycle d (M.tensor r) z) - (2 : ℚ) • eval _ (pushCycle d (M.wedge r) z) =
      ((2 : ℚ) ^ m) • eval r z

/-- Projection of finite-rank cycles to K-theory in a given weight,
compatible with all detectors. -/
structure Projection (M : RationalK R d) (m : ℕ) where
  proj (r : ℕ) : Cycle (SquareGL R r) d → M.motivic m
  universal (T : Type u) [AddCommGroup T] [Module ℚ T] (D : Detector M m T) :
    ∃ f : M.K →ₗ[ℚ] T,
      (∀ r β, f (M.cls r β) = D.eval r (primitiveCycle d β)) ∧
      (∀ r z, f (proj r z) = D.eval r z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
