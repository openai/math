module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.Raw

/-!
# Reciprocity passes through the patch

First pass the finite result to a finite-ring tour by Tracks lemmas,
then to the case of finite module over an arbitrary tight base. To
transfer to arbitrary coefficients we restrict to finitely generated
stages and test the pairing in finite quotients of a finitely generated
target.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
namespace RecImpl

open Nat (Primes)
open Common Filter
open GW.CountImpl

variable {R ι : Type} [CommRing R] [TopologicalSpace R] [Tight R]
  [Fintype ι] [DecidableEq ι] {p : Primes} [Algebra ℤ_[p] R]
  {S : Finset Tape} {ρ : RepMat G ι R} {q r : Tape}
  {X Y : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  {x : G → ι → X} {y : G → ι → Y}

structure Setup (p : Primes) [Algebra ℤ_[p] R]
    (S : Finset Tape) (ρ : RepMat G ι R) (q r : Tape)
    (x : G → ι → X) (y : G → ι → Y) : Prop where
  h : Tour p S ρ
  hx : Primal S ρ x
  hy : North p S (twin p ρ) y
  hl : ∀ s ∈ S, s ≠ tape p → s ≠ q → s ≠ r →
      (∃ v, Spur ρ x s v) ∨ ∃ v, Spur (Patch.twin p ρ) y s v
  hb : ∀ s, s = q ∨ s = r →
      s ∈ S ∧ Returning p s ∧
      (∀ g, Inertia s g → ρ g = 1) ∧ ρ (frob s) = 1 ∧
      ∀ g, Inertia s g → y g = 0

variable (d : Setup p S ρ q r x y)

include d in
lemma Setup.map
    {A X' Y' : Type} [CommRing A] [TopologicalSpace A] [Tight A] [Algebra ℤ_[p] A]
    [AddCommGroup X'] [Module A X'] [AddCommGroup Y'] [Module A Y']
    {φ : R →+* A} (f : X →ₛₗ[φ] X') (g : Y →ₛₗ[φ] Y') :
    Setup p S (pushM φ ρ) q r (fun i => f ∘ x i) (fun i => g ∘ y i) where
  h := d.h.push φ
  hx := d.hx.mapₛₗ f
  hy := by rw [← pushM_twin]; exact d.hy.mapₛₗ g
  hl s hs hp hq hr := by
    rcases d.hl s hs hp hq hr with ⟨_, e⟩ | ⟨_, e⟩
    · exact .inl ⟨_, e.mapₛₗ f⟩
    · rw [← pushM_twin]; exact .inr ⟨_, e.mapₛₗ g⟩
  hb s hs := by
    obtain ⟨hm, hv, hi, hf, hz⟩ := d.hb s hs
    have one i (hi : ρ i = 1) : pushM φ ρ i = 1 := by
      rw [pushM_apply, hi]; exact φ.mapMatrix.map_one
    refine ⟨hm, hv, fun i h => one i (hi i h), one _ hf, fun i h => ?_⟩
    rw [hz i h]
    exact funext fun _ => map_zero g

section
variable {M : Type} [AddCommGroup M] [m : Module R M] [Finite M]
  {a : G → ι → CharacterModule M} {b : G → ι → M} (h : Setup p S ρ q r a b)
include h

lemma finite_finite [Finite R] :
    dot M (a (tau p q)) (b (frob q)) = 0 ↔
    dot M (a (tau p r)) (b (frob r)) = 0 := by
  have := finite_chars M
  obtain ⟨k, hk⟩ := GW.pow_zero (R := R) p
  obtain ⟨σ, t, -⟩ := h.h.light.exists_tracks
  obtain ⟨x, u, -⟩ := h.hx.smallThin
  obtain ⟨y, v, -⟩ := h.hy.smallThin
  have t' := t.twin p
  have loc : ∀ᶠ n in haze, ∀ s ∈ S, s ≠ tape p → s ≠ q → s ≠ r →
      (∃ w, GW.Witness (σ n) (x n) (s n) w) ∨
      ∃ w, GW.Witness (GW.twin p (σ n)) (y n) (s n) w := by
    rw [eventually_all_finset]
    intro s hs
    simp only [eventually_imp_distrib_left]
    intro hp hq hr
    rcases h.hl s hs hp hq hr with ⟨_, e⟩ | ⟨_, e⟩
    · exact ((t.witness_iff u).mp e).mono fun _ e => .inl ⟨_, e⟩
    · exact ((t'.witness_iff v).mp e).mono fun _ e => .inr ⟨_, e⟩
  have here s (hs : s = q ∨ s = r) : ∀ᶠ n in haze,
      s n ∈ slice S n ∧ s n ≠ p ∧ (s n).val ≡ 1 [MOD p.val ^ k] ∧
      (∀ g ∈ (ratPlace (s n)).inertia, σ n g = 1) ∧
      σ n (ratPlace (s n)).arithFrob = 1 ∧
      ∀ g ∈ (ratPlace (s n)).inertia, y n g = 0 := by
    obtain ⟨hm, hret, hi, hf, hz⟩ := h.hb s hs
    rw [eventually_and, eventually_and, eventually_and, eventually_and, eventually_and]
    exact ⟨Eventually.of_forall (apply_mem_slice hm), hret.moving.apart p, hret.modEq_one k,
      (t.inertia_iff s (· = 1)).mp hi, (t.eq (frob s) _).mp hf, (v.inertia_iff s (· = 0)).mp hz⟩
  apply (eventually_const (f := haze)).mp
  filter_upwards [loc, here q (.inl rfl), here r (.inr rfl),
      h.h.tracks_ready t, (t.primal_iff u).mp h.hx, (t'.north_iff v).mp h.hy,
      u (tau p q), u (tau p r), v (frob q), v (frob r)] with
      n hl hq hr ready hx hy xq xr yq yr
  rw [← xq, ← xr, ← yq, ← yr]
  refine GW.raw_recip (q := q n) (r := r n) (mem_slice_of_tape h.h.valid.mem n)
    ready hk hx hy ?_ (by rintro _ (rfl|rfl) <;> assumption)
  intro s hs hp eq er
  obtain ⟨s, hs', rfl⟩ := mem_slice.mp hs
  exact hl s hs' (by rintro rfl; exact hp rfl) (by rintro rfl; exact eq rfl)
    (by rintro rfl; exact er rfl)

lemma finite_result :
    dot M (a (tau p q)) (b (frob q)) = 0 ↔
    dot M (a (tau p r)) (b (frob r)) = 0 := by
  obtain ⟨A, _, _, _, _, _, _, φ, -, hm⟩ := finite_base p R M
  subst m
  let := Module.compHom M φ
  let f : CharacterModule M →ₛₗ[φ] CharacterModule M :=
    { AddMonoidHom.id _ with map_smul' := fun _ _ => rfl }
  let g : M →ₛₗ[φ] M := { AddMonoidHom.id _ with map_smul' := fun _ _ => rfl }
  exact finite_finite (h.map f g)

end

include d in
lemma Setup.test (Z : Type) [AddCommGroup Z] [Module R Z] [Module.Finite R Z]
    [Module.Finite R X] (P : Y →ₗ[R] X →ₗ[R] Z) :
    ∑ i, P (y (frob q) i) (x (tau p q) i) = 0 ↔
    ∑ i, P (y (frob r) i) (x (tau p r) i) = 0 := by
  have check (z : Z) : z = 0 ↔
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M]
      (f : Z →ₗ[R] M) (c : CharacterModule M), c (f z) = 0 :=
    ⟨by rintro rfl; intros; rw [map_zero, map_zero],
     fun h => Tight.separate R Z fun f =>
       CharacterModule.eq_zero_of_character_apply (h _ f)⟩
  rw [check, check (∑ i, P (y (frob r) i) (x (tau p r) i))]
  refine forall_congr' fun M => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun f => forall_congr' fun c => ?_
  simp_rw [map_sum]
  have : Finite (X →ₗ[R] M) := by
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := X)
    exact Finite.of_injective (fun g : X →ₗ[R] M => g ∘ v)
      (fun _ _ h => LinearMap.ext_on hv (by rintro _ ⟨i, rfl⟩; exact congrFun h i))
  let L : X →ₗ[R] CharacterModule (X →ₗ[R] M) :=
    { toFun := fun x => AddMonoidHom.mk' (fun g => c (g x)) (fun _ _ => map_add c _ _)
      map_add' := by
        intro a b
        ext g
        change c (g (a+b)) = c _ + c _
        rw [map_add, map_add]
      map_smul' := by
        intro r a
        ext g
        change c (g (r • a)) = c (r • g a)
        rw [map_smul] }
  exact finite_result (d.map L (P.compr₂ f))

omit [TopologicalSpace R] [Tight R] in
lemma capture (S : Finset Tape) (ρ : RepMat G ι R) (x : G → ι → X) :
    ∃ Z : Set X, Z.Finite ∧
      ∀ D : Submodule R X, Z ⊆ D → ∀ x' : G → ι → D,
      (fun g => D.subtype ∘ x' g) = x →
      ∀ s ∈ S, (∃ v, Spur ρ x s v) → ∃ v, Spur ρ x' s v := by
  let J := {s : ↥S // ∃ v, Spur ρ x s.val v}
  choose w hw using fun s : J => s.prop
  refine ⟨_, Set.finite_range (fun t : J × ι => w t.1 t.2), ?_⟩
  intro D hD x' e s hs he
  let j : J := ⟨⟨s, hs⟩, he⟩
  refine ⟨fun i => ⟨w j i, hD ⟨(j, i), rfl⟩⟩, Spur.of_map D.subtype_injective ?_⟩
  rw [e]
  exact hw j

public lemma reciprocity {k : Type} [CommRing k] [Algebra R k]
    {x y : G → ι → k} (h : Tour p S ρ)
    (hx : Primal S ρ x) (hy : North p S (Patch.twin p ρ) y)
    (hl : ∀ s ∈ S, s ≠ tape p → s ≠ q → s ≠ r →
      (∃ v, Spur ρ x s v) ∨ ∃ v, Spur (Patch.twin p ρ) y s v)
    (hb : ∀ s, s = q ∨ s = r →
      s ∈ S ∧ Returning p s ∧
      (∀ g, Inertia s g → ρ g = 1) ∧ ρ (frob s) = 1 ∧
      ∀ g, Inertia s g → y g = 0) :
    y (frob q) ⬝ᵥ x (tau p q) = 0 ↔ y (frob r) ⬝ᵥ x (tau p r) = 0 := by
  obtain ⟨_, fx, cx⟩ := capture S ρ x
  obtain ⟨_, fy, cy⟩ := capture S (twin p ρ) y
  obtain ⟨D, hD, iD, u, hu, rfl⟩ := hx.stage fx
  obtain ⟨E, hE, iE, v, hv, rfl⟩ := hy.stage fy
  have setup : Setup p S ρ q r u v := by
    refine ⟨h, hu, hv, ?_, ?_⟩
    · intro s hs hp hq hr
      exact (hl s hs hp hq hr).imp (cx D iD u rfl s hs) (cy E iE v rfl s hs)
    · intro s e
      obtain ⟨a, b, c, d, f⟩ := hb s e
      exact ⟨a, b, c, d, fun g hg => funext fun i => Subtype.ext (congrFun (f g hg) i)⟩
  let Z := E * D
  have := Module.Finite.iff_fg.mpr hD
  have : Module.Finite R Z := Module.Finite.iff_fg.mpr (hE.mul hD)
  let P : E →ₗ[R] D →ₗ[R] Z :=
    { toFun := fun y => (((LinearMap.mul R k) y.val).comp D.subtype).codRestrict Z
        (fun x => Submodule.mul_mem_mul y.prop x.prop)
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (add_mul ..)
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (smul_mul_assoc ..) }
  have dot_zero (a : ι → D) (b : ι → E) :
      (E.subtype ∘ b) ⬝ᵥ (D.subtype ∘ a) = 0 ↔ ∑ i, P (b i) (a i) = 0 := by
    rw [← map_eq_zero_iff _ Z.subtype_injective, map_sum]
    rfl
  rw [dot_zero, dot_zero]
  exact setup.test Z P

end RecImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
