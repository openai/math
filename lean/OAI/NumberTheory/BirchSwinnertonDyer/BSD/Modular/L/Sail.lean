module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Borel
public import Mathlib.Algebra.Module.Injective

/-!
# Splitting the peak equations

Over a ring, suppose the fixed-level module is injective for the
deck group. Fix a GL₂(𝔽) slot acting centrally trivially. If the
stencil translates detect vectors, then for any system of peak
coefficients the peak equations cut out a direct summand. A splitting
can be made equivariant for the other slots. In particular we can impose
many such peak conditions and retain divisibility.

Here deck group = quotient of a larger acting group by a low normal
subgroup; use trace-splitting from that subgroup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Module Auto
open Nat (Primes)

variable {q : Primes} {R H U : Type} [CommRing R] [AddCommGroup H] [Module R H] [Group U]
  (a : U →* End R H) (K : Subgroup U)

/-- Hypotheses on the bigger action, including cofreeness
(trace splitting). -/
structure Sail : Prop where
  baer : Baer R H
  normal : K.Normal
  low (g) : g ∈ K → a g = 1
  trace : ∃ (I : Type) (_ : Fintype I) (d : I → U) (f : End R H),
    Reps K ⊤ d ∧ ∀ x, ∑ i, a (d i) (f (a (d i)⁻¹ x)) = x

/-- Requirements for the slot. The bigger group projects onto the
finite group; `off` is its action away from this slot. -/
structure Oar (ρ : GL2 (ZMod q) →* End R H) where
  proj : U →* GL2 (ZMod q)
  off : U →* End R H
  factor (d) : a d = ρ (proj d) * off d
  comm (g d) : Commute (ρ g) (off d)
  center (d) : d ∈ K → ∃ b, proj d = GL2.scalar b
  low (d) : d ∈ K → off d = 1
  section' (g) : ∃ d, proj d = g ∧ off d = 1
  detect (x) : (∀ g, stamp ρ (ρ g x) = 0) → x = 0

variable {a K}

private lemma retract (ha : Sail a K) {W : Type} [AddCommGroup W] [Module R W]
    (b : U →* End R W) (i : H →ₗ[R] W)
    (hi : Function.Injective i) (hb : ∀ g x, i (a g x) = b g (i x)) :
    ∃ r : W →ₗ[R] H, (∀ x, r (i x) = x) ∧
      ∀ g y, (∀ k ∈ K, b k y = y) → a g (r y) = r (b g y) := by
  obtain ⟨I,_,d,f,hd,hf⟩ := ha.trace
  obtain ⟨t,ht⟩ := ha.baer.extension_property i hi f
  have he (x) : t (i x) = f x := LinearMap.congr_fun ht x
  refine ⟨∑ j, (a (d j)).comp (t.comp (b (d j)⁻¹)),fun x => ?_,fun g y low => ?_⟩
  · simp only [LinearMap.sum_apply,LinearMap.comp_apply,← hb,he]
    exact hf x
  · obtain ⟨e,h⟩ := hd.perm (b:=g) (by trivial)
    simp only [LinearMap.sum_apply,map_sum,LinearMap.comp_apply]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    have m : d j * ((d (e j))⁻¹ * g) ∈ K := by
      simpa [← mul_assoc] using ha.normal.conj_mem _ (h j) (d j)
    have ma : a g * a (d j) = a (d (e j)) := by
      nth_rw 1 [← map_mul, ← mul_inv_cancel_left (d (e j)) (g * d j)]
      rw [map_mul,ha.low _ (h j),mul_one]
    rw [← End.mul_apply,ma,← End.mul_apply (b _), ← map_mul]
    rw [← inv_mul_cancel_left (d j) ((d (e j))⁻¹ * g),map_mul,End.mul_apply,low _ m]

namespace Oar

variable {ρ : GL2 (ZMod q) →* End R H}

local notation "G" => GL2 (ZMod q)

private def wind (o : Oar a K ρ) : U →* End R (G → H) where
  toFun d :=
    { toFun := fun w g => o.off d (w (g * o.proj d))
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' := fun d e => LinearMap.ext fun _ => funext fun _ => by
    simp [mul_assoc]

variable (o : Oar a K ρ)

private lemma its (d : U) (x : H) (g : G) :
    stamp ρ (ρ g (a d x)) = o.off d (stamp ρ (ρ (g * o.proj d) x)) := by
  rw [stamp_apply,stamp_apply,stamp_map,o.factor]
  congr 1
  funext v
  rw [End.mul_apply, ← End.mul_apply (ρ g), ← End.mul_apply (ρ v),
    ← map_mul, ← map_mul,
    ← End.mul_apply, (o.comm ..).eq,
    End.mul_apply, map_mul _ v, End.mul_apply]

include o

/-- The injection x ↦ (g ↦ stamp(g x)) splits by deck injectivity.
The peak equations at x say image = (g ↦ f(g)•x).
This embedding projects y onto a peak vector by applying splitting
to (g ↦ f(g)•y), using song to recheck the equations. -/
theorem split {f : G → R} (ha : Sail a K) (hs : Song f) :
    ∃ e : End R H, (∀ x, Peak ρ f (e x)) ∧ (∀ x, Peak ρ f x → e x = x) ∧
      ∀ d, o.proj d = 1 → Commute (a d) e := by
  let i := LinearMap.pi (fun g => (stamp ρ).comp (ρ g))
  have hi : Function.Injective i := (injective_iff_map_eq_zero _).mpr
    fun x e => o.detect _ (fun g => congrFun e g)
  obtain ⟨r,hr,he⟩ := retract ha o.wind i hi (fun d x => funext (o.its d x))
  let t := LinearMap.pi (fun g => f g • (1 : End R H))
  have low (x) k (hk : k ∈ K) : o.wind k (t x) = t x := by
    funext g
    change o.off k (f (g * o.proj k) • x) = _
    obtain ⟨b,hb⟩ := o.center k hk
    rw [o.low k hk,hb,hs.scalar]; rfl
  refine ⟨r.comp t, fun x g => ?_, fun x hx => ?_, fun d hd => ?_⟩
  · have e (v) : ρ v (r (t x)) = r (fun a => f (a*v) • x) := by
      obtain ⟨d,rfl,h⟩ := o.section' v
      have ad : a d = ρ (o.proj d) := by rw [o.factor,h,mul_one]
      rw [← ad,he _ _ (low _)]
      congr 1
      funext g
      change o.off d (f (g * _) • x) = _
      rw [h]; rfl
    rw [LinearMap.comp_apply,stamp_apply]
    simp only [← End.mul_apply,← map_mul]
    simp only [e]
    rw [← stamp_map r (fun v a => f (a*(v*g)) • x), ← map_smul]
    congr 1
    funext a
    let ell : R →ₗ[R] H := LinearMap.toSpanSingleton R _ x
    change (LinearMap.proj a : (G → H) →ₗ[R] H) (stamp (fun v a => f (a * (v * g)) • x)) = f g • (f a • x)
    rw [stamp_map, ← mul_smul, ← hs.mix]
    change _ = ell (stamp (fun v => f (a*v*g)))
    rw [stamp_map ell]
    congr 1
    funext v
    rw [mul_assoc]
    rfl
  · have ee : t x = i x := funext fun g => (hx g).symm
    rw [LinearMap.comp_apply,ee,hr]
  · refine LinearMap.ext fun x => ?_
    change a d (r (t x)) = r (t (a d x))
    rw [he _ _ (low _),o.factor,hd,map_one,one_mul]
    congr 1
    funext g
    change o.off d (f (g * _) • x) = _
    rw [hd,mul_one,map_smul]
    rfl

end Oar

variable (ρ : GL2 (ZMod q) →* End R H)

def peakSpace (f : GL2 (ZMod q) → R) : Submodule R H where
  carrier := {x | Peak ρ f x}
  zero_mem' := fun _ => by simp
  add_mem' := fun h h' g => by rw [map_add,map_add,h g,h' g,smul_add]
  smul_mem' := fun c _ h g => by rw [map_smul,map_smul,h g,smul_comm c]

def borelSpace : Submodule R H where
  carrier := {x | Bfix ρ x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun h h' g hg => by rw [map_add,h g hg,h' g hg]
  smul_mem' := fun c _ h g hg => by rw [map_smul,h g hg]

variable {ρ} {f : GL2 (ZMod q) → R} {x : H}

lemma Peak.map (h : Peak ρ f x) (e : End R H) (he : ∀ g, Commute (ρ g) e) :
    Peak ρ f (e x) := by
  intro g
  rw [← map_smul, ← h g, stamp_apply,stamp_apply,stamp_map]
  congr 1
  funext v
  rw [← End.mul_apply (ρ g), (he g).eq,End.mul_apply,
    ← End.mul_apply (ρ v), (he v).eq,End.mul_apply]

lemma Bfix.map (h : Bfix ρ x) (e : End R H) (he : ∀ g, Commute (ρ g) e) :
    Bfix ρ (e x) :=
  fun g hg => by rw [← End.mul_apply,(he g).eq,End.mul_apply,h g hg]

lemma divide_peaks {ι : Type*} [Finite ι] {q : ι → Primes}
    {ρ : (i : ι) → GL2 (ZMod (q i)) →* End R H}
    {f : (i : ι) → GL2 (ZMod (q i)) → R}
    (hsplit : ∀ i, ∃ e : End R H, (∀ x, Peak (ρ i) (f i) (e x)) ∧
      (∀ x, Peak (ρ i) (f i) x → e x = x) ∧ ∀ j, j ≠ i → ∀ g, Commute (ρ j g) e)
    (hx : ∀ i, Peak (ρ i) (f i) x)
    (n : ℕ) (h : ∃ y, n • y = x) :
    ∃ y, n • y = x ∧ ∀ i, Peak (ρ i) (f i) y := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ y, n • y = x ∧ ∀ i ∈ s, Peak (ρ i) (f i) y by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using h
  | insert i s hi ih =>
    obtain ⟨y,hy,hys⟩ := ih
    obtain ⟨e,p,fixed,comm⟩ := hsplit i
    refine ⟨e y, by rw [← map_nsmul,hy,fixed x (hx _)], ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨p _,fun _ hj => (hys _ hj).map e (comm _ (ne_of_mem_of_not_mem hj hi))⟩

lemma impose {ι : Type*} [Finite ι] {K : Type} [Field K] [Module K H] {q : ι → Primes}
    (ρ : (i : ι) → GL2 (ZMod (q i)) →* End K H) (P : ι → Submodule K H)
    (find : ∀ i, ∀ x : H, x ≠ 0 → ∃ y ∈ orbit (ρ i) x, y ≠ 0 ∧ y ∈ P i)
    (cross : ∀ i j, j ≠ i → ∀ x ∈ P j, ∀ g, ρ i g x ∈ P j)
    (hx : x ≠ 0) :
    ∃ y : H, y ≠ 0 ∧ ∀ i, y ∈ P i := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ y : H, y ≠ 0 ∧ ∀ i ∈ s, y ∈ P i by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨x,hx,by simp⟩
  | insert i s hi ih =>
    obtain ⟨v,hv,h⟩ := ih
    obtain ⟨y,hy,ne,m⟩ := find i v hv
    simp only [Finset.forall_mem_insert]
    exact ⟨y,ne, ⟨m,fun j hj =>
      orbit_le (cross i j (ne_of_mem_of_not_mem hj hi) v (h j hj)) hy⟩⟩

/-- The wild-slot transfer. In a p-primary group, S,Y divisible subgroups stable under s,
common p-torsion. s³=ps on S, and s²=p on Y. Then the kernel of s
on S is killed by p. -/
lemma krill (p : ℕ) (primary : ∀ x : H, ∃ n : ℕ, p^n • x = 0)
    (s : AddMonoid.End H) (S Y : AddSubgroup H)
    (same : ∀ x : H, p • x = 0 → (x ∈ S ↔ x ∈ Y))
    (divS : ∀ x ∈ S, ∃ y ∈ S, p • y = x)
    (divY : ∀ x ∈ Y, ∃ y ∈ Y, p • y = x)
    (stableS : ∀ x ∈ S, s x ∈ S) (stableY : ∀ x ∈ Y, s x ∈ Y)
    (cub : ∀ x ∈ S, s (s (s x)) = p • s x) (sq : ∀ x ∈ Y, s (s x) = p • x)
    (hx : x ∈ S) (he : s x = 0) : p • x = 0 := by
  obtain ⟨n,h⟩ := primary x
  induction n generalizing x with
  | zero =>
    simp at h
    rw [h,smul_zero]
  | succ n ih =>
    have px := S.nsmul_mem hx p
    have k : s (p • x) = 0 := by rw [map_nsmul,he,smul_zero]
    have t := ih px k (by rw [← mul_smul,← pow_succ]; exact h)
    obtain ⟨y,hy,e⟩ := divY _ ((same _ t).mp px)
    have t' : p • s y = 0 := by rw [← map_nsmul,e,k]
    obtain ⟨z,hz,a⟩ := divS _ ((same _ t').mpr (stableY _ hy))
    have zz : p • s z = p • x := by rw [← map_nsmul,a,sq _ hy,e]
    have k' : p • (s z - x) = 0 := by rw [smul_sub,zz,sub_self]
    have v := sq _ ((same _ k').mp (S.sub_mem (stableS _ hz) hx))
    rwa [k',map_sub,he,sub_zero,cub _ hz,zz] at v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
