module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx

/-!
# Adelic holomorphic forms

`Holo`, smooth G-module of adelic cusp forms weight 2; symbol embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm
local notation "𝟚" => (2 : ℤ)

def holoSpace : Submodule ℂ (G → ℍ → ℂ) where
  carrier := {x | (∀ g, Controlled (x g) ∧ Vanishing 2 (x g)) ∧
    (∀ r g, x (ratG r * g) = x g ∣[𝟚] r⁻¹) ∧
    (∃ K : Level, ∀ g, ∀ h ∈ K.sub, x (g*h) = x g)}
  zero_mem' := ⟨fun _ => ⟨.zero,.zero⟩,fun _ _ => (SlashAction.zero_slash ..).symm,
    ⊤,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,cx,K,xK⟩ ⟨hy,cy,L,yL⟩
    exact ⟨fun g => ⟨(hx g).1.add (hy g).1,(hx g).2.add (hy g).2⟩,fun r g => by
      rw [Pi.add_apply,cx,cy,Pi.add_apply,SlashAction.add_slash],
      K ⊓ L, fun g h hh => congrArg₂ (· + ·)
        (xK g h (Level.sub_mono inf_le_left hh))
        (yL g h (Level.sub_mono inf_le_right hh))⟩
  smul_mem' := by
    rintro c x ⟨hx,cx,K,xK⟩
    exact ⟨fun g => ⟨(hx g).1.smul c,(hx g).2.smul c⟩,fun r g => by
      rw [Pi.smul_apply,cx,Pi.smul_apply,GQ.smul_slash],
      K,fun g h hh => congrArg (c • ·) (xK g h hh)⟩

/-- Adelic holomorphic cusp forms weight two. -/
def Holo : Type := holoSpace

namespace Holo

instance : AddCommGroup Holo := inferInstanceAs (AddCommGroup holoSpace)
instance : Module ℂ Holo := inferInstanceAs (Module ℂ holoSpace)

def val (x : Holo) : G → ℍ → ℂ := x.1

instance : CoeFun Holo (fun _ => G → ℍ → ℂ) := ⟨val⟩

@[ext] lemma ext {x y : Holo} (h : ∀ g, x g = y g) : x = y :=
  Subtype.ext (funext h)

variable {x y : Holo} {N : ℕ}

lemma controlled (x : Holo) (g : G) : Controlled (x g) := (x.2.1 g).1

lemma vanishing (x : Holo) (g : G) : Vanishing 2 (x g) := (x.2.1 g).2

lemma covariance (x : Holo) (r : GQ) (g : G) :
    x (ratG r * g) = x g ∣[𝟚] r⁻¹ := x.2.2.1 r g

def evalAt (g : G) : Holo →ₗ[ℂ] (ℍ → ℂ) :=
  (LinearMap.proj g).comp holoSpace.subtype

@[simp] lemma evalAt_apply (x : Holo) (g) : evalAt g x = x g := rfl

@[simp] lemma zero_apply (g) : (0 : Holo) g = 0 := rfl

@[simp] lemma add_apply (x y : Holo) (g) : (x+y) g = x g + y g := rfl

@[simp] lemma sub_apply (x y : Holo) (g) : (x-y) g = x g - y g := rfl

@[simp] lemma neg_apply (x : Holo) (g) : (-x) g = - x g := rfl

@[simp] lemma smul_apply (c : ℂ) (x : Holo) (g) : (c • x) g = c • x g := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (x : ι → Holo) (g) :
    (∑ i ∈ s, x i) g = ∑ i ∈ s, x i g :=
  map_sum (evalAt g) x s

instance : SMul G Holo where
  smul h x := ⟨fun g => x (g*h), fun _ => x.2.1 _, fun r g => by
    dsimp only
    rw [mul_assoc,covariance], by
      obtain ⟨K,hK⟩ := x.2.2.2
      obtain ⟨L,hL⟩ := K.shrink_sub h
      exact ⟨L,fun g t ht => by simpa [mul_assoc,val] using hK (g*h) _ (hL t ht)⟩⟩

@[simp] lemma translate_apply (x : Holo) (h g : G) : (h • x) g = x (g*h) := rfl

instance : DistribMulAction G Holo where
  one_smul _ := ext fun _ => by simp
  mul_smul _ _ _ := ext fun _ => by simp [mul_assoc]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl

instance : SMulCommClass G ℂ Holo where
  smul_comm _ _ _ := ext fun _ => rfl

lemma smooth (x : Holo) : Smooth x :=
  x.2.2.2.imp fun _ h _ ht => ext fun _ => h _ _ ht

lemma shift {K : Level} (hx : Fixed K x) (g : G) {h : G} (hh : h ∈ K.sub) :
    x (g*h) = x g :=
  congrArg (evalAt g) (hx _ hh)

lemma at_rat (x : Holo) (r : GQ) : x (ratG r) = x 1 ∣[𝟚] r⁻¹ := by
  simpa using x.covariance r 1


private lemma cusp_aux {K : Level} (hx : Fixed K x) :
    IsCuspForm K.gamma 2 (x 1) := by
  refine ⟨⟨x.controlled _,fun γ hγ => ?_⟩,x.vanishing _⟩
  have h : ratG (GQ.int γ) ∈ K.sub := by rw [rat_int]; exact hγ
  have e := shift hx 1 (show ratG ((GQ.int γ)⁻¹) ∈ K.sub by rw [map_inv]; exact K.sub.inv_mem h)
  rw [one_mul, at_rat,inv_inv,GQ.slash_int] at e
  exact e

lemma cusp [NeZero N] (hx : Fixed (Level.kZero N) x) :
    IsCuspForm (Gamma0 N) 2 (x 1) :=
  Level.gamma_kZero N ▸ cusp_aux hx

lemma cusp_some (x : Holo) (g : G) :
    ∃ M, M ≠ 0 ∧ IsCuspForm (Gamma M) 2 (x g) := by
  obtain ⟨M,hM,h⟩ := (g • x).smooth.principal
  have : NeZero M := ⟨hM⟩
  exact ⟨M,hM,by simpa [Level.gamma_principal] using cusp_aux h⟩

lemma fixed_ext (hx : Fixed (Level.kZero N) x) (hy : Fixed (Level.kZero N) y)
    (he : x 1 = y 1) : x = y := by
  apply ext
  intro g
  obtain ⟨r,k,hk,rfl⟩ := g.exists_rat_kZero N
  change includeG k ∈ (Level.kZero N).sub at hk
  rw [shift hx _ hk,shift hy _ hk,at_rat,at_rat,he]

lemma of_cusp [NeZero N] {f : ℍ → ℂ} (hf : IsCuspForm (Gamma0 N) 2 f) :
    ∃ x : Holo, Fixed (Level.kZero N) x ∧ x 1 = f := by
  let K := Level.kZero N
  let z := G.extend (Level.det_kZero N) (fun r _ => f ∣[𝟚] r⁻¹)
  have hz r k (hk : k ∈ K.compact) : z (ratG r * includeG k) = f ∣[𝟚] r⁻¹ := by
    refine G.extend_apply _ ?_ r hk
    intro s l hl γ hγ
    rw [Level.gamma_kZero] at hγ
    rw [mul_inv_rev,← map_inv,SlashAction.slash_mul,GQ.slash_int,
      hf.invariant _ ((Gamma0 N).inv_mem hγ)]
  have hK g h (hh : h ∈ K.sub) : z (g*h) = z g := by
    obtain ⟨r,k,hk,rfl⟩ := g.exists_rat_kZero N
    obtain ⟨l,rfl⟩ := K.le_range hh
    rw [mul_assoc,← map_mul,hz _ _ (K.compact.mul_mem hk hh),hz _ _ hk]

  have hm : z ∈ holoSpace := by
    refine ⟨fun g => ?_,fun r g => ?_,K,hK⟩
    · obtain ⟨s,k,hk,rfl⟩ := g.exists_rat_kZero N
      rw [hz _ _ hk]
      exact ⟨hf.controlled.slashQ _ _,hf.vanishing.slashQ _⟩
    · obtain ⟨s,k,hk,rfl⟩ := g.exists_rat_kZero N
      rw [← mul_assoc,← map_mul,hz _ _ hk,hz _ _ hk,mul_inv_rev,SlashAction.slash_mul]
  refine ⟨⟨z,hm⟩,fun h hh => ext fun g => hK g h hh,?_⟩
  change z 1 = f
  simpa using hz 1 1 K.compact.one_mem

lemma finite (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (fixedSpace Holo ℂ (Level.kZero N)) := by
  have := IsCuspForm.finite_two N
  let L := ((evalAt 1).comp (fixedSpace Holo ℂ (Level.kZero N)).subtype).codRestrict
    (IsCuspForm.submodule (Gamma N) 2) (fun x => (cusp x.2).mono (gamma_le_gamma0 N))
  exact FiniteDimensional.of_injective L (fun x y h =>
    Subtype.ext (fixed_ext x.2 y.2 (congrArg Subtype.val h)))

lemma central (hx : Fixed (Level.kZero N) x) : Central x := by
  intro g hg
  apply ext
  intro h
  rw [translate_apply,(Subgroup.mem_center_iff.mp hg h)]
  obtain ⟨a,u,rfl⟩ := G.center_split hg

  rw [mul_assoc, ← Subgroup.mem_center_iff.mp (include_scalar_mem_center u) h,
    covariance, shift hx _ ((Level.kZero_centered N).scalar_mem _), ← map_inv,
    GQ.slash_scalar]
  simp

open Hecke

variable {q : Nat.Primes}


lemma at_here (hx : Fixed (Level.kZero N) x) (q : Nat.Primes) (r : GQ)
    (hm : G.away q (ratG r) ∈ (Level.kZero N).sub) :
    x (here q (ratAt q r)) = x 1 ∣[𝟚] r⁻¹ := by
  rw [← shift hx _ hm, ← ratG_apply, G.here_mul_away, at_rat]

private lemma at_upper (hx : Fixed (Level.kZero N) x) (q : Nat.Primes) (r : GQ)
    (hd : r.det = q.val) (hi : ∀ i j, ∃ n : ℕ, r i j = n) (hc : r 1 0 = 0) :
    x (here q (ratAt q r)) = x 1 ∣[𝟚] r⁻¹ := by
  apply at_here hx
  rw [Level.mem_sub]
  intro p
  by_cases h : p = q
  · subst p; rw [G.away_self]; exact one_mem _
  rw [G.away_ne _ h,ratG_apply]
  obtain ⟨k,hk⟩ : ratAt p r ∈ (includeK p).range := by
    rw [mem_range_includeK']
    constructor
    · intro i j
      obtain ⟨n,en⟩ := hi i j
      rw [ratAt_apply,en,Rat.cast_natCast]
      exact_mod_cast Padic.norm_int_le_one (p := p.val) n
    · rw [det_ratAt,hd,Rat.cast_natCast]
      exact norm_prime_other h
  have hz : k 1 0 = 0 := by
    apply PadicInt.ext
    rw [← includeK_apply,hk,ratAt_apply,hc]; simp
  exact ⟨k,(LocalLevel.mem_borel _ _).mpr (by rw [hz,map_zero]),hk⟩

private lemma at_unip (hx : Fixed (Level.kZero N) x) (i : ZMod q) :
    x (unip q i * diagL q) = x 1 ∣[𝟚] (uMat q (-(i.val : ℚ))) := by
  let r := GQ.of q.val i.val 0 1 (by simpa using q.property.pos)
  have hd : r.det = q.val := by simp [r,GQ.det_eq]
  have hi : ∀ i j, ∃ n : ℕ, r i j = n := by
    intro a b; fin_cases a <;> fin_cases b
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨0, by simp [r]⟩
    · exact ⟨1, by simp [r]⟩
  have he : unip q i * diagL q = here q (ratAt q r) := by
    rw [unip,hereK,MonoidHom.comp_apply,diagL,← map_mul]
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [GL2.mul_apply,r,uniformizer, -ZMod.natCast_val]
  let c : ℚˣ := Units.mk0 q.val (by exact_mod_cast q.property.ne_zero)
  have eu : uMat q (-(i.val : ℚ)) = GQ.scalar c * r⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext a b; fin_cases a <;> fin_cases b <;> simp [GQ.mul_apply,r,c]
  rw [he,at_upper hx q r hd hi rfl,eu,SlashAction.slash_mul,GQ.slash_scalar]
  simp

lemma up_eval [NeZero N] (hx : Fixed (Level.kZero N) x) (q : Nat.Primes) :
    (up q x) 1 = U q (x 1) := by
  rw [up_apply,sum_apply,U_apply]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun i => ?_
  rw [translate_apply,one_mul,at_unip hx,Equiv.neg_apply]
  simpa using slash_uMat_congr (k := 2) q (cusp hx).invariant.period_one
    (x := -(i.val:ℤ)) (y := (-i).val) (by simp)

lemma diag_eval (hx : Fixed (Level.kZero N) x) (q : Nat.Primes) :
    x (diagR q) = V q (x 1) := by
  let r := uMat q 0
  have hi : ∀ i j, ∃ n : ℕ, r i j = n := by
    intro a b; fin_cases a <;> fin_cases b
    · exact ⟨1, by simp [r]⟩
    · exact ⟨0, by simp [r]⟩
    · exact ⟨0, by simp [r]⟩
    · exact ⟨_,rfl⟩
  have he : diagR q = here q (ratAt q r) := by
    rw [diagR]; congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [r,uniformizer]
  let c : ℚˣ := Units.mk0 q.val (by exact_mod_cast q.property.ne_zero)
  have eu : vMat q = GQ.scalar c * r⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext a b; fin_cases a <;> fin_cases b <;> simp [GQ.mul_apply,r,c]
  rw [V_apply,he,at_upper hx q r (by simp [r]) hi rfl,eu,SlashAction.slash_mul,GQ.slash_scalar]
  simp

lemma hecke_eval [NeZero N] (hx : Fixed (Level.kZero N) x) (q : Nat.Primes) :
    (hecke q x) 1 = T q (x 1) := by
  rw [hecke_apply,add_apply,up_eval hx,translate_apply,one_mul,diag_eval hx,T_apply]

/-- Edge symbol. -/
def symbol : Holo →ₗ[ℂ] Raw ℂ where
  toFun x :=
    { val := fun g u v => edge u v (x g)
      cocycle := fun g u v w => by
        obtain ⟨N,hN,h⟩ := x.cusp_some g
        have : NeZero N := ⟨hN⟩
        exact h.edge_triangle ..
      covariant := fun r g a b => by
        obtain ⟨N,hN,h⟩ := x.cusp_some g
        have : NeZero N := ⟨hN⟩
        rw [covariance,h.edge_slash,inv_smul_smul,inv_smul_smul]
      smooth' := x.smooth.imp fun _ h _ ht _ _ _ => by rw [shift h _ ht] }
  map_add' x y := Raw.ext fun g u v => map_add (edge u v) (x g) (y g)
  map_smul' c x := Raw.ext fun g u v => map_smul (edge u v) c (x g)

lemma symbol_apply (x : Holo) (g u v) : symbol x g u v = edge u v (x g) := rfl

lemma symbol_translate (x : Holo) (g : G) : symbol (g • x) = g • symbol x :=
  Raw.ext fun _ _ _ => rfl

lemma symbol_injective : Function.Injective symbol := by
  rw [injective_iff_map_eq_zero]
  intro x hz
  apply ext
  intro g
  obtain ⟨N,hN,h⟩ := x.cusp_some g
  have : NeZero N := ⟨hN⟩
  exact h.of_edge_zero fun u v => by rw [← symbol_apply,hz,Raw.zero_apply]

lemma symbol_fixed {K : Level} : Fixed K (symbol x) ↔ Fixed K x := by
  simp only [Fixed,← symbol_translate,symbol_injective.eq_iff]

lemma symbol_central : Central (symbol x) ↔ Central x := by
  simp only [Central,← symbol_translate,symbol_injective.eq_iff]

lemma symbol_hecke (x : Holo) (q : Nat.Primes) : symbol (hecke q x) = hecke q (symbol x) := by
  simp [hecke_apply,up_apply,symbol_translate]

end Holo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
