module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Prism
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Witt
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Semi

/-! # Valuation property of Fontaine prism

Abstract Witt calculation. -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Inf WittVector

variable {p : ℕ} [Fact p.Prime] {V : Type} [CommRing V]

/-- Extending a known prism to the valuation ring. -/
@[expose] public def ValGood {C : Type} [CommRing C] (n : ℕ) (x : ℤ_[p] →+* V)
    (σ : ℤ_[p] →+* C) (f : C →+* red n x) (ξ : C) : Prop :=
  ∃ (W : Type) (_ : CommRing W) (g : C →+* W) (t : W →+* red n x),
    t.comp g = f ∧ Crystal ((p : ℤ_[p])^n) x (g.comp σ) t (g ξ)

private lemma trivial_good {C : Type} [CommRing C] (n : ℕ) (x : ℤ_[p] →+* V)
    (σ : ℤ_[p] →+* C) (f : C →+* red n x) (ξ : C) [Subsingleton (red n x)] :
    ValGood n x σ f ξ := by
  refine ⟨red n x, inferInstance, f, .id _, rfl, crystal_of_lift _ _ _ _ _
    (fun _ => ⟨_,rfl⟩) (Subsingleton.elim ..)
    (fun _ _ => ⟨0,0,Subsingleton.elim ..⟩)
    (fun _ _ => ⟨0,Subsingleton.elim ..⟩) ?_⟩
  intro A T _ _ h _ q _ qn
  have hA : (1 : A) = 0 := by
    rw [← map_one h, Subsingleton.elim (1 : red n x) 0, map_zero]
  obtain ⟨m,hm⟩ := qn
  have ht : (1 : T) ∈ RingHom.ker q := RingHom.mem_ker.mpr (by rw [map_one, hA])
  have hT : (1 : T) = 0 := by simpa [hm, Ideal.zero_eq_bot] using Ideal.pow_mem_pow ht m
  have : Subsingleton T := subsingleton_of_zero_eq_one hT.symm
  have : Subsingleton A := subsingleton_of_zero_eq_one hA.symm
  let l : red n x →+* T := {
    toFun := fun _ => 0
    map_one' := hT.symm
    map_zero' := rfl
    map_add' := fun _ _ => Subsingleton.elim ..
    map_mul' := fun _ _ => Subsingleton.elim ..
  }
  exact ⟨l, RingHom.ext fun _ => Subsingleton.elim ..,
    fun _ _ => RingHom.ext fun _ => Subsingleton.elim ..⟩

variable {R : Type} [CommRing R] [CharP R p] [PerfectRing R p]

private lemma factor {B : Type} [CommRing B] [CharP B p] (f : WittVector p R →+* B) :
    ∃ g : R →+* Perfection B p, ∀ b : WittVector p R, Perfection.coeff B p 0 (g (b.coeff 0)) = f b := by
  have k : RingHom.ker constantCoeff ≤ RingHom.ker f := by
    intro a e
    have d := map_dvd f ((witt_p_dvd a).mpr e)
    rwa [map_natCast, CharP.cast_eq_zero, zero_dvd_iff] at d
  have s : Function.Surjective (constantCoeff (R:=R) (p:=p)) :=
    fun a => ⟨teichmuller p a, by simp⟩
  let h := RingHom.liftOfSurjective _ s ⟨f,k⟩
  obtain ⟨g,hg⟩ := (Perfection.lift p R B).symm.surjective h
  change (Perfection.coeff B p 0).comp g = h at hg
  exact ⟨g, fun b => (DFunLike.congr_fun hg (constantCoeff b)).trans
    (RingHom.liftOfSurjective_comp_apply ..)⟩

public lemma valuation_good [IsDomain V]
    (hv : ∀ a b : V, a ∣ b ∨ b ∣ a) (hp : (p : V) ≠ 0)
    (root : ∀ a : V, ∃ b, b^p = a)
    (n : ℕ) (x : ℤ_[p] →+* V)
    (σ : ℤ_[p] →+* WittVector p R) (f : WittVector p R →+* red n x)
    (ξ : WittVector p R) (hz : f ξ = 0)
    (prim : ∀ m, ∃ (a : V) (b : R),
      b ^ p ^ m = ξ.coeff 0 ∧ a ^ p ^ m = p ∧ f (teichmuller p b) = rm n x a) :
    ValGood n x σ f ξ := by
  cases subsingleton_or_nontrivial (red n x)
  · exact trivial_good ..
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun e => by
    subst n
    simpa using red_p 0 x
  let q := redDown hn x
  have : Nontrivial (red 1 x) := by
    refine ⟨1,0,fun e => ?_⟩
    have h := (down_zero hn x 1).mp (by rw [map_one]; exact e)
    have k := pow_dvd_pow_of_dvd h n
    simp only [one_pow, pow_one, red_p, zero_dvd_iff, one_ne_zero] at k
  have : CharP (red 1 x) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by simpa using red_p 1 x)
  let c := Perfection.coeff (red 1 x) p 0
  obtain ⟨g,hg⟩ := factor (q.comp f)
  obtain ⟨t,ht,_⟩ := witt_lift q (down_surj hn x) (down_nil le_rfl hn x)
    (CharP.cast_eq_zero _ p) c
  have eq : t.comp (map g) = f := by
    refine (witt_lift q (down_surj hn x) (down_nil le_rfl hn x)
      (CharP.cast_eq_zero _ p) (c.comp g)).unique ?_ ?_
    · intro a
      rw [RingHom.comp_apply, map_teichmuller]
      exact ht _
    · intro a
      have e := hg (teichmuller p a)
      rw [teichmuller_coeff_zero] at e
      exact e.symm
  let z := map g ξ
  have tz : t z = 0 := (DFunLike.congr_fun eq ξ).trans hz
  have hx : ∀ m, ∃ a, rm 1 x a = Perfection.coeff _ p m (z.coeff 0) ∧ a ^ p ^ m = p := by
    intro m
    obtain ⟨a,b,hb,ha,e⟩ := prim m
    refine ⟨a, ?_, ha⟩
    rw [map_coeff, ← hb, map_pow, map_pow]
    have h := hg (teichmuller p b)
    rw [teichmuller_coeff_zero, RingHom.comp_apply, e, down_rm] at h
    rw [← h]
    exact (Perfection.coeffMonoidHom_pow_p_pow_self (g b) m).symm
  have k (a) (e : rm 1 x a = 0) : (p : V) ∣ a := by rwa [rm_zero, pow_one] at e
  have : IsDomain (Perfection (red 1 x) p) := perfectDomain fun a b => by
    obtain ⟨a,rfl⟩ := rm_surj _ _ a
    obtain ⟨b,rfl⟩ := rm_surj _ _ b
    exact (hv a b).imp (map_dvd _) (map_dvd _)
  refine ⟨_,_, map g,t,eq, crystal_of_lift n x _ t z ?_ tz ?_ ?_ witt_formalEtale⟩
  · have surj : Function.Surjective c := Perfection.coeff_surjective (fun a => by
      obtain ⟨a,rfl⟩ := rm_surj _ _ a
      obtain ⟨b,rfl⟩ := root a
      exact ⟨_, (map_pow _ b p).symm⟩) 0
    refine surj_nilp _ (red_nil ..) fun a => ?_
    obtain ⟨b,e⟩ := surj (q a)
    refine ⟨teichmuller p b, ?_⟩
    simpa only [pow_one] using (down_zero hn x _).mp (by
      rw [map_sub, ht, e, sub_self])
  · intro a e
    refine witt_kernel t z tz n ?_ (fun m hm => red_regular hp hm x)
      (by rw [e]; exact dvd_zero _)
    intro b d
    apply principal_val hv hp (rm 1 x) (rm_surj _ _) k _ hx
    rw [← ht]
    rw [down_zero, pow_one]
    have h := map_dvd t (witt_teich_sub b)
    rw [map_natCast, map_sub] at h
    simpa using dvd_sub d h
  · intro a d
    exact witt_regular z (primitive_ne hp _ k _ hx) n d

@[expose] public def Prism.ofWitt
    (σ : ℤ_[p] →+* WittVector p R)
    (θ : WittVector p R →+* IntC p) (ξ : WittVector p R)
    (hs : Function.Surjective θ) (hk : ∀ a, θ a = 0 ↔ ξ ∣ a)
    (hr : IsLeftRegular ξ)
    (prim : ∀ m, ∃ (a : Inte p) (b : R),
      b ^ p ^ m = ξ.coeff 0 ∧ a ^ p ^ m = p ∧ θ (teichmuller p b) = inc p a) :
    Prism p where
  B := WittVector p R
  σ := σ
  θ := θ
  ξ := ξ
  surj := hs
  ker := hk
  reg := hr
  lift := witt_formalEtale
  atVal u hv hp root n := valuation_good hv hp root _ _ _ _ _
    (by rw [RingHom.comp_apply, RingHom.comp_apply, (hk _).mpr dvd_rfl, map_zero, map_zero])
    (fun m => by
      obtain ⟨a,b,hb,ha,e⟩ := prim m
      exact ⟨u a, b, hb, by rw [← map_pow, ha, map_natCast], by
        rw [RingHom.comp_apply, RingHom.comp_apply, e, reduce_inc]; rfl⟩)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
