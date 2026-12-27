module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Potentially crystalline periods in the Tate case

Air only sees the twisted cyclotomic line: lifting even one period
of the quotient line would force Frobenius fixed vectors.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan

open Hodge Air Module CategoryTheory

variable {E : EC ℚ} {p : Nat.Primes} (C : E.Capstan p)

local notation "V" => P4.MatRep.V (E.cof.atPrime p p)
local notation "L" => signLine p C.χ p
local notation "T" => CRep.tateTwist p L 1
local notation "k" => ℚ_[p]

lemma no_fixed (K : Base p) : NoCrisFixed K ((V).res K.iota) := by
  let A : AV k := E.bc (algebraMap ℚ k)
  let B := A.bc (algebraMap k K)
  have i : (V).res K.iota ≅ B.VpRep p :=
    (CRep.resFunctor K.iota).mapIso (E.vpCofIsoAt p p) ≪≫
      (by rw [← K.restrict_prolong_base]; exact GS.resVpRep ..)
  exact (B.lieComparison K).noCrisFixed.iso i.symm

lemma image {X W : Type} [AddCommGroup X] [AddCommGroup W] [Module k X] [Module k W]
    [Module.Finite k X]
    (t : Module.End k X) (s : Module.End k W) (f : X →ₗ[k] W)
    (hf : ∀ x, s (f x) = f (t x)) (ht : ∀ x, t x = x → x = 0)
    (x : X) (hx : s (f x) = f x) : f x = 0 := by
  let d := t - LinearMap.id
  have hi : Function.Injective d := by
    rw [injective_iff_map_eq_zero]
    exact fun a h => ht a (sub_eq_zero.mp h)
  have hz (a) (h : s (f a) = f a) : d a ∈ f.ker := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,map_sub,← hf,h,LinearMap.id_apply,sub_self]
  let g := d.restrict (p := f.ker) (q := f.ker) fun a ha =>
    hz a (by rw [show f a = 0 from ha,map_zero])
  obtain ⟨y,hy⟩ := g.surjective_of_injective
    (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))) ⟨_,hz _ hx⟩
  rw [← show y.val = x from hi (congrArg Subtype.val hy)]
  exact y.prop

lemma image_air (f : V ⟶ L) (v : Air p V) : Air.map p f v = 0 := by
  by_contra ne
  have d : finrank (Snow p) (Air p L) = 1 := (signLine_pcris ..).finrank_eq.trans (finrank_self _)
  let z := Air.artin p L (signLine_finite ..) (1 : k)
  have nz : z ≠ 0 := by
    intro h
    apply one_ne_zero (α := k)
    apply Periods.pure_injective p L
    rw [map_zero]
    exact congrArg (fun z : Air p L => z.val) h
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ ne).mp d z
  obtain ⟨K,x,hx⟩ := Air.exists_lift (c • v)
  let g := ((Air.map p f).restrictScalars k).comp (ofCris V K)
  have h : g x = z := by
    change Air.map p f _ = _
    rw [hx, map_smul,hc]
  apply nz
  rw [← h]
  have := D.crisFinite (K := K) («V» := (V).res K.iota)
  have : FiniteDimensional k (Cris K ((V).res K.iota)) := .trans k K.unr _
  exact image (Cris.phi K _) (phi p _).toLinearMap g
    (fun _ => phi_map f _) (no_fixed K) _ (by rw [h]; exact phi_artin ..)

public theorem toric : ToricCase p (fun ℓ => (E.cof.atPrime p ℓ).V) C.χ where
  dim := by
    obtain ⟨i,f,hi,e,-⟩ := C.seq p
    have sur : Function.Surjective (Air.map p i) := by
      intro z
      obtain ⟨K,x,rfl⟩ := Air.exists_lift z
      have hx := image_air C f (ofCris V K x)
      rw [map_ofCris] at hx
      obtain ⟨y,rfl⟩ := (D.map_exact .cris (f := i.res K.iota) (g := f.res K.iota) hi e x).mp
        (ofCris_injective L K (hx.trans (map_zero _).symm))
      exact ⟨_,Air.map_ofCris i K y⟩
    exact (LinearEquiv.ofBijective _ ⟨Air.map_injective hi,sur⟩).finrank_eq.symm.trans
      (signLine_twist_dim p C.χ 1)
  seq ℓ := by
    obtain ⟨i,f,hi,e,hf,h⟩ := C.seq ℓ
    exact ⟨i,f,hi,e,hf,fun _ x hx => h x (hx.mono fun g hg => ⟨1,hg.trans (one_smul _ _).symm⟩)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan
