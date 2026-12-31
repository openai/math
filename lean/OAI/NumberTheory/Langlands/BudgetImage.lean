module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Match
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Lattice budget after embedding
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

variable {k B L L' : Type} [Field k] [CommRing B] [Algebra k B]
variable [Ring L] [Algebra k L] [Ring L'] [Algebra k L']
variable {m : Meter k L} {m' : Meter k L'}
variable {r : Reading k L B}
variable {f : L →ₐ[k] L'} {fee : L → ℝ} {fee' : L' → ℝ}

public lemma OK.beta_post [m.Regular] [m'.Regular] [m.Carries fee] [m'.Carries fee']
    (hr : r.OK m) (hr' : (r.post f).OK m')
    (hf : ∀ x, m.rat x → fee' (f x) = fee x) (D) :
    (r.post f).beta fee' D = r.beta fee D := by
  rw [← one_mul (r.beta _ _)]
  refine Scales.beta hr' hr (hr'.scales_of_eq hr zero_le_one tendsto_const_nhds ?_) D
  intro n x y _ hy
  obtain ⟨u,e⟩ := hy
  rw [one_mul]
  change fee' (f _ * Ring.inverse (f (r.eval n y))) / r.weight n = _
  rw [← e]
  change fee' (_ * Ring.inverse (Units.map f.toMonoidHom u).val) / _ = _
  rw [Ring.inverse_unit, Ring.inverse_unit]
  have hu : m.rat u := e.symm ▸ hr.rat n y
  have := hf _ (Meter.Regular.rat_mul (hr.rat n x) (Meter.Regular.rat_inv u hu))
  rw [map_mul] at this
  exact congrArg (· / r.weight n) this


lemma of_post (e : m.Embeds m' f) (h : (r.post f).OK m') : r.OK m := by
  have hr n x : m.rat (r.eval n x) := e.rat.mp (h.rat n x)
  refine ⟨h.pos, hr, fun x => ?_⟩
  obtain ⟨c, hc⟩ := h.bound x
  exact ⟨c,fun n => (e.height (hr n x)).ge.trans (hc n)⟩

lemma restrict {r : Reading k L' B} (hf : Function.Injective f) {C : Type} [CommRing C]
    [Algebra k C] (a : C →ₐ[k] B) (ρ : ℕ → C →ₐ[k] L)
    (ha : ∀ n c, f (ρ n c) = r.eval n (a c))
    (u : Bˣ) (hu : ∀ n, r.eval n u ∈ f.range ∧ r.eval n (u⁻¹).val ∈ f.range) :
    ∃ (S : Subalgebra k B) (s : Reading k L S) (a' : C →ₐ[k] S) (u' : Sˣ),
      s.post f = r.comp S.val ∧ (S.val.comp a' = a) ∧
      (∀ n c, s.eval n (a' c) = ρ n c) ∧ Units.map S.val.toMonoidHom u' = u := by
  let S := ⨅ n, f.range.comap (r.eval n)
  have mem x : x ∈ S ↔ ∀ n, r.eval n x ∈ f.range := Algebra.mem_iInf
  let p n := ((r.eval n).comp S.val).codRestrict f.range (fun x => (mem _).mp x.property n)
  let e := AlgEquiv.ofInjective f hf
  let s : Reading k L S := ⟨r.weight, fun n => e.symm.toAlgHom.comp (p n)⟩
  have h n x : f (s.eval n x) = r.eval n (S.val x) :=
    congrArg Subtype.val (e.apply_symm_apply (p n x))
  let a' := a.codRestrict S (fun c => (mem _).mpr fun n => ⟨_,ha n c⟩)
  let v : Sˣ :=
    ⟨⟨_,(mem _).mpr fun n => (hu n).1⟩,⟨_,(mem _).mpr fun n => (hu n).2⟩,
      Subtype.ext u.val_inv,Subtype.ext u.inv_val⟩
  refine ⟨S,s,a',v,?_,rfl,
    fun n c => hf ((h ..).trans (ha n c).symm), Units.ext rfl⟩
  change Reading.mk r.weight (fun n => f.comp (s.eval n)) =
    Reading.mk _ (fun n => (r.eval n).comp _)
  congr 1
  funext n
  exact AlgHom.ext (h n)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
open FundamentalCurve Trop

variable {k B C L : Type} [Field k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
variable [Ring L] [Algebra k L]
variable {m : Meter k L} {fee : L → ℝ}
variable [m.Regular] [m.Carries fee] [m.Carries m.height]

variable {R : Arith} {s : k →+* R.k} {X : R.G} {F : Form X} {ℓ : TorsionLength R}

/-- Lattice budget on a smaller wire. The systems and unit are realized
via operators on `X`; we need not lift the entire larger reading algebra. -/
public theorem BudgetLaw.of_embedding (h : ℓ.BudgetLaw s)
    {r : Reading k L B} (hr : r.OK m)
    {f : R.End s X →ₐ[k] L} (hf : Function.Injective f)
    (e : (F.meter s).Embeds m f)
    (hd : ∀ x, (F.meter s).rat x → fee (f x) = F.fee s ℓ x)
    (a : C →ₐ[k] B) (ρ : ℕ → C →ₐ[k] R.End s X) (ha : ∀ n c, f (ρ n c) = r.eval n (a c))
    {u : Bˣ} {v : ℕ → (R.End s X)ˣ} (hu : ∀ n, f (v n) = r.eval n u)
    {U V : System k C} {b c : ℝ}
    (hm : ∀ n, ℓ.Match F (ρ n) U V (KEnd.iso (v n)) (c * r.weight n) (b * r.weight n)) :
    r.beta fee |Trop.map a (U.term - V.term) - prin k u| ≤ b := by
  have hu' n : Units.map f.toMonoidHom (v n) = Units.map (r.eval n).toMonoidHom u :=
    Units.ext (hu n)
  obtain ⟨S,p,a',w,hp,ha',ha'',hw⟩ := Reading.restrict hf a ρ ha u
    (fun n => ⟨⟨_,hu n⟩, ⟨((v n)⁻¹).val, congrArg (fun z => z⁻¹.val) (hu' n)⟩⟩)
  let := e.regular
  let := e.carries hd
  let := e.carries (fee := (F.meter s).height) (fee' := m.height) (fun _ => e.height)
  have hpost : (p.post f).OK m := hp.symm ▸ hr.comp _
  have hok := Reading.of_post e hpost
  have ew (n) : Units.map (p.eval n).toMonoidHom w = v n := by
    refine Units.ext (hf ?_)
    change (p.post f).eval n w = f _
    rw [hp, hu, ← hw]
    rfl
  rw [← ha', ← hw, Trop.map_comp, ← map_prin, ← map_sub, ← Trop.map_abs,
    ← hr.beta_comp, ← hp, hok.beta_post hpost hd, map_sub,
    ← System.term_map, ← System.term_map]
  refine h hok (c := c) (fun n => ?_)
  have hwgt : p.weight n = r.weight n := congrArg (fun z => z.weight n) hp
  rw [KEnd.isoOf, ew, hwgt]
  exact (hm n).map a' (Reading.ok_fixed (hok.rat n)) (ha'' n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
