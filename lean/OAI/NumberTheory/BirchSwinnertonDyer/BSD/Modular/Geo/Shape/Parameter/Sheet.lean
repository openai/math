module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.AnnPos.Span

/-!
# Sheets over a parameter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common ProbeField IsLocalRing

variable {q : Nat.Primes}

namespace Shape.Parameter

variable {s : Shape q} {f : s.R} (p : s.Parameter f)

def base : DiskPos q →ₐ[ballCp q] s.R :=
  DiskPos.eval (⟨f,p.mem⟩ : maximalIdeal s.R)

lemma base_X : p.base DiskPos.X = f := DiskPos.eval_X _

instance : IsLocalHom p.base := by unfold base; infer_instance

lemma spans :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → s.R), Fintype.card ι = s.total f ∧
      ∀ y, ∃ a : ι → DiskPos q, y = ∑ i, p.base (a i) * r i := by
  cases s with
  | disk =>
    let n := (DiskPos.side f).order.toNat
    refine ⟨Fin n,inferInstance,fun i => DiskPos.X ^ i.val,?_,
      DiskPos.span ⟨_,p.mem⟩ (p.side ())⟩
    rw [Fintype.card_fin,total_disk]; rfl
  | ann t =>
    refine ⟨_,inferInstance,AnnPos.symbol f,?_,AnnPos.span ⟨_,p.mem⟩ p.side⟩
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,total_ann]; rfl

lemma integral : p.base.toRingHom.IsIntegral := by
  obtain ⟨ι,fi,r,-,h⟩ := p.spans
  apply RingHom.Finite.to_isIntegral
  let := p.base.toRingHom.toAlgebra
  change Module.Finite (DiskPos q) s.R
  have e : Submodule.span (DiskPos q) (Set.range r) = ⊤ := by
    refine top_unique (fun y _ => ?_)
    obtain ⟨a,rfl⟩ := h y
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (a i)
      (Submodule.subset_span (Set.mem_range_self _))
  exact ⟨e ▸ Submodule.fg_span (Set.finite_range r)⟩

/-- A sheet over the parameter, at the boundary. -/
structure Sheet where
  map : s.W →ₐ[Cp q] ProbeField q
  base_eq (a) : map (s.j (p.base a)) = tide a

namespace Sheet

variable {p}

lemma ext {u v : p.Sheet} (h : ∀ x, u.map x = v.map x) : u = v := by
  have : u.map = v.map := DFunLike.ext _ _ h
  cases u; cases v; congr

variable (p)

lemma independent :
    LinearIndependent (ProbeField q) (fun u : p.Sheet => fun y => u.map (s.j y)) := by
  let k (u : p.Sheet) := (u.map.toRingHom.comp s.j).toMonoidHom
  exact (linearIndependent_monoidHom ..).comp k fun _ _ e =>
    ext (DFunLike.congr_fun (s.alg_ext (DFunLike.congr_fun e)))

lemma bounds :
    Finite p.Sheet ∧ Nat.card p.Sheet ≤ s.total f := by
  obtain ⟨ι,fi,r,e,h⟩ := p.spans
  have hi : LinearIndependent (ProbeField q) (fun u : p.Sheet => fun i => u.map (s.j (r i))) := by
    refine linearIndependent_iff'.mpr (fun S c hc =>
      linearIndependent_iff'.mp (independent p) S c ?_)
    have t (i) : ∑ u ∈ S, c u * u.map (s.j (r i)) = 0 := by
      simpa using congrFun hc i
    funext y
    obtain ⟨a,rfl⟩ := h y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      map_sum,map_mul,base_eq,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm (c _) (tide _),← Finset.mul_sum,t,mul_zero]
  have := hi.finite
  let := Fintype.ofFinite p.Sheet
  exact ⟨inferInstance,by simpa [Nat.card_eq_fintype_card,e] using hi.fintype_card_le_finrank⟩

instance : Finite p.Sheet := (bounds p).1

variable {p}
  {h g : Move q} {u v w : p.Sheet}

def Takes (h : Move q) (u v : p.Sheet) : Prop :=
  ∀ a, h (u.map a) = v.map a

namespace Takes

lemma one : Takes 1 u u := fun _ => rfl

lemma inv (e : Takes h u v) : Takes h⁻¹ v u := fun x => h.symm_apply_eq.mpr (e x).symm

lemma mul (d : Takes g v w) (e : Takes h u v) : Takes (g*h) u w :=
  fun x => (congrArg g (e x)).trans (d x)

lemma fixes (e : Takes h u v) : Fixes (E q) h := by
  have he : h.toRingHom.comp boundary.toRingHom = boundary.toRingHom :=
    IsFractionRing.ringHom_ext (A := DiskPos q) (fun a => by
      change h (tide a) = tide a
      rw [← u.base_eq,e _,v.base_eq,u.base_eq])
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun he x

end Takes

lemma conjugate (u v : p.Sheet) : ∃ h, Takes h u v :=
  Ambient.move s.modest u.map.toRingHom v.map.toRingHom

lemma post (u : p.Sheet) (hh : Fixes (E q) h) :
    ∃ v, Takes h u v :=
  let k : ProbeField q →ₐ[Cp q] ProbeField q :=
    {h.toRingHom with commutes' := fun a => hh _ (FE (cpF a))}
  ⟨⟨k.comp u.map,fun a => (congrArg k (u.base_eq a)).trans (hh _ (tide_mem a))⟩,
    fun _ => rfl⟩

def Related (u v : p.Sheet) : Prop :=
  ∃ h, Fixes (B q) h ∧ Takes h u v

lemma Related.refl : Related u u := ⟨1,Fixes.one,Takes.one⟩

lemma Related.symm (e : Related u v) : Related v u :=
  let ⟨_,h,c⟩ := e; ⟨_,h.inv,c.inv⟩

lemma Related.trans (e : Related u v) (d : Related v w) : Related u w :=
  let ⟨_,h,c⟩ := e; let ⟨_,g,k⟩ := d; ⟨_,g.mul h,k.mul c⟩

def orbit (u : p.Sheet) : Set p.Sheet := {v | Related u v}

lemma conjugates_orbit (u : p.Sheet) (x : s.W) :
    conjugates (B q) (u.map x) ⊆ (fun v => v.map x) '' u.orbit := by
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨v,c⟩ := u.post (hh.mono EB)
  exact ⟨v,⟨h,hh,c⟩,(c x).symm⟩

lemma conj_finite (u : p.Sheet) (x) :
    (conjugates (B q) (u.map x)).Finite :=
  ((Set.toFinite u.orbit).image _).subset (u.conjugates_orbit x)

lemma steady (u : p.Sheet) (hg : Steady (B q) g) (x) :
    ‖g (u.map x)‖ = ‖u.map x‖ :=
  hg.finite (rigidB q) (u.conj_finite x)

lemma Related.norm (e : Related u v) (x) : ‖u.map x‖ = ‖v.map x‖ := by
  obtain ⟨_,h,c⟩ := e
  rw [← c x, steady u h.steady]

end Sheet
end Shape.Parameter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
