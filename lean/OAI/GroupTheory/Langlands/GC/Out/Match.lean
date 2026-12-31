module

public import OAI.GroupTheory.Langlands.GC.Out
public import OAI.GroupTheory.Langlands.GC.ArithBase

/-!
# Kummer calculation and matching via outlying valuations
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Out

open NumberTheory.Langlands

open Filter

variable {K : Type} [Field K] [NumberField K]

def embed (v : FinPlace K) : Additive Kˣ →+ Additive v.Compˣ :=
  (Units.map v.loc.base.toMonoidHom).toAdditive

variable {S : Finset (Place K)}

/-- Triviality of class group. -/
structure Orders (S : Finset (Place K)) where
  ord : ∀ v : W S, Additive v.val.Compˣ →+ ℤ
  fin (x : Additive Kˣ) : ∀ᶠ v in cofinite, ord v (embed v.val x) = 0
  surj (f : W S → ℤ) (h : ∀ᶠ v in cofinite, f v = 0) :
    ∃ x, ∀ v, ord v (embed v.val x) = f v

variable {A : GMod (GS S)} {p : ℕ} [NeZero p]

def Orders.Test (o : Orders S) (c : KSeq p (abs A)) :=
  ∀ (v : W S) (x), Unram A v ((c.res v.val.loc).κ x) ↔ (p : ℤ) ∣ o.ord v x

variable {o : Orders S} {c : KSeq p (abs A)}

theorem canMatch (t : o.Test c) : CanMatch A := by
  intro y hy
  choose z hz using fun (v : W S) ↦ (c.res v.val.loc).κ_surj (y v)
  let f v := o.ord v (z v)
  have : ∀ᶠ v in cofinite, f v % p = 0 :=
    hy.mono fun v hv ↦ Int.emod_eq_zero_of_dvd ((t v (z v)).mp (by rw [hz]; exact hv))
  obtain ⟨x,hx⟩ := o.surj _ this
  refine ⟨c.κ x, fun v ↦ ?_⟩
  rw [← hz v,c.res_κ,← map_sub,t v,map_sub]
  change _ ∣ f v - o.ord v (embed v.val x)
  rw [hx]
  exact ⟨f v / p, sub_eq_iff_eq_add'.mpr (Int.emod_add_mul_ediv ..).symm⟩

theorem base [DiscreteTopology A] (t : o.Test c)
    {U : Type} [AddCommGroup U] (u : U →+ Additive Kˣ)
    (inj : Function.Injective u)
    (units : ∀ x, (∀ v, o.ord v (embed v.val x) = 0) ↔ ∃ y, u y = x) :
    KBase c u where
  cover := GS.surjective S
  inj := inj
  sat x y e := by
    refine (units x).mp (fun v ↦ ?_)
    have h := (units _).mpr ⟨y,e.symm⟩ v
    rw [map_nsmul,map_nsmul,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (NeZero.ne _)
  range := by
    ext y
    rw [inflates]
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := c.κ_surj y
      let f v := o.ord v (embed v.val x)
      have dv (v) : (p : ℤ) ∣ f v :=
        (t v _).mp (by rw [embed,← c.res_κ]; exact h v)
      obtain ⟨a,ha⟩ := o.surj (fun v ↦ f v / p)
        ((o.fin x).mono fun v hv ↦ by rw [show f v = 0 from hv,Int.zero_ediv])
      have m (v) : o.ord v (embed v.val (x - p • a)) = 0 := by
        rw [map_sub,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,ha,Int.mul_ediv_cancel' (dv v)]
        exact sub_self _
      obtain ⟨z,hz⟩ := (units _).mp m
      exact ⟨z,by rw [AddMonoidHom.comp_apply,hz,map_sub,
        (c.κ_zero _).mpr ⟨a,rfl⟩, sub_zero]⟩
    · rintro ⟨x,rfl⟩ v
      rw [AddMonoidHom.comp_apply,c.res_κ,t]
      change _ ∣ o.ord v (embed v.val (u x))
      rw [(units _).mpr ⟨x,rfl⟩ v]
      exact dvd_zero _

end OAI.GroupTheory.Langlands.GC.Out
