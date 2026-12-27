module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Top cohomology by coinvariants

A corollary of PTCard at finite levels; useful also integrally and in families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory
variable {R F : Type} [CommRing R] [NontriviallyNormedField F]
variable (M : CRep R (GalAbs F)) (p : Nat.Primes) [Algebra ℤ_[p] R]

/-- Augmentation image after twist by -1. -/
def fog : Submodule R M :=
  ⨆ g, LinearMap.range (M.ρ g - (algebraMap ℤ_[p] R (cyc F p g)) • LinearMap.id)

theorem mem_fog (g : GalAbs F) (x : M) :
    M.ρ g x - algebraMap ℤ_[p] R (cyc F p g) • x ∈ M.fog p :=
  by unfold fog; exact Submodule.mem_iSup_of_mem g ⟨x,rfl⟩

theorem fog_le {N : Submodule R M}
    (h : ∀ g x, M.ρ g x - algebraMap ℤ_[p] R (cyc F p g) • x ∈ N) :
    M.fog p ≤ N :=
  iSup_le fun g y hy => by obtain ⟨x,rfl⟩ := hy; exact h g x

private lemma killed [Finite M] : ∃ n, KilledBy (p.val^n) M := by
  let a := (Nat.card M : ℤ_[p])
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hu := PadicInt.unitCoeff_spec ha
  use a.valuation
  intro x
  have hb : algebraMap ℤ_[p] R a • x = 0 := by
    let := Fintype.ofFinite M
    simp [a, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero]
  rw [hu, map_mul, mul_smul] at hb
  simpa only [map_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using
    ((PadicInt.unitCoeff ha).isUnit.map _).smul_eq_zero.mp hb

open muRep
variable [LocalFld F]

private lemma cycAct {n : ℕ} (h : KilledBy (p.val^n) M)
    (f : M →+ muRep F (p.val^n)) (g : GalAbs F) (x : M) :
    (muRep F (p.val^n)).ρ g (f x) = f (algebraMap ℤ_[p] R (cyc F p g) • x) := by
  let a := (cycMod F (p.val^n) g).val.val
  have hd : (cyc F p g).val - a ∈ RingHom.ker (PadicInt.toZModPow n) := by
    simp [a, RingHom.mem_ker, cyc_toZModPow]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hd
  obtain ⟨b,hb⟩ := hd
  rw [sub_eq_iff_eq_add.mp hb, map_add, map_natCast, add_smul, map_mul, mul_smul]
  simp only [map_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, h _, zero_add, map_nsmul]
  apply muRep.ext
  rw [val_ρ, val_nsmul]
  exact cycMod_spec g (pow_val (f x))

/-- Local PT count for a finite module, as a twisted coinvariant formula. -/
theorem card_H2_local [Finite M] [DiscreteTopology M] :
    Nat.card (M.H 2) = Nat.card (M ⧸ M.fog p) := by
  obtain ⟨n,h⟩ := killed M p
  let A := M ⧸ M.fog p
  let π : M →+ A := (M.fog p).mkQ.toAddMonoidHom
  let N := muRep F (p.val^n)
  have ps : Function.Surjective π := Submodule.mkQ_surjective _
  have hc : CyclicOf (p.val^n) N := ⟨NeZero.ne _, inferInstance, card _ _⟩
  have hk : KilledBy (p.val^n) A := by
    intro x
    obtain ⟨x,rfl⟩ := ps x
    rw [← map_nsmul, h, map_zero]
  have := Finite.of_surjective π ps
  change Nat.card (M.H 2) = Nat.card A
  rw [M.card_H_local_two_hom h, ← hc.card_hom hk]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun f => Hom.ofAdd (f.comp π) ?_ continuous_of_discreteTopology) ?_)
  · intro g x
    rw [cycAct M p h]
    apply congrArg f
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (M.mem_fog p g x)
  constructor
  · intro f f' he
    ext x
    obtain ⟨x,rfl⟩ := ps x
    exact congrArg (fun h : M.ab ⟶ N => h x) he
  intro f
  suffices hvan : (M.fog p).toAddSubgroup ≤ f.hom.toAddMonoidHom.ker by
    exact ⟨QuotientAddGroup.lift _ _ hvan, hom_ext fun _ => rfl⟩

  intro x hx
  change x ∈ M.fog p at hx
  change f.hom.toAddMonoidHom x = 0
  refine Submodule.iSup_induction (motive := fun x => f.hom.toAddMonoidHom x = 0)
    _ hx ?_ (map_zero _) ?_
  · intro g x hx
    obtain ⟨y,rfl⟩ := hx
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      ← cycAct M p h]
    exact sub_eq_zero.mpr (f.comm g y)
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

omit [LocalFld F] in
theorem map_fog {N : CRep R (GalAbs F)} (f : M ⟶ N) (hf : Function.Surjective f) :
    (M.fog p).map f.hom = N.fog p := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (M.fog_le p ?_)) (N.fog_le p ?_)
  · intro g x
    rw [Submodule.mem_comap, map_sub, map_smul, f.comm]
    apply mem_fog
  · intro g x
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨_, M.mem_fog p g y, by rw [map_sub, map_smul, f.comm]⟩

/-- Inertia augmentation image. -/
def soot : Submodule R M :=
  ⨆ g : localInertia F, LinearMap.range (M.ρ g - LinearMap.id)

theorem mem_soot {g : GalAbs F} (hg : g ∈ localInertia F) (x : M) :
    M.ρ g x - x ∈ M.soot := by
  unfold soot
  exact Submodule.mem_iSup_of_mem (⟨g,hg⟩ : localInertia F) ⟨x,rfl⟩

theorem soot_le {N : Submodule R M}
    (h : ∀ g ∈ localInertia F, ∀ x, M.ρ g x - x ∈ N) :
    M.soot ≤ N :=
  iSup_le fun g y hy => by obtain ⟨x,rfl⟩ := hy; exact h g g.property x

theorem soot_stable (g : GalAbs F) :
    M.soot ≤ M.soot.comap (M.ρ g) := by
  refine M.soot_le fun t ht x => ?_
  have ht' : g*t*g⁻¹ ∈ localInertia F := Subgroup.Normal.conj_mem inferInstance t ht g
  simpa [← Module.End.mul_apply, ← map_mul] using M.mem_soot ht' (M.ρ g x)

/-- Action on inertia coinvariants. -/
def ash : Representation R (GalAbs F) (M ⧸ M.soot) :=
  M.ρ.quotient M.soot M.soot_stable

theorem ash_mkQ (g : GalAbs F) (x : M) :
    M.ash g (M.soot.mkQ x) = M.soot.mkQ (M.ρ g x) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
