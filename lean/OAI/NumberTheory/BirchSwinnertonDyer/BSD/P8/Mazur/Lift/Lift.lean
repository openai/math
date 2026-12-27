module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Tides
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts

/-!
# Lifting stage logarithms to the tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open Common Comparator.Kato
open Comparator.Kato.Compass (tide)
open scoped Classical LocalNorm

namespace Lift
open Filter Function

variable (p : Primes) (E : EC ℚ) (s : ℚ)

def incl (n : ℕ) : E.pts (tide p n) →+ E.pts (Sky p) :=
  E.mapPts ((emb p n).restrictScalars ℚ)

def ell (n : ℕ) : E.pts (tide p n) →+ Sky p :=
  (emb p n).toAddMonoidHom.comp (stageLog E s)

theorem incl_inj (n) : Injective (incl p E n) := E.mapPts_injective _

private theorem eventual_emb (x : Sky p) : ∀ᶠ n in atTop, ∃ y, emb p n y = x := by
  obtain ⟨m,hm⟩ := level_exists x
  exact (eventually_ge_atTop m).mono (fun n h => exists_emb (level_mono p h hm))

private theorem lift_ring {S : Type} [CommRing S] (a : ℚ →+* S) (ha : a.FiniteType)
    (f : S →+* Sky p) :
    ∀ᶠ n in atTop, ∃ g : S →+* tide p n, (emb p n).toRingHom.comp g = f := by
  let := a.toAlgebra
  obtain ⟨⟨t,ht⟩⟩ := ha
  have h : ∀ᶠ n in atTop, ∀ x ∈ t, ∃ y, emb p n y = f x :=
    (eventually_all_finset _).mpr (fun x _ => eventual_emb p (f x))
  filter_upwards [h] with n hn
  let i := (emb p n).restrictScalars ℚ
  let b : S →ₐ[ℚ] Sky p := ⟨f,DFunLike.congr_fun (Subsingleton.elim (f.comp a) _)⟩
  have le : ⊤ ≤ i.range.comap b := by rw [← ht]; exact Algebra.adjoin_le (fun x hx => hn x hx)
  let e := AlgEquiv.ofInjective i i.injective
  let c := b.codRestrict i.range (fun x => le (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℚ S)))
  refine ⟨(e.symm.toAlgHom.comp c).toRingHom, RingHom.ext (fun x => ?_)⟩
  exact congrArg Subtype.val (e.apply_symm_apply (c x))

theorem lifts (x : E.pts (Sky p)) :
    ∀ᶠ n in atTop, ∃ y, incl p E n y = x := by
  obtain ⟨c,h⟩ := E.space.exists_affChart_contains x
  filter_upwards [lift_ring p c.a c.finiteType (c.lift h)] with n hn
  obtain ⟨g,hg⟩ := hn
  refine ⟨E.map g (Subsingleton.elim ..) c.pt, ?_⟩
  exact (E.map_map g _ (emb p n).toRingHom (Subsingleton.elim ..) c.pt).trans
    ((E.space.map_congr hg c.pt).trans (c.map_lift h))

private theorem ell_map {m n : ℕ} (i : tide p m →ₐ[K p] tide p n) (x : E.pts (tide p m)) :
    ell p E s n (E.mapPts (i.restrictScalars ℚ) x) = emb p n (i (stageLog E s x)) := by
  exact congrArg (emb p n) (stageLog_map E s _ i.toLinearMap.continuous_of_finiteDimensional x)

private theorem tower {B F : Type} [Field B] [Field F] [Algebra B F]
    {a b c : IntermediateField B F} (ab : a ≤ b) (bc : b ≤ c) :
    ∃ i : a →ₐ[B] b, ∀ z, IntermediateField.inclusion bc (i z) =
      IntermediateField.inclusion (ab.trans bc) z :=
  ⟨IntermediateField.inclusion ab, fun _ => rfl⟩

private theorem tower_tide {m n : ℕ} (h : m ≤ n) :
    ∃ i : tide p m →ₐ[K p] tide p n, ∀ z, emb p n (i z) = emb p m z :=
  tower (tide_mono p h) (tide_le p n)

private theorem climb {m n : ℕ} (h : m ≤ n) (x : E.pts (tide p m)) :
    ∃ y, incl p E n y = incl p E m x ∧ ell p E s n y = ell p E s m x := by
  obtain ⟨i,hi⟩ := tower_tide p h
  refine ⟨E.mapPts (i.restrictScalars ℚ) x, ?_, ?_⟩
  · have e : ((emb p n).restrictScalars ℚ).comp (i.restrictScalars ℚ) =
        (emb p m).restrictScalars ℚ := AlgHom.ext hi
    exact (E.mapPts_mapPts _ _ x).trans (congrArg (fun j => E.mapPts j x) e)
  · exact (ell_map p E s i x).trans (hi _)

private theorem persists (m : ℕ) (x : E.pts (tide p m)) :
    ∀ᶠ n in atTop, ∀ y, incl p E n y = incl p E m x → ell p E s n y = ell p E s m x := by
  filter_upwards [eventually_ge_atTop m] with n h y hy
  obtain ⟨z,hz,e⟩ := climb p E s h x
  rwa [incl_inj p E n (hy.trans hz.symm)]

private theorem total :
    ∃ f : E.pts (Sky p) →+ Sky p, ∀ n x, f (incl p E n x) = ell p E s n x := by
  have ex (x) :
      ∃ z : Sky p, ∀ᶠ n in atTop, ∃ y, incl p E n y = x ∧ ell p E s n y = z := by
    obtain ⟨m,y,rfl⟩ := (lifts p E x).exists
    exact ⟨_, (eventually_ge_atTop m).mono (fun _ h => climb p E s h y)⟩
  choose f hf using ex
  have e n x : f (incl p E n x) = ell p E s n x := by
    obtain ⟨m,⟨y,hy,h⟩,ht⟩ := ((hf (incl p E n x)).and (persists p E s n x)).exists
    exact h.symm.trans (ht y hy)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, e⟩
  · simpa using e 0 0
  · intro x y
    change f (x+y) = f x + f y
    obtain ⟨n,⟨a,rfl⟩,b,rfl⟩ := ((lifts p E x).and (lifts p E y)).exists
    rw [← map_add,e,e,e,map_add]

@[no_expose] def skyLog : E.pts (Sky p) →+ Sky p := (total p E s).choose

theorem sky_incl (n) (x) : skyLog p E s (incl p E n x) = ell p E s n x :=
  (total p E s).choose_spec n x

theorem sky_spin (a : A p) (x : E.pts (Sky p)) :
    skyLog p E s (E.mapPts ((spin p a).toAlgHom.restrictScalars ℚ) x) = spin p a (skyLog p E s x) := by
  obtain ⟨n,y,rfl⟩ := (lifts p E x).exists
  let i := (gal p n (reduce p n a)).toAlgHom
  have h z : emb p n (i z) = spin p a (emb p n z) :=
    (emb_gal ..).trans (seat_reduce a (emb_mem n z))
  have e :
      ((spin p a).toAlgHom.restrictScalars ℚ).comp ((emb p n).restrictScalars ℚ) =
        ((emb p n).restrictScalars ℚ).comp (i.restrictScalars ℚ) :=
    AlgHom.ext (fun z => (h z).symm)
  rw [sky_incl,incl,E.mapPts_mapPts,e,← E.mapPts_mapPts,← incl,sky_incl,ell_map,h]
  rfl

def layer (n : ℕ) : Submodule (Z p) (Sky p) where
  __ := (ell p E s n).range
  smul_mem' c _ h := by
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,hy⟩ := stageLog_stable E s p c (K := tide p n) (show stageLog E s x ∈ _ from ⟨x,rfl⟩)
    refine ⟨y,?_⟩
    change emb p n (stageLog E s y) = c • emb p n (stageLog E s x)
    rw [hy,map_mul,← IsScalarTower.algebraMap_smul (K p),Algebra.smul_def]
    exact congrArg (· * _) ((emb p n).commutes c)

theorem layer_mono : Monotone (layer p E s) := by
  rintro m n h _ ⟨x,rfl⟩
  obtain ⟨y,-,hy⟩ := climb p E s h x
  exact ⟨y,hy⟩

theorem floor (z) :
    z ∈ ⨆ n, layer p E s n ↔ ∃ x, skyLog p E s x = z := by
  rw [Submodule.mem_iSup_of_directed _ (layer_mono p E s).directed_le]
  constructor
  · rintro ⟨n,x,rfl⟩
    exact ⟨_,sky_incl p E s n x⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨n,y,rfl⟩ := (lifts p E x).exists
    exact ⟨n,y,(sky_incl p E s n y).symm⟩

theorem stable (a : A p) (z) (h : z ∈ ⨆ n, layer p E s n) :
    spin p a z ∈ ⨆ n, layer p E s n := by
  rw [floor] at h ⊢
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,sky_spin p E s a x⟩

theorem full (hs : s ≠ 0) (z) :
    ∃ r : ℕ, p.val^r • z ∈ ⨆ n, layer p E s n := by
  obtain ⟨n,y,rfl⟩ := (eventual_emb p z).exists
  obtain ⟨r,x,h⟩ := stageLog_absorb E s p hs y
  refine ⟨r,le_iSup (layer p E s) n ⟨x,?_⟩⟩
  exact (congrArg (emb p n) h).trans (map_nsmul ..)

end Lift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
