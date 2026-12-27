module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge.ReadsDual
open CRep

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
  {z z' : GalAbs K → V} {x x' : DR K V} {i : ℤ}

lemma mono (h : ReadsDual K V z x i) {j : ℤ} (hj : j ≤ i) : ReadsDual K V z x j :=
  let ⟨b,hb,e⟩ := h
  ⟨b,hb,fun g => Periods.fil_anti p V hj (e g)⟩

lemma add (h : ReadsDual K V z x i) (h' : ReadsDual K V z' x' i) :
    ReadsDual K V (z+z') (x+x') i := by
  obtain ⟨b,hb,e⟩ := h
  obtain ⟨b',hb',e'⟩ := h'
  refine ⟨b+b', Submodule.add_mem _ hb hb', fun g => ?_⟩
  rw [Pi.add_apply, map_add, D.val_add, smul_add, map_add, add_sub_add_comm,
    add_sub_add_comm (Periods.gal K V g b), add_sub_add_comm]
  exact Submodule.add_mem _ (e g) (e' g)

lemma smul (h : ReadsDual K V z x i) (a : ℚ_[p]) :
    ReadsDual K V (a • z) (a • x) i := by
  obtain ⟨b,hb,e⟩ := h
  refine ⟨a • b, Submodule.smul_of_tower_mem _ _ hb, fun g => ?_⟩
  rw [Pi.smul_apply, map_smul, D.val_smul, LinearMap.map_smul_of_tower, smul_comm _ a,
    ← smul_sub, ← smul_sub, ← smul_sub]
  exact Submodule.smul_of_tower_mem _ _ (e g)

lemma coboundary (v : V) (i : ℤ) : ReadsDual K V (V.coboundary v) 0 i := by
  refine ⟨_, periods_pure_fil K V v, fun g => ?_⟩
  rw [coboundary_apply, map_sub, Periods.gal_pure, D.val_zero, smul_zero, sub_zero, sub_self]
  exact Submodule.zero_mem _

lemma move (h : ReadsDual K V z x i) (e : x-x' ∈ DR.fil K V i) :
    ReadsDual K V z x' i := by
  rw [DR.mem_fil, D.val_sub] at e
  obtain ⟨b,hb,r⟩ := h
  refine ⟨b,hb,fun g => ?_⟩
  convert Submodule.add_mem _ (r g) (Submodule.smul_of_tower_mem _ (logChi K g) e) using 1
  rw [smul_sub]
  abel

end BSD.Common.Hodge.ReadsDual

namespace BSD.Common.Hodge.ReadsDual
open CRep CategoryTheory

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
  {z : GalAbs K → V} {x : DR K V} {i : ℤ}

lemma map (h : ReadsDual K V z x i) {W : CRep ℚ_[p] (GalAbs K)} (f : V ⟶ W) :
    ReadsDual K W (fun g => f (z g)) (DR.map K f x) i := by
  obtain ⟨b,hb,r⟩ := h
  refine ⟨_, Periods.map_mem_fil f.hom hb, fun g => ?_⟩
  rw [DR.map, D.val_map, Periods.gal_map K V W g f.hom (f.comm g)]
  have := Periods.map_mem_fil f.hom (r g)
  rw [map_sub, map_sub, LinearMap.map_smul_of_tower, Periods.map_pure, map_sub] at this
  exact this

end BSD.Common.Hodge.ReadsDual

end OAI.NumberTheory.BirchSwinnertonDyer
