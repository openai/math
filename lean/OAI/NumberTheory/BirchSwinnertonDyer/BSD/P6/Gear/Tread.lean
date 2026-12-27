module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Minor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Reflect.Spindle


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear

open _root_.CategoryTheory CategoryTheory Limits SharedCat Depth P3 P3.Vol Precision Germ P3.Paired
open P4 Invariant Route

attribute [local irreducible] FlagBan.instPreadditive

public theorem gears :
    ∀ k : ℤ, Epoch.boundary + 1 ≤ k → ∀ r : ℕ, k+11 ≤ r →
    ∀ (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (X : Entries S),
    ∃ (b : PBase B.R.W.arch Unit) (A : CochainComplex (PCat b) ℤ)
      (p : PMor (k+9) A A) (seed : Seed A p),
    (∀ n, ((A.X n).l ()).Thin) ∧
    Nonempty (Plenty B.toContext ((Finset.range r).map B.axis) (seed.aim k (by omega))) ∧
    (∀ d : Datum B,
      ∃ h : (seed.aim k (by omega)).Supported (flagOps d.main),
        ∀ m (hm : m+1 ≤ k) i D, Nonempty
          ((((seed.aim k (by omega)).target m hm).minor d.main (h.target m hm)).packet i D ≅
              (Pair.map (growth (O i D)) ((analyticY d S hs).obj X)).complex.homology (m+1))) ∧
    (∀ n : ℤ, n ≤ 0 ∨ Epoch.boundary + 1 < n → ∀ (d : Datum B) i D,
      IsZero ((Pair.map (growth (O i D)) ((analyticY d S hs).obj X)).complex.homology n)) ∧
    1 ≤ k ∧ ∀ d : Datum B, (b.S () : Set _) ⊆ flagOps d.main :=
  by
    intro k hk r hr B S hs X
    obtain ⟨A,p,seed,t,u,v⟩ := Reflect.spindle B S hs X k (by omega) r (by omega)
    have covers (d : Datum B) := Reflect.carries d (Reflect.sample_zone B r)
    refine ⟨_, A, p, seed, t, u, ?_, ?_, by omega, covers⟩
    · intro d
      refine ⟨(seed.supported_aim k _).mono (covers d), ?_⟩
      intro m hm i D
      exact v m (by omega) d.base (Reflect.carries d) i D _ (Reflect.models S hs X d i D _)
    · intro n hn d i D
      exact (Reflect.models S hs X d i D n).outside hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear
