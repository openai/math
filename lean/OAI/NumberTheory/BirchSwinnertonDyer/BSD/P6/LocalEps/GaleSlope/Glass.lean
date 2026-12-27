module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopeJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate

/-!
# Turning potential crystalline periods into columns

With the Tate twist built in.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

variable {V : CRep ℚ_[p] (Gp p)}
variable (b : Coord V)

def dropFn (x : Air p V) (i : b.ι) : BCris p :=
  ((BDR.mem_cris_iff p _).mp (x.mem_cris (b.b.coord i))).choose

lemma dropFn_spec (x : Air p V) (i : b.ι) :
    algebraMap _ (BDR p) (dropFn b x i) = x.val (b.b.coord i) :=
  ((BDR.mem_cris_iff p _).mp (x.mem_cris (b.b.coord i))).choose_spec

def dropCol : Air p V →ₗ[ℚ_[p]] b.ι → BCris p where
  toFun := dropFn b
  map_add' x y := by
    funext i
    apply BCris.inj
    rw [Pi.add_apply, map_add, dropFn_spec, dropFn_spec, dropFn_spec]
    rfl
  map_smul' c x := by
    funext i
    apply BCris.inj
    rw [Pi.smul_apply, algebraMap.smul, dropFn_spec, dropFn_spec]
    rfl

lemma dropCol_spec (x : Air p V) (i : b.ι) :
    algebraMap _ (BDR p) (dropCol b x i) = x.val (b.b.coord i) :=
  dropFn_spec b x i


lemma dropCol_snow (a : Snow p) :
    ∃ c : BCris p, ∀ x : Air p V, dropCol b (a • x) = c • dropCol b x := by
  obtain ⟨c,hc⟩ := (BDR.mem_cris_iff p _).mp (Snow.bdr_mem p a)
  refine ⟨c, fun x => funext fun i => BCris.inj p ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, dropCol_spec, dropCol_spec, hc,
    Air.val_smul, Periods.smul_apply, Algebra.smul_def]

lemma dropCol_phi [Module.Finite ℚ_[p] V] (x : Air p V) (i : b.ι) :
    BCris.phi (dropCol b x i) = dropCol b (Air.phi p V x) i := by
  apply BCris.inj
  rw [BCris.algebraMap_phi, dropCol_spec, dropCol_spec]
  rfl

lemma dropCol_gal (g : Gp p) (x : Air p V) (i : b.ι) :
    (∑ j, b.ρ g i j • (g • dropCol b x j)) = dropCol b (Air.gal p V g x) i := by
  have e : (b.b.coord i).comp (V.ρ g) = ∑ j, b.ρ g i j • b.b.coord j := by
    apply b.b.ext
    intro j
    simp [LinearMap.sum_apply, Basis.coord_apply, Finsupp.single_apply,
      Coord.ρ, LinearMap.toMatrix_apply]
  apply BCris.inj
  rw [map_sum, dropCol_spec, Air.val_gal, Periods.gal_apply, e]
  change _ = g • _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [algebraMap.smul, algebraMap.smul', dropCol_spec, map_smul, smul_comm g]


lemma dropCol_span (h : IsPCris p V) (i : b.ι) :
    Pi.single i 1 ∈ Submodule.span (BCris p) (Set.range (dropCol b)) := by
  obtain ⟨L,h⟩ := h
  let S := Submodule.span (BCris p) (Set.range (dropCol b))
  have aux (y : Periods p V) (hy : y ∈ D.span .cris L (V.res L.iota)) :
      ∃ z ∈ S, ∀ j, algebraMap _ (BDR p) (z j) = y (b.b.coord j) := by
    induction hy using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨x,hx,a,ha,rfl⟩ := e
      obtain ⟨c,rfl⟩ := (BDR.mem_cris_iff p _).mp ha
      let u := Air.ofCris V L ⟨x,hx⟩
      refine ⟨c • dropCol b u, S.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩), fun j => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, map_mul, dropCol_spec]
      rfl
    | zero => exact ⟨0, S.zero_mem, fun _ => map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,eu⟩ := hx
      obtain ⟨v,hv,ev⟩ := hy
      exact ⟨u+v, S.add_mem hu hv, fun j => by rw [Pi.add_apply, map_add, eu, ev]; rfl⟩
    | smul a y _ hy =>
      obtain ⟨u,hu,eu⟩ := hy
      exact ⟨a • u, S.smul_of_tower_mem _ hu, fun j => by
        rw [Pi.smul_apply, algebraMap.smul, eu]; rfl⟩
  obtain ⟨z,hz,e⟩ := aux (Periods.pure p V (b.b i)) (h.spans _)
  suffices Pi.single i 1 = z from this.symm ▸ hz
  funext j
  apply BCris.inj
  rw [e, Periods.pure_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    Pi.single_apply]
  simp only [eq_comm (a := i)]
  split <;> simp


variable (K : Base p)

/-- Right inclusion. -/
def pane : BCris p →ₐ[ℚ_[p]] JoinRing K :=
  Algebra.TensorProduct.includeRight

lemma pane_gal (g : Gp p) (x : BCris p) :
    JoinRing.gal K g (pane K x) = pane K (g • x) := JoinRing.gal_tmul ..

lemma pane_phi (x : BCris p) :
    JoinRing.phi K (pane K x) = pane K (BCris.phi x) := JoinRing.phi_tmul ..

/-- Columns for the Join construction. -/
def glass : Air p V →ₗ[ℚ_[p]] b.ι → JoinRing K where
  toFun x i := pane K (BCris.t p * dropCol b x i)
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' c x := by
    funext i
    simp

lemma glass_apply (x : Air p V) (i : b.ι) :
    glass b K x i = pane K (BCris.t p * dropCol b x i) := rfl

lemma glass_snow (a : Snow p) :
    ∃ c : JoinRing K, ∀ x : Air p V, glass b K (a • x) = c • glass b K x := by
  obtain ⟨c,h⟩ := dropCol_snow b a
  refine ⟨pane K c, fun x => funext fun i => ?_⟩
  rw [glass_apply, Pi.smul_apply, glass_apply, h, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm, map_mul]

lemma glass_phi [Module.Finite ℚ_[p] V] (x : Air p V) (i : b.ι) :
    JoinRing.phi K (glass b K x i) =
      (p : K) • glass b K (Air.phi p V x) i := by
  have h : BCris.phi (BCris.t p) = (p : BCris p) * BCris.t p := BCris.inj p (by
    rw [BCris.algebraMap_phi, map_mul, map_natCast, BCris.algebraMap_t, BDR.phi_t])
  rw [glass_apply, pane_phi, map_mul BCris.phi, dropCol_phi, glass_apply, h, mul_assoc,
    map_mul, Algebra.smul_def, map_natCast, map_natCast]

lemma glass_gal (g : Gp p) (x : Air p V) (i : b.ι) :
    (∑ j, b.ρ g i j • JoinRing.gal K g (glass b K x j)) =
      tateChar ℚ_[p] p ℚ_[p] 1 g • glass b K (Air.gal p V g x) i := by
  simp_rw [glass_apply, pane_gal, ← map_smul (pane K)]
  rw [← map_sum, tateChar_one, ← chiQp_apply, ← dropCol_gal, Finset.mul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul', BCris.smul_t, smul_mul_assoc, mul_smul_comm (b.ρ g i j), smul_comm]


lemma glass_span (h : IsPCris p V) (i : b.ι) :
    Pi.single i 1 ∈ Submodule.span (JoinRing K) (Set.range (glass b K)) := by
  let S := Submodule.span (JoinRing K) (Set.range (glass b K))
  have aux (x : b.ι → BCris p) (hx : x ∈ Submodule.span (BCris p) (Set.range (dropCol b))) :
      (fun j => pane K (x j)) ∈ S := by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp (BCris.isUnit_t p)
      convert S.smul_mem (pane K u) (show glass b K x ∈ S from Submodule.subset_span ⟨_,rfl⟩)
        using 1
      funext j
      rw [Pi.smul_apply, glass_apply, smul_eq_mul, ← map_mul, ← mul_assoc, hu, one_mul]
    | zero => simpa only [Pi.zero_apply, map_zero] using! S.zero_mem
    | add x y _ _ hx hy =>
      convert S.add_mem hx hy using 1
      funext j; simp
    | smul a x _ hx =>
      convert S.smul_mem (pane K a) hx using 1
      funext j; simp
  convert aux _ (dropCol_span b h i) using 1
  funext j
  simp [Pi.single_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
