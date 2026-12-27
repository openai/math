module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Pay.Debt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# PID pricing with cohomological divisor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Module
variable {R S : Type} [CommRing R] [CommRing S]
  (p : Nat.Primes) {K : Type} [NormedField K]


variable {ι : Type} [Fintype ι]

/-- Send coefficients to linear combination. -/
def band (R : Type) [CommRing R] {X : Type} [AddCommGroup X] [Module R X]
    (v : ι → X) : (ι → R) →ₗ[R] X :=
  Fintype.linearCombination R v

abbrev Rest (R : Type) [CommRing R] {X : Type} [AddCommGroup X] [Module R X]
    (v : ι → X) := X ⧸ (band R v).range

section Band
variable {X Y : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] {σ : R →+* S} (R) (v : ι → X)

lemma band_apply (r) : band R v r = ∑ i, r i • v i := rfl

@[simp] lemma band_single [DecidableEq ι] (i) (r) :
    band R v (Pi.single i r) = r • v i := by
  simp [band_apply, Pi.single_apply, ite_smul]

@[simp] lemma band_basis (i) : band R v (Pi.basisFun R ι i) = v i := by
  classical
  simp

lemma band_bijective (b : Basis ι R X) : Bijective (band R b) := by
  let e := (Pi.basisFun R ι).equiv b (Equiv.refl ι)
  have : band R b = e.toLinearMap := (Pi.basisFun R ι).ext fun i => by
    simp [e]
  rw [this]
  exact e.bijective

variable {R}

lemma map_bandₛ [Module S Y] (f : X →ₛₗ[σ] Y) (w : ι → Y)
    (h : ∀ i, f (v i) = w i) (r) :
    f (band R v r) = band S w (σ ∘ r) := by
  simp only [band_apply, map_sum, LinearMap.map_smulₛₗ, h, Function.comp_apply]

lemma map_band [Module R Y] (f : X →ₗ[R] Y) (w : ι → Y) (h : ∀ i, f (v i) = w i) (r) :
    f (band R v r) = band R w r :=
  map_bandₛ v f w h r

lemma basis_of_band (h : Bijective (band R v)) : ∃ b : Basis ι R X, ⇑b = v :=
  ⟨(Pi.basisFun R ι).map (LinearEquiv.ofBijective _ h), funext fun i => by simp⟩

def restEquiv [Module R Y] (w : ι → Y) (e : X ≃ₗ[R] Y) (h : ∀ i, e (v i) = w i) :
    Rest R v ≃ₗ[R] Rest R w :=
  Submodule.Quotient.equiv _ _ e (by
    rw [← LinearMap.range_comp]
    exact congrArg _ (LinearMap.ext fun _ => map_band v e.toLinearMap w h _))

end Band

namespace Music

open LinearMap
variable {I : Tracks} (M : Music R I)

abbrev Im : Submodule R M.C.X2 := range M.C.d1

/-- The upper differential hits a free submodule of full rank,
with chosen lift into the middle term. -/
structure Roof where
  b : Basis I.I2 R M.Im
  t : M.Im →ₗ[R] M.C.X1
  dt (x) : M.C.d1 (t x) = x.val

namespace Map

variable {M} {N : Music K I} {σ : R →+* K} (f : Map σ M N)

private lemma roof_surjective (b : Basis ι R M.Im)
    (h : N.C.Pure) :
    Surjective (band K (fun i => f.m.f2 (b i).val)) := by
  intro x
  obtain ⟨y,rfl⟩ := h.surjective x
  let S := (band K (fun i => f.m.f2 (b i).val)).range
  change N.C.d1 y ∈ S
  rw [← N.b1.sum_repr y, map_sum]
  refine S.sum_mem (fun i _ => ?_)
  rw [map_smul]
  apply S.smul_mem
  rw [← f.m_b1]
  let z := M.b1 i
  obtain ⟨r,hr⟩ := (band_bijective R b).2 (M.C.d1.rangeRestrict z)
  refine ⟨σ ∘ r,?_⟩
  rw [f.m.comm1, ← map_bandₛ b (f.m.f2.comp M.Im.subtype) (fun i => f.m.f2 (b i).val)
    (fun _ => rfl) r, hr]
  rfl

include f in
lemma roof [IsDomain R] [IsPrincipalIdealRing R]
    (h : N.C.Pure) : Nonempty M.Roof := by
  have := M.free2
  have := M.finite2
  let b := Module.Free.chooseBasis R M.Im
  have hle := M.Im.finrank_le
  rw [finrank_eq_card_basis b, finrank_eq_card_basis M.b2] at hle
  have hge := finrank_le_finrank_of_surjective (f.roof_surjective b h)
  rw [finrank_eq_card_basis N.b2, finrank_eq_card_basis (Pi.basisFun ..)] at hge
  obtain ⟨t,ht⟩ := projective_lifting_property M.C.d1.rangeRestrict (.id : M.Im →ₗ[R] _)
    (range_eq_top.mp (range_rangeRestrict _))
  exact ⟨b.reindex (Fintype.equivOfCardEq (hle.antisymm hge)), t,
    fun x => congrArg Subtype.val (DFunLike.congr_fun ht x)⟩

lemma roof_basis (d : M.Roof) (h : N.C.Pure) :
    ∃ b : Basis I.I2 K N.C.X2, ∀ i, f.m.f2 (d.b i) = b i := by
  have := N.finite2
  have hs := f.roof_surjective d.b h
  have hi := (injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_eq_card_basis N.b2, finrank_eq_card_basis (Pi.basisFun ..)])).mpr hs
  obtain ⟨b,e⟩ := basis_of_band _ ⟨hi,hs⟩
  exact ⟨b,congrFun e.symm⟩

lemma z_surjective [IsDomain R] [IsPrincipalIdealRing R]
    (hσ : Surjective σ) (h : N.C.Pure) : Surjective f.m.z := by
  obtain ⟨d⟩ := f.roof h
  obtain ⟨b,hb⟩ := f.roof_basis d h
  rintro ⟨x,hx : N.C.d1 _ = 0⟩
  obtain ⟨z,rfl⟩ := f.b1.surjective hσ x
  obtain ⟨r,hr⟩ := (band_bijective R d.b).2 (M.C.d1.rangeRestrict z)
  have e : σ ∘ r = 0 := (band_bijective K b).1 (by
    rw [map_zero, ← map_bandₛ d.b (f.m.f2.comp M.Im.subtype) b hb, hr]
    rw [f.m.comm1] at hx
    exact hx)
  have hd : f.m.f1 (d.t (M.C.d1.rangeRestrict z)) = 0 := by
    rw [← hr]
    change (f.m.f1.comp d.t) _ = _
    rw [map_bandₛ d.b (f.m.f1.comp d.t) _ (fun _ => rfl), e, map_zero]
  refine ⟨⟨z - d.t (M.C.d1.rangeRestrict z), ?_⟩, Subtype.ext ?_⟩
  · rw [mem_ker, map_sub, d.dt, sub_eq_zero]; rfl
  · change f.m.f1 (_ - _) = _
    rw [map_sub,hd,sub_zero]

lemma h1_surjective [IsDomain R] [IsPrincipalIdealRing R]
    (hσ : Surjective σ) (h : N.C.Pure) : Surjective f.m.h1 :=
  Trio.Map.h1_surjective (f.z_surjective hσ h)

end Map

namespace Roof
variable {M} (d : M.Roof)

def down : M.C.X1 →ₗ[R] M.C.Z :=
  (LinearMap.id - d.t.comp M.C.d1.rangeRestrict).codRestrict _
    (fun x => by rw [mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, comp_apply, d.dt, sub_eq_zero]; rfl)

lemma down_val (x) : (d.down x).val = x - d.t (M.C.d1.rangeRestrict x) := rfl

lemma down_val' (x : M.C.Z) : d.down x = x := by
  have h : M.C.d1.rangeRestrict x = 0 := Subtype.ext x.2
  apply Subtype.ext
  rw [d.down_val, h, map_zero, sub_zero]

lemma down_up (x) : d.down (d.t x) = 0 := by
  apply Subtype.ext
  rw [d.down_val, show M.C.d1.rangeRestrict (d.t x) = x from Subtype.ext (d.dt x),
    sub_self]
  rfl

lemma down_surjective : Surjective d.down :=
  fun x => ⟨x,d.down_val' x⟩

variable (v : ι → M.C.Z)

/-- Linear map of the three blocks of columns. -/
def up : ((M.C.X0 × (ι → R)) × M.Im) →ₗ[R] M.C.X1 :=
  (M.C.Z.subtype.comp (M.C.d0'.coprod (band R v))).coprod d.t

lemma up_apply (x r y) :
    d.up v ((x,r),y) = (M.C.d0' x + band R v r).val + d.t y := rfl

def upBasis : Basis ((I.I0 ⊕ ι) ⊕ I.I2) R ((M.C.X0 × (ι → R)) × M.Im) :=
  (M.b0.prod (Pi.basisFun R ι)).prod d.b

lemma up_cols :
    d.up v ∘ d.upBasis = M.cols v (d.t ∘ d.b) := by
  funext i
  rcases i with ((i|i)|i) <;> simp [up,upBasis,Music.cols]

lemma rest (z : ι → M.C.H1) (hv : ∀ i, M.C.q1 (v i) = z i) :
    Nonempty ((M.C.X1 ⧸ (d.up v).range) ≃ₗ[R] Rest R z) := by
  let g := (band R z).range.mkQ ∘ₗ M.C.q1 ∘ₗ d.down
  have hg : Surjective g :=
    Submodule.mkQ_surjective _ |>.comp (M.C.q1_surjective.comp d.down_surjective)
  have he : Function.Exact (d.up v) g := by
    intro x
    change (band R z).range.mkQ _ = 0 ↔ _
    rw [← mem_ker, Submodule.ker_mkQ, comp_apply]
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨b,hb⟩ := M.C.q1_eq_zero'.mp
        (show M.C.q1 (d.down x - band R v r) = 0 by rw [map_sub,map_band v _ _ hv,hr,sub_self])
      refine ⟨((b,r), M.C.d1.rangeRestrict x),?_⟩
      rw [d.up_apply, hb, sub_add_cancel, d.down_val, sub_add_cancel]
    · rintro ⟨⟨⟨b,r⟩,y⟩, rfl⟩
      rw [d.up_apply, map_add, d.down_val', d.down_up, add_zero, map_add, M.C.q1_d0',
        zero_add,map_band v _ _ hv]
      exact mem_range_self _ _
  exact ⟨he.linearEquivOfSurjective hg⟩

lemma independent (z : ι → M.C.H1) (hv : ∀ i, M.C.q1 (v i) = z i)
    (hi : Injective (d.up v)) :
    Subsingleton M.C.H0 ∧ Injective (band R z) := by
  constructor
  · rw [M.C.h0_subsingleton_iff, injective_iff_map_eq_zero]
    intro x hx
    have h : d.up v ((x,0),0) = d.up v 0 := by
      rw [d.up_apply, map_zero, map_zero, map_zero, add_zero, add_zero]
      exact hx
    exact congrArg (fun y => y.1.1) (hi h)
  · rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨b,hb⟩ := M.C.q1_eq_zero'.mp ((map_band v _ z hv r).trans hr)
    have h : d.up v ((-b,r),0) = d.up v 0 := by
      rw [d.up_apply, map_neg, hb, neg_add_cancel, map_zero, map_zero]
      simp
    exact congrArg (fun y => y.1.2) (hi h)

end Roof

lemma inj_of_det [IsDomain R] [DecidableEq ι]
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (b : Basis ι R X) (c : Basis ι R Y)
    (f : X →ₗ[R] Y) (h : c.det (f ∘ b) ≠ 0) : Injective f := by
  have := Module.Free.of_basis c
  have := Module.Finite.of_basis c
  rw [Basis.det_comp_basis, Ne, det_eq_zero_iff_ker_ne_bot, not_ne_iff, ker_eq_bot] at h
  intro x y
  obtain ⟨x,rfl⟩ := (c.equiv b (.refl _)).surjective x
  obtain ⟨y,rfl⟩ := (c.equiv b (.refl _)).surjective y
  exact fun e => congrArg _ (h e)

open Pay

/-- Numerator and denominator for a column price. These realize the
two cohomological costs and compute price at *all* indicated fibers. -/
structure Invoice (z : ι → M.C.H1) where
  num : R
  den : R
  num_pays : Pays num (Rest R z)
  den_pays : Pays den M.C.H2
  empty : Subsingleton M.C.H0
  indep : Injective (band R z)
  ratio [DecidableEq ι] {K : Type} [NormedField K] {σ : R →+* K} {N : Music K I}
    (f : Map σ M N) (h : N.C.Pure) (x : Basis ι K N.C.H1) :
    σ den ≠ 0 ∧
    σ num = N.rawCost x * x.det (f.m.h1 ∘ z) * σ den

variable {M} in
lemma Invoice.rate {z : ι → M.C.H1} (r : M.Invoice z) (p : Nat.Primes)
    {σ : R →+* K} {N : Music K I}
    (f : Map σ M N) (h : N.C.Pure)
    (x : Basis ι K N.C.H1) (hx : ∀ i, f.m.h1 (z i) = x i) :
    σ r.num ≠ 0 ∧ σ r.den ≠ 0 ∧ N.price p x = pitch p (σ r.num) - pitch p (σ r.den) := by
  classical
  obtain ⟨hb,ha⟩ := r.ratio f h x
  have hu := (N.rawCost_unit h x).ne_zero
  rw [ha, show f.m.h1 ∘ z = ⇑x from funext hx, Basis.det_self, mul_one,
      pitch_mul _ hu hb, N.pitch_rawCost _ h]
  exact ⟨mul_ne_zero hu hb,hb,by ring⟩

/-- One pure specialization with frame is enough to construct the invoice. -/
lemma Map.invoice [IsDomain R] [IsPrincipalIdealRing R]
    {M} {σ : R →+* K} {N : Music K I}
    (f : Map σ M N) (h : N.C.Pure)
    (z : ι → M.C.H1) (x : Basis ι K N.C.H1)
    (hx : ∀ i, f.m.h1 (z i) = x i) : Nonempty (M.Invoice z) := by
  classical
  obtain ⟨d⟩ := f.roof h
  choose v hv using fun i => M.C.q1_surjective (z i)
  have hI := N.balanced h x
  let w := hI.order

  let a := M.b1.det (M.cols v (d.t ∘ d.b) ∘ w)
  let b := M.b2.det (M.Im.subtype ∘ d.b)
  have rate [DecidableEq ι] {L : Type} [NormedField L] {τ : R →+* L}
      {P : Music L I} (g : Map τ M P) (hp : P.C.Pure)
      (y : Basis ι L P.C.H1) :
      τ b ≠ 0 ∧ τ a = P.rawCost y * y.det (g.m.h1 ∘ z) * τ b := by
    obtain ⟨u,hu⟩ := g.roof_basis d hp
    constructor
    · dsimp only [b]
      rw [← g.b2.det, show g.m.f2 ∘ M.Im.subtype ∘ d.b = ⇑u from funext hu]
      exact (Basis.isUnit_det ..).ne_zero
    · exact g.det_cols hI hp y v z hv _ _ (fun i => d.dt (d.b i))

  obtain ⟨hb,ha'⟩ := rate f h x
  have ha : σ a ≠ 0 := by
    rw [ha', show f.m.h1 ∘ z = ⇑x from funext hx, Basis.det_self, mul_one]
    exact mul_ne_zero (N.rawCost_unit h x).ne_zero hb
  have bp := pays_basis_det M.Im.subtype d.b M.b2 (ne_zero_of_map hb)
  rw [Submodule.range_subtype] at bp
  have ae : a = M.b1.det (d.up v ∘ d.upBasis.reindex w.symm) := by
    dsimp only [a]
    rw [← d.up_cols]
    congr 1
    ext
    simp
  have hn := ne_zero_of_map ha
  rw [ae] at hn
  have ap := pays_basis_det _ _ _ hn
  rw [← ae] at ap
  obtain ⟨he,hi⟩ := d.independent v z hv (inj_of_det _ _ _ hn)
  obtain ⟨u⟩ := d.rest v z hv
  exact ⟨a,b,ap.congr u,bp,he,hi,rate⟩

end Music
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
