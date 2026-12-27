module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.Fan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind

open BSDSpec.P8.VII Polynomial

section

open Common Module

variable (p : Nat.Primes)

local notation "K" => ℚ_[p]
local notation "R" => LocalInt K
local notation "M" => AV.localNeron (J.bc (algebraMap ℚ K))

public lemma p_exact : Exact p R := by
  exact ⟨Nat.cast_ne_zero.mpr p.property.ne_zero, PadicInt.maximalIdeal_eq_span_p⟩

private def pair : Fin 2 → J.toGS.Lie := ![west, east]

private lemma pair_vane (i : Fin 2) :
    (M).lie (vane K i) = J.lieExtend K (pair i) := by
  fin_cases i
  · exact vane₀_lie _
  · exact vane₁_lie _

include p in
private lemma field_basis :
    ∃ b : Basis (Fin 2) ℚ J.toGS.Lie, ⇑b = pair := by
  have loc : LinearIndependent ℚ pair := by
    obtain ⟨b, hb⟩ := fans (p_exact p)
    have h : Function.Injective (fun x : ℚ => x • (1 : K)) := by
      simp only [Algebra.smul_def, mul_one]
      exact (algebraMap ℚ K).injective
    refine LinearIndependent.of_comp (J.lieExtend K)
      (LinearIndependent.restrict_scalars h ?_)
    have eq : J.lieExtend K ∘ pair = (M).isBaseChange_lie.basis b := by
      funext i
      rw [IsBaseChange.basis_apply, hb, pair_vane]
      rfl
    rw [eq]
    exact Basis.linearIndependent _
  refine ⟨basisOfLinearIndependentOfCardEqFinrank loc
    (by rw [Fintype.card_fin, J.toGS.finrank_lie, J.dim_eq]), ?_⟩
  simp

private lemma local_coord (b : Basis (Fin 2) ℚ J.toGS.Lie) (hb : ⇑b = pair)
    (x : J.toGS.Lie) (hx : x ∈ J.integralLieZ) (i : Fin 2) :
    ‖(b.repr x i : K)‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := fans (p_exact p)
  have eq : (M).isBaseChange_lie.basis c = (J.isBaseChange_lieExtend K).basis b := by
    ext1 j
    erw [IsBaseChange.basis_apply, (J.isBaseChange_lieExtend K).basis_apply b, hb, hc, pair_vane]
  obtain ⟨y, hy⟩ := (J.mem_integralLieZ x).mp hx p
  change (M).lie y = J.lieExtend K x at hy
  change ‖algebraMap ℚ K _‖ ≤ 1
  erw [← (J.isBaseChange_lieExtend K).basis_repr_comp_apply b,
    ← eq, ← hy, (M).isBaseChange_lie.basis_repr_comp_apply c]
  exact (c.repr y i).property

-- Compare Comparator/Elliptic/Tamagawa
private lemma integral (x : ℚ) (hx : ∀ q : Nat.Primes, ‖(x : ℚ_[q])‖ ≤ 1) :
    (↑x.num : ℚ) = x := by
  apply Rat.coe_int_num_of_den_eq_one
  by_contra h
  obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd h
  have : Fact q.Prime := ⟨hq⟩
  have h : (x.den : ℤ_[q]) ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact map_dvd (Nat.castRingHom ℤ_[q]) d
  exact h (PadicInt.isUnit_den _ (hx ⟨q, hq⟩))

private lemma integral_basis (b : Basis (Fin 2) ℚ J.toGS.Lie) (hb : ⇑b = pair) :
    J.IsNeronBasis b := by
  change Submodule.span ℤ (Set.range b) = J.integralLieZ
  apply le_antisymm
  · rw [Submodule.span_le, hb]
    rintro _ ⟨i, rfl⟩
    exact (J.mem_integralLieZ _).mpr fun q => ⟨_, pair_vane q i⟩
  · intro x hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [← integral _ (fun p => local_coord p b hb x hx i), Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

public lemma coordinates_impl :
    ∃ b : Basis (Fin 2) ℚ J.toGS.Lie, J.IsNeronBasis b ∧
      ∀ {T : Type} [CommRing T] (f : ℚ →+* T) (Z : Cpt (DualNumber T)) (z : T),
        Z.x.snd = z * (2 * Z.y.fst) →
        Z.y.snd = z * ((derivative (quintic T)).eval Z.x.fst) →
        (J.toGS.bc f).toLie (J.α.app ((algebraMap T (DualNumber T)).comp f) Z) =
          z • (J.lieBaseChange f (b 0) + Z.x.fst • J.lieBaseChange f (b 1)) := by
  obtain ⟨b, hb⟩ := field_basis ⟨2, Nat.prime_two⟩
  refine ⟨b, integral_basis b hb, ?_⟩
  intro T _ f Z z hx hy
  let P := Z.map (DualNum.proj T)
  rw [hb]
  change log _ f (rise.app _ Z) =
    z • (J.lieBaseChange f west + P.x • J.lieBaseChange f east)
  rw [← wind, gust_unique P Z rfl z hx hy, flow_scale]

open CategoryTheory IsLocalRing

section Geometry

open AlgebraicGeometry

variable {k : Type} [Field k]

/-- Local reach: tangent surjectivity gives a smooth open. Its image
meets any nonempty open since target irreducible. -/
lemma reach {X Y : Sch k} [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
    [PreirreducibleSpace Y.scheme.left] [IsAlgClosed k]
    (u : X ⟶ Y)
    (x : X.pt (.id k)) (h : Function.Surjective (u.tangent x))
    {U : X.scheme.left.Opens} (hx : X.support x ∈ U)
    (V : Y.scheme.left.Opens) (hv : (V : Set Y.scheme.left).Nonempty) :
    ∃ x' : X.pt (.id k), X.support x' ∈ U ∧ Y.support (u.app _ x') ∈ V := by
  simp only [Sch.support_app]
  refine DenseRange.exists_mem_open Sch.dense_support
    (U.isOpen.inter (V.isOpen.preimage u.scheme.left.continuous)) ?_
  obtain ⟨Z, j, ⟨z, rfl⟩, _, _⟩ := u.exists_smooth_open x h
  rw [Sch.support_app] at hx
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := nonempty_preirreducible_inter
    ((j ≫ u).scheme.left.isOpenMap _ (U.isOpen.preimage j.scheme.left.continuous))
    V.isOpen ((Set.Nonempty.image _ ⟨Z.support z, hx⟩)) hv
  rw [Sch.scheme_comp, Over.comp_left, Scheme.Hom.comp_apply] at e
  exact ⟨_, ht, e⟩

/-- Allow an auxiliary function to be kept nonvanishing. -/
lemma reach_unit {X Y : Sch k} [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
    [PreirreducibleSpace Y.scheme.left] [IsAlgClosed k]
    (u : X ⟶ Y)
    (x : X.pt (.id k)) (h : Function.Surjective (u.tangent x))
    (d : ∀ {S : Type} [CommRing S] {f : k →+* S}, X.pt f → S)
    (nat : ∀ {S : Type} [CommRing S] {f : k →+* S}
      (i : S →+* k) (e : i.comp f = .id k) (t : X.pt f), d (X.map i e t) = i (d t))
    (hx : IsUnit (d x))
    (V : Y.OpenSub) (hv : (V.opens : Set Y.scheme.left).Nonempty) :
    ∃ x' : X.pt (.id k), IsUnit (d x') ∧ V.contains (u.app _ x') := by
  obtain ⟨c, hc⟩ := X.exists_affChart_contains x
  have ok (y : X.pt (.id k)) (hy : c.contains y) :
      (c.away (d c.pt)).contains y ↔ IsUnit (d y) := by
    rw [c.contains_away_iff _ hy]
    have : d y = c.lift hy (d c.pt) :=
      (congrArg (fun z => d z) (c.map_lift hy)).symm.trans (nat ..)
    rw [this]
  obtain ⟨y, hy, hv⟩ := reach u x h
    (((c.away (d c.pt)).contains_iff x).mp ((ok x hc).mpr hx)) V.opens hv
  rw [← Sch.AffChart.contains_iff] at hy
  exact ⟨y, (ok y (Sch.AffChart.contains_mono (c.away_le _) hy)).mp hy,
    (V.contains_local _).mpr hv⟩

lemma open_bc {O : Type} [CommRing O] [IsLocalRing O] {Y : Sch O}
    (a : O →+* k) [IsLocalHom a] (V : Y.OpenSub)
    (hv : ∃ (L : Type) (_ : Field L) (b : O →+* L)
      (_ : IsLocalHom b) (x : Y.pt b), V.contains x) :
    ((V.bc a).opens : Set (Y.bc a).scheme.left).Nonempty := by
  obtain ⟨L, _, b, _, x, hx⟩ := hv
  have e : Y.scheme.hom (Y.support x) = spMap a (closedPoint k) := by
    rw [Sch.support, ← Scheme.Hom.comp_apply, Sch.probe_over]
    exact (comap_closedPoint b).trans (comap_closedPoint a).symm
  obtain ⟨p, he, -⟩ := Scheme.exists_preimage_of_isPullback (Y.isPullback_bc a) _ _ e
  rw [Sch.OpenSub.opens_bc]
  exact ⟨p, show Y.bcProj a p ∈ V.opens from he.symm ▸ (V.contains_local _).mp hx⟩

end Geometry

abbrev patch := (SmoothCurve R).prod (SmoothCurve R)

def add : patch p ⟶ (N K).space where
  app _ x := catchPoint x.1 + catchPoint x.2
  naturality i h x := by
    change _ = (N K).map _ h _
    rw [map_add, map_catch, map_catch]
    rfl

open AlgebraicGeometry in
instance : Smooth (patch p).scheme.hom := by
  let X := SmoothCurve R
  have : Smooth (Sch.prodFst X X).scheme.left :=
    MorphismProperty.of_isPullback (X.isPullback_prod X).flip inferInstance
  change Smooth (X.prod X).scheme.hom
  rw [← Over.w (Sch.prodFst X X).scheme]
  unfold X at *
  infer_instance

section

variable {k : Type} [Field k] {a : LocalInt ℚ_[p] →+* k}

/-- The two Abel images have spanning tangents when abscissas are distinct. -/
lemma speeds (x y : Mark a) (h : (raw x).x - (raw y).x ≠ 0)
    (v : ((N K).bc a).Lie) :
    ∃ t s : k, t • speed (β K) x + s • speed (β K) y = v := by
  obtain ⟨b, hb⟩ := fans (p_exact p)
  let g := (N K).lieBasisBC a b
  obtain ⟨c, d, rfl⟩ : ∃ c d : k, c • g 0 + d • g 1 = v := by
    have := g.sum_repr v
    rw [Fin.sum_univ_two] at this
    exact ⟨_, _, this⟩
  let t := (d - c * (raw y).x) / ((raw x).x - (raw y).x)
  refine ⟨t, c - t, ?_⟩
  have e : t * (raw x).x + (c - t) * (raw y).x = d := by
    unfold t
    field_simp
    ring
  unfold g
  rw [GS.lieBasisBC_apply, GS.lieBasisBC_apply, hb, true_speed, true_speed,
    smul_add, smul_add, add_add_add_comm, ← add_smul, add_sub_cancel,
    smul_smul, smul_smul, ← add_smul, e]
  rfl

lemma realize (x : Mark a) (t : k) :
    ∃ z : Mark (df a), (SmoothCurve R).map (DualNum.proj k) (g := a) rfl z = x ∧
      log (N K) a (catchPoint z) = t • speed (β K) x := by
  refine ⟨(SmoothCurve R).map _ (scale_comp a t) (jet x), Subtype.ext rfl, ?_⟩
  rw [← map_catch]
  exact log_scale ..

/-- Surjective tangent for the sum on the pair chart. -/
lemma tangent (x y : Mark a) (h : (raw x).x - (raw y).x ≠ 0) :
    Function.Surjective ((add p).tangent (f := a) (x, y)) := by
  rintro ⟨w, hw⟩
  obtain ⟨t, s, e⟩ := speeds p x y h (log (N K) a w)
  obtain ⟨X, hX, eX⟩ := realize p x t
  obtain ⟨Y, hY, eY⟩ := realize p y s
  rw [← eX, ← eY, ← map_add] at e
  refine ⟨⟨(X, Y), Prod.ext hX hY⟩, Subtype.ext ?_⟩
  change catchPoint X + catchPoint Y = w
  change (N K).map (DualNum.proj k) (g := a) rfl w = catchPoint x + catchPoint y at hw
  have := congrArg GS.Lie.val e
  rwa [log_val, log_val, hw, map_add ((N K).map (DualNum.proj k) _),
    map_catch, map_catch, hX, hY, sub_left_inj] at this

end

open scoped LocalNorm LocalIntAlgebra

local notation "Ω" => AlgebraicClosure K
local notation "S" => LocalInt Ω
local notation "κ" => LocalRes Ω
local notation "ψ" => algebraMap R S
local notation "ρ" => RingHom.comp (residue S) ψ

lemma lift_raw (P : Cpt κ) : ∃ Q : Cpt S, Q.map (residue S) = P := by
  obtain ⟨x, hx⟩ := residue_surjective P.x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (inc ((quintic S).eval x)) (show 0 < 2 by decide)
  obtain ⟨z, -, hz⟩ := lift_square hy
  have e : (residue S z) ^ 2 = P.y ^ 2 := by
    rw [← map_pow, hz, ← eval_map_apply, quintic_map, hx, P.eqn]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · exact ⟨⟨x, z, hz⟩, Cpt.ext hx h⟩
  refine ⟨⟨x, -z, by rw [neg_sq, hz]⟩, Cpt.ext hx ?_⟩
  change residue S (-z) = _
  rw [map_neg, h, neg_neg]

abbrev redMark : Mark ψ → Mark ρ := (SmoothCurve R).map (residue S) rfl

/-- Lift points over the algebraically closed residue field. -/
lemma liftMark : Function.Surjective (redMark p) := by
  intro x
  obtain ⟨Q, h⟩ := lift_raw p (raw x)
  refine ⟨⟨Q, ?_⟩, Subtype.ext h⟩
  rw [← Sch.OpenSub.contains_map_local_iff _ _ (residue S) rfl]
  change (curve.regular R).contains (a := ρ) (Q.map _)
  rw [h]
  exact x.property
-- Interface adapted from Grain (86).
public lemma mobility_impl
    (disc : ∀ {T : Type} [CommRing T], Cpt T → Cpt T → T)
    (nat : ∀ {T U : Type} [CommRing T] [CommRing U] (f : T →+* U) P Q,
      disc (P.map f) (Q.map f) = f (disc P Q))
    (vis : let ok (P : Cpt S) :=
             IsUnit ((derivative (quintic S)).eval P.x) ∨ IsUnit (2 * P.y)
           ∃ P Q, ok P ∧ ok Q ∧ IsUnit (P.x - Q.x) ∧ IsUnit (disc P Q))
    (V : (M).scheme.space.OpenSub)
    (ne : ∃ (k : Type) (_ : Field k) (b : R →+* k)
      (_ : IsLocalHom b) (x : (M).scheme.pt b), V.contains x) :
    ∃ (y : (M).scheme.pts S) (P Q : Cpt S),
      let t := algebraMap S Ω
      let i := algebraMap K Ω
      let j := i.comp (algebraMap ℚ K)
      (M).generic.app i ((M).scheme.map t rfl y) =
        J.α.app j (P.map t) + J.α.app j (Q.map t) ∧
      V.contains ((M).scheme.map (IsLocalRing.residue S) rfl y) ∧ IsUnit (disc P Q) := by
  obtain ⟨P, Q, hP, hQ, hd, hu⟩ := vis
  let x := redMark p ⟨P, (curve.contains _).mpr hP⟩
  let y := redMark p ⟨Q, (curve.contains _).mpr hQ⟩
  have diff : (raw x).x - (raw y).x ≠ 0 := by
    change residue S _ - residue S _ ≠ 0
    rw [← map_sub]
    exact (hd.map (residue S)).ne_zero
  let X := (patch p).bc ρ
  let H := (N K).bc ρ
  let u : X ⟶ H.space := (add p).bc ρ
  have : AlgebraicGeometry.Smooth X.scheme.hom :=
    MorphismProperty.of_isPullback ((patch p).isPullback_bc ρ) inferInstance
  have := connected_model (p_exact p)
  have := H.integral_of_smooth_conn
  let d {T : Type} [CommRing T] {f : κ →+* T} (t : X.pt f) := disc (raw t.1) (raw t.2)
  have hd : IsUnit (d (f := .id κ) (x, y)) := by
    change IsUnit (disc (P.map _) (Q.map _))
    rw [nat]
    exact hu.map _
  obtain ⟨⟨m, n⟩, hm, hv⟩ := reach_unit u (x, y) (tangent p x y diff) d
    (fun i _ t => nat i _ _) hd (V.bc ρ) (open_bc _ _ ne)
  obtain ⟨s, rfl⟩ := liftMark p m
  obtain ⟨t, rfl⟩ := liftMark p n
  refine ⟨catchPoint s + catchPoint t, raw s, raw t, ?_, ?_, ?_⟩
  · let i := algebraMap K Ω
    have e : inc.comp ψ = i.comp (incK K) := rfl
    change (π K).app i ((N K).map inc e _) = _
    rw [map_add, map_add, map_catch, map_catch]
    exact congrArg₂ _ (β_π K i _) (β_π K i _)
  · change V.contains ((N K).map _ _ _)
    rw [map_add, map_catch, map_catch]
    exact hv
  · rw [← isUnit_map_iff (residue S), ← nat]
    exact hm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind
