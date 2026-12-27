module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Stock.Raw
public import Mathlib.Analysis.Normed.Module.Completion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace Stock

open Filter
open scoped Topology

/-!
# Completing Raw
-/

lemma extend_alg {k R S T : Type*} [CommRing k] [CommRing R] [SeminormedCommRing S]
    [NormedCommRing T] [CompleteSpace T] [Algebra k R] [Algebra k S] [Algebra k T]
    (d : R →ₐ[k] S) (hd : DenseRange d) (f : R →ₐ[k] T) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C * ‖d x‖) :
    ∃ g : S →ₐ[k] T, Continuous g ∧ ∀ x, g (d x) = f x := by
  let : PseudoMetricSpace R := .induced d inferInstance
  have hdu : IsUniformInducing d :=
    (Isometry.of_dist_eq (f:=d) fun _ _ => rfl).isUniformInducing
  have hf : UniformContinuous f := by
    apply LipschitzWith.uniformContinuous (K:=Real.toNNReal C)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm_sub, ← map_sub]
    change _ ≤ _ * dist (d x) (d y)
    rw [dist_eq_norm_sub, ← map_sub]
    exact (h _).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  obtain ⟨g,hg,he⟩ : ∃ g : S → T, Continuous g ∧ ∀ x, g (d x) = f x :=
    ⟨_,(uniformContinuous_uniformly_extend hdu hd hf).continuous,
      uniformly_extend_of_ind hdu hd hf⟩
  refine ⟨{
    toFun := g
    map_zero' := by simpa using he 0
    map_one' := by simpa using he 1
    map_add' := hd.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ _ => by rw [← map_add, he, he, he, map_add])
    map_mul' := hd.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
      (fun _ _ => by rw [← map_mul, he, he, he, map_mul])
    commutes' := fun _ => by rw [← d.commutes, he, f.commutes]
  },hg,he⟩

def both (J : Band) (x : Raw p) := max (cost J.lo x) (cost J.hi x)

lemma both_add (J : Band) (x y : Raw p) :
    both J (x+y) ≤ max (both J x) (both J y) := by
  unfold both
  rw [max_max_max_comm]
  exact max_le_max (cost_add ..) (cost_add ..)

lemma both_nonneg (J : Band) (x : Raw p) : 0 ≤ both J x :=
  le_max_of_le_left (cost_nonneg ..)

lemma both_le {I J : Band} (h : I ≤ J) (x : Raw p) : both I x ≤ both J x :=
  max_le (cost_between h.1 (I.le.trans h.2) _) (cost_between (h.1.trans I.le) h.2 _)

lemma both_smul (J : Band) (c : ℚ_[p]) (x : Raw p) :
    both J (c • x) = ‖c‖ * both J x := by
  rw [both, both, cost_smul, cost_smul, mul_max_of_nonneg _ _ (norm_nonneg _)]

def bothSemi (p : Nat.Primes) (J : Band) : RingSeminorm (Raw p) where
  toFun := both J
  map_zero' := by simp [both]
  neg' := by simp [both]
  add_le' x y := (both_add J x y).trans (max_le (le_add_of_nonneg_right (both_nonneg ..))
    (le_add_of_nonneg_left (both_nonneg ..)))
  mul_le' x y := by
    unfold both
    rw [cost_mul, cost_mul]
    exact max_le
      (mul_le_mul (le_max_left ..) (le_max_left ..) (cost_nonneg ..) (both_nonneg ..))
      (mul_le_mul (le_max_right ..) (le_max_right ..) (cost_nonneg ..) (both_nonneg ..))

/-- Completion data for the perfect ring on a band. -/
structure RingData (p : Nat.Primes) (J : Band) where
  R : Type
  [ring : NormedCommRing R]
  [alg : NormedAlgebra ℚ_[p] R]
  [complete : CompleteSpace R]
  put : Raw p →ₐ[ℚ_[p]] R
  dense : DenseRange put
  norm (x) : ‖put x‖ = both J x

attribute [instance] RingData.ring RingData.alg RingData.complete

open UniformSpace in
noncomputable opaque filled (p : Nat.Primes) (J : Band) : RingData p J := by
  letI : SeminormedCommRing (Raw p) := {
    (bothSemi p J).toSeminormedRing with mul_comm := mul_comm }
  letI : NormedAlgebra ℚ_[p] (Raw p) := {
    (inferInstance : Algebra ℚ_[p] (Raw p)) with
      norm_smul_le := fun _ _ => (both_smul J _ _).le }
  exact {
    R := Completion (Raw p)
    put := ⟨Completion.coeRingHom, fun _ => rfl⟩
    dense := Completion.denseRange_coe
    norm := Completion.norm_coe
  }

/-! ## Moving the radius -/

structure Move (p : Nat.Primes) where
  t : Tilt p →*₀ Tilt p
  f : AInf p →+* AInf p
  atRad : Rad → Rad
  mono : Monotone atRad
  teich : ∀ a : TiltInt p, ∃ b : TiltInt p, b.val = t a.val ∧ f (AInf.teich a) = AInf.teich b
  wt : ∀ s a, w s (t a) = w (atRad s) a

namespace Move

def identity (p : Nat.Primes) : Move p where
  t := MonoidWithZeroHom.id _
  f := RingHom.id _
  atRad := id
  mono := monotone_id
  teich a := ⟨a,rfl,rfl⟩
  wt _ _ := rfl

def frob (p : Nat.Primes) : Move p where
  t := powMonoidWithZeroHom p.2.ne_zero
  f := AInf.phi.toRingHom
  atRad := Rad.times p
  mono := Rad.monotone_times p
  teich a := ⟨TiltInt.phi a,rfl,AInf.phi_teich a⟩
  wt s a := by
    change w s (a ^ p.val) = _
    rw [w, w, Rad.coe_times, norm_pow, Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]

def gal (g : Gp p) : Move p where
  t := (MulSemiringAction.toRingHom _ _ g).toMonoidWithZeroHom
  f := MulSemiringAction.toRingHom _ _ g
  atRad := id
  mono := monotone_id
  teich a := ⟨g • a,rfl,(AInf.teich_smul g a).symm⟩
  wt s a := by
    change w s (g • a) = w s a
    have := dist_smul g a 0
    rw [smul_zero, dist_zero_right, dist_zero_right] at this
    rw [w, w, this]

variable (M : Move p)

def band (J : Band) : Band :=
  ⟨M.atRad J.lo, M.atRad J.hi, M.mono J.le⟩

lemma good (a : TiltInt p) (ha : a ≠ 0) :
    IsUnit ((witt.comp M.f) (AInf.teich a)) := by
  obtain ⟨b,he,hf⟩ := M.teich a
  rw [RingHom.comp_apply, hf, ← τ_int, he]
  exact ((Ne.isUnit (by exact fun h => ha (Subtype.ext h))).map M.t).map τ

def raw : Raw p →ₐ[ℚ_[p]] Raw p where
  __ := lift _ M.good
  commutes' x := by
    apply lift_commutes
    intro c
    rw [lift_witt, RingHom.comp_apply, commutes_padic]
    exact IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Raw p) c

lemma raw_witt (x : AInf p) : M.raw (witt x) = witt (M.f x) :=
  lift_witt _ M.good x

lemma raw_τ (a : Tilt p) : M.raw (τ a) = τ (M.t a) := by
  induction a using tilt_induction with
  | int a =>
    obtain ⟨b,he,hf⟩ := M.teich a
    rw [τ_int, raw_witt, hf, ← he, τ_int]
  | div a b hb eb e =>
    simp only [map_mul, eb] at e
    exact ((hb.isUnit.map M.t).map τ).mul_right_cancel e

lemma cost_raw (s : Rad) (x : Raw p) : cost s (M.raw x) = cost (M.atRad s) x := by
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  simp only [map_smul, map_mul, raw_τ, raw_witt, cost_smul, cost_mul, cost_τ, cost_witt, M.wt]
  rw [g_natural M.f s (M.atRad s)]
  intro a
  obtain ⟨b,he,hf⟩ := M.teich a
  exact ⟨b,hf, he.symm ▸ M.wt s a.val⟩

lemma both_raw (J : Band) (x : Raw p) : both J (M.raw x) = both (M.band J) x := by
  rw [both, cost_raw, cost_raw]; rfl

end Move

abbrev Fill (p : Nat.Primes) (J : Band) := (filled p J).R

namespace Fill
variable {I J : Band}

def put (J : Band) : Raw p →ₐ[ℚ_[p]] Fill p J := (filled p J).put

lemma norm_put (J : Band) (x : Raw p) : ‖put J x‖ = both J x :=
  (filled p J).norm x

lemma denseRange (p : Nat.Primes) (J : Band) : DenseRange (put (p:=p) J) :=
  (filled p J).dense

def T (J : Band) : Tilt p →*₀ Fill p J :=
  (put J).toMonoidWithZeroHom.comp τ

lemma bound (J : Band) (z : AInf p) : ‖put J (witt z)‖ ≤ 1 := by
  rw [norm_put, both, cost_witt, cost_witt]
  exact max_le (g_bound ..) (g_bound ..)

lemma dense (p : Nat.Primes) (J : Band) :
    Dense (Submodule.span ℚ_[p] (Set.range (T (p:=p) J)) : Set (Fill p J)) := by
  intro x
  induction x using (denseRange p J).induction_on with
  | hp => exact isClosed_closure
  | ih x =>
    obtain ⟨c,a,z,rfl⟩ := raw_shape x
    apply mem_closure_of_tendsto (raw_limit (put J) (bound J) c a z)
    refine Eventually.of_forall fun _ => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

instance : NormOneClass (Fill p J) :=
  ⟨by simpa [both] using norm_put J (1 : Raw p)⟩

@[simp] lemma both_pt (s : Rad) (x : Raw p) : both (Band.pt s) x = cost s x :=
  max_self _

instance (s : Rad) : NormMulClass (Fill p (Band.pt s)) :=
  ⟨(denseRange p _).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (fun x y => by rw [← map_mul, norm_put, norm_put, norm_put, both_pt, both_pt, both_pt,
      cost_mul])⟩

instance : IsUltrametricDist (Fill p J) := by
  have h : ∀ x y : Fill p J, ‖x+y‖ ≤ max ‖x‖ ‖y‖ :=
    (denseRange p J).induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
      rw [← map_add, norm_put, norm_put, norm_put]
      exact both_add ..
  exact ⟨fun x y z => by simpa [dist_eq_norm_sub] using h (x-y) (y-z)⟩

private lemma canMove (M : Move p) (h : M.band J ≤ I) :
    ∃ f : Fill p I →ₐ[ℚ_[p]] Fill p J, Continuous f ∧
      ∀ x, f (put I x) = put J (M.raw x) :=
  extend_alg _ (denseRange p I) ((put J).comp M.raw) 1 (fun x => by
    rw [AlgHom.comp_apply, norm_put, norm_put, Move.both_raw, one_mul]
    exact both_le h _)

@[no_expose] def move (M : Move p) (h : M.band J ≤ I) : Fill p I →ₐ[ℚ_[p]] Fill p J :=
  (canMove M h).choose

@[fun_prop] lemma continuous_move (M : Move p) (h : M.band J ≤ I) : Continuous (move M h) :=
  (canMove M h).choose_spec.1

lemma move_put (M : Move p) (h : M.band J ≤ I) (x) :
    move M h (put I x) = put J (M.raw x) :=
  (canMove M h).choose_spec.2 x

lemma move_T (M : Move p) (h : M.band J ≤ I) (a : Tilt p) :
    move M h (T I a) = T J (M.t a) := by
  change move M h (put I (τ a)) = put J (τ (M.t a))
  rw [move_put, Move.raw_τ]

lemma norm_move_put (M : Move p) (h : M.band J ≤ I) (x) :
    ‖move M h (put I x)‖ = both (M.band J) x := by
  rw [move_put, norm_put, Move.both_raw]

lemma ext_T (f g : Fill p I →ₐ[ℚ_[p]] Fill p J) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ a : Tilt p, f (T I a) = g (T I a)) (x) : f x = g x := by
  refine closure_minimal ?_ (isClosed_eq cf cg) (dense p I x)
  intro x hx
  change f x = g x
  exact Submodule.span_induction (p:= fun y _ => f y = g y)
    (by rintro _ ⟨a,rfl⟩; exact e _)
    (by simp) (fun _ _ _ _ h k => by rw [map_add, map_add, h, k])
    (fun _ _ _ h => by rw [map_smul, map_smul, h]) hx

def act (g : Gp p) : Fill p J →ₐ[ℚ_[p]] Fill p J :=
  move (Move.gal g) (le_refl J)

@[fun_prop] lemma continuous_act (g : Gp p) : Continuous (act (J:=J) g) :=
  continuous_move _ _

lemma act_T (g : Gp p) (a : Tilt p) : act g (T J a) = T J (g • a) :=
  move_T (.gal g) (le_refl J) _

instance : MulSemiringAction (Gp p) (Fill p J) where
  smul g x := act g x
  one_smul x := ext_T (act 1) (AlgHom.id _ _) (continuous_act _) continuous_id
    (fun _ => by simp [act_T]) x
  mul_smul g h x := ext_T (act (g*h)) ((act g).comp (act h)) (continuous_act _)
    ((continuous_act _).comp (continuous_act _)) (fun _ => by simp [act_T,mul_smul]) x
  smul_mul g := map_mul (act g)
  smul_add g := map_add (act g)
  smul_zero g := map_zero (act g)
  smul_one g := map_one (act g)

instance : SMulCommClass (Gp p) ℚ_[p] (Fill p J) :=
  ⟨fun g r x => map_smul (act g) r x⟩

instance : IsIsometricSMul (Gp p) (Fill p J) := by
  refine ⟨fun g => Isometry.of_dist_eq (fun x y => ?_)⟩
  change dist (act g x) (act g y) = dist x y
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
  generalize x-y = z
  induction z using (denseRange p J).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z => rw [act, norm_move_put, norm_put]; rfl

lemma norm_point (s : Rad) (S : Finset ℤ) (a : ℤ → Tilt p) :
    ‖∑ n ∈ S, ((p.val:ℚ_[p]) ^ n) • T (Band.pt s) (a n)‖₊ =
      S.sup fun n => ‖(p.val:ℚ_[p]) ^ n‖₊ * ‖a n‖₊ ^ s.val := by
  let c := fun n : ℤ => (p.val:ℚ_[p]) ^ n
  change ‖∑ n ∈ S, c n • put (Band.pt s) (τ (a n))‖₊ = _
  simp only [← map_smul, ← map_sum]
  have e (z) : ‖put (p:=p) (Band.pt s) z‖₊ = v p s z := by
    rw [← NNReal.coe_inj, coe_nnnorm, norm_put, both_pt]; rfl
  rw [e]
  have e' (n : ℤ) :
      ‖(p.val:ℚ_[p]) ^ n‖₊ * ‖a n‖₊ ^ s.val = v p s (c n • τ (a n)) := by
    rw [← NNReal.coe_inj, ← cost, cost_smul, cost_τ, NNReal.coe_mul, NNReal.coe_rpow]; rfl
  simp only [e']
  apply le_antisymm
  · apply (v p s).map_sum_le
    intro i hi
    exact Finset.le_sup (f:=fun j => v p s (c j • τ (a j))) hi
  refine Finset.sup_le (fun i hi => ?_)
  rw [← NNReal.coe_le_coe]
  refine cost_le_sum s S c a ?_ i hi
  intro i _ j _ h _
  simp only [c, norm_zpow, Padic.norm_p] at h
  exact (zpow_right_strictAnti₀ (q_pos p) (q_lt_one p)).injective h

/-- Construction of the perfect period rings satisfying the norm interface. -/
theorem exists_model (p : Nat.Primes) : Nonempty (BModel p) :=
  ⟨{
    B := Fill p
    T := T
    W J := (put J).toRingHom.comp witt
    W_bound J := bound J
    W_teich J a := congrArg (put J) (τ_int a).symm
    dense := dense p
    gal_T _ := act_T
    res h := move (.identity p) h
    phi h := move (.frob p) h
    res_T h := move_T (.identity p) h
    phi_T h := move_T (.frob p) h
    norm_res {I J} h y := (denseRange p I).induction_on y (isClosed_le (by fun_prop)
      continuous_norm) (fun _ => by rw [norm_move_put, norm_put]; exact both_le h _)
    norm_phi {I J} h y := (denseRange p I).induction_on y (isClosed_eq (by fun_prop)
      (by fun_prop)) (fun _ => by rw [norm_move_put, norm_move_put]; rfl)
    norm_boundary {J} y := (denseRange p J).induction_on y (isClosed_eq continuous_norm
      (by fun_prop)) (fun x => by
        rw [norm_move_put, norm_move_put, norm_put]
        change both J x = max (both (Band.pt J.lo) x) (both (Band.pt J.hi) x)
        rw [both_pt, both_pt]
        rfl)
    norm_point := norm_point
  }⟩

end Fill
end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
