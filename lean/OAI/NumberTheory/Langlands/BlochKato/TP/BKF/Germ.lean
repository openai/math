module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Surface

/-!
## Leg probes

A probe is just a ring hom specializing to a leg to nilpotent
order. It canonically extends to the leg local ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {p : ℕ} [Fact p.Prime] {R J : Type*} [CommRing R] [CommRing J]

lemma aq_ext {f g : AQ p →+* J}
    (e : ∀ a, f (incQ p a) = g (incQ p a)) (x) : f x = g x :=
  DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AinfC p))
    (RingHom.ext e)) x

lemma aq_lift (f : AinfC p →+* J) (hp : IsUnit (p : J)) :
    ∃ g : AQ p →+* J, ∀ a, g (incQ p a) = f a :=
  ⟨IsLocalization.Away.lift (p : AinfC p) (g := f) (by rwa [map_natCast]), fun _ => IsLocalization.Away.lift_eq ..⟩

lemma z_ext (sep : Separated (p : R)) (f g : ℤ_[p] →+* R) (x) : f x = g x := by
  refine sub_eq_zero.mp (sep _ fun n => ?_)
  have d := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
  simpa using dvd_sub (map_dvd f d) (by simpa using map_dvd g d :
     f _ ∣ g (x - (x.appr n : ℤ_[p])))

namespace Surface
variable (S : Surface p)

lemma leg_scalar (f) (x : ℤ_[p]) : S.leg f (algebraMap _ _ x) =
    S.alg (algebraMap ℚ_[p] _ (algebraMap _ _ x)) := by
  rw [leg, RingHom.comp_apply, ← S.edge_scalar f]
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

lemma land_touch_xi {f : ℤ} (hf : f < 1) (k : ℕ) : Touch S.land (xi p f ^ k) :=
  (S.touch_land_xi hf).pow (S.shore_reg _ (S.xi_unit _)) k

lemma clear_leg (f) (k : ℕ) (x : S.O) :
    ∃ (m : ℕ) (a : AinfC p), S.uniform ^ k ∣ (p : S.O) ^ m * x - S.leg f a := by
  obtain ⟨q, d⟩ := (S.touch_jet f k).approx x
  obtain ⟨m, a, e⟩ := IsLocalization.Away.surj (p : AinfC p) q
  rw [map_pow, S.edge_xi] at d
  refine ⟨m, a, ?_⟩
  rw [leg, RingHom.comp_apply, ← e, map_natCast, map_mul, map_pow, map_natCast,
      mul_comm (S.edge _ _), ← mul_sub]
  exact dvd_mul_of_dvd_right d _

structure Germ (f : ℤ) (x : AinfC p →+* J) (P : S.O →+* J) : Prop where
  on (a) : P (S.leg f a) = x a
  nil : IsNilpotent (P S.uniform)

variable {f : ℤ} {x : AinfC p →+* J}

lemma germ (hp : IsUnit (p : J)) (hz : IsNilpotent (x (ξ p f))) :
    ∃ P, S.Germ f x P := by
  obtain ⟨k, d⟩ := hz
  obtain ⟨X, e⟩ := aq_lift x hp
  obtain ⟨P, h⟩ := (S.touch_jet f k).lift X (by rw [map_pow, xi, e, d])
  exact ⟨P, fun _ => (h _).trans (e _), k, by rw [← S.edge_xi f, h, xi, e, d]⟩

variable {S} {P : S.O →+* J}

namespace Germ

open ArithmeticGeometry.Langlands

variable (h : S.Germ f x P)
include h

lemma xi : P S.uniform = x (ξ p f) := by rw [← h.on, S.leg_ξ]

lemma nil_ξ : IsNilpotent (x (ξ p f)) := by rw [← h.xi]; exact h.nil

lemma map (l : J →+* R) : S.Germ f (l.comp x) (l.comp P) :=
  ⟨fun _ => congrArg l (h.on _), h.nil.map l⟩

lemma shore (k f' : ℤ) (e : f' + k = f) (hf' : f' < 1) (y : S.shore →+* J)
    (ey : ∀ a, y (S.land (incQ p a)) = x (phi p k a)) (a : S.shore) :
    P (S.inlet hf' a) = y a := by
  subst f
  obtain ⟨n, d⟩ := h.nil
  refine (S.land_touch_xi hf' n).unique (g := P.comp (S.inlet hf')) (g' := y) ?_ ?_ a
  · rw [RingHom.comp_apply, S.inlet_land, map_pow, map_pow, S.edge_xi, d]
  · refine aq_ext (f := (P.comp (S.inlet hf')).comp S.land) (g := y.comp S.land) fun b => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, S.inlet_land, ey, ← h.on, S.leg_shift]
    rfl

lemma scalar {a b : AinfC p →+* R} {l : R →+* J} (ha : x = l.comp a)
    (sep : Separated (p : R)) {Q} (g : S.Germ f (l.comp b) Q) (v : ℚ_[p]) :
    P (S.alg (algebraMap _ _ v)) = Q (S.alg (algebraMap _ _ v)) := by
  subst x
  have := padicIsLocalization p
  let i := S.alg.comp (algebraMap ℚ_[p] _)
  refine DFunLike.congr_fun (show P.comp i = Q.comp i from
    IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p])) (RingHom.ext fun z => ?_)) v
  change P (S.alg _) = Q (S.alg _)
  rw [← S.leg_scalar f, h.on, g.on]
  exact congrArg l (z_ext sep (a.comp _) (b.comp _) z)

end Germ
end Surface

lemma ga_phi (g : Gp p) (i : ℤ) (x) :
    ga p g (phi p i x) = phi p i (ga p g x) := by
  have step y : ga p g (phi p 1 y) = phi p 1 (ga p g y) := by
    rw [phi, zpow_one]
    exact WittVector.ext fun n => by simp only [ga, Ainf.coeff_map, Witt.coeff_frob, map_pow]
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [phi_zero, phi_zero]
  | succ i _ ih => rw [add_comm, phi_add, step, ih, phi_add]
  | pred i _ ih =>
    apply (phi p 1).injective
    rw [← step, ← phi_add, ← phi_add, add_comm, sub_add_cancel, ih]

lemma ga_ξ_zero (g : Gp p) : Associated (ga p g (ξ p 0)) (ξ p 0) :=
  have h : Ainf.Generator (ga p g (ξ p 0)) := (generator p).map _ _
  associated_of_dvd_dvd ((h.theta_eq_zero _).mp (generator p).1)
    (((generator p).theta_eq_zero _).mp h.1)

namespace Surface
variable (S : Surface p)

def twist (g : Gp p) : S.O →+* S.O :=
  ((S.gal g).toRingHom.comp S.O.subtype).codRestrict _ (fun x => S.gal_int _ x.property)

lemma twist_leg (g f a) : S.twist g (S.leg f a) = S.leg f (ga p g a) := by
  ext
  change S.gal g (S.pt (phiQ _ _ _)) = (S.pt (phiQ _ _ _) : S.F)
  rw [phiQ_inc, phiQ_inc, S.gal_pt, ga_phi]

lemma twist_alg (g a) : S.twist g (S.alg a) = S.alg (g a) :=
  Subtype.ext (S.gal_alg ..)

lemma twist_xi (g) : Associated (S.twist g S.uniform) S.uniform := by
  rw [← S.leg_ξ 0, S.twist_leg]
  exact (ga_ξ_zero g).map _

variable {S}

lemma Germ.spin {f : ℤ} {x : AinfC p →+* J} {P}
    (h : S.Germ f x P) (g : Gp p) :
    S.Germ f (x.comp (ga p g)) (P.comp (S.twist g)) := by
  refine ⟨fun _ => by rw [RingHom.comp_apply, S.twist_leg, h.on]; rfl, ?_⟩
  obtain ⟨n, d⟩ := h.nil
  have := ((S.twist_xi g).map P).symm.pow_pow (n := n)
  exact ⟨n, this.eq_zero_iff.mp d⟩

end Surface

lemma nil_unit {x y : J} (hy : IsNilpotent y) (hx : IsCoprime x y) : IsUnit x := by
  obtain ⟨n, d⟩ := hy
  rw [← isCoprime_zero_right, ← d]
  exact hx.pow_right

lemma germ_z {x : AinfC p →+* J} {f : ℤ} (hp : IsUnit (p : J)) (hz : IsNilpotent (x (ξ p f))) :
    IsUnit (x (z p)) :=
  nil_unit hz (z_ξ_coprime _ hp _)

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
