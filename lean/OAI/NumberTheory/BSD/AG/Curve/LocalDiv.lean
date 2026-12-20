module
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Space.BasicOpen

/-!
# Cartier sections from local equations

We give criteria for a zero locus to admit a line and section,
and for a section to have the Cartier property. Essentially these
are nonzerodivisor calculations in the local rings, phrased
as statements about values near a point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace LocalDiv
open Filter Topology

variable {X Y : Space} {s t u : Val X} {p : Point X} {L M : Line X}

/-! ## Cancellation -/

/-- Multiplication by s detects equality of regular functions at p
by testing nearby. -/
def CancelAt (p : Point X) (s : Val X) : Prop :=
  ∀ ⦃t u : Val X⦄, RegAt p t → RegAt p u →
    (∀ᶠ q in 𝓝 p, s q.x * t q.x = s q.x * u q.x) → t p.x = u p.x

def Cancel (s : Val X) : Prop := ∀ p, CancelAt p s

namespace CancelAt

theorem dvd (h : CancelAt p t)
    (hd : ∀ᶠ q in 𝓝 p, s q.x ∣ t q.x) : CancelAt p s := by
  intro a b ha hb e
  apply h ha hb
  filter_upwards [hd,e] with q hq eq
  obtain ⟨z,hz⟩ := hq
  rw [hz, mul_comm _ z, mul_assoc, eq, mul_assoc]

theorem unit (h : IsUnit (s p.x)) : CancelAt p s :=
  fun _ _ _ _ e => h.mul_left_cancel e.self_of_nhds

theorem of_pull {f : Hom X Y} {v : Val Y} (h : CancelAt p (f.val v)) :
    CancelAt (f.point p) v :=
  fun _ _ ha hb e => h ha.pull hb.pull ((f.continuous_point.tendsto p).eventually e)

theorem pull {f : Hom X Y} (hf : f.IsOpenImmersion) {v : Val Y}
    (h : CancelAt (f.point p) v) : CancelAt p (f.val v) := by
  intro a b ha hb e
  obtain ⟨a,rfl⟩ := hf.surjective_val a
  obtain ⟨b,rfl⟩ := hf.surjective_val b
  apply h (hf.regAt_iff.mpr ha) (hf.regAt_iff.mpr hb)
  rw [← hf.map_nhds]
  exact e

theorem line (h : CancelAt p s) (ht : L.RegAt p t) (hu : L.RegAt p u)
    (e : ∀ᶠ q in 𝓝 p, s q.x * t q.x = s q.x * u q.x) : t p.x = u p.x := by
  apply (((L.frame p)⁻¹).isUnit.map (Val.eval p.x)).mul_left_cancel
  refine h ht hu ?_
  filter_upwards [e] with q eq
  rw [Val.mul_apply, mul_left_comm, eq, mul_left_comm, Val.mul_apply]

end CancelAt

theorem Cancel.pow (h : Cancel s) (hs : L.Section s) (n : ℕ) : Cancel (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => .unit isUnit_one
  | succ n ih =>
    intro p t u ht hu e
    have eq : ∀ᶠ q in 𝓝 p, s q.x * t q.x = s q.x * u q.x := by
      filter_upwards [ht.eventually, hu.eventually, e.eventually_nhds] with q ht hu eq
      apply (ih q).line ((hs q).mul (Line.zero_regAt_iff.mpr ht))
        ((hs q).mul (Line.zero_regAt_iff.mpr hu))
      simpa only [pow_succ, Val.mul_apply, mul_assoc] using eq
    exact h p ht hu eq

theorem Cancel.affine [Affine X] (a : O X) (ha : IsRegular a) : Cancel a.val := by
  intro p t u ht hu e
  obtain ⟨f,hf,hf'⟩ := Affine.mem_nhds_iff.mp (ht.eventually.and (hu.eventually.and e))
  let U := basicOpen f
  let b : O U.space := ⟨U.incl.val t, reg_open_iff.mpr fun _ h => (hf' h).1⟩
  let c : O U.space := ⟨U.incl.val u, reg_open_iff.mpr fun _ h => (hf' h).2.1⟩
  have hr : IsRegular (algebraMap _ (O U.space) a) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) (O U.space)
        (isRegular_iff_mem_nonZeroDivisors.mp ha))
  have bc : b = c := hr.1 (O.ext (Val.ext _ _ fun x => (hf' x.2).2.2))
  exact congrArg (O.eval (X := U.space) (R := p.R) ⟨p.x,hf⟩) bc

/-! ## Local divisibility -/

/-- The property (of X at p) that principal ideal membership
is detected on zeros. -/
def DivAt (p : Point X) : Prop :=
  ∀ ⦃s t : Val X⦄, RegAt p s → RegAt p t →
    (∀ᶠ q in 𝓝 p, s q.x = 0 → t q.x = 0) →
    ∃ u, RegAt p u ∧ (∀ᶠ q in 𝓝 p, t q.x = s q.x * u q.x)

namespace DivAt

theorem affine_dvd [Affine X] (a b : O X)
    (h : ∀ q : Point X, a.val q.x = 0 → b.val q.x = 0) : a ∣ b := by
  let I := Ideal.span {a}
  let f := Ideal.Quotient.mk I
  have ha : f a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have : Small.{0} (O X ⧸ I) := small_of_surjective Ideal.Quotient.mk_surjective
  let e := (Shrink.ringEquiv.{0} (O X ⧸ I)).symm
  suffices f b = 0 from Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  apply e.injective
  apply eq_of_lr
  intro R i
  obtain ⟨q,hq⟩ := Affine.point_bijective.2 (i.comp (e.toRingHom.comp f))
  simp only [map_zero]
  rw [show i (e (f b)) = b.val q from (DFunLike.congr_fun hq b).symm]
  apply h ⟨R,q⟩
  change O.eval q a = 0
  simp [hq, ha]

theorem affine [Affine X] (p : Point X) : DivAt p := by
  intro s t hs ht h
  obtain ⟨f,hf,hf'⟩ := Affine.mem_nhds_iff.mp (hs.eventually.and (ht.eventually.and h))
  let U := basicOpen f
  let a : O U.space := ⟨U.incl.val s, reg_open_iff.mpr fun _ h => (hf' h).1⟩
  let b : O U.space := ⟨U.incl.val t, reg_open_iff.mpr fun _ h => (hf' h).2.1⟩
  obtain ⟨⟨c,hc⟩,e⟩ := affine_dvd a b (fun q => (hf' q.x.2).2.2)
  obtain ⟨u,rfl⟩ := U.isOpenImmersion_incl.surjective_val c
  refine ⟨u,⟨U,hf,hc⟩,?_⟩
  filter_upwards [U.2.mem_nhds hf] with q hq
  exact congrArg (O.eval (X := U.space) (R := q.R) ⟨q.x,hq⟩) e

theorem open_iff {f : Hom X Y} (hf : f.IsOpenImmersion) :
    DivAt p ↔ DivAt (f.point p) := by
  constructor
  · intro h s t hs ht e
    obtain ⟨u,hu,eu⟩ := h hs.pull ht.pull ((f.continuous_point.tendsto p).eventually e)
    obtain ⟨u,rfl⟩ := hf.surjective_val u
    refine ⟨u,hf.regAt_iff.mpr hu,?_⟩
    rw [← hf.map_nhds]
    exact eu
  · intro h s t hs ht e
    obtain ⟨s,rfl⟩ := hf.surjective_val s
    obtain ⟨t,rfl⟩ := hf.surjective_val t
    obtain ⟨u,hu,eu⟩ := h (hf.regAt_iff.mpr hs) (hf.regAt_iff.mpr ht)
      (by rw [← hf.map_nhds]; exact e)
    exact ⟨_,hu.pull,(f.continuous_point.tendsto p).eventually eu⟩

theorem affine_open (U : Open X) [Affine U.space] (hp : p ∈ U) : DivAt p :=
  (open_iff U.isOpenImmersion_incl).mp (affine (X := U.space) ⟨p.R,p.x,hp⟩)

theorem line (h : DivAt p) (hs : L.RegAt p s) (ht : M.RegAt p t)
    (hz : ∀ᶠ q in 𝓝 p, s q.x = 0 → t q.x = 0) :
    ∃ u, (M-L).RegAt p u ∧ (∀ᶠ q in 𝓝 p, t q.x = s q.x * u q.x) := by
  obtain ⟨u,hu,e⟩ := h hs ht (by
    filter_upwards [hz] with q hq z
    have := (((L.frame p)⁻¹).isUnit.map (Val.eval q.x)).mul_right_eq_zero.mp z
    rw [Val.mul_apply, hq this, mul_zero])
  refine ⟨((M-L).frame p).val * u, ?_, ?_⟩
  · rwa [Line.RegAt, Units.inv_mul_cancel_left]
  · filter_upwards [e] with q eq
    rw [Line.sub_frame, div_eq_mul_inv, Units.val_mul, mul_assoc, Val.mul_apply,
      mul_left_comm, Val.mul_apply, mul_left_comm (s q.x), ← mul_assoc _ (s q.x)]
    simp only [Val.mul_apply] at eq
    rw [← eq, ← Val.mul_apply, ← Val.mul_apply, Units.mul_inv_cancel_left]

end DivAt

/-! ## Cartier criterion -/

theorem cuts (hd : ∀ p : Point X, DivAt p) (hs : L.Section s)
    (h : Cancel s) : L.Cuts s where
  isSection := hs
  cancel {M t u} ht hu e := Val.ext _ _ (fun {R} x =>
    (h ⟨R,x⟩).line (ht _) (hu _) (Eventually.of_forall (fun q => congrArg (Val.eval q.x) e)))
  divide {M t} ht hz := by
    choose u hu e using fun p => (hd p).line (hs p) (ht p) (Eventually.of_forall fun _ => hz _)
    refine ⟨.ofFun (fun {R} x => u ⟨R,x⟩ x), ?_,
      Val.ext _ _ (fun {R} x => (e ⟨R,x⟩).self_of_nhds)⟩
    intro p
    apply (hu p).congr
    filter_upwards [(hu p).eventually, (e p).eventually_nhds] with q hq eq
    exact (h q).line hq (hu q)
      ((eq.and (e q)).mono fun r hr => hr.1.symm.trans hr.2)

theorem cartier (hd : ∀ p : Point X, DivAt p) (hs : L.Section s)
    (h : Cancel s) : L.Cartier s :=
  ⟨cuts hd hs h, fun U =>
    cuts (fun _ => (DivAt.open_iff U.isOpenImmersion_incl).mpr (hd _))
      (hs.pull _) (fun _ => (h _).pull U.isOpenImmersion_incl)⟩

/-! ## Building a divisor -/

variable {P : Point X → Prop}

structure Equation (P : Point X → Prop) (p : Point X) (s : Val X) : Prop where
  reg : RegAt p s
  zeros : ∀ᶠ q in 𝓝 p, s q.x = 0 ↔ P q

theorem Equation.eventually (h : Equation P p s) :
    ∀ᶠ q in 𝓝 p, Equation P q s :=
  (h.reg.eventually.and h.zeros.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩

structure Locus (P : Point X → Prop) : Prop where
  div (p : Point X) : DivAt p
  loc (p : Point X) : ∃ s, Equation P p s
  regular {p : Point X} {s} : Equation P p s → CancelAt p s

namespace Locus

variable (h : Locus P)

theorem cancel (h : Locus P) (hs : L.Section s) (hz : ∀ p : Point X, s p.x = 0 ↔ P p) :
    Cancel s := by
  intro p
  apply CancelAt.dvd (h.regular ⟨hs p,Eventually.of_forall ?_⟩)
  · exact Eventually.of_forall (fun q => dvd_mul_left _ _)
  · exact fun q =>
      (((L.frame p)⁻¹).isUnit.map (Val.eval q.x)).mul_right_eq_zero.trans (hz q)

def eqn (h : Locus P) (p : Point X) : Val X := (h.loc p).choose

theorem eqn_spec (p : Point X) : Equation P p (h.eqn p) := (h.loc p).choose_spec

/-! If s,t are equations at p then t/s has a well-defined value at p. -/

def Ratio (p : Point X) (s t u : Val X) : Prop :=
  RegAt p u ∧ ∀ᶠ q in 𝓝 p, t q.x = s q.x * u q.x

namespace Ratio

theorem eventually (hr : Ratio p s t u) : ∀ᶠ q in 𝓝 p, Ratio q s t u :=
  hr.1.eventually.and hr.2.eventually_nhds

theorem refl : Ratio p s s 1 :=
  ⟨.one, Eventually.of_forall (fun _ => (mul_one _).symm)⟩

theorem mul (hr : Ratio p s t u) {v w} (hv : Ratio p t v w) :
    Ratio p s v (u * w) := by
  refine ⟨hr.1.mul hv.1,?_⟩
  filter_upwards [hr.2, hv.2] with q hu hw
  rw [hw, hu, mul_assoc]
  rfl

end Ratio

include h

theorem ratio (hs : Equation P p s) (ht : Equation P p t) : ∃ u, Ratio p s t u :=
  h.div p hs.reg ht.reg ((hs.zeros.and ht.zeros).mono fun _ h => (h.1.trans h.2.symm).mp)

theorem unique (hs : Equation P p s) (hu : Ratio p s t u) {v} (hv : Ratio p s t v) :
    u p.x = v p.x :=
  h.regular hs hu.1 hv.1 ((hu.2.and hv.2).mono fun _ h => h.1.symm.trans h.2)

theorem exists_frame (s : Val X) :
    ∃ u : (Val X)ˣ, ∀ p, Equation P p s →
      ∃ v, Ratio p s (h.eqn p) v ∧ v p.x = u.val p.x := by
  have ex (p : Point X) : ∃ a : p.Rˣ, Equation P p s →
      ∃ v, Ratio p s (h.eqn p) v ∧ v p.x = a.val := by
    by_cases hs : Equation P p s
    · obtain ⟨v,hv⟩ := h.ratio hs (h.eqn_spec _)
      obtain ⟨w,hw⟩ := h.ratio (h.eqn_spec _) hs
      exact ⟨⟨v p.x, w p.x, h.unique hs (hv.mul hw) .refl,
        h.unique (h.eqn_spec _) (hw.mul hv) .refl⟩, fun _ => ⟨v,hv,rfl⟩⟩
    · exact ⟨1, fun h => (hs h).elim⟩
  choose a ha using ex
  exact ⟨⟨.ofFun (fun {R} x => (a ⟨R,x⟩).val), .ofFun (fun {R} x => (a ⟨R,x⟩).inv),
    Val.ext _ _ (fun {R} x => (a ⟨R,x⟩).mul_inv), Val.ext _ _ (fun {R} x => (a ⟨R,x⟩).inv_mul)⟩,ha⟩

/-- Candidate frame attached to s: at q where s is an equation,
this is the value (at q) of the chosen equation at q over s. -/
def frame (s : Val X) : (Val X)ˣ := (h.exists_frame s).choose

theorem frame_spec (hs : Equation P p s) :
    ∃ v, Ratio p s (h.eqn p) v ∧ v p.x = (h.frame s).val p.x :=
  (h.exists_frame s).choose_spec p hs

theorem coherence (hs : Equation P p s) (ht : Equation P p t) :
    RegAt p (((h.frame t)⁻¹).val * (h.frame s).val) := by
  obtain ⟨u,hu⟩ := h.ratio hs ht
  apply hu.1.congr
  filter_upwards [hs.eventually, ht.eventually, hu.eventually] with q hs ht hu
  obtain ⟨v,hv,ev⟩ := h.frame_spec hs
  obtain ⟨w,hw,ew⟩ := h.frame_spec ht
  rw [Val.mul_apply, ← ev, h.unique hs hv (hu.mul hw), Val.mul_apply, ew,
    mul_comm (u q.x), ← mul_assoc, ← Val.mul_apply, Units.inv_mul, Val.one_apply, one_mul]

def line : Line X where
  frame p := h.frame (h.eqn p)
  coherence p := (h.eqn_spec p).eventually.mono fun q e =>
    ⟨h.coherence e (h.eqn_spec q), h.coherence (h.eqn_spec q) e⟩

theorem realize :
    ∃ (L : Line X) (s : Val X), L.Section s ∧ (∀ p : Point X, s p.x = 0 ↔ P p) := by
  refine ⟨h.line, .ofFun (fun {R} x => h.eqn ⟨R,x⟩ x), ?_,
    fun p => (h.eqn_spec p).zeros.self_of_nhds⟩
  intro p
  apply (h.eqn_spec p).reg.congr
  filter_upwards [(h.eqn_spec p).eventually] with q e
  change _ = (((h.frame (h.eqn p))⁻¹).val q.x) * h.eqn q q.x
  obtain ⟨v,hv,ev⟩ := h.frame_spec e
  rw [hv.2.self_of_nhds, mul_comm _ (v q.x), ev, ← mul_assoc, ← Val.mul_apply,
    Units.inv_mul, Val.one_apply, one_mul]

end Locus
end LocalDiv
end OAI.NumberTheory.BSD.AG.Curve
