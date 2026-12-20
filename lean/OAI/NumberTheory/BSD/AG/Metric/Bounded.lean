module
public import OAI.NumberTheory.BSD.AG.Metric.Norm
import OAI.NumberTheory.BSD.AG.Metric.Extras
import OAI.NumberTheory.BSD.AG.VB.LineSection
import OAI.NumberTheory.BSD.AG.Curve.Lift
import OAI.NumberTheory.BSD.AG.Curve.Geometry
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Boundedness via rings of families

Bound the fee of a section in the metric built from any theta presentation.

We give both the bound on a fixed stage fiber at a fixed world, and the
adelic upper bound when the base is the algebraic numbers. For a family
of worlds we consider scalar families that are uniformly bounded and
are bounded by one outside finitely many primes. In both settings the
point of the base gives a hom to this ring. Any family of points of a
stage over it then comes from a morphism on the Spec. For the curve this
uses normalized coordinates; then we can lift through products and
division towers. On this Spec, any line with theta presentation acquires
a trivialization with metric distortion controlled, again by those
normalized coordinates. Now any section has controlled fee, since it
becomes a scalar in that trivialization.

This avoids compactness hypotheses and does not need finite presentation
of all spaces here.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness Filter

namespace FamilyBound

variable {I : Type}

private structure Control (w : I → World) (r : I → ℝ) : Prop where
  nn (i : I) : 0 ≤ r i
  bound : ∃ b, ∀ i, r i ≤ b
  small : ∀ᶠ p : Nat.Primes in cofinite, ∀ (g : ℂ ≃+* Cp p) (i), w i = .fin g → r i ≤ 1

variable {w : I → World} {r s : I → ℝ}

private lemma Control.of_le (h : Control w s) (hn : ∀ i, 0 ≤ r i) (le : ∀ i, r i ≤ s i) :
    Control w r := by
  obtain ⟨b,hb⟩ := h.bound
  exact ⟨hn, ⟨b,fun i => (le i).trans (hb i)⟩,
    h.small.mono fun _ h' g i hi => (le i).trans (h' g i hi)⟩

private lemma Control.one : Control w (fun _ => 1) :=
  ⟨fun _ => zero_le_one, ⟨1,fun _ => le_rfl⟩, Eventually.of_forall fun _ _ _ _ => le_rfl⟩

private lemma Control.mul (h : Control w r) (k : Control w s) :
    Control w (fun i => r i * s i) := by
  obtain ⟨b,hb⟩ := h.bound
  obtain ⟨c,hc⟩ := k.bound
  refine ⟨fun i => mul_nonneg (h.nn i) (k.nn i), ⟨b*c, fun i =>
    mul_le_mul (hb i) (hc i) (k.nn i) ((h.nn i).trans (hb i))⟩, ?_⟩
  filter_upwards [h.small,k.small] with _ x y g i hi
  exact (mul_le_of_le_one_left (k.nn i) (x g i hi)).trans (y g i hi)

private lemma Control.pow (h : Control w r) (n : ℕ) :
    Control w (fun i => r i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

private lemma Control.slack (E : Geo) :
    Control w (fun i => E.slack (w i)) := by
  refine ⟨fun _ => zero_le_one.trans (E.one_le_slack _),
    ⟨_,fun _ => E.slack_max _⟩, ?_⟩
  filter_upwards [cofinite_good E] with _ hp g i hi
  rw [hi,E.slack_good g hp]

/-- Ring of controlled scalar families. -/
private def ringOf (w : I → World) : Subring (I → ℂ) where
  carrier := {a | Control w (fun i => (w i).v (a i))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero]
    exact Control.one.of_le (fun _ => le_rfl) (fun _ => zero_le_one)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.one_apply, map_one]
    exact .one
  neg_mem' := by simp
  mul_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, map_mul]
    exact fun hx hy => hx.mul hy
  add_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    intro x y hx hy
    obtain ⟨b,hb⟩ := hx.bound
    obtain ⟨c,hc⟩ := hy.bound
    refine ⟨fun _ => AbsoluteValue.nonneg .., ⟨b+c,fun i =>
      ((w i).v.add_le ..).trans (add_le_add (hb i) (hc i))⟩, ?_⟩
    filter_upwards [hx.small,hy.small] with p h k g i hi
    refine ((w i).v_add ..).trans ?_
    have hl : (w i).loss 2 = 1 := by rw [hi]; rfl
    rw [hl,one_mul]
    exact max_le (h g i hi) (k g i hi)

private def ev (w : I → World) (i : I) : ringOf w →+* ℂ :=
  (Pi.evalRingHom _ i).comp (ringOf w).subtype

private lemma ev_control (x : ringOf w) :
    Control w (fun i => (w i).v (ev w i x)) := x.property

private lemma ev_ext {x y : ringOf w} (h : ∀ i, ev w i x = ev w i y) :
    x = y :=
  Subtype.ext (funext h)

private def ofAlg (w : I → World) : alg →+* ringOf w :=
  (RingHom.pi fun _ => algebraMap alg ℂ).codRestrict _ fun x => by
    change Control w (fun i => (w i).v (x : ℂ))
    refine ⟨fun _ => AbsoluteValue.nonneg .., ?_, ?_⟩
    · obtain ⟨K,_,hK⟩ := exists_numberField x.property
      let y : K := ⟨x,hK⟩
      have h : cofinite.IsBoundedUnder (· ≤ ·) (fun v : Place K => v.abs y) :=
        ⟨1, cofinite_abs_le_one y⟩
      obtain ⟨b,hb⟩ := h.bddAbove_range_of_cofinite
      refine ⟨b, fun i => ?_⟩
      rw [show (x : ℂ) = y from rfl, ← place_abs]
      exact hb (Set.mem_range_self _)
    · filter_upwards [cofinite_v_le_one x.property] with p h g i hi
      rw [hi]
      exact h g

private def ofConst (I : Type) (v : World) : ℂ →+* ringOf (fun _ : I => v) :=
  (RingHom.pi fun _ => RingHom.id ℂ).codRestrict _ fun x => by
    change Control _ (fun _ => v.v x)
    refine ⟨fun _ => v.v.nonneg _, ⟨v.v x,fun _ => le_rfl⟩, ?_⟩
    cases v with
    | inf => exact Eventually.of_forall fun _ _ _ h => by cases h
    | @fin q e =>
      filter_upwards [eventually_cofinite_ne q] with p hp g i h
      cases h; contradiction

-- Clearing the cofinite bound by one integer; cf. SF.clear_slack.
private lemma clear (f : World → ℝ) (b : ℝ) (hb : ∀ w, f w ≤ b)
    (hs : ∀ᶠ p : Nat.Primes in cofinite, ∀ (g : ℂ ≃+* Cp p), f (.fin g) ≤ 1) :
    ∃ d : ℕ, 0 < d ∧
      (∀ g, f (.inf g) ≤ d) ∧
      (∀ (p : Nat.Primes) (g : ℂ ≃+* Cp p), (World.fin g).v d * f (.fin g) ≤ 1) := by
  rw [eventually_cofinite] at hs
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  let d := 2^n * ∏ p ∈ hs.toFinset, p.val ^ n
  have dp : 0 < d := mul_pos (pow_pos (by decide) _) (Finset.prod_pos fun p _ =>
    pow_pos p.property.pos _)
  have dn : (2:ℝ)^n ≤ d := by
    exact_mod_cast Nat.le_of_dvd dp (show (2:ℕ)^n ∣ d from dvd_mul_right ..)
  refine ⟨d,dp, fun _ => (hb _).trans (hn.le.trans dn), fun p g => ?_⟩
  by_cases hp : ∀ (g : ℂ ≃+* Cp p), f (.fin g) ≤ 1
  · rw [mul_comm]
    exact (mul_le_of_le_one_left (AbsoluteValue.nonneg ..) (hp g)).trans (by mist only)
  obtain ⟨k,hk⟩ : p.val ^ n ∣ d := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem _ (hs.mem_toFinset.mpr hp)) _
  rw [hk, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, World.v_p, inv_pow]
  have bp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hp' : 0 < (p.val : ℝ)^n := by positivity
  have hf := (hb (.fin g)).trans (hn.le.trans (pow_le_pow_left₀ (by norm_num) bp n))
  rw [mul_assoc, inv_mul_le_iff₀ hp', mul_one]
  exact (mul_le_mul_of_nonneg_left hf (AbsoluteValue.nonneg ..)).trans
    (mul_le_of_le_one_left hp'.le (by mist only))

/-! ## Normalized coordinates over the ring -/

private structure Balanced (v : World) (z x : ℂ) : Prop where
  z_le : v.v z ≤ 1
  x_le : v.v x ≤ 1
  one : z = 1 ∨ x = 1

private lemma balance (v : World) (z x : ℂ) (h : z ≠ 0 ∨ x ≠ 0) :
    ∃ u : ℂ, IsUnit u ∧ Balanced v (u*z) (u^2*x) := by
  have pos : 0 < max (v.v z ^ 2) (v.v x) :=
    h.elim (fun hz => lt_max_of_lt_left (pow_pos (v.v.pos hz) _))
      (fun hx => lt_max_of_lt_right (v.v.pos hx))
  rcases le_total (v.v x) (v.v z ^ 2) with hz|hx
  · rw [max_eq_left hz] at pos
    have hn : z ≠ 0 := by rintro rfl; simp at pos
    refine ⟨z⁻¹, (isUnit_iff_ne_zero.mpr hn).inv, ?_⟩
    rw [inv_mul_cancel₀ hn]
    refine ⟨by simp, ?_, Or.inl rfl⟩
    rw [map_mul, map_pow, map_inv₀, inv_pow]
    exact (inv_mul_le_iff₀ pos).mpr (by simpa)
  · rw [max_eq_right hx] at pos
    have hn : x ≠ 0 := by rintro rfl; simp at pos
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ (by decide : 0 < 2)
    have un : u ≠ 0 := by rintro rfl; simpa [hn] using hu.symm
    refine ⟨u, isUnit_iff_ne_zero.mpr un, ?_⟩
    rw [hu, inv_mul_cancel₀ hn]
    refine ⟨?_, by simp, Or.inr rfl⟩
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow, map_mul, mul_pow, ← map_pow, hu, map_inv₀]
    exact (inv_mul_le_iff₀ pos).mpr (by simpa)

variable {G : Geo}
section
variable [Curve.CoordAPI] [Curve.PtAPI]

private lemma balanced_bounds (v : World) (p : Curve G (.of ℂ)) (u : ℂ)
    (h : Balanced v (u * Curve.Z G p) (u^2 * Curve.X G p)) :
    green G v (Curve.toPt G p) / v.v u ≤ G.slack v ∧
    (green G v (Curve.toPt G p) / v.v u)⁻¹ ≤ G.slack v ∧
    v.v (u^3 * Curve.Y G p) ≤ G.slack v ^ 8 := by
  have e : max (v.v (u * Curve.Z G p)^2) (v.v (u^2 * Curve.X G p)) = 1 := by
    refine le_antisymm (max_le (pow_le_one₀ (v.v.nonneg _) h.z_le) h.x_le) ?_
    rcases h.one with hz|hx
    · exact le_max_of_le_left (by rw [hz,map_one,one_pow])
    · exact le_max_of_le_right (by rw [hx,map_one])
  rw [map_mul, map_mul, map_pow, mul_pow,
    ← mul_max_of_nonneg _ _ (sq_nonneg _)] at e
  mist only [e, Curve.ZX_green G v p, Curve.Y_green G v p]

private lemma balanced_rep (v : World) (p : Curve G (.of ℂ)) :
    ∃ z x y : ℂ, Balanced v z x ∧ Curve.HasRep p z x y ∧ v.v y ≤ G.slack v ^ 8 := by
  obtain ⟨u,hu,h⟩ := balance v (Curve.Z G p) (Curve.X G p)
    ((Curve.coord p).raw.cover.imp (fun h => h.ne_zero) (fun h => h.ne_zero))
  exact ⟨_, _, u^3 * Curve.Y G p, h, ⟨u,hu,rfl,rfl,rfl⟩, (balanced_bounds v p u h).2.2⟩

omit [Curve.CoordAPI] [Curve.PtAPI] in
private lemma mem_ringOf (r : I → ℂ) (h : ∀ i, (w i).v (r i) ≤ 1) :
    r ∈ ringOf w :=
  Control.one.of_le (fun _ => AbsoluteValue.nonneg ..) h

private lemma balanced_family (w : I → World) (p : I → Curve G (.of ℂ)) :
    ∃ z x y : ringOf w,
      (∀ i, Balanced (w i) (ev w i z) (ev w i x)) ∧
      (∀ i, Curve.HasRep (p i) (ev w i z) (ev w i x) (ev w i y)) := by
  choose z x y h rep hy using fun i => balanced_rep (w i) (p i)
  exact ⟨⟨z,mem_ringOf _ fun i => (h i).z_le⟩,
    ⟨x,mem_ringOf _ fun i => (h i).x_le⟩,
    ⟨y,((Control.slack G).pow 8).of_le (fun _ => AbsoluteValue.nonneg ..) hy⟩, h, rep⟩

omit [Curve.CoordAPI] [Curve.PtAPI] in
private lemma cop {z x : ringOf w}
    (h : ∀ i, ev w i z = 1 ∨ ev w i x = 1) :
    IsCoprime z x := by
  refine ⟨1,1-z, ev_ext fun i => ?_⟩
  simp only [map_add, map_mul, map_one, map_sub]
  rcases h i with hz|hx
  · simp [hz]
  · simp [hx]

end

/-! ## Frames with controlled norm -/

private abbrev pt (w : I → World) (i : I) : Spec (ringOf w) (.of ℂ) := ev w i

/-- Trivialization on Spec with metric distortion bounded in both directions. -/
private def Framed (w : I → World) (L : Line (Spec (ringOf w))) (r : I → ℝ) : Prop :=
  ∃ (e : L.Iso 0) (c : I → ℝ), Control w c ∧ Control w (fun i => (c i)⁻¹) ∧
    ∀ i, r i = (w i).v (e.val (pt w i)) * c i

section
variable {L M : Line (Spec (ringOf w))}

private lemma Framed.zero : Framed w 0 (fun _ => 1) :=
  ⟨.refl _, fun _ => 1, .one, by simp only [inv_one]; exact .one, by simp⟩

private lemma Framed.add (h : Framed w L r) (k : Framed w M s) :
    Framed w (L+M) (fun i => r i * s i) := by
  obtain ⟨e,c,hc,hci,he⟩ := h
  obtain ⟨f,d,hd,hdi,hf⟩ := k
  refine ⟨(e.add f).copy (by rw [add_zero]), fun i => c i * d i, hc.mul hd, ?_, fun i => ?_⟩
  · simp only [mul_inv]
    exact hci.mul hdi
  · simp only [he,hf, Line.Iso.copy_val, Line.Iso.add_val, Val.mul_apply, map_mul]
    exact mul_mul_mul_comm ..

private lemma Framed.neg (h : Framed w L r) :
    Framed w (-L) (fun i => (r i)⁻¹) := by
  obtain ⟨e,c,hc,hci,he⟩ := h
  refine ⟨e.neg.copy (by rw [neg_zero]), fun i => (c i)⁻¹, hci, by simpa, fun i => ?_⟩
  dsimp only
  rw [he, mul_inv, Line.Iso.copy_val, Line.Iso.neg_val, ← map_inv₀]
  congr 2
  exact inv_eq_of_mul_eq_one_right
    (congrArg (Val.eval (pt w i)) e.val_mul_symm)

private lemma Framed.section_control (h : Framed w L r) {t} (ht : L.Section t) :
    Control w (fun i => (w i).v (t (pt w i)) * r i) := by
  obtain ⟨e,c,hc,-,he⟩ := h
  obtain ⟨x,hx⟩ := Line.zero_section_iff.mp (e.transport ht) (spec_plot_id _)
  have eq (i) : e.val (pt w i) * t (pt w i) = ev w i x := hx _ (pt w i)
  simp only [he, ← mul_assoc, ← map_mul]
  simp_rw [mul_comm _ (e.val _), eq]
  exact (ev_control x).mul hc

end

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.PtAPI]

private lemma lift_curve (w : I → World) (p : I → Curve G (.of ℂ)) :
    ∃ f : Hom (Spec (ringOf w)) (Curve G),
      (∀ i, f (pt w i) = p i) ∧
      Framed w ((Curve.θ G).pull f)
        (fun i => green G (w i) (Curve.toPt G (f (pt w i)))) := by
  obtain ⟨z,x,y,h,rep⟩ := balanced_family w p
  have eqn : y^2 = x^3 + G.a*x*z^4 + G.b*z^6 := by
    refine ev_ext fun i => ?_
    simp only [map_pow, map_add, map_mul, map_intCast]
    exact (rep i).raw.equation
  have := Smooth.map G (ofAlg w)
  obtain ⟨f,e,he⟩ := Curve.lift_affine eqn (cop fun i => (h i).one)
  let u (i : I) : ℂ := e.val (pt w i)
  have hu (i) : IsUnit (u i) := e.isUnit.map (Val.eval (pt w i))
  refine ⟨f, fun i => ?_, e, ?_⟩
  · exact Eq.symm ((rep i).eq ⟨u i,hu i,he (pt w i)⟩)
  · let c (i : I) := green G (w i) (Curve.toPt G (f (pt w i))) / (w i).v (u i)
    have hp (i) := (w i).v.pos (hu i).ne_zero
    have nn (i) : 0 ≤ c i := (div_pos (green_pos ..) (hp i)).le
    have bound (i) : c i ≤ G.slack (w i) ∧ (c i)⁻¹ ≤ G.slack (w i) := by
      have h' := h i
      change Balanced _ (pt w i z) (pt w i x) at h'
      rw [(he _).1,(he _).2.1] at h'
      have b := balanced_bounds _ _ _ h'
      exact ⟨b.1,b.2.1⟩
    exact ⟨c,(Control.slack G).of_le nn (fun i => (bound i).1),
      (Control.slack G).of_le (fun i => inv_nonneg.mpr (nn i)) (fun i => (bound i).2),
      fun i => (mul_div_cancel₀ _ (hp i).ne').symm⟩

omit [Curve.PtAPI] in
private lemma curve_ext {f g : Hom (Spec (ringOf w)) (Curve G)}
    (h : ∀ i, f (pt w i) = g (pt w i)) : f = g :=
  Curve.hom_ext_joint (pt w) (fun _ ha => ev_ext fun i =>
    (ha i).trans (map_zero (ev w i)).symm) h

private lemma framed_curve (f : Hom (Spec (ringOf w)) (Curve G)) :
    Framed w ((Curve.θ G).pull f)
      (fun i => green G (w i) (Curve.toPt G (f (pt w i)))) := by
  obtain ⟨g,h,hg⟩ := lift_curve w (fun i => f (pt w i))
  rwa [← curve_ext h]

/-! ## Stage families -/

private lemma lift_cell (w : I → World) (d : Bool) (p : I → cell G d (.of ℂ)) :
    ∃ f : Hom (Spec (ringOf w)) (cell G d), ∀ i, f (pt w i) = p i := by
  cases d with
  | false => exact (lift_curve w p).imp fun _ => And.left
  | true =>
    let a (i : I) : ℚ →+ Curve G (.of ℂ) := p i
    choose f h _ using fun q : ℚ => lift_curve w (fun i => a i q)
    let F : ℚ →+ Hom (Spec (ringOf w)) (Curve G) :=
      ⟨⟨f,curve_ext fun i => (h 0 i).trans (map_zero (a i))⟩, fun r s => curve_ext
        (fun i => by rw [Hom.add_apply, h, h, h, map_add])⟩
    exact ⟨DT.lift F,fun i => DT.ext fun q => h q i⟩

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
  {L : Line (stage E A t J)} {m : World → stage E A t J (.of ℂ) → ℝ}

private lemma lift_power (w : I → World) (p : I → power E t J (.of ℂ)) :
    ∃ f : Hom (Spec (ringOf w)) (power E t J), ∀ i, f (pt w i) = p i := by
  choose f h using fun j : ↥J => lift_cell w _ (fun i => p i j)
  exact ⟨Hom.pi f,fun i => funext fun j => h j i⟩

private lemma framed_stage (h : Builds L m) (f : Hom (Spec (ringOf w)) (stage E A t J)) :
    Framed w (L.pull f) (fun i => m (w i) (f (pt w i))) := by
  induction h with
  | zero => rw [Line.zero_pull]; exact .zero
  | add _ _ i j => rw [Line.add_pull]; exact i.add j
  | neg _ i => rw [Line.neg_pull]; exact i.neg
  | theta => rw [← Line.pull_comp]; exact framed_curve _

private lemma control_stage (h : Builds L m) {s} (hs : L.Section s)
    (e : A →+* ℂ) (ee : A →+* ringOf w) (he : ∀ i, (ev w i).comp ee = e)
    (x : I → power E t J (.of ℂ)) :
    Control w (fun i => (w i).v (s (R := .of ℂ) (e, x i)) * m (w i) (e, x i)) := by
  obtain ⟨g,hg⟩ := lift_power w x
  let f : Hom (Spec (ringOf w)) (stage E A t J) := (Spec.map ee).pair g
  have hf (i) : f (pt w i) = (e, x i) := Prod.ext (he i) (hg i)
  simpa only [Hom.val_apply, hf] using (framed_stage h f).section_control (hs.pull f)

end FamilyBound

open FamilyBound

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.PtAPI]
variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}

public lemma Builds.bddAbove_fee {L : Line (stage E A t J)} {m}
    (h : Builds L m) {s} (hs : L.Section s) (e : A →+* ℂ) (w : World) :
    BddAbove (Set.range fun x => w.v (s (R := .of ℂ) (e,x)) * m w (e,x)) := by
  obtain ⟨b,hb⟩ := (control_stage h hs e ((ofConst _ w).comp e) (fun _ => rfl) id).bound
  exact ⟨b, by rintro _ ⟨x,rfl⟩; exact hb x⟩

public lemma adelic_bound {L : Line (stage E alg t J)}
    (h : Thetalike L) {s} (hs : L.Section s) :
    ∃ d : ℕ, 0 < d ∧
      (∀ g, sNorm L (algebraMap alg ℂ) (.inf g) s ≤ d) ∧
      (∀ (p : Nat.Primes) (g : ℂ ≃+* Cp p),
        (World.fin g).v d * sNorm L (algebraMap alg ℂ) (.fin g) s ≤ 1) := by
  let worlds : World × power E t J (.of ℂ) → World := Prod.fst
  have c := control_stage h.builds hs (algebraMap alg ℂ) (ofAlg worlds) (fun _ => rfl) Prod.snd
  obtain ⟨b,hb⟩ := c.bound
  exact FamilyBound.clear (fun w => sNorm L (algebraMap alg ℂ) w s) b
    (fun w => sNorm_le fun x => hb (w,x))
    (c.small.mono fun _ h' g => sNorm_le fun x => h' g (.fin g, x) rfl)

end OAI.NumberTheory.BSD.AG.stage
