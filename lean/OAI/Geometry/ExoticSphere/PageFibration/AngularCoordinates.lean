import Mathlib.Topology.Homotopy.Lifting
import OAI.Geometry.Skein.FramedCurve.Components

/-!
Lifts of circle coordinates describe changes of angle and parametrizations of embedded arcs.
-/

/-! ## Angular sweep -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Set Function Filter _root_.Topology Skein.FramedCurve

open Real

lemma spin_add (x y : ℝ) : spin (x+y) = spin x * spin y := by
  simp only [spin, mul_add, Circle.exp_add]

lemma spin_zero : spin 0 = 1 := by simp [spin]

lemma spin_neg (x : ℝ) : spin (-x) = (spin x)⁻¹ := by
  apply mul_left_cancel (a := spin x)
  rw [← spin_add, add_neg_cancel, spin_zero, mul_inv_cancel]

lemma spin_sub (x y : ℝ) : spin (x-y) = spin x / spin y := by
  rw [sub_eq_add_neg, spin_add, spin_neg, div_eq_mul_inv]

lemma spin_eq_one {x : ℝ} : spin x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [← spin_zero, spin_eq]; simp

lemma spin_one : spin 1 = 1 :=
  spin_eq_one.mpr ⟨1, by simp⟩

lemma spin_int (i : ℤ) : spin i = 1 :=
  spin_eq_one.mpr ⟨i, rfl⟩

lemma spin_surj : Surjective spin :=
  fun z => surjOn_univ.mp (spin_bij.surjOn.mono (subset_univ _) Subset.rfl) z

lemma spin_cont : Continuous spin := Circle.exp.continuous.comp (continuous_const.mul continuous_id)

variable {X : Type} [TopologicalSpace X]

lemma spin_unique [PreconnectedSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : spin ∘ f = spin ∘ g) (x : X) (hx : f x = g x) : f = g := by
  have t := Circle.isCoveringMap_exp.eq_of_comp_eq
    ((continuous_const (y := (2*π))).mul hf)
    ((continuous_const (y := (2*π))).mul hg) h x (by simp [hx])
  exact funext fun y => mul_left_cancel₀ two_pi_pos.ne' (congrFun t y)

lemma spin_const [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, spin (f x) = 1) (x y : X) : f x = f y :=
  congrFun (spin_unique hf (continuous_const (y := f y))
    (funext fun z => (h z).trans (h y).symm) y rfl) x

lemma spin_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {a : X → Circle} (ha : Continuous a) :
    ∃ f, Continuous f ∧ a = spin ∘ f := by
  inhabit X
  obtain ⟨x, hx⟩ := Circle.exp_surjective (a default)
  let A : C(X, Circle) := ⟨a, ha⟩
  obtain ⟨g, _, hg⟩ :=
    (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts A default x hx).exists
  refine ⟨fun y => g y / (2*π), g.continuous.div_const _, funext fun y => ?_⟩
  dsimp [spin]
  rw [mul_div_cancel₀ _ two_pi_pos.ne']
  exact (congrFun hg y).symm

/-- Sweep in turns along the segment. -/
def AngleChange (a : ℝ → Circle) (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f seg ∧ EqOn a (spin ∘ f) seg ∧ f 1 - f 0 = r

variable {a b : ℝ → Circle} {r s : ℝ}

lemma AngleChange.mk {f : ℝ → ℝ} (hf : ContinuousOn f seg) :
    AngleChange (spin ∘ f) (f 1 - f 0) :=
  ⟨f, hf, fun _ _ => rfl, rfl⟩

lemma AngleChange.continuous (h : AngleChange a r) : ContinuousOn a seg := by
  obtain ⟨f, c, e, _⟩ := h
  exact (spin_cont.comp_continuousOn c).congr e

lemma has_angleChange (ha : ContinuousOn a seg) : ∃ r, AngleChange a r := by
  let ρ : ℝ → ℝ := fun x => ↑(projIcc 0 1 zero_le_one x)
  have c : Continuous (a ∘ ρ) :=
    ha.comp_continuous (continuous_projIcc.subtype_val) fun _ => (projIcc 0 1 zero_le_one _).property
  obtain ⟨f, cf, ef⟩ := spin_lift c
  refine ⟨_, f, cf.continuousOn, ?_, rfl⟩
  rw [← ef]
  intro x hx
  exact congrArg a (by simp [ρ, projIcc_of_mem _ hx])

lemma AngleChange.congr (h : AngleChange a r) (e : EqOn a b seg) : AngleChange b r := by
  obtain ⟨f, c, E, t⟩ := h
  exact ⟨f, c, e.symm.trans E, t⟩

lemma AngleChange.ends (h : AngleChange a r) : a 1 / a 0 = spin r := by
  obtain ⟨f, c, e, rfl⟩ := h

  rw [e seg_one, e seg_zero, spin_sub]; rfl

lemma AngleChange.int (h : AngleChange a r) (e : a 0 = a 1) : ∃ n : ℤ, r = n :=
  spin_eq_one.mp (by rw [← h.ends, e, div_self'])

lemma AngleChange.from (h : AngleChange a r) (p : ℝ) (e : a 0 = spin p) :
    ∃ f : ℝ → ℝ, ContinuousOn f seg ∧ EqOn a (spin ∘ f) seg ∧ f 0 = p ∧ f 1 = r + p := by
  obtain ⟨f, c, E, rfl⟩ := h
  refine ⟨fun t => f t - f 0 + p, (c.sub continuousOn_const).add continuousOn_const,
    ?_, by simp, rfl⟩
  intro x hx
  rw [comp_apply, spin_add, spin_sub, ← e, E seg_zero, E hx, comp_apply, comp_apply,
    div_mul_cancel]

lemma AngleChange.unique (h : AngleChange a r) (k : AngleChange a s) : r = s := by
  obtain ⟨p, e⟩ := spin_surj (a 0)
  obtain ⟨f, c, E, f0, f1⟩ := h.from p e.symm
  obtain ⟨g, d, H, g0, g1⟩ := k.from p e.symm
  have : PreconnectedSpace seg := Subtype.preconnectedSpace isPreconnected_Icc
  have t := spin_unique c.domRestrict d.domRestrict
    (funext fun x => (E x.property).symm.trans (H x.property)) ⟨0, seg_zero⟩ (f0.trans g0.symm)
  exact add_right_cancel (f1.symm.trans ((congrFun t ⟨1, seg_one⟩).trans g1))

lemma angleChange_spin : AngleChange spin 1 := by
  simpa using AngleChange.mk continuousOn_id

lemma angleChange_const (z : Circle) : AngleChange (fun _ => z) 0 := by
  obtain ⟨p, rfl⟩ := spin_surj z
  exact ⟨fun _ => p, continuousOn_const, fun _ _ => rfl, sub_self _⟩

lemma AngleChange.mul (h : AngleChange a r) (k : AngleChange b s) :
    AngleChange (fun t => a t * b t) (r+s) := by
  obtain ⟨f, c, E, rfl⟩ := h
  obtain ⟨g, d, H, rfl⟩ := k
  refine ⟨_, c.add d, ?_, by dsimp; ring⟩
  intro x hx
  dsimp
  rw [E hx, H hx]
  exact (spin_add _ _).symm

lemma AngleChange.inv (h : AngleChange a r) : AngleChange (fun t => (a t)⁻¹) (-r) := by
  obtain ⟨f, c, E, rfl⟩ := h
  refine ⟨_, c.neg, ?_, by dsimp; ring⟩
  intro x hx
  dsimp
  rw [E hx]
  exact (spin_neg _).symm

lemma AngleChange.div (h : AngleChange a r) (k : AngleChange b s) :
    AngleChange (fun t => a t / b t) (r-s) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact h.mul k.inv

lemma AngleChange.const_mul (h : AngleChange a r) (z : Circle) :
    AngleChange (fun t => z * a t) r := by
  simpa only [zero_add] using (angleChange_const z).mul h

lemma AngleChange.mul_const (h : AngleChange a r) (z : Circle) :
    AngleChange (fun t => a t * z) r := by
  simpa only [add_zero] using h.mul (angleChange_const z)

lemma AngleChange.pow (h : AngleChange a r) (n : ℕ) : AngleChange (fun t => a t ^ n) (n*r) := by
  induction n with

  | zero => simpa using angleChange_const 1
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma AngleChange.zpow (h : AngleChange a r) (n : ℤ) : AngleChange (fun t => a t ^ n) (n*r) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa [← neg_mul] using (h.pow (n+1)).inv

lemma AngleChange.reverse (h : AngleChange a r) : AngleChange (fun t => a (1-t)) (-r) := by
  obtain ⟨g, c, E, rfl⟩ := h
  have m : MapsTo (fun t => 1-t) seg seg := fun x hx =>
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  exact ⟨_, c.comp (by fun_prop) m, fun _ hx => E (m hx), by simp⟩

/-- Add sweeps across a cut. -/
lemma AngleChange.combine {f g : ℝ → ℝ}
    (h : AngleChange (a ∘ f) r) (k : AngleChange (a ∘ g) s) (ha : ContinuousOn a seg)
    (cf : ContinuousOn f seg) (cg : ContinuousOn g seg)
    (mf : MapsTo f seg seg) (mg : MapsTo g seg seg)
    (f0 : f 0 = 0) (cut : f 1 = g 0) (g1 : g 1 = 1) : AngleChange a (r+s) := by
  obtain ⟨_, q, c, E, _⟩ := has_angleChange ha
  have t : r = q (f 1) - q (f 0) :=
    h.unique ⟨q ∘ f, c.comp cf mf, fun _ hx => E (mf hx), rfl⟩
  have u : s = q (g 1) - q (g 0) :=
    k.unique ⟨q ∘ g, c.comp cg mg, fun _ hx => E (mg hx), rfl⟩
  exact ⟨q, c, E, by rw [t, u, f0, cut, g1]; ring⟩

/-- Homotopy invariance (same displacement endpoints for all paths). Use also for loops,
endpoints not fixed. -/
lemma AngleChange.homotopy {h : ℝ → ℝ → Circle}
    (start : AngleChange (h 0) r) (ch : ContinuousOn (uncurry h) (seg ×ˢ seg))
    (he : ∀ x ∈ seg, h x 1 / h x 0 = h 0 1 / h 0 0) :
    AngleChange (h 1) r := by
  let ρ : ℝ → ℝ := fun x => ↑(projIcc 0 1 zero_le_one x)

  have c : Continuous (fun z : ℝ × ℝ => h (ρ z.1) (ρ z.2)) :=
    ch.comp_continuous (f := Prod.map ρ ρ)
      (continuous_projIcc.subtype_val.prodMap (continuous_projIcc.subtype_val))
      (fun _ => ⟨(projIcc 0 1 zero_le_one _).property, (projIcc 0 1 zero_le_one _).property⟩)
  obtain ⟨f, cf, ef⟩ := spin_lift c
  have E (x : ℝ) : AngleChange (h (ρ x)) (f (x, 1) - f (x, 0)) := by
    refine ⟨fun t => f (x, t), cf.continuousOn.comp (by fun_prop) (mapsTo_univ ..), ?_, rfl⟩
    intro t ht
    have e := congrFun ef (x, t)
    change h _ (ρ t) = _ at e
    simpa [ρ, projIcc_of_mem _ ht] using e
  have ρ0 : ρ 0 = 0 := by simp [ρ]
  have ρ1 : ρ 1 = 1 := by simp [ρ]
  have eq : (fun x => f (x, 1) - f (x, 0)) = fun _ => r :=
    spin_unique (by fun_prop) continuous_const
      (funext fun x => ((E x).ends.symm.trans (he _ (projIcc 0 1 zero_le_one _).property)).trans start.ends)
      0 ((E 0).unique (by rwa [ρ0]))
  rw [← congrFun eq 1]
  simpa only [ρ1] using E 1

variable {F : Circle → Circle}

lemma AngleChange.lift (h : AngleChange (F ∘ spin) r) (cF : Continuous F) :
    ∃ f, Continuous f ∧ F ∘ spin = spin ∘ f ∧ Periodic (fun x => f x - x*r) 1 := by
  obtain ⟨f, c, e⟩ := spin_lift (cF.comp spin_cont)
  have t : f 1 - f 0 = r :=
    h.unique ⟨f, c.continuousOn, fun _ _ => congrFun e _, rfl⟩ |>.symm
  have w (x : ℝ) : spin (f (x+1) - f x) = 1 := by
    have E : ∀ x, spin (f x) = F (spin x) := congrFun e.symm
    rw [spin_sub, E, E, spin_period, div_self']
  refine ⟨f, c, e, fun x => ?_⟩
  have E := spin_const (f := fun x => f (x+1) - f x) (by fun_prop) w x 0
  rw [zero_add, t] at E
  dsimp; rw [add_mul]; linarith

/-- Degree multiplication for angle maps. -/
lemma AngleChange.post (h : AngleChange a r) (e : a 0 = a 1)
    (cF : Continuous F) (k : AngleChange (F ∘ spin) s) : AngleChange (F ∘ a) (r*s) := by
  obtain ⟨f, c, E, P⟩ := k.lift cF
  obtain ⟨n, rfl⟩ := h.int e
  obtain ⟨g, d, H, G⟩ := h
  refine ⟨f ∘ g, c.comp_continuousOn d, ?_, ?_⟩
  · intro x hx
    rw [comp_apply, H hx]
    exact congrFun E _

  · dsimp
    have t := P.int_mul n (g 0)
    rw [mul_one, ← G, add_sub_cancel] at t
    rw [← G, sub_mul]
    linarith

lemma seg_smoothLoop {x y : ℝ} (hx : x ∈ seg) (hy : y ∈ seg) (e : spin x = spin y) :
    x = y ∨ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by
  rcases hx.1.eq_or_lt with h|h <;> rcases hy.1.eq_or_lt with h'|h'
  · exact .inl (h.symm.trans h')
  · exact .inr (.inl ⟨h.symm, spin_bij.injOn ⟨h', hy.2⟩ ⟨zero_lt_one, le_rfl⟩
      (by rw [← e, ← h, spin_zero, spin_one])⟩)
  · exact .inr (.inr ⟨spin_bij.injOn ⟨h, hx.2⟩ ⟨zero_lt_one, le_rfl⟩
      (by rw [e, ← h', spin_zero, spin_one]), h'.symm⟩)
  · exact .inl (spin_bij.injOn ⟨h, hx.2⟩ ⟨h', hy.2⟩ e)

lemma spin_seg : spin '' seg = univ :=
  Subset.antisymm (subset_univ _) (fun _ _ =>
    image_mono Ioc_subset_Icc_self (spin_bij.surjOn (mem_univ _)))

lemma spin_quotient : IsQuotientMap (seg.domRestrict spin) :=
  spin_cont.continuousOn.domRestrict.isClosedMap.isQuotientMap
    spin_cont.continuousOn.domRestrict (by
      intro z
      obtain ⟨x, hx, e⟩ := (spin_seg ▸ (mem_univ z) : z ∈ spin '' seg)
      exact ⟨⟨x, hx⟩, e⟩)

lemma as_circle {f : ℝ → X} (hf : ContinuousOn f seg) (e : f 0 = f 1) :

    ∃ g : Circle → X, Continuous g ∧ EqOn f (g ∘ spin) seg := by
  let p : C(seg, Circle) := ⟨_, spin_quotient.continuous⟩
  have q : IsQuotientMap p := spin_quotient
  let F : C(seg, X) := ⟨_, hf.domRestrict⟩
  have k : FactorsThrough F p := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ E
    rcases seg_smoothLoop hx hy E with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact e
    · exact e.symm
  exact ⟨q.lift F k, (q.lift F k).continuous,
    fun x hx => ContinuousMap.congr_fun (q.lift_comp F k).symm ⟨x, hx⟩⟩

/-- Circle homeos have degree ±1. More generally for loops factoring each other. -/
lemma AngleChange.unit_of_mul (h : AngleChange a r) (k : AngleChange b s)
    (e : a 0 = a 1) (e' : b 0 = b 1) (hm : r*s = 1) :
    |r| = 1 := by
  obtain ⟨m, rfl⟩ := h.int e
  obtain ⟨n, rfl⟩ := k.int e'
  have hm' : m*n = 1 := by exact_mod_cast hm
  have hb : m ∣ 1 := ⟨n, hm'.symm⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hb) with rfl|rfl <;> simp

end PageFibration

end

end OAI.Geometry.ExoticSphere

/-! A little topology of embedded segments, concatenation, embedded loops. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Set Function Filter _root_.Topology Skein.FramedCurve

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : ℝ → X}

/-- Embedded segment. -/
structure SimpleArc (f : ℝ → X) : Prop where
  continuous : ContinuousOn f seg
  inj : InjOn f seg

/-- Embedded loop. -/
structure SimpleLoop (f : ℝ → X) : Prop where
  continuous : ContinuousOn f seg
  ends : f 0 = f 1
  simple : ∀ ⦃x⦄, x ∈ seg → ∀ ⦃y⦄, y ∈ seg → f x = f y →
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

lemma seg_rev : MapsTo (fun t => 1-t) seg seg :=
  fun _ hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

lemma spin_simpleLoop : SimpleLoop spin :=
  ⟨spin_cont.continuousOn, spin_zero.trans spin_one.symm,
    fun _ hx _ hy => seg_smoothLoop hx hy⟩

lemma SimpleLoop.map (h : SimpleLoop f) {u : X → Y} (cu : ContinuousOn u (f '' seg))
    (iu : InjOn u (f '' seg)) : SimpleLoop (u ∘ f) :=
  ⟨cu.comp h.continuous (mapsTo_image _ _), congrArg u h.ends,
    fun _ hx _ hy e => h.simple hx hy (iu ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ e)⟩

lemma SimpleLoop.inj (h : SimpleLoop f) : InjOn f (Ioc 0 1) := by
  intro x hx y hy e
  rcases h.simple (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) e with
    r | ⟨r,_⟩ | ⟨_,r⟩
  · exact r
  · exact (hx.1.ne' r).elim
  · exact (hy.1.ne' r).elim

lemma SimpleLoop.circle (h : SimpleLoop f) :
    ∃ g : Circle → X, Continuous g ∧ Injective g ∧ EqOn f (g ∘ spin) seg ∧
      f '' seg = range g := by
  obtain ⟨g, c, e⟩ := as_circle h.continuous h.ends
  refine ⟨g, c, ?_, e, ?_⟩
  · intro x y t
    obtain ⟨u, hu, rfl⟩ := spin_bij.surjOn (mem_univ x)
    obtain ⟨v, hv, rfl⟩ := spin_bij.surjOn (mem_univ y)
    exact congrArg spin (h.inj hu hv ((e (Ioc_subset_Icc_self hu)).trans
      (t.trans (e (Ioc_subset_Icc_self hv)).symm)))
  · rw [e.image_eq, image_comp, spin_seg, image_univ]

lemma SimpleArc.of_chunk {n : ℕ} {M : Manifold.Gluing.OpenManifold n} {f}
    (h : EmbeddedArc M .edge f) : SimpleArc f :=
  ⟨h.ct, h.inj⟩

lemma SimpleLoop.unit_angleChange {c : ℝ → Circle} {r : ℝ}
    (h : SimpleLoop c) (surj : c '' seg = univ) (hr : AngleChange c r) : |r| = 1 := by
  obtain ⟨f, hf, i, e, t⟩ := h.circle
  have surj' : Surjective f := range_eq_univ.mp (t.symm.trans surj)
  let g := invFun f
  have l : f ∘ g = id := funext (rightInverse_invFun surj')
  have hg : Continuous g := (hf.isClosedEmbedding i).isEmbedding.continuous_iff.mpr
    (l.symm ▸ continuous_id)
  obtain ⟨s, k⟩ := has_angleChange (hg.comp spin_cont).continuousOn
  refine hr.unit_of_mul k h.ends (congrArg g spin_simpleLoop.ends) ?_
  apply (hr.post h.ends hg k).unique
  exact angleChange_spin.congr fun x hx =>
    (show g (c x) = spin x from (congrArg g (e hx)).trans
      (leftInverse_invFun i (spin x))).symm

/-- Reparametrize same loop. Sign uniform across all test angles. -/
lemma SimpleLoop.compare [T2Space X] (hf : SimpleLoop f) (hg : SimpleLoop g)
    (e : f '' seg = g '' seg) :
    ∃ r : ℝ, |r| = 1 ∧ ∀ (a : X → Circle), ContinuousOn a (f '' seg) →
      ∀ s, AngleChange (a ∘ f) s → AngleChange (a ∘ g) (r*s) := by
  obtain ⟨p, c, i, E, t⟩ := hf.circle
  let q := invFun p
  have l : LeftInverse q p := leftInverse_invFun i
  have K : EqOn (p ∘ q) id (g '' seg) := by
    rw [← e, t]
    rintro _ ⟨x, rfl⟩
    exact congrArg p (l x)

  have qg : SimpleLoop (q ∘ g) := hg.map
    ((c.isClosedEmbedding i).isEmbedding.continuousOn_iff.mpr
      (continuousOn_id.congr K))
    (fun _ hx _ hy T => (K hx).symm.trans ((congrArg p T).trans (K hy)))
  obtain ⟨r, hr⟩ := has_angleChange qg.continuous
  have surj : (q ∘ g) '' seg = univ := by
    rw [image_comp, ← e, t, ← range_comp, l.id, range_id]
  refine ⟨r, qg.unit_angleChange surj hr, fun a ha s hs => ?_⟩
  have ap : Continuous (a ∘ p) :=
    ha.comp_continuous c fun x => t.symm ▸ mem_range_self x
  exact (hr.post qg.ends ap (hs.congr fun _ hx => congrArg a (E hx))).congr
    (fun x hx => congrArg a (K ⟨x, hx, rfl⟩))

omit [TopologicalSpace X] [TopologicalSpace Y] in
section

def concat (f g : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1/2 then f (2*t) else g (2*t-1)

lemma concat_post (u : X → Y) :
    u ∘ concat f g = concat (u ∘ f) (u ∘ g) :=
  funext fun t => by unfold concat; rw [comp_apply]; split <;> rfl

lemma concat_zero : concat f g 0 = f 0 := by simp [concat]

lemma concat_one : concat f g 1 = g 1 := by norm_num [concat]

lemma concat_lower {x : ℝ} (hx : x ∈ seg) : concat f g (x/2) = f x := by
  rw [concat, ite_eq_left (by linarith [hx.2]), show 2*(x/2) = x by ring]

lemma concat_upper (e : f 1 = g 0) {x : ℝ} (hx : x ∈ seg) :
    concat f g ((x+1)/2) = g x := by
  rcases hx.1.eq_or_lt with rfl|h
  · norm_num [concat, e]
  rw [concat, ite_eq_right (by linarith), show 2*((x+1)/2)-1 = x by ring]

lemma concat_cases {t : ℝ} (ht : t ∈ seg) :
    (∃ x ∈ seg, t = x/2) ∨ (∃ x ∈ seg, t = (x+1)/2) := by
  rcases le_total t (1/2) with h|h
  · exact .inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, by ring⟩
  · exact .inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, by ring⟩

lemma lower_mem {x : ℝ} (hx : x ∈ seg) : x/2 ∈ seg :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma upper_mem {x : ℝ} (hx : x ∈ seg) : (x+1)/2 ∈ seg :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma concat_image (e : f 1 = g 0) :
    concat f g '' seg = f '' seg ∪ g '' seg := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    rcases concat_cases ht with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact .inl ⟨x, hx, (concat_lower hx).symm⟩
    · exact .inr ⟨x, hx, (concat_upper e hx).symm⟩
  · rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨_, lower_mem hx, concat_lower hx⟩
    · exact ⟨_, upper_mem hx, concat_upper e hx⟩

end

lemma concat_continuous (cf : ContinuousOn f seg) (cg : ContinuousOn g seg) (e : f 1 = g 0) :
    ContinuousOn (concat f g) seg := by
  let p : Path (f 0) (g 0) := ⟨⟨_, cf.domRestrict⟩, rfl, e⟩
  let q : Path (g 0) (g 1) := ⟨⟨_, cg.domRestrict⟩, rfl, rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (p.trans q).continuous.congr fun t => ?_
  rw [Path.trans_apply]
  simp [p, q, concat]

lemma AngleChange.concat {a b : ℝ → Circle} {r s : ℝ} (h : AngleChange a r) (k : AngleChange b s)
    (e : a 1 = b 0) : AngleChange (concat a b) (r+s) :=
  AngleChange.combine (h.congr (fun _ hx => (concat_lower hx).symm))
    (k.congr (fun _ hx => (concat_upper e hx).symm))
    (concat_continuous h.continuous k.continuous e)
    (f := fun x => x/2) (g := fun x => (x+1)/2)
    (by fun_prop) (by fun_prop)
    (fun _ hx => lower_mem hx) (fun _ hx => upper_mem hx)
    (by norm_num) (by norm_num) (by norm_num)

lemma SimpleArc.simpleLoop (hf : SimpleArc f) (hg : SimpleArc g)
    (e : f 1 = g 0) (d : f 0 = g 1)
    (sep : Disjoint (f '' Ioo 0 1) (g '' seg)) : SimpleLoop (concat f g) := by
  refine ⟨concat_continuous hf.continuous hg.continuous e, by rw [concat_zero, concat_one, d], ?_⟩
  have aux (x y : ℝ) (hx : x ∈ seg) (hy : y ∈ seg)
      (he : concat f g (x/2) = concat f g ((y+1)/2)) :
      x/2 = (y+1)/2 ∨ (x/2 = 0 ∧ (y+1)/2 = 1) := by
    rw [concat_lower hx, concat_upper e hy] at he
    rcases hx.1.eq_or_lt with rfl|l
    · have := hg.inj seg_one hy (d.symm.trans he)
      right; constructor <;> linarith

    rcases hx.2.eq_or_lt with rfl|u
    · have := hg.inj seg_zero hy (e.symm.trans he)
      left; linarith
    exact (disjoint_left.mp sep ⟨x, ⟨l, u⟩, he⟩ ⟨y, hy, rfl⟩).elim
  intro t ht u hu he
  rcases concat_cases ht with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;>
    rcases concat_cases hu with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · rw [concat_lower hx, concat_lower hy] at he
    rw [hf.inj hx hy he]; left; rfl
  · exact (aux x y hx hy he).imp_right Or.inl
  · rcases aux y x hy hx he.symm with h|⟨h,k⟩
    · exact .inl h.symm
    · exact .inr (.inr ⟨k, h⟩)
  · rw [concat_upper e hx, concat_upper e hy] at he
    rw [hg.inj hx hy he]; left; rfl

end PageFibration

end

end OAI.Geometry.ExoticSphere

/-! `SimpleLoop` in a link. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.FramedCurve

lemma antipodal {f : Circle → ℝ} (h : Continuous f) : ¬ Injective f := by
  let g (x : Circle) := f (-1 * x)
  obtain ⟨a, b, A, B⟩ : ∃ a b, f a ≤ g a ∧ g b ≤ f b := by
    have t : (-1 : Circle) * -1 = 1 := Subtype.ext (by simp)
    rcases le_total (f 1) (f (-1)) with h|h
    · exact ⟨1, -1, by simpa [g], by simpa [g, t]⟩
    · exact ⟨-1, 1, by simpa [g, t], by simpa [g]⟩
  obtain ⟨x, _, e⟩ := isPreconnected_univ.intermediate_value₂
    (mem_univ a) (mem_univ b) h.continuousOn
    ((h.comp (continuous_const.mul continuous_id)).continuousOn) A B
  intro i
  have n := mul_right_cancel ((one_mul x).trans (i e))
  have := congrArg (fun z : Circle => (z : ℂ)) n
  norm_num at this

lemma slit_circle {x : Circle} (n : x ≠ -1) : (x : ℂ) ∈ Complex.slitPlane := by
  by_contra! h
  have h' : ¬ (0 < (x : ℂ).re ∨ (x : ℂ).im ≠ 0) := h
  push Not at h'
  have e : (x : ℂ) = (x : ℂ).re := Complex.ext (by simp) (by simp [h'.2])
  have m := congrArg norm e
  simp [abs_of_nonpos h'.1] at m
  apply n; apply Subtype.ext; apply Complex.ext <;> simp [h'.2]
  linarith

lemma surj_circle {f : Circle → Circle} (h : Continuous f) (i : Injective f) :
    Surjective f := by
  intro y; by_contra! n
  let q x := (-1 : Circle) * (f x / y)
  have p x : q x ≠ -1 := fun e =>
    n x (div_eq_one.mp (mul_left_cancel (e.trans (mul_one _).symm)))
  have ct : Continuous (fun x => (q x : ℂ).arg) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (Complex.continuousAt_arg (slit_circle (p x))).comp (f := fun x => (q x : ℂ))
        ((continuous_const.mul (h.div' continuous_const)).subtype_val.continuousAt))
  refine antipodal ct (fun a b e => ?_)
  have m := congrArg Circle.exp e
  rw [Circle.exp_arg, Circle.exp_arg] at m
  exact i (div_left_inj.mp (mul_left_cancel m))

variable {m n k : ℕ} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold k}

/-- Smooth embedded circle as a set. -/
def SmoothLoop (A : OpenManifold m) (s : Set A.X) :=
  ∃ g, EmbeddedArc A .loop g ∧ s = range g

lemma SimpleLoop.smoothLoop [T2Space A.X] {f : ℝ → A.X} {a : Ribbon A}
    (h : SimpleLoop f) (t : f '' seg ⊆ a.s) : SmoothLoop A (f '' seg) := by
  obtain ⟨ι, F, g, K, e⟩ := loops a.compact a.interiorPoint
  obtain ⟨b, c, j, _, eq⟩ := h.circle
  rw [eq] at t ⊢
  rw [← e] at t
  obtain ⟨i, mi⟩ := mem_iUnion.mp (t (mem_range_self 1))
  let G : Circle → A.X := g i
  have sub : range b ⊆ range G := by
    refine Subset.trans ?_ (image_subset_range (g i) CurveShape.loop.span)
    rw [K.component mi]
    exact (isPreconnected_range c).subset_connectedComponentIn (mem_range_self _) t
  choose p hp using fun x => sub (mem_range_self x)
  have pe : G ∘ p = b := funext hp
  have emb : IsEmbedding G :=
    ((continuousOn_univ.mp (K.embeddedArc i).ct).isClosedEmbedding
      (injOn_univ.mp (K.embeddedArc i).inj)).isEmbedding
  have sur := surj_circle (f := p) (emb.continuous_iff.mpr (pe.symm ▸ c))
    (Injective.of_comp (f := G) (pe.symm ▸ j))
  refine ⟨G, K.embeddedArc i, ?_⟩
  show _ = range G
  rw [←pe, range_comp, sur.range_eq, image_univ]

lemma peel_smoothAt [T2Space B.X] {s : Set A.X} (cp : IsCompact s)
    {f : A.X → B.X} (i : ∀ x ∈ s, ImmersionAt A B f x) (j : InjOn f s)
    {p : C.X → A.X} (u : ∀ y, p y ∈ s) {y} (w : SmoothAt C B (f ∘ p) y) :
    SmoothAt C A p y := by
  obtain ⟨r, hr, e⟩ := (i _ (u y)).ret
  have t : Tendsto (f ∘ p) (𝓝 y) (𝓝[f '' s] (f (p y))) :=
    tendsto_nhdsWithin_iff.mpr ⟨w.continuous, Eventually.of_forall (fun z => mem_image_of_mem _ (u z))⟩
  have loc : ∀ᶠ z in 𝓝[f '' s] (f (p y)), r z ∈ s ∧ f (r z) = z := by
    rw [← compact_map cp (fun x h => (i x h).continuous.continuousWithinAt) j (u y),
      eventually_map]
    filter_upwards [e.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with z ez m
    change r (f z) = z at ez
    rw [ez]; exact ⟨m, rfl⟩
  apply (hr.comp (f := f ∘ p) w).congr
  filter_upwards [t.eventually loc] with z h
  exact j h.1 (u z) h.2

lemma SmoothLoop.pull [T2Space B.X] {s : Set A.X} {f : A.X → B.X}
    (r : SmoothLoop B (f '' s)) (cp : IsCompact s)
    (i : ∀ x ∈ s, ImmersionAt A B f x) (j : InjOn f s) : SmoothLoop A s := by
  obtain ⟨g, k, e⟩ := r

  choose p u eq using fun x => e.symm.subset (mem_range_self x)
  have eg : f ∘ p = g := funext eq
  subst g
  refine ⟨p, ⟨?_, fun _ hx _ hy h => k.inj hx hy (congrArg f h)⟩,
    Subset.antisymm ?_ (range_subset_iff.mpr u)⟩
  · exact fun x hx => (k.reg x hx).of_comp
      (peel_smoothAt cp i j u (k.reg x hx).smoothAt) (i _ (u x)).smoothAt
  intro y hy
  obtain ⟨x, h⟩ := e.subset (mem_image_of_mem _ hy)
  exact ⟨x, j (u x) hy h⟩

lemma SimpleLoop.occurs [T2Space B.X] {g : ℝ → A.X} (r : SimpleLoop g) {a : Ribbon B}
    {f : A.X → B.X}
    (i : ∀ x ∈ g '' seg, ImmersionAt A B f x) (j : InjOn f (g '' seg))
    (u : MapsTo f (g '' seg) a.s) : SmoothLoop A (g '' seg) := by
  refine SmoothLoop.pull ?_ (isCompact_Icc.image_of_continuousOn r.continuous) i j
  rw [← image_comp]
  exact (r.map (fun x hx => (i x hx).continuous.continuousWithinAt) j).smoothLoop
    (a := a) (by rw [image_comp]; exact u.image_subset)

/-- Test projection immersion on a smooth segment in the set at this point. -/
def ImmersedAlongCurve (A : OpenManifold m) (B : OpenManifold n) (f : A.X → B.X) (s : Set A.X)
    (x : A.X) :
    Prop :=
  ∃ (k : ℝ → A.X) (t : ℝ), t ∈ seg ∧ k t = x ∧ MapsTo k seg s ∧
    SmoothAt R A k t ∧ ImmersionAt R B (f ∘ k) t

lemma immersedAlongCurve_chunk [T2Space A.X] {g} (k : EmbeddedArc A .loop g)
    {f : A.X → B.X} (c : ∀ x ∈ range g, SmoothAt A B f x)
    (j : InjOn f (range g))
    (h : ∀ x ∈ range g, ImmersedAlongCurve A B f (range g) x) :
    EmbeddedArc B .loop (f ∘ g) := by
  refine ⟨?_, j.comp k.inj (fun _ _ => mem_range_self _)⟩
  intro x hx
  obtain ⟨b, t, ht, e, u, s, v⟩ := h _ (mem_range_self x)

  have map : map b (𝓝[seg] t) ≤ map g (𝓝 x) := by
    have a := k.map_span hx
    rw [show CurveShape.loop.span = univ from rfl, nhdsWithin_univ, image_univ] at a
    rw [a, ← e]
    exact s.continuous.continuousWithinAt.tendsto_nhdsWithin u
  have ud := (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc zero_lt_one)) t ht
  obtain ⟨p, rfl, i, w⟩ := (v.of_comp s (c _ (u ht))).change (k.reg x hx) e ud map
  have sm := (c _ (mem_range_self (p t))).comp (k.reg _ hx).smoothAt
  refine ⟨sm, ?_⟩
  have inj := (v.congr_on (sm.comp (g := f ∘ g) i.smoothAt) ud (w.fun_comp f) (congrArg f e)).inj
  rw [sm.d_comp i.smoothAt] at inj
  intro a b h
  obtain ⟨a, rfl⟩ := (i.localDiffeoAt rfl).bij.2 a
  obtain ⟨b, rfl⟩ := (i.localDiffeoAt rfl).bij.2 b
  rw [inj h]

end PageFibration

end

end OAI.Geometry.ExoticSphere
