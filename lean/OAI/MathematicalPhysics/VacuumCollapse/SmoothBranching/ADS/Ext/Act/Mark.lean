module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Melt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Marking the pass footprints

A cutoff lemma: sets separated by liftable scores are separated
by a holomorphic (in the zoom sense) mask if there is some leeway.
We include symmetry requirements throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Year Set

variable [Zoom]
section

variable {A M : Type} [Reps A M]

def Honors (E : A → A → Prop) (f : A → K) : Prop :=
  ∀ ⦃x y⦄, E x y → f x = f y

structure Marks (E : A → A → Prop) (P Q : Set A) (f : A → K) : Prop where
  honors : Honors E f
  range (x) : f x ∈ Icc 0 1
  one : ∀ ⦃x⦄, x ∈ P → f x = 1
  zero : ∀ ⦃x⦄, x ∉ Q → f x = 0

def Mark (E : A → A → Prop) (P Q : Set A) : Prop :=
  ∃ f : A → K, Marks E P Q f ∧ Lifts f

namespace Mark
variable {E : A → A → Prop} {P P' Q Q' : Set A}

theorem threshold {f : A → K} (lf : Lifts f) (hf : Honors E f)
    {a b : K} (lt : a < b)
    (hp : ∀ x ∈ P, b ≤ f x) (hq : ∀ x ∉ Q, f x ≤ a) :
    Mark E P Q := by
  have ha := sub_pos.mpr lt
  refine ⟨fun x => K.smoothTransition ((f x - a) * (b-a)⁻¹), ?_,
    ((lf.sub (.const a)).mul (.const _)).smoothTransition⟩
  refine ⟨?_, fun x => ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x y he
    simp only [hf he]
  · intro x hx
    apply K.smoothTransition.one_of_one_le
    rw [← div_eq_mul_inv, one_le_div ha]
    exact sub_le_sub_right (hp x hx) _
  · intro x hx
    exact K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hq x hx)) (inv_nonneg.mpr ha.le))

theorem mono (h : Mark E P Q) (l : P' ⊆ P) (r : Q ⊆ Q') : Mark E P' Q' := by
  obtain ⟨f, hf, lf⟩ := h
  exact ⟨f, ⟨hf.honors, hf.range, fun _ h => hf.one (l h),
    fun _ h => hf.zero (fun q => h (r q))⟩, lf⟩

theorem compl (h : Mark E P Q) : Mark E Qᶜ Pᶜ := by
  obtain ⟨f, hf, lf⟩ := h
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, (LiftsOn.const 1).sub lf⟩
  · exact fun _ _ e => congrArg (1 - ·) (hf.honors e)
  · exact fun x => ⟨sub_nonneg.mpr (hf.range x).2, sub_le_self _ (hf.range x).1⟩
  · exact fun _ x => sub_eq_self.mpr (hf.zero x)
  · exact fun _ x => sub_eq_zero.mpr (hf.one (of_not_not x)).symm

theorem inter (h : Mark E P Q) (h' : Mark E P' Q') :
    Mark E (P ∩ P') (Q ∩ Q') := by
  obtain ⟨f, hf, lf⟩ := h
  obtain ⟨g, hg, lg⟩ := h'
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, lf.mul lg⟩
  · exact fun _ _ e => congrArg₂ (· * ·) (hf.honors e) (hg.honors e)
  · intro x
    exact ⟨mul_nonneg (hf.range x).1 (hg.range x).1,
      (mul_le_of_le_one_left (hg.range x).1 (hf.range x).2).trans (hg.range x).2⟩
  · intro x hx
    rw [hf.one hx.1, hg.one hx.2, mul_one]
  · intro x hx
    refine mul_eq_zero.mpr ?_
    exact (not_and_or.mp hx).imp (fun h => hf.zero h) (fun h => hg.zero h)

end Mark

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Pairs of related points come from affine isometries. -/
def Motions (E : A → A → Prop) : Prop :=
  ∀ ⦃x y⦄, E x y → ∃ T : A → A, Lifts T ∧ (∀ u v, T (u+v) = T u + T v) ∧
    Function.Surjective T ∧ (∀ u, pairZ (T u) (T u) = pairZ u u) ∧
    ∀ u, E (u+x) (T u + y)

variable [AddCommGroup M] [Module ℝ M] [RepsCart A M]
variable [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem Mark.freeze {E : A → A → Prop} {P Q U V : Set A} (h : Mark E P Q)
    (m : Motions E) {b w : ℝ} (hb : b < w)
    (hu : ∀ x ∈ U, disc b x ⊆ P)
    (hv : ∀ y ∈ Q, disc b y ⊆ V) :
    ∃ f, Marks E U V f ∧ UniformZ w f := by
  obtain ⟨g, hg, lg⟩ := h
  refine ⟨_, ⟨?_, fun _ => Melt.mem lg (fun _ _ => hg.range _), ?_, ?_⟩, Melt.uniform lg w⟩
  · intro x y e
    obtain ⟨T, l, a, s, p, he⟩ := m e
    exact Melt.turn lg T l a s p (fun u _ => hg.honors (he u))
  · exact fun x hx => Melt.eq lg (fun _ h => hg.one (hu x hx (h.high hb)))
  · exact fun _ hx => Melt.eq lg fun y h => hg.zero (fun q => hx (hv y q (h.high hb).sub_symm))

end

abbrev StagePt := K × K4

def span (U : K → Set K4) : Set StagePt := {p | p.2 ∈ U p.1}

def matchPt (r : Credit.Lattice) (p q : StagePt) : Prop :=
  ∃ t θ, r.Jump p.1 q.1 t θ ∧ q.2 = shift t θ p.2

def Stable (b : ℝ) (U : Set StagePt) : Prop :=
  ∀ x ∈ U, disc b x ⊆ U

theorem Terrain.mark {r b f I D} (hf : Terrain r b f I D)
    {i} (hi : i ∈ Icc (-1) 31) {l u} (hl : l < u) :
    Mark (matchPt r) (span (patch (f i) u)) (span (patch (f i) l)) := by
  obtain ⟨s, hs, hs'⟩ := exists_between hl
  refine Mark.threshold (hf.lifts _ hi) ?_ (K.real_strictMono hs) ?_ ?_
  · rintro ⟨v,x⟩ ⟨v',y⟩ ⟨t, θ, j, e⟩
    change f i v x = f i v' y
    change y = shift _ _ x at e
    rw [e, hf.period hi j]
  · exact fun _ h => h s hs'
  · intro p h
    exact le_of_not_gt fun g => h fun _ ht => (K.real_strictMono ht).le.trans g.le

theorem Terrain.stable_patch {r b f I} (hf : Terrain r b f I univ)
    {i} (hi : i ∈ Icc (-1) 31) {l} (hl : l ∈ I) :
    Stable b (span (patch (f i) l)) :=
  fun _ hx _ d => hf.stable hi hl trivial trivial d hx

namespace Scene
variable [Request] [Design] [Forecast] (a : Scene)

abbrev same := matchPt a.group

abbrev soft := 10 ^ 6 * a.y.B0

structure Wax : Prop extends a.Sight where
  motions : Motions a.same
  sweepMark {t u : Trim} : t < u →
    Mark a.same {p | p.2 ∈ a.sweep u.θ} {p | p.2 ∈ a.sweep t.θ}

namespace Wax
variable {a : Scene} (h : a.Wax)
include h

theorem zoneMark {t u : Trim} (e : t < u) (m : Cut) (k : Rank) :
    Mark a.same (span (a.zone u m k)) (span (a.zone t m k)) :=
  ((h.sweepMark e).inter (h.terrain.mark (back_mem m) (Trim.h_strict e)).compl).inter
    (h.shoals.mark (back_mem k.castSucc) (Trim.w_strict e)).compl

omit h in
theorem soft_buffer : a.buffer < a.soft :=
  mul_lt_mul_of_pos_right (by norm_num) a.y.B0_pos

end Wax

/-- A mask, clear on P and opaque outside Q. -/
structure Mask (P Q : K → Set K4) (f : StagePt → K) : Prop where
  honors : Honors a.same f
  range (z) : f z ∈ Icc 0 1
  uniform : UniformZ a.soft f
  clear : ∀ v x, x ∈ P v → f (v,x) = 0
  dense : ∀ v x, x ∉ Q v → f (v,x) = 1

namespace Wax
variable {a : Scene} (h : a.Wax)
include h
variable [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem mask {P Q} (m : Mark a.same (span P) (span Q))
    (p : Stable a.buffer (span P)) (q : Stable a.buffer (span Q)) :
    ∃ f, a.Mask P Q f := by
  have op {S} (s : Stable a.buffer S) : Stable a.buffer Sᶜ :=
    fun _ hx _ d hy => hx (s _ hy (mem_disc.mp d).sub_symm)
  obtain ⟨f, mf, uf⟩ := m.compl.freeze h.motions soft_buffer (op q) (op p)
  exact ⟨f, mf.honors, mf.range, uf,
    fun _ _ hp => mf.zero (not_not.mpr hp), fun _ _ hq => mf.one hq⟩

theorem zoneMask {t u : Trim} (e : t < u) (m : Cut) (k : Rank) :
    ∃ f, a.Mask (a.zone u m k) (a.zone t m k) f :=
  h.mask (h.zoneMark e m k) (fun _ x _ => h.stable_zone x) (fun _ x _ => h.stable_zone x)

theorem plumeMask {t u : Trim} (e : t < u) (j : Rank) :
    ∃ f, a.Mask (a.plume t j) (a.plume u j) f :=
  h.mask (h.terrain.mark (rank_mem j) (Trim.plume_strict e))
    (h.terrain.stable_patch (rank_mem j) (station_mem t.plume_mem))
    (h.terrain.stable_patch (rank_mem j) (station_mem u.plume_mem))

end Wax
end Scene

/-! ## The haze cutoff -/

namespace Scene
variable [Request] [Design] [Forecast] (a : Scene)

def mist (j : Rank) (l u : ℝ) : Plate.Family K :=
  fun v z => K.smoothTransition
    (((a.plan j).haze v z - K.real l) * (K.real u - K.real l)⁻¹)

variable (j : Rank) {l u : ℝ}

theorem mist_range (l u : ℝ) (v z) : a.mist j l u v z ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem mist_one (h : l < u) {v z} (hu : K.real u ≤ (a.plan j).haze v z) :
    a.mist j l u v z = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [← div_eq_mul_inv, one_le_div (sub_pos.mpr (K.real_strictMono h))]
  exact sub_le_sub_right hu _

theorem mist_zero (h : l < u) {v z} (hl : (a.plan j).haze v z ≤ K.real l) :
    a.mist j l u v z = 0 :=
  K.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
    (inv_nonneg.mpr (sub_nonneg.mpr (K.real_strictMono h).le)))

namespace Wind
variable {a : Scene} {j : Rank} (h : a.Wind j)
include h

theorem mist_period {vs t} (r : Round a.group.f a.group.slow vs t) :
    Plate.Holds (a.mist j l u) vs t := by
  intro v z hz
  unfold mist
  rw [(h.period r).1 v hz]

/-- Haze only present on the route (use a flight of length zero). -/
theorem mem_route {v z} (hz : z ∈ Plate.band) (hh : 0 < (a.plan j).haze v z) :
    z ∈ (a.plan j).route v := by
  have hp := h.permit.schedule_ok v z hz hh
  have hz' := add_nonneg hp.1 h.permit.l_pos.le
  obtain ⟨f⟩ := h.permit.flight v z hz hh 0 ⟨le_rfl, hz'⟩
  apply f.routes 0 ⟨le_rfl, zero_le_one⟩
  exact f.starts.high (lt_add_of_pos_right _ (mul_pos (by norm_num) f.c_pos))

variable [ArcTheory]

theorem haze_disc {p} (hp : p ∈ Plate.familyBand) {q} (hq : q ∈ disc a.y.B0 p) :
    High 0 ((a.plan j).haze q.1 q.2 - (a.plan j).haze p.1 p.2) := by
  have hw := h.permit.haze.hol p hp
  have pr (s) (hs : s ∈ disc a.y.B0 p) : Price 0 ((a.plan j).haze s.1 s.2) := by
    rw [disc_prod] at hs
    have hm := h.scale s.1 s.2 (Plate.disc_subset_band hp h.permit.pos.le hs.2)
    exact Price.one.of_le hm.1 hm.2
  simpa only [Function.uncurry, zero_add, sub_self] using
    hw.high_sub_disc pr hq mem_disc_self (mem_disc.mp hq)

theorem mist_joint [ElemTheory] : Plate.Joint0 a.y.B0 (a.mist j l u) := by
  let c := (K.real u - K.real l)⁻¹
  have pc : Price 0 c := by
    simpa only [map_inv₀, map_sub] using Price.real ((u - l)⁻¹)
  refine ⟨h.permit.pos.le, ?_, ?_, ?_, ?_⟩
  · intro v z hz r hr
    unfold mist
    rw [h.permit.haze.conic v hz hr]
  · intro p hp
    apply (hol_smoothTransition (((a.plan j).haze p.1 p.2 - K.real l)*c)).comp
      (((h.permit.haze.hol p hp).sub (.const (K.real l))).mul (.const c))
    intro q hq
    simp only [mem_disc, Function.uncurry, ← sub_mul, sub_sub_sub_cancel_right]
    simpa only [zero_add] using (h.haze_disc hp hq).mul_price pc
  · exact ((h.permit.haze.lifts.sub (.const (K.real l))).mul (.const c)).smoothTransition
  · intro v z _
    have r := a.mist_range j l u v z
    exact (Price.one.of_le r.1 r.2).mono (neg_nonpos.mpr h.permit.pos.le)

end Wind
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
