module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow

/-!
# From local charts to a global projection

The formal counterpart of restricting a local homeomorphism to an entire
sheet. Work in the relation `Lifts`, declaring *every* exterior point to
lift to 0. We prove every fiber is a single orbit:

* `Sheet` records the local mapping properties we need, in terms of lifting
  in ordinary neighborhoods. This follows from clear-of-center local
  diffeomorphism plus branch chart formulas and chart regularity.
* Consequently `Pass` holds in the plane locally: to move from u to v,
  any two lifts over u can be moved to two over v, staying distinct (as
  orbits) if distinct. Use ordinary compactness of pairs of torus points.
* Thus having a single-orbit fiber is locally constant; and far out
  there's an obvious single sheet.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set

variable [Scale]

open Filter
open scoped FastCol Topology

namespace Pillow

/-- Local orientation/regularity hypotheses. -/
structure Positive (p : Pillow) : Prop extends Local p where
  above {x} (hx : Clear x) : Above (jac p.proj x)
  bud_above (i) {y} (hy : rad y < p.size) : Above (jac (p.budChart i) y)

variable {p : Pillow} {x y : Plane}

/-- Lift a disk-plane point y to a torus point x. Include one exterior sheet,
collapsing the exterior to the lattice. -/
def Lifts (p : Pillow) (y x : Plane) : Prop :=
  (Deck x ∧ 1 ≤ rsq y) ∨ (¬ Deck x ∧ p.proj x = y)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Orb.lifts {w}
    (h : Orb x w) (k : p.Local) :
    p.Lifts y x ↔ p.Lifts y w := by
  rw [Lifts, Lifts, h.deck, h.map k]

lemma lifts_iff (d : ¬ Deck x) : p.Lifts y x ↔ p.proj x = y := by simp [Lifts, d]

/-- Local covering properties on ordinary scales. -/
structure Sheet (p : Pillow) (x : Plane) : Prop where
  inj : ∃ S ∈ aNhd x, ∀ ⦃u v y⦄, u ∈ S → v ∈ S → p.Lifts y u → p.Lifts y v → Orb u v
  /-- Lifts near x can be moved to follow any small perturbation of the target,
  uniformly near any given (y,x), staying in any prescribed neighborhood of x. -/
  move {y : Plane} (l : Limited y) {S} (s : S ∈ aNhd x) :
    ∀ᶠ q in aNhd (y, y) ×ˢ aNhd x,
      p.Lifts q.1.1 q.2 → ∃ w ∈ S, p.Lifts q.1.2 w
  bound : ∃ r : ℝ, ∀ᶠ w in aNhd x, ¬ Deck w → rsq (p.proj w) ≤ fixed r

private lemma chart {c} {g : Plane → Plane} (cog : Panel g c)
    (f : Plane → Plane)
    (radial : ∀ w, rad (f w - c) = rad (w - x))
    (onto : Function.Surjective f) (uniq : ∀ {w z}, f w = f z → Orb w z)
    (image : ∀ᶠ w in aNhd x, ¬ Deck w ∧ p.proj w = g (f w)) :
    p.Sheet x := by
  have jog : Tendsto f (aNhd x) (aNhd c) := by
    refine (rad_basis c).tendsto_right_iff.mpr fun _ r => ?_
    filter_upwards [(rad_basis x).mem_of_mem r] with w hw
    simpa only [mem_ofPred_eq, radial]
  have run : Tendsto p.proj (aNhd x) (aNhd (g c)) :=
    (cog.av.tendsto.comp jog).congr' (image.mono fun _ h => h.2.symm)
  constructor
  · obtain ⟨U, u, i⟩ := cog.inj
    refine ⟨_, image.and (jog.eventually_mem u), ?_⟩
    rintro w z y ⟨⟨m, e⟩, wU⟩ ⟨⟨n, h⟩, zU⟩ lw lz
    exact uniq (i wU zU (by rw [← e, ← h, (lifts_iff m).mp lw, (lifts_iff n).mp lz]))
  · intro y _ S s
    have hit : ∀ᶠ z in aNhd (g c), ∃ w ∈ S, p.Lifts z w := by
      obtain ⟨r, R, use⟩ := (rad_basis x).mem_iff.mp (inter_mem s image)
      apply cog.descend_eventually
      filter_upwards [(rad_basis c).mem_of_mem R] with v vU
      obtain ⟨w, rfl⟩ := onto v
      obtain ⟨wS, d, e⟩ := use (show rad (w - x) < r by rwa [← radial])
      exact ⟨w, wS, .inr ⟨d, e⟩⟩
    rw [aNhd_prod (y, y)]
    by_cases h : g c ≈ₛ y
    · rw [h.aNhd_eq] at hit
      filter_upwards [(tendsto_snd.comp tendsto_fst).eventually hit] with _ ok _ using ok
    · filter_upwards [((run.comp tendsto_snd).prodMk (tendsto_fst.comp tendsto_fst)).eventually
        (separate h), tendsto_snd.eventually image] with q ne qU l
      exact (ne ((lifts_iff qU.1).mp l)).elim
  · obtain ⟨K, comp, near, -⟩ := cog.av.limited.aCompact_mem univ_mem
    obtain ⟨r, -, h⟩ := comp.bound (f := rsq) (by fun_prop)
    refine ⟨r, ?_⟩
    filter_upwards [run.eventually_mem near] with w hw _
    exact le_trans (le_abs_self _) (by simpa only [cmag_real] using (h _ hw).le)

lemma Positive.chart (h : p.Positive) (c : Clear x) : Panel p.proj x :=
  ⟨h.avr c, h.above c⟩

lemma Positive.flower (h : p.Positive) (i) (r : rad x < p.size) :
    Panel (p.budChart i) x := ⟨h.bud_avr i r, h.bud_above i r⟩

lemma Positive.flower_sheet (h : p.Positive) (c : Center x) {i} (k : Deck (x - pin i)) :
    p.Sheet x := by
  refine Pillow.chart (h.flower i (x := 0) (by simpa using h.size_above.pos))
    (fun w => bud (w - x)) (by simp [rad_bud]) ?_ ?_ ?_
  · intro y
    obtain ⟨w, rfl⟩ := bud_onto y
    exact ⟨w + x, by simp⟩
  · exact fun e => Orb.at_center c (bud_fiber e)
  · filter_upwards [(rad_basis x).mem_of_mem h.size_above] with v r
    have o : Orb v (pin i + (v - x)) := .inl (by convert k using 1; abel)
    exact ⟨mt o.deck.mp (h.small_pin r i), h.chart_bud k r⟩

lemma Lifts.depth (h : p.Local) (l : p.Lifts y x) (r : rad x < p.size) :
    max (1 - rsq y) 0 = p.ratio * rsq x := by
  rcases l with ⟨d, v⟩ | ⟨d, rfl⟩
  · rw [max_eq_right (sub_nonpos.mpr v), (h.small_deck r).mp d, rsq_zero, mul_zero]
  · have n := mt (h.small_deck r).mpr d
    rw [h.brim_rsq r n, sub_sub_cancel,
      max_eq_left (mul_nonneg h.ratio_above.pos.le (rsq_nonneg x))]

lemma Lifts.brim_unique {w} (h : p.Local) (l : p.Lifts y x) (l' : p.Lifts y w)
    (r : rad x < p.size) (s : rad w < p.size) : x = w ∨ x = -w := by
  have he := mul_left_cancel₀ h.ratio_above.pos.ne'
    ((l.depth h r).symm.trans (l'.depth h s))
  rcases (rsq_nonneg x).eq_or_lt with hx | hx
  · rw [rsq_eq_zero.mp hx.symm, rsq_eq_zero.mp (hx.trans he).symm]; exact .inl rfl
  have n := rsq_pos.mp hx
  have m := rsq_pos.mp (hx.trans_eq he)
  rw [lifts_iff (mt (h.small_deck r).mp n), h.brim_chart r n, brim] at l
  rw [lifts_iff (mt (h.small_deck s).mp m), h.brim_chart s m, brim, ← he] at l'
  rcases double_fiber (sub_pos.mpr (h.brim_small r)) (by simpa) (l.trans l'.symm) with e | e
  · left; simpa using congrArg mirror e
  · right; simpa using congrArg mirror e

lemma Local.in_collar (h : p.Local) {t} (r : t ∈ Ioc 0 p.size)
    (s : 1 - rsq y < p.ratio * t ^ 2) : ∃ v, rad v < t ∧ p.Lifts y v := by
  rcases lt_or_ge (rsq y) 1 with a | a
  · obtain ⟨v, u, n, e⟩ := h.collar r a s
    exact ⟨v, u, .inr ⟨mt (h.small_deck (u.trans_le r.2)).mp n, e⟩⟩
  · exact ⟨0, by simpa using r.1, .inl ⟨deck_zero, a⟩⟩

lemma Local.brim_sheet (h : p.Local) (k : Deck x) (xl : Limited x) : p.Sheet x := by
  have ball := (rad_basis x).mem_of_mem h.size_above
  have o (u) : Orb u (u - x) := .inl (by simpa)
  constructor
  · exact ⟨_, ball, fun u v y r s l m => Orb.at_center k.center
      (Lifts.brim_unique h (((o u).lifts h).mp l) (((o v).lifts h).mp m) r s)⟩
  · intro y yl S s
    obtain ⟨r, R, f⟩ := (rad_basis x).mem_iff.mp s
    have t := R.min h.size_above
    have near : ∀ᶠ q in aNhd (y, y) ×ˢ aNhd x,
        rsq q.1.1 - rsq q.1.2 + p.ratio * rsq (q.2 - x) < p.ratio * min r p.size ^ 2 := by
      have al := (yl.prod yl).prod xl
      have a : AvRegAt
          (fun q => rsq q.1.1 - rsq q.1.2 + p.ratio * rsq (q.2 - x)) ((y, y), x) := by
        fun_prop (disch := first | assumption | exact h.ratio_bdd)
      have b := a.tendsto
      simp only [aNhd_prod ((y, y), x), sub_self, rsq_zero, mul_zero, add_zero] at b
      filter_upwards [b.eventually_mem (mag_basis_zero.mem_of_mem (h.ratio_above.mul t.sq))]
        with q m
      exact (le_abs_self _).trans_lt (by simpa [cmag_real] using m)
    filter_upwards [near, tendsto_snd.eventually_mem ball]
    rintro ⟨⟨z, w⟩, u⟩ b s l
    have d := (((o u).lifts h).mp l).depth h s
    obtain ⟨v, rv, i⟩ := h.in_collar (y := w) ⟨t.pos, min_le_right ..⟩ (by
      linear_combination b + ((le_max_left _ _).trans_eq d))
    exact ⟨v + x, f (by simpa using rv.trans_le (min_le_left ..)),
      ((o _).lifts h).mpr (by simpa)⟩
  · refine ⟨1, ?_⟩
    filter_upwards [ball] with w r d
    rw [(o w).map h, h.brim_rsq r (sub_ne_zero.mpr fun e => d (e.symm ▸ k)), fixed_one]
    exact sub_le_self _ (mul_nonneg h.ratio_above.pos.le (rsq_nonneg _))

lemma Positive.sheet (h : p.Positive) (xl : Limited x) : p.Sheet x := by
  by_cases s : Clear x
  · refine Pillow.chart (h.chart s) id (fun _ => rfl) Function.surjective_id
      (fun {w z} (e : w = z) => e ▸ Orb.refl _) ?_
    filter_upwards [clear_eventually s] with _ u using ⟨fun k => u.not_center k.center, rfl⟩
  obtain ⟨c, C, e⟩ := near_of_not_clear s
  have t : p.Sheet c := by
    rcases C.cases with k | ⟨i, k⟩
    · exact h.brim_sheet k (e.symm.limited xl)
    exact h.flower_sheet C k
  obtain ⟨a, b, d⟩ := t
  constructor <;> rw [e.aNhd_eq] <;> assumption

/-! ## Globalize -/

lemma Sheet.pair (h : p.Local) (sx : p.Sheet x) (v) :
    ∃ S ∈ aNhd x, ∃ T ∈ aNhd v, ∀ ⦃a b c d y⦄,
      a ∈ S → b ∈ T → c ∈ S → d ∈ T →
      Orb c d → p.Lifts y a → p.Lifts y b → Orb a b := by
  obtain ⟨U, u, I⟩ := sx.inj
  obtain ⟨r, R, k⟩ := (rad_basis x).mem_iff.mp u
  refine ⟨_, (rad_basis x).mem_of_mem R.div_two, _, (rad_basis v).mem_of_mem R.div_two.div_two, ?_⟩
  intro a b c d y sa tb sc td o la lb
  simp only [mem_ofPred] at sa tb sc td
  obtain ⟨w, e, f⟩ := o.shift b
  have g : rad (w - x) < r := by
    rw [rad_sub_rev] at td
    linear_combination rad_triangle w c x + sc + f + rad_triangle b v d + tb + td
  exact (I (k (sa.trans (half_lt_self R.pos))) (k g) la ((e.lifts h).mpr lb)).trans e

namespace Positive
variable (h : p.Positive)

private def box := {x : Plane | cmag x ≤ 1 / 2}

private lemma compact : ACompact box := aCompact_cmag (by ptrop)

private lemma reduce (x) : ∃ a ∈ box, Orb x a := by
  obtain ⟨k, d, e⟩ := deck_reduce x
  exact ⟨_, e, .inl (by simpa)⟩

private def Pass (p : Pillow) (u v : Plane) : Prop :=
  ∀ ⦃a b⦄, p.Lifts u a → p.Lifts u b →
    ∃ c d, p.Lifts v c ∧ p.Lifts v d ∧ (Orb c d → Orb a b)

private def Single (p : Pillow) (y : Plane) : Prop :=
  (∃ x, p.Lifts y x) ∧ ∀ ⦃x w⦄, p.Lifts y x → p.Lifts y w → Orb x w

private lemma step {u v} (f : Pass p u v) (g : Pass p v u) (s : Single p u) : Single p v := by
  constructor
  · obtain ⟨a, l⟩ := s.1
    obtain ⟨c, -, e, -⟩ := f l l
    exact ⟨c, e⟩
  · intro a b l m
    obtain ⟨_, _, e, k, o⟩ := g l m
    exact o (s.2 e k)

include h
private lemma nearby (yl : Limited y) : ∀ᶠ q in aNhd (y, y), Pass p q.1 q.2 := by
  suffices k : ∀ᶠ q in aNhd (y, y), ∀ r ∈ box ×ˢ box,
      p.Lifts q.1 r.1 → p.Lifts q.1 r.2 →
        ∃ c d, p.Lifts q.2 c ∧ p.Lifts q.2 d ∧ (Orb c d → Orb r.1 r.2) by
    filter_upwards [k] with q move a b l m
    obtain ⟨x, s, e⟩ := reduce a
    obtain ⟨z, t, f⟩ := reduce b
    obtain ⟨c, d, i, j, w⟩ :=
      move (x, z) ⟨s, t⟩ ((e.lifts h.toLocal).mp l) ((f.lifts h.toLocal).mp m)
    exact ⟨c, d, i, j, fun o => e.trans ((w o).trans f.symm)⟩
  refine (compact.prod compact).uniform ?_
  rintro ⟨x, z⟩ ⟨xB, zB⟩
  have X := h.sheet (compact.limited xB)
  have Z := h.sheet (compact.limited zB)
  obtain ⟨S, s, T, t, both⟩ := X.pair h.toLocal z
  rw [aNhd_prod (x, z)]
  filter_upwards [
    (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).eventually (X.move yl s),
    (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)).eventually (Z.move yl t),
    tendsto_snd.eventually_mem (prod_mem_prod s t)] with _ i j k l m
  obtain ⟨c, cs, e⟩ := i l
  obtain ⟨d, dt, f⟩ := j m
  exact ⟨c, d, e, f, fun o => both k.1 k.2 cs dt o l m⟩

private lemma connected (xl : Limited x) (yl : Limited y) : Single p x = Single p y := by
  have same {u} (l : Limited u) : ∀ᶠ v in aNhd u, Single p v = Single p u := by
    have m := h.nearby l
    rw [aNhd_prod (u, u)] at m
    have c : Tendsto (fun _ => u) (aNhd u) (aNhd u) :=
      fun _ s => mem_map.mpr <| Eventually.of_forall fun _ => mem_of_aNhd s
    filter_upwards [(tendsto_id.prodMk c).eventually m, (c.prodMk tendsto_id).eventually m]
      with _ i j using propext ⟨step i j, step j i⟩
  have lc : IsLocallyConstant (fun v => Single p (sfixed Plane v)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun v =>
      (tendsto_sfixed _ v).eventually (same (limited_sfixed v))
  exact ((xl.residue.symm.mem (same xl)).symm.trans
    (lc.apply_eq_of_preconnectedSpace ..)).trans (yl.residue.symm.mem (same yl))

lemma bound : ∃ r : ℝ, 1 ≤ r ∧ ∀ x, ¬ Deck x → rsq (p.proj x) ≤ fixed r := by
  have i : ∀ᶠ r in atTop, ∀ x ∈ box, ¬ Deck x → rsq (p.proj x) ≤ fixed r := by
    refine compact.uniform fun x xb => ?_
    obtain ⟨r, f⟩ := (h.sheet (compact.limited xb)).bound
    filter_upwards [prod_mem_prod (eventually_ge_atTop r) f] with q e d using
      (e.2 d).trans (fixed_le.mpr e.1)
  obtain ⟨r, l, k⟩ := ((eventually_ge_atTop 1).and i).exists
  refine ⟨r, l, fun x => ?_⟩
  obtain ⟨a, ab, o⟩ := reduce x
  rw [o.deck, o.map h.toLocal]
  exact k a ab

private lemma single (y) : Single p y := by
  obtain ⟨r, l, k⟩ := h.bound
  have ge : 1 ≤ fixed r := by simpa using fixed_le.mpr l
  have s {w} (far : fixed r < rsq w) : Single p w := by
    have e {a} (m : p.Lifts w a) : Deck a :=
      m.elim And.left fun v => (far.not_ge (v.2 ▸ k _ v.1)).elim
    exact ⟨⟨0, .inl ⟨deck_zero, ge.trans far.le⟩⟩, fun _ _ i j => .inl ((e i).sub (e j))⟩
  rcases lt_or_ge (fixed r) (rsq y) with f | f
  · exact s f
  rw [h.connected (show Limited y by ptrop [f]) ((limited_fixed r).prod limited_one)]
  exact s (by simp [rsq]; nlinarith)

lemma onto (hy : rsq y < 1) : ∃ x, ¬ Deck x ∧ p.proj x = y := by
  obtain ⟨x, m⟩ := (h.single y).1
  exact ⟨_, m.resolve_left (fun v => hy.not_ge v.2)⟩

lemma inside (d : ¬ Deck x) : rsq (p.proj x) < 1 := by
  by_contra! bad
  have o := (h.single _).2 (.inr ⟨d, rfl⟩) (.inl ⟨deck_zero, bad⟩)
  exact d (o.deck.mpr deck_zero)

lemma fiber (d : ¬ Deck x) (e : ¬ Deck y) : p.proj x = p.proj y ↔ Orb x y :=
  ⟨fun f => (h.single _).2 (.inr ⟨d, f⟩) (.inr ⟨e, rfl⟩), fun o => o.map h.toLocal⟩

lemma depth_bound : ∃ C, Limited C ∧ ∀ x, cmag x ≤ 1 / 2 → x ≠ 0 →
    1 - rsq (p.proj x) ≤ C * rsq x ∧ rsq x ≤ C * (1 - rsq (p.proj x)) := by
  have a := h.size_above.sq
  have b := h.ratio_above.mul a
  refine ⟨(min (p.size ^ 2) (p.ratio * p.size ^ 2))⁻¹, by ptrop [(a.min b).fat], fun x s n => ?_⟩
  have d : ¬ Deck x := fun k => n (k.eq_zero (s.trans_lt (by norm_num)))
  have r := rsq_nonneg x
  have l := sub_nonneg.mpr (h.inside d).le
  simp only [le_inv_mul_iff₀ (a.min b).pos]
  refine And.imp
    (le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) l))
    (le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) r)) ?_
  rcases lt_or_ge (rad x) p.size with v | v
  · rw [h.brim_rsq v n, sub_sub_cancel, ← mul_assoc, mul_comm _ p.ratio]
    exact ⟨mul_le_of_le_one_left r (h.brim_range.trans (by norm_num)),
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h.ratio_above.pos.le
        (pow_le_one₀ h.size_above.pos.le (h.size_bounds.2.trans (by norm_num)))) r⟩
  constructor
  · apply le_trans (mul_le_of_le_one_right a.pos.le (sub_le_self _ (rsq_nonneg _)))
    rw [← sq_rad]
    exact pow_le_pow_left₀ h.size_above.pos.le v _
  · have w : rsq x ≤ 1 := by
      rw [← sq_rad]
      exact pow_le_one₀ (rad_nonneg _) (by linear_combination rad_le_cmag x + 2 * s)
    apply le_trans (mul_le_of_le_one_right b.pos.le w)
    by_contra! bad
    obtain ⟨y, q, e⟩ := h.in_collar ⟨h.size_above.pos, le_rfl⟩ bad
    have sum : cmag x + cmag y < 1 := by
      linear_combination s + cmag_le_rad y + q + h.size_bounds.2
    apply (q.trans_le v).ne
    rcases (h.single _).2 (.inr ⟨d, rfl⟩) e with k | k
    · rw [sub_eq_zero.mp (k.eq_zero ((cmag_sub_le ..).trans_lt sum))]
    · rw [add_eq_zero_iff_eq_neg.mp (k.eq_zero ((cmag_add_le ..).trans_lt sum)), rad_neg]

end Positive

/-! ## Regularity and constant area -/

lemma Local.local_reg (h : p.Local) : RegularOn p.proj {x | ¬ Center x} := by
  refine periodic_reg noncenter_open
    (fun _ _ s k => mt (center_add_iff k.center).mp s)
    (fun _ k x => h.deck x k) ?_
  intro x _
  by_cases a : Clear x
  · obtain ⟨_, u, f, -⟩ := h.avr a
    exact ⟨_, u, f.mono inter_subset_right⟩
  obtain ⟨c, C, e⟩ := near_of_not_clear a
  rw [e.aNhd_eq]
  refine ⟨_, (rad_basis c).mem_of_mem h.size_above, ?_⟩
  have s {v} (n : ¬ Center v) : v - c ≠ 0 := sub_ne_zero.mpr (fun r => n (r.symm ▸ C))
  rcases C.cases with k | ⟨i, k⟩
  · exact ((brim_reg p.ratio).comp (RegularOn.id.sub (.const c))
      (fun _ r => ⟨s r.1, h.brim_small r.2⟩)).congr
      (fun _ r => h.chart_brim k r.2 (sub_ne_zero.mp (s r.1)))
  · have f := regularOn_of_av (U := {v | rad v < p.size})
      (fun v (r : rad v < _) => by ptrop [r, h.size_bounds.2, h.size_bounds.1])
      (fun _ => h.bud_avr i)
    refine (f.comp (bud_reg.comp (RegularOn.id.sub (.const c)) (fun _ r => s r.1)) ?_).congr
      (fun v r => h.chart_bud k r.2)
    intro v r
    change rad (bud _) < _
    rw [rad_bud]; exact r.2

lemma Positive.global (h : p.Positive) : p.Global :=
  ⟨h.fiber, h.inside, h.depth_bound, h.onto, h.local_reg⟩

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Orb.jac_eq
    (o : Orb x y) (h : p.Local) :
    jac p.proj x = jac p.proj y := by
  have s {x y} (e : Deck (x - y)) : jac p.proj x = jac p.proj y := by
    have q := fderiv_comp_add_right (𝕜 := 𝓡) (f := p.proj) (x := y) (x - y)
    rw [funext (fun z => h.deck z e), add_sub_cancel] at q
    rw [jac, jac, q]
  rcases o with e | e
  · exact s e
  rw [s (y := -y) (by simpa)]
  have k : fderiv 𝓡 p.proj (-y) = -fderiv 𝓡 p.proj y := by
    simpa [h.even] using fderiv_comp_smul (-1 : 𝓡) (f := p.proj) (x := -y)
  rw [jac, jac, k]
  simp [wedge]

namespace Local
variable (h : p.Local)
include h

lemma jac_pin (i) (r : rad x < p.size) (n : x ≠ 0) :
    jac p.proj (pin i + x) = jac (p.budChart i) (bud x) * 2 := by
  have e : (fun y => p.proj (pin i + y)) =ᶠ[𝓝 x] (fun y => p.budChart i (bud y)) :=
    (continuous_rad.continuousAt.eventually (gt_mem_nhds r)).mono fun _ s => h.bud_chart i s
  have a := jac_congr e
  rw [jac_comp (h.bud_avr i (by simpa [rad_bud])).reg.diff
    (bud_reg.regAt (eventually_ne_nhds n)).diff,
    jac_bud n, jac, fderiv_comp_add_left] at a
  exact a

lemma area_brim (r : rad x < p.size) (n : x ≠ 0) : jac p.proj x = p.J := by
  have e : p.proj =ᶠ[𝓝 x] brim p.ratio := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds r),
      eventually_ne_nhds n] with _ s m using h.brim_chart s m
  rw [jac_congr e, jac_brim n (h.brim_small r), ratio, mul_div_cancel₀ _ two_ne_zero]

lemma positive (area : ∀ x, Clear x → jac p.proj x = p.J)
    (bud_area : ∀ i y, rad y < p.size → jac (p.budChart i) y = p.J / 2) : p.Positive :=
  ⟨h,
    fun s => by rw [area _ s]; exact ⟨h.J_pos, h.J_fat⟩,
    fun i _ r => by rw [bud_area i _ r]; exact h.ratio_above⟩

lemma good (area : ∀ x, Clear x → jac p.proj x = p.J)
    (bud_area : ∀ i y, rad y < p.size → jac (p.budChart i) y = p.J / 2)
    (equator : p.Positive → ∀ s, p.proj (s, -(1 / 4)) = rot (-s) p.anchor) : p.Good := by
  have pos := h.positive area bud_area
  refine ⟨h, pos.global, ?_, fun i y => bud_area i y, equator pos⟩
  intro x n
  by_cases a : Clear x
  · exact area x a
  obtain ⟨c, C, e⟩ := near_of_not_clear a
  have r : rad (x - c) < p.size := e.mem ((rad_basis c).mem_of_mem h.size_above)
  have m : x - c ≠ 0 := sub_ne_zero.mpr fun f => n (f.symm ▸ C)
  rcases C.cases with k | ⟨i, k⟩
  · rw [Orb.jac_eq (y := x - c) (.inl (by simpa)) h, h.area_brim r m]
  have o : Orb x (pin i + (x - c)) := .inl (by convert k using 1; abel)
  rw [o.jac_eq h, h.jac_pin i r m, bud_area _ _ (by simpa [rad_bud]),
    div_mul_cancel₀ _ two_ne_zero]

end Local

lemma Good.positive (h : p.Good) : p.Positive :=
  h.toLocal.positive (fun _ a => h.area a.not_center) (fun i _ => h.bud_area i)

/-! ## Descending data -/

def render {Y} (p : Pillow) (f : Plane → Plane → Y) (y) := f (Classical.epsilon (p.Lifts y)) y

lemma Positive.render_eq {Y} {f : Plane → Plane → Y} (h : p.Positive)
    (l : p.Lifts y x) (inv : ∀ w, Orb w x → f w y = f x y) : p.render f y = f x y :=
  inv _ ((h.single y).2 (Classical.epsilon_spec ⟨x, l⟩) l)

lemma Positive.focus (h : p.Positive) (yl : Limited y) :
    (∃ x, Clear x ∧ p.proj x = y) ∨
      ∃ i, ∀ ⦃S⦄, S ∈ aNhd 0 → ∀ᶠ z in aNhd y, ∃ v ∈ S, p.Lifts z (post i + v) := by
  obtain ⟨x, l⟩ := (h.single y).1
  by_cases a : Clear x
  · exact .inl ⟨x, a, (lifts_iff (fun k => a.not_center k.center)).mp l⟩
  obtain ⟨c, C, k⟩ := near_of_not_clear a
  obtain ⟨i, s⟩ := center_site C
  have o : Orb x (post i + (x - c)) := .inl (by convert s.deck using 1; abel)
  have m : post i + (x - c) ≈ₛ post i := by
    simpa only [anear_iff_rad, add_sub_cancel_left] using k
  right
  refine ⟨i, fun S u => ?_⟩
  have b : {w | w - post i ∈ S} ∈ aNhd (post i) := by
    have t := ((AvRegAt.id (post_limited i)).sub (.const (post_limited i))).tendsto
    exact t.eventually_mem (by simpa)
  have e := (h.sheet (post_limited i)).move yl b
  rw [aNhd_prod (y, y)] at e
  have f : Tendsto (fun z => ((y, z), post i + (x - c))) (aNhd y)
      ((aNhd y ×ˢ aNhd y) ×ˢ aNhd (post i)) :=
    ((AvRegAt.const yl).tendsto.prodMk tendsto_id).prodMk
      (fun _ t => mem_map.mpr (Eventually.of_forall fun _ => m.mem t))
  filter_upwards [f.eventually e] with z g
  obtain ⟨w, v, t⟩ := g ((o.lifts h.toLocal).mp l)
  exact ⟨w - post i, v, by simpa⟩

end Pillow
end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
