module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Travel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.RaySizes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Annulus

-- internal

/-!
# Stability and strip criteria for reduction hypotheses

We prove

* Sufficiency of qualitative inequalities at fixed period
  (`Base.exists`, `Dock.exists`, `Room.exists`)
* Stability (`Based.stable`, `Moored.stable`, `Roomy.stable`) under
  small high-Banach-norm perturbations respecting symmetry
* Strip criteria for slow cycles.

Main idea: reduce uniformity on the whole punctured space to a condition
`Scope` about limits after recentering at each dyadic annulus. This
works for any number of strips (growing period). For `Moored`, apply
to positivity of the Gram witness determinant. For `Roomy`, we ask
to see a gentle limit. Here the argument is:

* Gentle with uniform margins passes to limits, at any rescaling.
* Conversely, if at **every** dyadic rescaling we see a gentle
  limit (margins not necessarily uniform), we have gentle estimates
  with some standard margin and bound. Key technique: transfer from
  a gentle limit metric at the scale of a given hyperstate. Receive
  an individual offer on a finite block of evolution; it suffices
  by blocking and spillover.

Uses nonperiodic limits, hence `Wild`; see Travel for global ray
evolution, exponential gain on the radius, and jet stability over
finite time.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

open Filter Function Topology
open RaySizes -- internal

open scoped Accelerate FastAdditive
open scoped FastGear

/-! ## Changing bound constants and orders -/

section Weaken

variable {n k : ℕ} {g : Met} {a : Anchor} {r : Ref} {s ν ν' K L : ℝ}

theorem Base.weaken (h : Base k s g K) (hle : K ≤ L) : Base k s g L := /-impl-/
  ⟨h.pos, h.one_le.trans hle, h.has, h.ub.mono hle, h.temp, fun x hx => (h.bound x hx).trans hle⟩

theorem GentleBound.weaken (h : GentleBound g ν K) (hv : ν ≤ ν') (hle : K ≤ L) :
    GentleBound g ν' L := /-impl-/ by
  obtain ⟨one, μ, ⟨lo, hi⟩, b⟩ := h
  exact ⟨one.trans hle, μ, ⟨lo, hi.trans (sub_le_sub hv
    (one_div_le_one_div_of_le (zero_lt_one.trans_le one) hle))⟩, fun z hz s hs =>
    (b z hz s hs).weaken (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg
      (div_nonneg (len_nonneg _) (len_nonneg _)) _))⟩

theorem Room.weaken (h : Room n k g K) (hle : K ≤ L) : Room n k g L := /-impl-/
  ⟨h.toBase.weaken hle, h.gentle.weaken le_rfl hle⟩

theorem Dock.weaken (h : Dock n k a K) (hle : K ≤ L) : Dock n k a L := /-impl-/ by
  have v := one_div_le_one_div_of_le (zero_lt_one.trans_le h.one_le) hle
  exact ⟨h.toBase.weaken hle, v.trans h.outer, (add_le_add le_rfl v).trans h.gap,
    h.inner.trans (sub_le_sub le_rfl v), fun t ht => v.trans (h.witness t ht)⟩

theorem Safe.weaken (h : Safe k r g K) (hle : K ≤ L) : Safe k r g L := /-impl-/ by
  have v := one_div_le_one_div_of_le (zero_lt_one.trans_le h.one_le) hle
  exact ⟨h.one_le.trans hle,
    fun f hf => (h.cap_bound f hf).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl v) (Gear.norm_nonneg ..)),
    fun u hu => (h.gauge u hu).trans (mul_le_mul_of_nonneg_right hle (Gear.norm_nonneg ..))⟩

theorem Room.lower {n j : ℕ} (h : Room n k g K) (hj : j ≤ n) :
    Room j k g K := /-impl-/ by
  refine ⟨h.toBase.lower (by gcongr), h.gentle.weaken ?_ le_rfl⟩
  unfold rate
  gcongr

theorem Dock.lower {n j : ℕ} {a : Anchor} (h : Dock n k a K) (hj : j ≤ n) :
    Dock j k a K := /-impl-/
  ⟨h.toBase.lower (by unfold fuel; gcongr), h.outer, h.gap, h.inner, h.witness⟩

end Weaken

section

variable {k : ℋ ℕ} {g : ℋ Met} {n : ℕ}

theorem Based.lower {s t : ℝ} (h : Based k s g) (ht : t ≤ s) :
    Based k t g := /-impl-/
  h.imp fun _ e => e.mono fun h => h.lower ht

theorem Roomy.lower (h : Roomy n k g) {j : ℕ} (hj : j ≤ n) :
    Roomy j k g := /-impl-/
  h.imp fun _ e => e.mono fun h => h.lower hj

theorem Moored.lower {a : ℋ Anchor} (h : Moored n k a) {j : ℕ} (hj : j ≤ n) :
    Moored j k a := /-impl-/
  h.imp fun _ e => e.mono fun h => h.lower hj

end

/-! ## The base condition and pointed criteria -/

section

variable {k : ℕ} {g : Met}

/-- Qualitative hypotheses suffice at one period. -/
theorem Base.exists {s : ℝ} (hk : 0 < k)
    (hg : Gear.Has k s g) (ht : Temp g) :
    ∃ K, Base k s g K := /-impl-/ by
  have b : (1 : ℝ) < 2^k := one_lt_pow₀ one_lt_two hk.ne'
  obtain ⟨C, hC⟩ := (Annulus.compact (2^k)).bddAbove_image
    (f := fun x => temporalSize (g x))
    (fun x hx => ((ht x (Annulus.ne_zero hx)).temporalSize_cont.comp
      (hg.2.cont x (Annulus.ne_zero hx))).continuousWithinAt)
  refine ⟨max (max C 1) (Gear.norm k s g), hk, le_sup_of_le_left le_sup_right, hg,
    Gear.Bd.ub ⟨hg, le_max_right ..⟩ hk, ht, fun x hx => ?_⟩
  obtain ⟨i, h⟩ := Annulus.move b hx
  rw [← Annulus.scale_inv hg.2.per i x]
  exact le_sup_of_le_left (le_sup_of_le_left (hC ⟨_, h, rfl⟩))

theorem Room.exists {n : ℕ} (hk : 0 < k)
    (hg : Gear.Has k (n+1) g) (ht : Temp g) (h : Gentle g (rate n)) :
    ∃ K, Room n k g K := /-impl-/ by
  obtain ⟨K, b⟩ := Base.exists hk hg ht
  obtain ⟨L, h⟩ := h
  exact ⟨max K L, b.weaken le_sup_left, h.weaken le_rfl le_sup_right⟩

end

variable {k : ℋ ℕ} {g g' : ℋ Met} {n : ℕ}
variable {g₀ : Met} {s : ℝ}

-- begin internal

private theorem base_intro (hk : Ev (0 < k)) (hb : Gear.Bounded k s g) {K : ℝ}
    (h : Ev (∀ x, x ≠ 0 → Temporal (g x) ∧ temporalSize (g x) ≤ K)) :
    Based k s g := by
  obtain ⟨L, _, hl⟩ := hb
  refine ⟨max (max K 1) L, ?_⟩
  evt [hk, hl, h] with hk hl h
  rw [mul_one] at hl
  exact ⟨hk, le_sup_of_le_left le_sup_right, hl.1, hl.2.mono le_sup_right,
    fun x hx => (h x hx).1,
    fun x hx => le_sup_of_le_left (le_sup_of_le_left (h x hx).2)⟩

-- end internal

theorem Based.scale (hg : Based k s g) {t : ℋ ℝ} (ht : Ev (0 < t)) :
    Based k s (Gear.scale t g) := /-impl-/ by
  obtain ⟨K, h⟩ := hg
  have hg : Based k s g := ⟨K, h⟩
  refine base_intro hg.pos (hg.bounded.scale ht) (K := K) ?_
  evt [h, ht] with b t
  intro x hx
  exact ⟨b.temp _ (smul_ne_zero t.ne' hx), b.bound _ (smul_ne_zero t.ne' hx)⟩

-- begin internal
-- Spillover: to show that some standard K works eventually,
-- it suffices to show that every positive infinite K does.

private theorem spill {p : ℋ (ℝ → Prop)} (h : ∀ K : ℋ ℝ, Follows K atTop → Ev (p K)) :
    ∃ K : ℝ, Ev (p K) := (Spillover.standard h).exists

private theorem tiny {K : ℋ ℝ} (h : Follows K atTop) : Cv (1/K) 0 :=
  tendsto_const_nhds.div_atTop h

/-- The pointed criterion: after scaling about every dyadic annulus there
is a jet limit, temporal and enjoying the qualitative strict condition P. -/
private structure Scope (q : ℕ) (P : Met → Prop) (k : ℋ ℕ) (s : ℝ) (g : ℋ Met) : Prop where
  per : Ev (0 < k)
  size : Gear.Bounded k s g
  sym : Ev g.Symm
  view (i : ℋ ℤ) : ∃ m, Frost q (Gear.scale (2^i) g) m ∧ Temp m ∧ P m

section
variable {q : ℕ} {P : Met → Prop}

private theorem Scope.strip (hs : (4 : ℕ) / (2 : ℝ) + q < s)
    (hk : Ev (0 < k)) (hg : Ev (Gear.Has k s g)) (hy : Ev g.Symm)
    (hl : ∀ i : ℋ ℤ, ∃ m, Gear.Has 1 s m ∧ Temp m ∧ P m ∧ Gear.StripLim s (Gear.scale (2^i) g) m) :
    Scope q P k s g := by
  refine ⟨hk, Gear.bounded_of_strip hg ?_, hy, ?_⟩
  · intro i
    obtain ⟨m, h, _, _, e⟩ := hl i
    exact ⟨m, h.punc, e⟩
  · intro i
    obtain ⟨m, h, t, p, e⟩ := hl i
    exact ⟨m, e.frost (hg.mono fun u => u.patch i) h hs, t, p⟩

private theorem Scope.move (h : Scope q P k s g) (hs : (4 : ℕ) / (2 : ℝ) + q < s)
    (hy : Ev g'.Symm) (hd : Gear.Uo k s (g'-g) 1) : Scope q P k s g' := by
  refine ⟨h.per, (hd.big.add h.size).congr (Ev.all (sub_add_cancel ..)), hy, fun i => ?_⟩
  obtain ⟨m, u, t, p⟩ := h.view i
  refine ⟨m, ?_, t, p⟩
  have D := hd.patch i
  have e : Gear.StripLim s (Gear.scale (2^i) (g'-g)) 0 := by
    intro j
    simp only [sub_zero]
    exact D.strip_cv j
  have f := e.frost (n := q) D.has (Gear.has_zero (k := 0)) hs
  intro x hx y c
  apply ((f x hx y c).add (u x hx y c)).congr
  · exact Ev.all (.of_forall fun z => (sub_add_cancel ..).symm)
  · exact .of_forall fun z => (zero_add _).symm

private theorem Scope.base (h : Scope q P k s g) : Based k s g := by
  suffices ∃ K : ℝ, Ev (∀ x, x ≠ 0 → Temporal (g x) ∧ temporalSize (g x) ≤ K) from
    this.elim fun _ => base_intro h.per h.size
  refine spill fun K hK => Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  obtain ⟨i, b, b0, c⟩ := Annulus.probe one_lt_two hx
  obtain ⟨m, w, t, _⟩ := h.view i
  have cv : Cv (g x) (m b) :=
    Cv.congr_ev (w b b0 _ c).val (.all (congrArg g (smul_inv_smul₀ (by positivity) _)))
  rw [Ev.and_iff]
  constructor
  · have a : Ev ((g x).Symm → Temporal (g x)) := cv.eventually (t _ b0).eventually
    evt [a, h.sym] with a b
    exact a (b x)
  · obtain ⟨C, lt⟩ := exists_gt (temporalSize (m b))
    have u := ((t _ b0).temporalSize_cont.tendsto.comp cv).eventually (ge_mem_nhds lt)
    evt [u, hK.ev (eventually_ge_atTop C)] with u l
    exact u.trans l

private theorem Based.temp_lim {q : ℕ∞} (h : Based k s g) (hf : Frost q g g₀) :
    ∃ K : ℝ, ∀ x, x ≠ 0 → Temporal (g₀ x) ∧ temporalSize (g₀ x) ≤ K := by
  obtain ⟨K, e⟩ := h
  exact ⟨K, fun x hx => (isCompact_temporal _ K).isClosed.mem_of_tendsto
    (hf x hx x cv_const).val (e.mono fun b => ⟨b.temp x hx, b.bound x hx⟩)⟩

private theorem scope_intro (h : Based k s g) (hs : (4 : ℕ) / (2 : ℝ) + q < s)
    (p : ∀ (a : ℋ ℝ), Ev (0 < a) → ∀ m, Frost q (Gear.scale a g) m → P m) :
    Scope q P k s g := by
  refine ⟨h.pos, h.bounded, ?_, ?_⟩
  · obtain ⟨_, e⟩ := h
    evt [e]
    intro x
    by_cases hx : x = 0
    · rw [hx, e.has.1]; exact fun _ _ => rfl
    · exact (e.temp x hx).isMetric.symm
  · intro i
    have pos : Ev (0 < (2 : ℝ)^i) := by evt []; positivity
    obtain ⟨_, norm⟩ := Gear.normalized h.bounded
      ((le_add_of_nonneg_right (Nat.cast_nonneg q)).trans_lt hs)
    obtain ⟨m, _, _, _, f⟩ := norm _ pos
    specialize f q hs
    obtain ⟨_, b⟩ := (h.scale pos).temp_lim f
    exact ⟨m, f, fun x hx => (b x hx).1, p _ pos m f⟩

end

-- end internal

theorem Based.stable {s : ℝ} (hg : Based k s g) (hs : 6 ≤ s)
    (hsy : Ev g'.Symm)
    (hd : Gear.Uo k s (g'-g) 1) :
    Based k s g' := /-impl-/ by
  have hs' : (4 : ℕ) / (2 : ℝ) + (0 : ℕ) < s := by push_cast; linarith
  exact ((scope_intro (P := fun _ => True) hg hs' (by simp)).move hs' hsy hd).base

/-! ## Witness stability -/

theorem Moored.scale {a : ℋ Anchor} (ha : Moored n k a) {t : ℋ ℝ} (ht : Ev (0 < t)) :
    Moored n k ⟨a.e, a.d, Gear.scale t a.g⟩ := /-impl-/ by
  obtain ⟨L, h⟩ := ha.based.scale ht
  obtain ⟨K, e⟩ := ha
  refine ⟨max L K, ?_⟩
  evt [h, e, ht]
  have b := e.weaken (le_max_right L _)
  refine ⟨h.weaken le_sup_left, b.outer, b.gap, b.inner, fun s hs => ?_⟩
  dsimp only
  rw [Gear.scale_scale]
  exact b.witness _ (mul_pos ht hs)

-- begin internal

private def peg (g : Met) := witDet g (X.cons 1 0)

private theorem wit_iff (g : Met) (x) : HasWit false g x ↔ 0 < witDet g x := by
  let J := witJac false g x
  constructor
  · intro h
    apply Mat.PosDef.det_pos
    simpa [J, Mat.pull] using Mat.PosDef.one.pull_of_injective h.mv_injective
  · intro h
    refine ⟨(J.tp.mm J).inv.mm J.tp, ?_⟩
    rw [Mat.mm_assoc]
    exact Mat.inv_mm_self (A := J.tp.mm J) h.ne'

private theorem cvpeg (h : Frost 11 g g₀) (t : Temp g₀) : Cv (peg g) (peg g₀) := by
  have ne : (X.cons 1 0 : X 4) ≠ 0 := by
    intro e
    have := congrFun e 0
    simp at this
  have c := (witJac_jet false).cv (h _ ne _ cv_const) (by simp) (t _ ne).isMetric.det
  have gram : Continuous (fun J : Mat 5 4 => J.tp.mm J) := by
    unfold Mat.mm Mat.tp
    fun_prop
  have ct := Mat.continuous_det.comp gram
  exact (ct.tendsto _).comp c

private theorem tempScale {t : ℝ} (ht : 0 < t) (h : Temp g₀) : Temp (Gear.scale t g₀) :=
  fun _ x => h _ (smul_ne_zero ht.ne' x)

-- end internal

theorem Moored.pole_lim {a : ℋ Anchor} (ha : Moored n k a) (hf : Frost 11 a.g g₀) :
    Pole g₀ := /-impl-/ by
  obtain ⟨_, b⟩ := ha.based.temp_lim hf
  obtain ⟨K, e⟩ := ha
  intro t ht
  have c := cvpeg (hf.scale ht.ne' cv_const) (tempScale ht (fun x hx => (b x hx).1))
  have d : 1/K ≤ peg (Gear.scale t g₀) := ge_of_tendsto c (e.mono fun a => a.witness t ht)
  obtain ⟨_, a⟩ := e.frequently.exists
  exact (wit_iff _ _).mpr ((one_div_pos.mpr (zero_lt_one.trans_le a.one_le)).trans_le d)

-- begin internal

private def Margin (a : ℋ Anchor) :=
  ∀ K : ℋ ℝ, Follows K atTop → Ev (1/K ≤ a.e ∧ a.e + 1/K ≤ a.d ∧ a.d ≤ 1 - 1/K)

private theorem fixedMargin {e d : ℝ} (he : 0 < e) (hd : e < d) (hd' : d < 1) :
    Margin ⟨e, d, g⟩ := by
  intro K hK
  rw [Ev.and_iff, Ev.and_iff]
  exact ⟨(tiny hK).eventually (ge_mem_nhds he),
    ((tiny hK).const_add e).eventually (ge_mem_nhds (by rwa [add_zero])),
    ((tiny hK).const_sub 1).eventually (le_mem_nhds (by rwa [sub_zero]))⟩

private theorem moor {a : ℋ Anchor} (base : Based k (fuel n) a.g) (hm : Margin a)
    {b : ℝ} (hb : 1 < b)
    (view : ∀ i : ℋ ℤ, ∃ m, Frost 11 (Gear.scale (b^i) a.g) m ∧ Temp m ∧ Pole m) :
    Moored n k a := by
  obtain ⟨L, base⟩ := base
  refine spill fun K hK => ?_
  suffices Ev (∀ t, 0 < t → 1/K ≤ peg (Gear.scale t a.g)) by
    evt [base, hK.ev (eventually_ge_atTop L), hm K hK, this] with g le m h
    exact ⟨g.weaken le, m.1, m.2.1, m.2.2, h⟩
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  obtain ⟨i, e⟩ := Ev.exists_iff.mp (ht.mono fun p => Annulus.factor_pos p hb)
  obtain ⟨r, e⟩ := Ev.exists_iff.mp e
  obtain ⟨s, d, c⟩ := exists_cv_mem isCompact_Icc (Ev.and_iff.mp e).1
  have pos : 0 < s := zero_lt_one.trans_le d.1
  obtain ⟨m, f, m0, p⟩ := view i
  have u := cvpeg (f.scale pos.ne' c) (tempScale pos m0)
  have w : 0 < peg (Gear.scale s m) := (wit_iff _ _).mp (p s pos)
  evt [e, (tiny hK).eventually_lt u w] with e z
  rw [e.2, ← Gear.scale_scale]
  exact z.le

private theorem moor_scope {a : ℋ Anchor} (hm : Margin a) (h : Scope 11 Pole k (fuel n) a.g) :
    Moored n k a :=
  moor h.base hm one_lt_two h.view

private theorem fuel_le : (4 : ℕ) / (2 : ℝ) + (11 : ℕ) < fuel n := by
  unfold fuel
  push_cast
  linarith

-- end internal

/-- Anchoring a slow cycle. -/
theorem Moored.of_strip {e d : ℝ}
    (he : 0 < e) (hd : e < d) (hd' : d < 1)
    (hk : Ev (0 < k))
    (hg : Ev (Gear.Has k (fuel n) g)) (hsy : Ev g.Symm)
    (hl : ∀ i : ℋ ℤ, ∃ g₀ : Met,
      Gear.Has 1 (fuel n) g₀ ∧ Temp g₀ ∧ Pole g₀ ∧
      Gear.StripLim (fuel n) (Gear.scale (2^i) g) g₀) :
    Moored n k ⟨e, d, g⟩ := /-impl-/
  moor_scope (fixedMargin he hd hd') (Scope.strip fuel_le hk hg hsy hl)

theorem Moored.stable {a b : ℋ Anchor} (ha : Moored n k a)
    (he : Ev (a.e = b.e)) (hd : Ev (a.d = b.d))
    (hsy : Ev b.g.Symm)
    (hg : Gear.Uo k (fuel n) (b.g-a.g) 1) :
    Moored n k b := /-impl-/ by
  have sc : Scope 11 Pole k (fuel n) a.g :=
    scope_intro ha.based fuel_le (fun t p _ f => (ha.scale p).pole_lim f)
  refine moor_scope ?_ (sc.move fuel_le hsy hg)
  obtain ⟨L, h⟩ := ha
  intro K hK
  evt [he, hd, h, hK.ev (eventually_ge_atTop L)] with e d h le
  have b := h.weaken le
  rw [← e, ← d]
  exact ⟨b.outer, b.gap, b.inner⟩

section

variable {k : ℕ} {K : ℝ}

theorem Dock.exists {n : ℕ} {a : Anchor} (hk : 0 < k)
    (he : 0 < a.e) (hd : a.e < a.d) (hd' : a.d < 1)
    (hg : Gear.Has k (fuel n) a.g) (ht : Temp a.g) (hp : Pole a.g) :
    ∃ K, Dock n k a K := /-impl-/ by
  obtain ⟨L, e⟩ := Base.exists hk hg ht
  have m : Margin a := fixedMargin (g := a.g) he hd hd'
  have b : Based k (fuel n) a.g := ⟨L, Ev.all e⟩
  suffices Moored n k a from this.imp fun _ => Ev.const_iff.mp
  refine moor b m (one_lt_pow₀ one_lt_two hk.ne') fun i => ⟨a.g, ?_, ht, hp⟩
  have f : Frost 11 a.g a.g :=
    frost_const.mpr (hg.c (by unfold fuel; push_cast; linarith)).2
  intro x hx y hy
  exact (f x hx y hy).congr
    (.all (.of_forall fun z => Annulus.scale hg.2.per i z)) .rfl

theorem Dock.pole {n : ℕ} {a : Anchor} (ha : Dock n k a K) : Pole a.g := /-impl-/
  fun t ht => (wit_iff _ _).mpr
    ((one_div_pos.mpr (zero_lt_one.trans_le ha.one_le)).trans_le (ha.witness t ht))

end

/-! ## Ray steps: scaling -/

theorem Based.wild_lim (hg : Based k s g) (hs : 6 ≤ s) (hf : Frost 2 g g₀) :
    Wild g₀ := /-impl-/ by
  obtain ⟨L, b⟩ := hg.temp_lim hf
  obtain ⟨K, h⟩ := hg.lower hs
  obtain ⟨C, m⟩ := mildBase K
  refine ⟨fun x hx => ⟨(hf _ hx _ cv_const).reg,
    (eventually_ne_nhds hx).mono fun y hy => (b y hy).1⟩, max L C, fun x hx =>
    ⟨(b x hx).2.trans le_sup_left, le_sup_of_le_right ?_⟩⟩
  exact le_of_tendsto
    (((hf _ hx _ cv_const).fderiv_cv (by decide)).norm.const_mul (len x))
    (h.mono fun a => (m a).der x hx)

open Set

section

variable {g : Met}

-- begin internal

variable {a b : ℝ} {z : RayPt}

private theorem Wild.fdiff (h : Wild g) (hz : z ∈ rays) (t) :
    DifferentiableAt ℝ (rayFlow g t) z :=
  (h.flow_cAt_one hz t).diff1.comp (f := fun z => (t, z)) z (by fun_prop)

private theorem resized_flow (h : Wild g) (ha : 0 < a) (hb : 0 < b) (hz : z ∈ rays) (t) :
    rayFlow g t (resize a b z) = resize a b (rayFlow (Gear.scale a g) t z) :=
  h.flow_scale ha hb hz t

private theorem step_resize (h : Wild g) (ha : 0 < a) (hb : 0 < b) (hz : z ∈ rays) (t C) :
    gentleStep g t (resize a b z) C ↔ gentleStep (Gear.scale a g) t z C := by
  let L := resize a b
  have d1 := (h.fdiff (resized ha hb hz) t).hasFDerivAt.comp z L.hasFDerivAt
  have d2 := L.hasFDerivAt.comp z ((h.scale ha).fdiff hz t).hasFDerivAt
  have e (v) :
      fderiv ℝ (rayFlow g t) (resize a b z) (resize a b v) =
      resize a b (fderiv ℝ (rayFlow (Gear.scale a g) t) z v) :=
    DFunLike.congr_fun (d1.unique (d2.congr_of_eventuallyEq
      (by filter_upwards [open_rays.mem_nhds hz] with y p; exact resized_flow h ha hb p t))) v
  have onto : Surjective (resize a b) :=
    fun z => ⟨(a⁻¹ • z.1, b⁻¹ • z.2), by
      simp [resize_eq, smul_inv_smul₀ ha.ne', smul_inv_smul₀ hb.ne']⟩
  unfold gentleStep
  rw [resized_flow h ha hb hz t]
  dsimp only
  rw [onto.forall]
  simp only [rayFreq_resize ha hb, e, width_resize ha hb]
  rw [mul_left_comm C (a*b), mul_left_comm C (a*b),
    mul_le_mul_iff_right₀ (mul_pos ha hb), mul_le_mul_iff_right₀ (mul_pos ha hb)]

private theorem gain_resize (h : Wild g) (ha : 0 < a) (hb : 0 < b) (hz : z ∈ rays) (t) :
    gain g t (resize a b z) = gain (Gear.scale a g) t z := by
  unfold gain
  rw [resized_flow h ha hb hz t]
  simp [resize_eq, len_smul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne']

private theorem side_resize (ha : 0 < a) (b) (z) (s : ℝ) :
    0 ≤ s * (resize a b z).1 0 ↔ 0 ≤ s * z.1 0 := by
  change 0 ≤ s * (a * z.1 0) ↔ _
  rw [mul_left_comm, mul_nonneg_iff_of_pos_left ha]

-- end internal

theorem GentleBound.scale {ν K : ℝ}
    (h : GentleBound g ν K) (hg : Wild g) {t : ℝ} (ht : 0 < t) :
    GentleBound (Gear.scale t g) ν K := /-impl-/ by
  obtain ⟨k, μ, m, s⟩ := h
  refine ⟨k, μ, m, fun z hz r hr => ?_⟩
  change gentleStep _ _ _ (K * gain _ _ _ ^ μ)
  rw [← gain_resize hg ht one_pos hz, ← step_resize hg ht one_pos hz]
  exact s _ (resized ht one_pos hz) _ ((side_resize ht 1 z r).mpr hr)

end

-- begin internal

private theorem room_intro (hb : Based k (n+1) g) {K : ℝ}
    (h : Ev (GentleBound g (rate n) K)) : Roomy n k g := by
  obtain ⟨L, b⟩ := hb
  refine ⟨max K L, ?_⟩
  evt [b, h]
  exact ⟨b.weaken le_sup_right, h.weaken le_rfl le_sup_left⟩

-- end internal

theorem Roomy.scale (hg : Roomy n k g) (hn : 20 ≤ n) {t : ℋ ℝ} (ht : Ev (0 < t)) :
    Roomy n k (Gear.scale t g) := /-impl-/ by
  have b := hg.based.scale ht
  obtain ⟨K, h⟩ := hg
  refine room_intro b (K := K) ?_
  evt [h, ht]
  exact h.gentle.scale (h.toBase.wild (sixth hn)) ht

/-! ## Ray steps: closedness and transfer with strict slack -/

-- begin internal

private def Paired (C a b : ℝ) := b ≤ C*a ∧ a ≤ C*b

private theorem Paired.closed {C a b : ℋ ℝ} {C₀ a₀ b₀}
    (c : Cv C C₀) (ca : Cv a a₀) (cb : Cv b b₀)
    (h : Ev (Paired C a b)) : Paired C₀ a₀ b₀ :=
  ⟨le_of_tendsto_of_tendsto cb (c.mul ca) (h.mono fun h => h.1),
    le_of_tendsto_of_tendsto ca (c.mul cb) (h.mono fun h => h.2)⟩

private theorem Paired.lift {C a b : ℋ ℝ} {C₀ a₀ b₀ D}
    (c : Cv C C₀) (ca : Cv a a₀) (cb : Cv b b₀)
    (p : 0 < a₀) (q : 0 ≤ b₀)
    (l : D < C₀) (h : Paired D a₀ b₀) : Ev (Paired C a b) := by
  have q' : 0 < b₀ := q.lt_of_ne (by rintro rfl; simpa using p.trans_le h.2)
  exact ((cb.eventually_lt (c.mul ca) (h.1.trans_lt (by gcongr))).and
    (ca.eventually_lt (c.mul cb) (h.2.trans_lt (by gcongr)))).mono fun _ h => ⟨h.1.le, h.2.le⟩

private theorem Paired.scale {C a b} (h : Paired C a b) {r : ℝ} (hr : 0 ≤ r) :
    Paired C (r*a) (r*b) := by
  rw [Paired, mul_left_comm C r, mul_left_comm C r]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hr, mul_le_mul_of_nonneg_left h.2 hr⟩

private theorem pair_mul {C D a b c : ℝ} (p : 0 ≤ C) (q : 0 ≤ D)
    (h : Paired C a b) (k : Paired D b c) :
    Paired (D*C) a c := by
  constructor
  · rw [mul_assoc]
    exact k.1.trans (mul_le_mul_of_nonneg_left h.1 q)
  · rw [mul_comm D C, mul_assoc]
    exact h.2.trans (mul_le_mul_of_nonneg_left k.2 p)

private def tangent (g : Met) (t : ℝ) (z : RayPt) := fderiv ℝ (rayFlow g t) z

open scoped Pointwise in
private theorem by_sphere {g : Met} {t C : ℝ} {z : RayPt}
    (p : Paired C (rayFreq z) (rayFreq (rayFlow g t z)))
    (h : ∀ v ∈ Metric.sphere 0 1, Paired C (width z v)
      (width (rayFlow g t z) (tangent g t z v))) :
    gentleStep g t z C := by
  refine ⟨p.1, p.2, fun v => ?_⟩
  obtain ⟨w, hw, e⟩ : v ∈ ‖v‖ • Metric.sphere 0 1 := by
    rw [smul_sphere _ _ zero_le_one]; simp
  dsimp only
  rw [← e, map_smul, width_smul, width_smul]
  exact (h w hw).scale (abs_nonneg _)

private structure StepLimit (g : ℋ Met) (t : ℋ ℝ) (z : ℋ RayPt)
    (g₀ : Met) (t₀ : ℝ) (z₀ : RayPt) : Prop where
  rays' : z₀ ∈ rays
  pos : 0 < gain g₀ t₀ z₀
  cvgain : Cv (gain g t z) (gain g₀ t₀ z₀)
  freq : Cv (rayFreq z) (rayFreq z₀)
  freq_end : Cv (rayFreq (rayFlow g t z)) (rayFreq (rayFlow g₀ t₀ z₀))
  widths : ∀ {v : ℋ RayPt} {v₀}, Cv v v₀ →
    Cv (width z v) (width z₀ v₀) ∧
    Cv (width (rayFlow g t z) (tangent g t z v))
      (width (rayFlow g₀ t₀ z₀) (tangent g₀ t₀ z₀ v₀))

private theorem gain_pos {g : Met} {z} (w : Wild g) (hz : z ∈ rays) (t) :
    0 < gain g t z :=
  div_pos (len_pos.mpr (w.flows hz t).2.1) (len_pos.mpr hz.1)

section
variable {z : ℋ RayPt} {z₀ : RayPt} {t : ℋ ℝ} {t₀ : ℝ}

private theorem cvlen {d} {x : ℋ (X d)} {x₀} (cx : Cv x x₀) : Cv (len x) (len x₀) :=
  (continuous_len.tendsto _).comp cx

private theorem cvwidth {v : ℋ RayPt} {v₀} (c : Cv z z₀) (hz : z₀ ∈ rays) (cv : Cv v v₀) :
    Cv (width z v) (width z₀ v₀) :=
  Cv.post (c.prodMk_nhds cv) (width_cont continuousAt_fst continuousAt_snd hz)

private theorem step (w : Wild g₀) (f : Frost 2 g g₀) (ct : Cv t t₀)
    (cz : Cv z z₀) (hz : z₀ ∈ rays) :
    StepLimit g t z g₀ t₀ z₀ := by
  have y := (w.flows hz t₀).2
  have j : CvJet 1 (rayFlow g t) z (rayFlow g₀ t₀) z₀ :=
    (Frost.flow f le_rfl w hz cz ct).comp (f := fun x => (t, x)) (f₀ := fun x => (t₀, x))
      ((CvJet.const ct).prodMk (.id cz))
  refine ⟨hz, gain_pos w hz _,
    (cvlen j.val.fst_nhds).div (cvlen cz.fst_nhds) (len_ne_zero.mpr hz.1),
    cz.post continuous_rayFreq.continuousAt,
    j.val.post continuous_rayFreq.continuousAt,
    fun cv => ⟨cvwidth cz hz cv, cvwidth j.val y (Cv.clm_apply (j.fderiv_cv le_rfl) cv)⟩⟩

variable {C : ℋ ℝ} {C₀ : ℝ}

private theorem StepLimit.closed (l : StepLimit g t z g₀ t₀ z₀) (c : Cv C C₀)
    (h : Ev (gentleStep g t z C)) : gentleStep g₀ t₀ z₀ C₀ := by
  have e := Paired.closed c l.freq l.freq_end (h.mono fun h => ⟨h.1, h.2.1⟩)
  refine ⟨e.1, e.2, fun v => ?_⟩
  obtain ⟨a, b⟩ := l.widths (v₀ := v) cv_const
  exact Paired.closed c a b (h.mono fun h => h.2.2 v)

private theorem StepLimit.up (l : StepLimit g t z g₀ t₀ z₀) (c : Cv C C₀)
    {B} (b : B < C₀) (h : gentleStep g₀ t₀ z₀ B) : Ev (gentleStep g t z C) := by
  refine Ev.mp (Paired.lift c l.freq l.freq_end (rayFreq_pos l.rays') (rayFreq_nonneg _)
    b ⟨h.1, h.2.1⟩)
    ((Ev.forall_iff.mpr ?_).mono fun w p => by_sphere p w)
  refine fun v => Ev.imp_iff.mpr fun hv => ?_
  obtain ⟨v₀, a, cv⟩ := exists_cv_mem (isCompact_sphere ..) hv
  exact Paired.lift c (l.widths cv).1 (l.widths cv).2
    (width_pos l.rays' (by rintro rfl; simp at a))
    (width_nonneg ..) b (h.2.2 v₀)

end

-- end internal

theorem Roomy.gentle_lim (hg : Roomy n k g) (hn : 20 ≤ n) (hf : Frost 2 g g₀) :
    Gentle g₀ (rate n) := /-impl-/ by
  have b := hg.based.lower (sixth hn)
  obtain ⟨K, h⟩ := hg
  have e := h.mono (fun p => p.gentle.2)
  obtain ⟨μ, v⟩ := Ev.exists_iff.mp e
  obtain ⟨m, mem, c⟩ := exists_cv_mem isCompact_Icc (Ev.and_iff.mp v).1
  obtain ⟨_, a⟩ := h.frequently.exists
  refine ⟨K, a.one_le, m, mem, fun z hz t ht => ?_⟩
  have l := step (b.wild_lim le_rfl hf) hf (t₀ := t) cv_const cv_const hz
  exact l.closed ((l.cvgain.rpow c (.inl l.pos.ne')).const_mul K)
    (v.mono fun h => h.2 z hz t ht)

/-! ## Blocking -/

-- begin internal

private def Paid (g : Met) (μ t : ℝ) (z : RayPt) (C : ℝ) :=
  gentleStep g t z (C * gain g t z ^ μ)

/-- At every outgoing state, one longish block can pay for itself (cost
constant 1); shorter steps can be paid for at cost K. No upper bound
on block length is needed, only a lower bound to iterate. -/
private def Offer (g : Met) (μ K : ℝ) (z : RayPt) (σ : ℝ) :=
  ∃ T : ℝ, 1 ≤ T ∧
    gentleStep g (σ*T) z (gain g (σ*T) z ^ μ) ∧
    ∀ t ∈ Icc 0 T, Paid g μ (σ*t) z K

section
variable {g : Met} {z : RayPt}

private theorem chain (w : Wild g) (hz : z ∈ rays) (s t : ℝ) (v) :
    tangent g (s+t) z v =
      tangent g t (rayFlow g s z) (tangent g s z v) := by
  have d := (w.fdiff (w.flows hz s).2 t).hasFDerivAt.comp _ (w.fdiff hz s).hasFDerivAt
  have e : rayFlow g (s+t) =ᶠ[𝓝 z] rayFlow g t ∘ rayFlow g s := by
    filter_upwards [open_rays.mem_nhds hz] with y h
    exact w.add h s t
  exact DFunLike.congr_fun ((d.congr_of_eventuallyEq e).fderiv) v

private theorem extend (w : Wild g) (hz : z ∈ rays) {C μ s t : ℝ} (p : 0 ≤ C)
    (h : gentleStep g s z (gain g s z ^ μ))
    (b : Paid g μ t (rayFlow g s z) C) :
    Paid g μ (s+t) z C := by
  have y := (w.flows hz s).2
  have m := gain_pos w hz s
  have n := gain_pos w y t
  have e : gain g (s+t) z = gain g t (rayFlow g s z) * gain g s z := by
    unfold gain
    rw [w.add hz, div_mul_div_cancel₀ (len_ne_zero.mpr y.1)]
  rw [Paid, e, Real.mul_rpow n.le m.le, ← mul_assoc]
  unfold gentleStep
  dsimp only
  rw [w.add hz]
  have a : 0 ≤ gain g s z ^ μ := by positivity
  have c : 0 ≤ C * gain g t (rayFlow g s z) ^ μ := by positivity
  obtain ⟨f, l⟩ := pair_mul a c ⟨h.1, h.2.1⟩ ⟨b.1, b.2.1⟩
  refine ⟨f, l, fun v => ?_⟩
  have ch := chain w hz s t v
  unfold tangent at ch
  rw [ch]
  exact pair_mul a c (h.2.2 v) (b.2.2 _)

private theorem pay (w : Wild g) {C μ : ℝ} (p : 0 ≤ C)
    (block : ∀ z ∈ rays, ∀ σ : ℝ, |σ| = 1 → 0 ≤ σ * z.1 0 → Offer g μ C z σ)
    (z) (hz : z ∈ rays) (t) (ht : 0 ≤ t*z.1 0) : Paid g μ t z C := by
  obtain ⟨σ, hs, hx, e⟩ := face ht
  suffices ∀ (n : ℕ) z, z ∈ rays → 0 ≤ σ * z.1 0 → ∀ r : ℝ, 0 ≤ r → r < n → Paid g μ (σ*r) z C by
    obtain ⟨n, l⟩ := exists_nat_gt |t|
    rw [← e]
    exact this n z hz hx _ (abs_nonneg _) l
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ a b
    rw [Nat.cast_zero] at b
    exact (b.not_ge a).elim
  | succ n ih =>
    intro z hz hx r hr lt
    obtain ⟨s, lo, h, short⟩ := block z hz σ hs hx
    rcases le_total r s with rs | rs
    · exact short r ⟨hr, rs⟩
    rw [show σ*r = σ*s + σ*(r-s) by ring]
    push_cast at lt
    exact extend w hz p h (ih (rayFlow g (σ*s) z) (w.flows hz (σ*s)).2
      (outgoing w hz hs hx (zero_lt_one.trans_le lo).le) _ (sub_nonneg.mpr rs)
      (by linarith only [lt, lo]))

private theorem long_block {ν σ : ℝ} (w : Wild g) (h : Gentle g ν)
    (hz : z ∈ rays) (hs : |σ| = 1) (hx : 0 ≤ σ * z.1 0) :
    ∃ T, 1 ≤ T ∧ ∃ B, gentleStep g (σ*T) z B ∧ B < gain g (σ*T) z ^ ν := by
  obtain ⟨K, k, μ, ⟨_, m⟩, h⟩ := h
  have p := zero_lt_one.trans_le k
  have m : μ < ν := m.trans_lt (sub_lt_self _ (one_div_pos.mpr p))
  have side (t) (ht : 0 ≤ t) : 0 ≤ σ*t*z.1 0 := by
    rw [mul_comm σ, mul_assoc]; exact mul_nonneg ht hx
  have large : Tendsto (fun t => gain g (σ*t) z) atTop atTop := by
    obtain ⟨C, c⟩ := wild_iff.mp w
    obtain ⟨L, s⟩ := speed C
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.const_mul_atTop
      (Real.exp_pos (-(L+1))))
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa [hs, abs_of_nonneg ht] using gain_bound (s _ c) w hz (side t ht)
  obtain ⟨T, a, lt⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop (sub_pos.mpr m)).comp large).eventually (eventually_gt_atTop K))).exists
  refine ⟨T, a, _, h _ hz _ (side T (zero_le_one.trans a)), ?_⟩
  have q := gain_pos w hz (σ*T)
  change K * gain g (σ*T) z ^ μ < _
  rw [← lt_div_iff₀ (Real.rpow_pos_of_pos q μ), ← Real.rpow_sub q]
  exact lt

end

/-- Pick an offer in a gentle limit and transfer it: the whole block
with a strict margin, shorter steps with any unlimited prefactor. -/
private theorem offer_lim {ν σ₀ : ℝ} {σ K μ : ℋ ℝ} {z : ℋ RayPt} {z₀ : RayPt}
    (w : Wild g₀) (h : Gentle g₀ ν) (f : Frost 2 g g₀)
    (hk : Follows K atTop) (hm : Cv μ ν)
    (c : Cv z z₀) (cs : Cv σ σ₀)
    (hz : z₀ ∈ rays) (hs : |σ₀| = 1) (hx : 0 ≤ σ₀ * z₀.1 0) :
    Ev (Offer g μ K z σ) := by
  obtain ⟨T, lo, B, cost, slack⟩ := long_block w h hz hs hx
  have l := step w f (cs.mul_const T) c hz
  have block := l.up (l.cvgain.rpow hm (.inl l.pos.ne')) slack cost
  suffices Ev (∀ t ∈ Icc 0 T, Paid g μ (σ*t) z K) by
    evt [block, this]
    exact ⟨T, lo, block, this⟩
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  obtain ⟨t₀, mem, ct⟩ := exists_cv_mem isCompact_Icc ht
  have l := step w f (cs.mul ct) c hz
  have big : Follows (K * gain g (σ*t) z ^ μ) atTop :=
    hk.atTop_mul_pos (Real.rpow_pos_of_pos l.pos _) (l.cvgain.rpow hm (.inl l.pos.ne'))
  obtain ⟨D, d⟩ : ∃ D, gentleStep g₀ (σ₀*t₀) z₀ D := by
    obtain ⟨_, _, _, _, b⟩ := h
    exact ⟨_, b z₀ hz _ (by rw [mul_comm σ₀, mul_assoc]; exact mul_nonneg mem.1 hx)⟩
  evt [l.up cv_const (lt_add_one D) d, big.ev (eventually_ge_atTop (D+1))] with cost le
  exact cost.weaken le

private theorem offer_resize {g : Met} (w : Wild g) {a b μ σ K : ℝ} {z}
    (ha : 0 < a) (hb : 0 < b) (hz : z ∈ rays)
    (h : Offer (Gear.scale a g) μ K z σ) :
    Offer g μ K (resize a b z) σ := by
  simpa only [Offer, Paid, step_resize w ha hb hz, gain_resize w ha hb hz]

private theorem zoom {z : ℋ RayPt} (hz : Ev (z ∈ rays)) :
    ∃ (i : ℋ ℤ) (b : ℋ ℝ) (y : ℋ RayPt) (y₀ : RayPt), Cv y y₀ ∧ y₀ ∈ rays ∧
      Ev (0 < b ∧ z = resize (2^i) b y ∧ y ∈ rays) := by
  obtain ⟨i, x, n, c⟩ := Annulus.probe one_lt_two (hz.mono fun h => h.1)
  obtain ⟨j, p, m, d⟩ := Annulus.probe one_lt_two (hz.mono fun h => h.2)
  refine ⟨i, 2^j, _, (x, p), c.prodMk_nhds d, ⟨n, m⟩, ?_⟩
  evt [c.eventually_ne n, d.eventually_ne m] with x0 p0
  refine ⟨by positivity, Prod.ext ?_ ?_, x0, p0⟩
  · exact (smul_inv_smul₀ (by positivity : (2 : ℝ)^i ≠ 0) _).symm
  · exact (smul_inv_smul₀ (by positivity : (2 : ℝ)^j ≠ 0) _).symm

private theorem offer {ν : ℝ} {K μ : ℋ ℝ}
    (hk : Follows K atTop) (hm : Cv μ ν)
    (hn : 20 ≤ n) (h : Scope 2 (Gentle · ν) k (n+1) g)
    {z : ℋ RayPt} (hz : Ev (z ∈ rays)) {σ : ℋ ℝ}
    (hs : Ev (|σ| = 1)) (hx : Ev (0 ≤ σ * z.1 0)) :
    Ev (Offer g μ K z σ) := by
  obtain ⟨i, b, y, Y, c, r, e⟩ := zoom hz
  have p : Ev (0 < (2 : ℝ)^i) := by evt []; positivity
  have a := h.base.lower (sixth hn)
  have a' := a.scale p
  obtain ⟨m, f, _, g0⟩ := h.view i
  have w := a'.wild_lim le_rfl f
  obtain ⟨s, _, cs⟩ := exists_cv_mem isCompact_Icc (hs.mono fun h => abs_le.mp h.le)
  have sn : |s| = 1 := isClosed_eq continuous_abs continuous_const |>.mem_of_tendsto cs hs
  have out : 0 ≤ s * Y.1 0 := by
    have l : Continuous (fun y : RayPt => y.1 0) := by fun_prop
    apply ge_of_tendsto (cs.mul ((l.tendsto _).comp c))
    change Ev (0 ≤ σ * y.1 0)
    evt [e, p, hx]
    rwa [e.2.1, side_resize p] at hx
  have offer := offer_lim w g0 f hk hm c cs r sn out
  obtain ⟨_, a⟩ := a
  evt [offer, a, e, p]
  rw [e.2.1]
  exact offer_resize (a.wild le_rfl) p e.1 e.2.2 offer

private theorem room_scope (hn : 20 ≤ n)
    (h : Scope 2 (Gentle · (rate n)) k (n+1) g) : Roomy n k g := by
  suffices ∃ K : ℝ, Ev (GentleBound g (rate n) K) from
    this.elim fun _ => room_intro h.base
  refine spill fun K hk => ?_
  let μ : ℋ ℝ := rate n - 1/K
  have hm : Cv μ (rate n) := (sub_zero (rate n)) ▸ (tiny hk).const_sub (rate n)
  have o : Ev (∀ z ∈ rays, ∀ σ : ℝ, |σ| = 1 → 0 ≤ σ * z.1 0 → Offer g μ K z σ) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hz =>
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hs =>
        Ev.imp_iff.mpr (offer hk hm hn h hz hs)
  have v : 0 < rate n := by unfold rate; positivity
  obtain ⟨_, b⟩ := h.base
  evt [b, o, hk.ev (eventually_ge_atTop 1), hm.ev (le_mem_nhds v)] with b o p m
  exact ⟨p, μ, ⟨m, le_rfl⟩, pay (b.wild (sixth hn)) (zero_le_one.trans p) o⟩

-- end internal

/-- Gentleness along a slow cycle (for transport solvability later). -/
theorem Roomy.of_strip (hn : 20 ≤ n)
    (hk : Ev (0 < k))
    (hg : Ev (Gear.Has k (n+1) g)) (hsy : Ev g.Symm)
    (hl : ∀ i : ℋ ℤ, ∃ g₀ : Met,
      Gear.Has 1 (n+1) g₀ ∧ Temp g₀ ∧ Gentle g₀ (rate n) ∧
      Gear.StripLim (n+1) (Gear.scale (2^i) g) g₀) :
    Roomy n k g := /-impl-/
  room_scope hn (Scope.strip (by push_cast; linarith only [sixth hn]) hk hg hsy hl)

theorem Roomy.stable (hg : Roomy n k g) (hn : 20 ≤ n)
    (hsy : Ev g'.Symm)
    (hd : Gear.Uo k (n+1) (g'-g) 1) :
    Roomy n k g' := /-impl-/ by
  have e : (4 : ℕ) / (2 : ℝ) + (2 : ℕ) < n+1 := by push_cast; linarith only [sixth hn]
  exact room_scope hn ((scope_intro (P := (Gentle · (rate n))) hg.based e
    (fun a p _ f => (hg.scale hn p).gentle_lim hn f)).move e hsy hd)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
