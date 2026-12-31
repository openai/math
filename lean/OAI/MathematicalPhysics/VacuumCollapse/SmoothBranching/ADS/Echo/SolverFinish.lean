module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverEmpty
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# The periodic fill theorem

First construct the nonlinear and tangent solvers. Then prove
drive and kernel results; conclude SolverTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Nonlinear and tangent fill

Both for nonlinear solve and for forced tangent solve, we use a
contraction on loads (source and momentum):
* Given a load, solve the empty linear problem for it (`repair`).
* Use the result to produce an ansatz at speed; this includes
  snapping, so we have clean FG jets exactly.
* Compute the corresponding load at speed, minus the one at empty.
* Our fixed point iteration is to subtract this difference from
  the target load. This is contracting by Taylor.
* At the fixed point we have solved, up to exactly the discrepancy
  in the empty linear problem. This is controlled by a divergence
  error. Bianchi now closes the estimate, so in particular when
  targeting zero or compatible source we solve exactly.

ADS qecho.
-/

section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {F : Family X} {P Q : Plan} {k w z : ℝ}
variable {r : Phase → Phase → Prop}

/-! ### Contraction principle -/

open Filter

def reap (u : ℕ → Cargo) : Cargo :=
  (fun θ x => harvest (fun n => (u n).1 θ x), harvestW (fun n => (u n).2))

theorem match_reap {u v} (h : ∀ n, MatchC r (u n) (v n)) :
    MatchC r (reap u) (reap v) :=
  ⟨fun _ _ e _ hx => congrArg harvest (funext fun n => (h n).1 e hx),
    fun _ _ e => funext fun x => congrArg harvest (funext fun n => congrFun ((h n).2 e) x)⟩

theorem ready_lim {f : ℕ → LabTen} {g} (m : ∀ n, ReadyF (f n))
    (l : ∀ θ, ∀ x ∈ kTube, LimZ atTop (fun n => f n θ x) (g θ x)) :
    ReadyF g where
  symm θ x hx := symm_lim (l θ x hx) (fun n => (m n).symm θ x hx)
  deck θ t v hx := lim_eq (l _ _ (by rw [← Bounce.tick_pos]; exact Bounce.tick.pos_tube hx))
    (l _ _ hx) (fun n => (m n).deck θ t v hx)
  invt θ t v hx := lim_eq (l _ _ (Bounce.neg_tube hx))
    ((l _ _ hx).linear (IsLinearMap.mk' (fun A => mirDisk * A * mirDisk)
      ⟨fun _ _ => by simp [mul_add, add_mul], fun _ _ => by simp⟩))
    (fun n => (m n).invt θ t v hx)

section

variable [PhasePaletteTheory]

theorem Family.Load.reaped {u : X → ℕ → Cargo} (h : ∀ n, F.Load w (fun a => u a n))
    (d : F.Valid) (e : ∀ a ∈ F.dom, ∀ n : ℕ, PriceC (w+n) (u a (n+1) - u a n)) :
    F.Load w (fun a => reap (u a)) ∧
      ∀ a ∈ F.dom, ∀ n : ℕ, PriceC (w+n) (u a n - reap (u a)) := by
  have b a (ha : a ∈ F.dom) θ x (hx : x ∈ kThick (2*F.k) kTube) :
      Ripe w (fun n => (u a n).1 θ x) :=
    fun n => (((h _).sub (h _)).eval a ha).source.bulk.price_thick
      (d.plan a ha) (e a ha n).1 θ x hx
  have p a (ha : a ∈ F.dom) θ x : Ripe w (fun n => (u a n).2 θ x) :=
    fun n => (e a ha n).2 θ x
  refine ⟨⟨⟨?_, ?_⟩, Signal.harvest (fun n => (h n).signal) d p⟩, ?_⟩
  · exact fun a ha => ready_lim (fun n => (h n).source.ready a ha)
      (fun _ _ hx => (b a ha _ _ (subset_kThick hx)).convs.limZ)
  · exact Bulk.limit d fun v =>
      let ⟨n, j⟩ := plenty w v
      ⟨_, (h n).source.bulk, fun a ha θ x hx => ((b a ha θ x hx).error n).mono j⟩
  · exact fun a ha n => ⟨fun θ x hx => (b a ha θ x (subset_kThick hx)).error n,
      fun θ x => (p a ha θ x).error n⟩

def casts (B : Cargo → Cargo) (target : Cargo) : ℕ → Cargo
  | 0 => 0
  | n+1 => target - B (casts B target n)

def land (B : Cargo → Cargo) (target : Cargo) := reap (casts B target)

/-- The feedback term in the iteration improves price by one. -/
def Family.Feeds (F : Family X) (w : ℝ) (B : X → Cargo → Cargo) : Prop :=
  ∀ ⦃u⦄, F.Load w u → F.Load (w+1) (fun a => B a (u a))

theorem Family.Feeds.iter {B t} (h : F.Feeds w B) (s : F.Load w t) (n) :
    F.Load w (fun a => casts (B a) (t a) n) := by
  induction n with
  | zero => exact .zero
  | succ n i => exact s.sub ((h i).mono (by linarith only))

namespace Plan

structure Floats (P : Plan) (k w : ℝ) (B : Cargo → Cargo) : Prop where
  valid : P.Valid k
  single : (Family.singleton P k).Feeds w (fun _ => B)
  reel (q) : (P.reel k q).Feeds w (fun _ => B)

namespace Floats

variable {B : Cargo → Cargo} {t : Cargo}
variable (h : P.Floats k w B) (s : P.Load k w t)
include h s

theorem iter (n) : P.Load k w (casts B t n) :=
  (h.single.iter s.single n).eval () (Set.mem_univ _)

theorem sync {B' t' l} (j : Q.Floats l z B') (a : Q.Load l z t')
    (e : MatchC r t t')
    (p : ∀ {u v}, P.Load k w u → Q.Load l z v → MatchC r u v → MatchC r (B u) (B' v)) :
    MatchC r (land B t) (land B' t') := by
  refine match_reap ?_
  intro n
  induction n with
  | zero => exact .zero
  | succ n i => exact e.sub (p (h.iter s n) (j.iter a n) i)

variable [Box.StepTheory] [ArcTheory]

/-- Since we know the improvement for arcs, we have a contraction. -/
theorem contracts {v} (b : P.Load k w v) (e : PriceC z (t-v)) :
    PriceC (z+1) (B t - B v) := by
  rw [← add_sub_cancel w z] at e
  have i := h.reel (z-w) (u := chord t v)
    ⟨s.source.chord b.source h.valid e.1, s.signal.chord b.signal h.valid e.2⟩
  have c : PriceC (w+1+(z-w)) (B (chord t v 1) - B (chord t v 0)) :=
    ⟨i.source.bulk.lip, i.signal.face.lip⟩
  rw [chord_one, chord_zero] at c
  exact c.mono (by linarith only)

theorem gain (n : ℕ) : PriceC (w+n) (casts B t (n+1) - casts B t n) := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]
            exact (h.iter s 1).price.sub (h.iter s 0).price
  | succ n i =>
    rw [casts]
    conv => rhs; rhs; rw [casts]
    rw [sub_sub_sub_cancel_left, Nat.cast_succ, ← add_assoc]
    exact (h.contracts (h.iter s _) (h.iter s _) i).sub_symm

theorem lands : P.Load k w (land B t) ∧ SameC (t - B (land B t)) (land B t) := by
  obtain ⟨a, b⟩ := Family.Load.reaped (u := fun _ => casts B t) (h.single.iter s.single)
    (Family.valid_singleton.mpr h.valid) (fun _ _ => h.gain s)
  have c := b () (Set.mem_univ _)
  have j := a.eval () (Set.mem_univ _)
  refine ⟨j, PriceC.same fun z => ?_⟩
  obtain ⟨n, l⟩ := plenty w z
  refine PriceC.sub_trans ?_ ((c (n+1)).mono (by push_cast; linarith only [l]))
  rw [casts, sub_sub_sub_cancel_left]
  exact (h.contracts (h.iter s n) j (c n)).mono (by linarith only [l])

end Floats
end Plan

variable [Box.StepTheory] [ArcTheory]

theorem Family.Feeds.lands {B t} (h : F.Feeds w B) (d : F.Valid)
    (j : ∀ a ∈ F.dom, (F.plan a).Floats F.k w (B a)) (s : F.Load w t) :
    F.Load w (fun a => land (B a) (t a)) :=
  (Load.reaped (u := fun a => casts (B a) (t a)) (h.iter s) d
    (fun a ha => (j a ha).gain (s.eval a ha))).1

end

/-! ### Closing by Bianchi -/

namespace Plan

variable {σ : Speed} {g u v : LabTen}

theorem Valid.cold (d : P.Valid k) : P.Cool k 0 := ⟨d, Price.zero⟩

theorem Run.slow (d : P.Run k σ) : Price (Echo.toll k) σ :=
  d.speed.mono (by unfold reserve; linarith only [d.valid.toll_pos])

variable [LinearTheory]

theorem Cool.vac (d : P.Cool k σ) : Vac σ (bgT σ) :=
  ⟨d.bg_clean, fun θ x hx => bg_res d.pos θ x (Trim.shell_full.symm ▸ hx)⟩

theorem Bulk.div_sub (h : P.Bulk k u) (j : P.Bulk k v) (ν) (g) :
    SameT (divB ν g (u-v)) (divB ν g u - divB ν g v) :=
  fun _ _ hx => (divB_linear _ _ _ hx).sub h.smoothT j.smoothT

theorem Bulk.div_defect (h : P.Bulk k u) (j : P.Bulk k v) {ν}
    (c : SameT (divB ν g u) 0) :
    SameT (divB ν g (u-v)) (-divB ν g v) := by
  rw [← zero_sub]
  exact (h.div_sub j _ _).trans (c.sub (SameT.refl _))

variable [PhasePaletteTheory] [PaletteTheory] [ArcTheory] [KmanTheory]

theorem Bulk.stillD (h : P.Bulk k u) (j : P.Bulk k v) (d : P.Valid k) (e : SameT u v) :
    SameT (stillD u) (stillD v) := by
  refine PriceT.same fun w => ?_
  rw [← add_sub_cancel_right w (toll k)]
  exact ((d.cold.bg _).divB_price ⟨d, Price.zero⟩ (h.sub j)
    (PriceT.zero.congr fun θ x hx => (sub_eq_zero.mpr (e θ x hx)).symm)).congr (h.div_sub j _ _)

omit [LinearTheory] [ArcTheory] in
theorem Metric.from_empty
    (m : P.Metric k σ (toll k) g) (d : P.Run k σ) : PriceT (toll k) (g - bgT 0) := by
  rw [funext bg_plain]
  exact (m.single.perturb d.single.valid (.const d.slow) d.valid.toll_pos.le).price
    () (Set.mem_univ _)

variable [Box.StepTheory]

/-- Absorbing the compatibility defect. -/
theorem Source.close
    (a : P.Source k w u) (m : P.Metric k σ (toll k) g) (d : P.Run k σ)
    (h : ∀ z, PriceT z (stillD u) → PriceT (z - 1008*k) u)
    (i : PriceT z (divB σ.ν g u)) : PriceT (z - toll k) u := by
  have l := echo_floor.trans d.valid.lower
  have n : k ≤ toll k := by unfold toll; linarith only [l]
  have step (p) (b : PriceT p u) : PriceT (min (z-1008*k) (p+1)) u := by
    rw [← add_sub_cancel_right (min _ _) (1008*k)]
    refine h _ ?_
    have e := (m.mono n).divB_joint (d.valid.cold.bg _) d.valid d.cool.speed Price.zero
      (by rw [sub_zero]; exact d.slow) (m.from_empty d) a.bulk b
    rw [← sub_add_cancel (stillD u) (divB σ.ν g u)]
    exact (e.sub_symm.mono (by unfold toll; linarith only [l, min_le_right (z-1008*k) (p+1)])).add
      (i.mono (by linarith only [min_le_left (z-1008*k) (p+1)]))
  have iter (r : ℕ) : PriceT (min (z-1008*k) (w+r)) u := by
    induction r with
    | zero => rw [Nat.cast_zero, add_zero]; exact a.price.mono (min_le_right ..)
    | succ r b =>
      rw [Nat.cast_succ, ← add_assoc]
      apply (step _ b).mono
      rw [← min_add_add_right]
      exact le_min (min_le_left ..) (min_le_min (by linarith only) le_rfl)
  obtain ⟨r, hr⟩ := plenty w (z-toll k)
  exact (iter r).mono (le_min (by unfold toll; linarith only [l]) hr)

end Plan

theorem Vac.lin_compat [DetuneTheory] {σ : Speed} {g u : LabTen}
    (c : Vac σ g) (a : FitG σ 0 g) (b : FitH σ 0 u) (h : CleanVar σ.ν g u) :
    SameT (divB σ.ν g (linRes σ.ν g u)) 0 :=
  fun θ x hx => DetuneTheory.div_linRes a b c.clean h θ x
    (Trim.shell_full.symm ▸ hx) (c.res θ x hx)

/-- Target attained modulo the compatibility condition. -/
structure Reached (k : ℝ) (σ : Speed) (g : LabTen) (t a : Cargo) : Prop where
  wall : a.2 = t.2
  cost {v} : PriceT v (divB σ.ν g t.1) → PriceT (v - toll k) (a.1 - t.1)

variable [EmptyTheory]

theorem Plan.Load.repair {c} (b : P.Load k w c) (d : P.Valid k) :
    P.Variation k 0 (w-20000*k) (repair P.s c) :=
  (EmptyTheory.works (Family.valid_singleton.mpr d) b.single).eval () (Set.mem_univ _)

def baseline (s : Strip) (q : Cargo) := dReadout 0 (bgT 0) (repair s q)

section

variable [LinearTheory] [PhasePaletteTheory] [PaletteTheory] [ArcTheory] [KmanTheory]
  [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory]

theorem Family.Load.baseline {c} (h : F.Load w c) (d : F.Valid) :
    F.Load (w - 20000*F.k - 12*F.k) (fun a => baseline (F.strip a) (c a)) :=
  (d.cold.bg _).dReadout d.cold (fun a ha => (d.plan a ha).cold.bg_clean)
    (EmptyTheory.works d h)
    (fun a ha => (EmptyTheory.laws (d.plan a ha) (h.eval a ha)).clean)

variable [Box.StepTheory]

theorem Plan.Load.reached {q t a σ g}
    (h : P.Load k w q) (d : P.Run k σ)
    (m : P.Metric k σ (toll k) g)
    (l : P.Load k w t) (o : P.Load k z a)
    (i : SameC (t - (a - baseline P.s q)) q)
    (c : SameT (divB σ.ν g a.1) 0) : Reached k σ g t a := by
  have j := (SameC.of_eq (Eq.refl (baseline P.s q))).sub i
  rw [sub_sub_eq_add_sub, add_sub_cancel] at j
  have b := ((h.single.baseline d.single.valid).eval () (Set.mem_univ _)).source.bulk
  have r := EmptyTheory.laws d.valid h
  refine ⟨sub_eq_zero.mp (j.2.trans (sub_eq_zero.mpr r.mom)), fun e => ?_⟩
  have u := o.source.bulk
  have v := l.source.bulk
  refine ((o.source.mono (min_le_left z w)).sub (l.source.mono (min_le_right z w))).close m d ?_
    (e.neg.congr (u.div_defect v c).symm)
  intro x f
  have s := d.valid.cold
  have p : SameT (stillD (baseline P.s q).1) 0 :=
    s.vac.lin_compat (s.bg 0).ready.toFitG (h.repair d.valid).ready.toFitH r.clean
  have y := b.div_defect h.source.bulk p
  have n := (u.sub v).stillD (b.sub h.source.bulk) d.valid j.1
  have a := (f.congr (n.trans y)).neg
  rw [neg_neg] at a
  exact (r.price a).congr j.1.symm

end

omit [EmptyTheory] in
theorem Plan.Run.reel {σ} (d : P.Run k σ) (q) :
    (P.reel k q).Run (fun _ => σ) := ⟨d.valid.reel q, .const d.speed⟩

variable {l : ℝ}

def trial (s : Strip) (σ : Speed) (q : Cargo) := pullT σ (repair s q)

theorem MatchC.repair {σ τ s t a b} (e : MatchC r a b) (j : Relation σ τ r) (i : s = t) :
    MatchT r (repair s a) (repair t b) :=
  i ▸ EmptyTheory.sync j e

theorem MatchC.trial {σ τ s t a b} (e : MatchC r a b) (j : Relation σ τ r) (i : s = t) :
    MatchT r (trial s σ a) (trial t τ b) :=
  (e.repair j i).pull j

variable [LinearTheory]

omit [EmptyTheory] in
theorem Reached.zero {σ g p a} (h : Reached k σ g (0, p) a) :
    SameT a.1 0 := by
  refine PriceT.same fun v => ?_
  rw [← add_sub_cancel_right v (toll k)]
  exact h.cost (fun _ _ hx => ((divB_linear _ _ _ hx).zero).symm ▸ Price.zero)

theorem Plan.Load.base {c} (h : P.Load k w c) (d : P.Valid k) :
    (dReport P.s 0 (bgT 0) (EmptyTheory.repair P.s c)).1 = baseline P.s c := by
  rw [dReport, d.cold.snap_bg, dsnap_clean _ _ d.cold.bg_clean (EmptyTheory.laws d h).clean]
  rfl

variable [PhasePaletteTheory]

theorem MatchC.baseline [KShellTheory]
    {σ τ a b} (e : MatchC r a b) (j : Relation σ τ r) (i : P.s = Q.s)
    (d : P.Valid k) (d' : Q.Valid l)
    (h : P.Load k w a) (h' : Q.Load l z b) :
    MatchC r (baseline P.s a) (baseline Q.s b) := by
  have p : Relation 0 0 r :=
    ⟨rfl, rfl, j.nonempty, j.deck, fun v t => by simp; exact v⟩
  exact ((MatchT.bg p).duet (d.cold.bg 0).ready.toSmoothT
    (d'.cold.bg 0).ready.toSmoothT).dReadout
    ((e.repair j i).duet (h.repair d).ready.toSmoothT (h'.repair d').ready.toSmoothT) p

variable [PaletteTheory]

theorem Family.Load.trial {σ c} (h : F.Load w c) (d : F.Run σ) :
    F.Variation σ (w - 20000*F.k) (fun a => trial (F.strip a) (σ a) (c a)) :=
  (EmptyTheory.works d.valid h).pull d.valid d.cool.speed d.cool.cost

theorem Plan.Load.trial {σ c} (h : P.Load k w c) (d : P.Run k σ) :
    P.Variation k σ (w - 20000*k) (trial P.s σ c) :=
  (h.repair d.valid).pull d.cool

/-! ### Solving for given momentum -/

namespace Filling

def raw (s) (σ : Speed) (q) := bgT σ + trial s σ q

def field (s σ q) := snap s σ (raw s σ q)

def feedback (s σ q) := readout σ (field s σ q) - baseline s q

def wet (s σ p) := field s σ (land (feedback s σ) (0, p))

open Classical in
/-- Our final choice specifies exactly the background in the zero case,
so this special value holds even beyond the disk. -/
def fill (s σ p) := if p = 0 then bgT σ else wet s σ p

omit [LinearTheory] [PhasePaletteTheory] [PaletteTheory] in
theorem dry (s σ) : fill s σ 0 = bgT σ := ite_eq_left rfl

theorem raw_fam {σ c} (d : F.Run σ) (m : 2*toll F.k ≤ w) (h : F.Load w c) :
    F.Metric σ (w - 20000*F.k) (fun a => raw (F.strip a) (σ a) (c a)) :=
  (d.cool.bg _).add (h.trial d) d.cool.high (by unfold toll at m; linarith only [m, d.cool.cost])

theorem raw_plan {σ c} (d : P.Run k σ) (m : 2*toll k ≤ w) (h : P.Load k w c) :
    P.Metric k σ (w - 20000*k) (raw P.s σ c) :=
  (raw_fam d.single m h.single).eval () (Set.mem_univ _)

variable [ArcTheory] [KmanTheory] [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory]
    [Box.StepTheory] [WAction.Theory] [FG.Theory] [FG.FixTheory]

section
variable {σ : X → Speed} (d : F.Run σ) (m : 2*toll F.k ≤ w)
include d m

omit [DetuneTheory] in
theorem field_fam {c} (h : F.Load w c) :
    F.Metric σ (w - toll F.k) (fun a => field (F.strip a) (σ a) (c a)) :=
  ((raw_fam d m h).snap d.cool (by unfold toll at m; linarith only [m, d.cool.cost])).mono
    (by unfold toll; linarith only [d.cool.cost])

theorem output {c} (h : F.Load w c) :
    F.Load (w - 20000*F.k - 40*F.k)
      (fun a => readout (σ a) (field (F.strip a) (σ a) (c a))) :=
  (raw_fam d m h).report_load d.cool (by unfold toll at m; linarith only [m, d.cool.cost])

end

theorem price {σ c} (d : P.Run k σ) (m : 2*toll k ≤ w) (h : P.Load k w c) :
    PriceC (w+1) (feedback P.s σ c) := by
  have l := echo_floor.trans d.valid.lower
  have i := ((d.cool.bg _).replace_empty_sec d.cool (by unfold toll; linarith only [l])
    d.slow (h.repair d.valid) (by unfold toll at *; linarith only [l, m])).1
  simp only [Prod.fst_sub, h.base d.valid] at i
  have e : SameC (report P.s σ (bgT σ)).1 0 := by
    rw [report, d.cool.snap_bg]
    exact ⟨d.cool.vac.res, bg_mom d.pos⟩
  rw [feedback, ← sub_zero (readout σ _)]
  exact (i.mono (by unfold toll; linarith only [l])).congr
    (((SameC.of_eq rfl).sub e).sub (SameC.of_eq rfl))

theorem feeds {σ} (d : F.Run σ) (m : 2*toll F.k ≤ w) :
    F.Feeds w (fun a => feedback (F.strip a) (σ a)) :=
  fun _ h => ((output d m h).sub ((h.baseline d.valid).mono
    (by linarith only [d.cool.cost]))).reprice
    (fun a ha => price (d.eval a ha) m (h.eval a ha))

theorem floats {σ} (d : P.Run k σ) (m : 2*toll k ≤ w) :
    P.Floats k w (feedback P.s σ) :=
  ⟨d.valid, feeds d.single m, fun q => feeds (d.reel q) m⟩

theorem wet_fam {σ p} (d : F.Run σ) (m : 2*toll F.k ≤ w) (h : F.Signal w p) :
    F.Metric σ (w-toll F.k) (fun a => wet (F.strip a) (σ a) (p a)) :=
  field_fam d m ((feeds d m).lands d.valid (fun a ha => floats (d.eval a ha) m) ⟨.zero, h⟩)

theorem agree {σ} (d : P.Run k σ) (p θ x) (hx : x ∈ kThick (2*k) kTube) :
    wet P.s σ p θ x = fill P.s σ p θ x := by
  rw [fill]
  split
  · subst p
    refine eq_of_price fun w => ?_
    have h : P.Metric k σ (max (2*toll k) (w+toll k) - toll k) (wet P.s σ 0) :=
      (wet_fam d.single (le_max_left _ _) .zero).eval () (Set.mem_univ _)
    exact (h.bulk.price_thick d.valid h.price θ x hx).mono
      (le_sub_iff_add_le.mpr (le_max_right ..))
  · rfl

theorem works {σ p} (d : F.Run σ) (m : 2*toll F.k ≤ w) (h : F.Signal w p) :
    F.Metric σ (w-toll F.k) (fun a => fill (F.strip a) (σ a) (p a)) := by
  have i := wet_fam d m h
  refine ⟨?_, i.bulk.congr d.valid fun a ha θ x hx =>
    congrArg (· - _) (agree (d.eval a ha) (p a) θ x hx)⟩
  intro a ha
  rw [fill]
  split
  · exact (d.cool.bg 0).ready a ha
  · exact i.ready a ha

variable {σ τ : Speed} (d : P.Run k σ)
include d

omit [DetuneTheory] in
theorem field_plan {c} (h : P.Load k (2*toll k) c) :
    P.Metric k σ (toll k) (field P.s σ c) :=
  ((field_fam d.single le_rfl h.single).eval () (Set.mem_univ _)).mono
    (show toll k ≤ 2*toll k - toll k by linarith only)

theorem laws {p} (h : P.Signal k (2*toll k) p) :
    Vac σ (fill P.s σ p) ∧ mom σ (fill P.s σ p) = p := by
  rw [fill]
  split
  · subst p; exact ⟨d.cool.vac, bg_mom d.pos⟩
  have t : P.Load k (2*toll k) (0, p) := ⟨.zero, h⟩
  obtain ⟨i, j⟩ := (floats d le_rfl).lands t
  have m := field_plan d i
  have c := clean_snap d.valid.strip (raw_plan d le_rfl i).ready.toFitG d.cool.freq
  have a := i.reached d m t ((output d.single le_rfl i.single).eval () (Set.mem_univ _)) j
    (fun θ x hx => DetuneTheory.div_res m.ready.toFitG c θ x (Trim.shell_full.symm ▸ hx))
  exact ⟨⟨c, a.zero⟩, a.wall⟩

theorem sync [KShellTheory] {p p'} (d' : Q.Run l τ) (i : P.s = Q.s) (j : Relation σ τ r)
    (h : P.Signal k (2*toll k) p) (h' : Q.Signal l (2*toll l) p') (e : AgreeW r p p') :
    MatchT r (fill P.s σ p) (fill Q.s τ p') := by
  have field_match {u v} (a : P.Load k (2*toll k) u) (b : Q.Load l (2*toll l) v)
      (c : MatchC r u v) : MatchT r (field P.s σ u) (field Q.s τ v) :=
    (((MatchT.bg j).add (c.trial j i)).duet (raw_plan d le_rfl a).ready.toSmoothT
      (raw_plan d' le_rfl b).ready.toSmoothT).snap j i
  have f := floats d le_rfl
  have f' := floats d' le_rfl
  have a : P.Load k (2*toll k) (0, p) := ⟨.zero, h⟩
  have a' : Q.Load l (2*toll l) (0, p') := ⟨.zero, h'⟩
  intro θ φ u x hx
  rw [← agree d _ _ _ (subset_kThick hx), ← agree d' _ _ _ (subset_kThick hx)]
  exact field_match (f.lands a).1 (f'.lands a').1 (f.sync a f' a'
    ⟨fun _ _ _ _ _ => rfl, e⟩ fun b c m =>
      (((field_match b c m).duet (field_plan d b).ready.toSmoothT
        (field_plan d' c).ready.toSmoothT).readout j).sub
        (m.baseline j i d.valid d'.valid b c)) u hx

end Filling

/-! ### Solving for forced variations -/

namespace TangentFill

variable [ArcTheory] [KmanTheory] [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory]
    [Box.StepTheory] [WAction.Theory] [FG.Theory] [FG.FixTheory]

def field (s σ g q) := dsnap s σ g (trial s σ q)

def out (s σ g q) := dReadout σ (snap s σ g) (field s σ g q)

def feedback (s σ g q) := out s σ g q - baseline s q

def fill (s σ g t) := field s σ g (land (feedback s σ g) t)

section
variable {σ : X → Speed} {g c} (d : F.Run σ) (m : F.Metric σ (toll F.k) g)
    (h : F.Load w c)
include d m h

theorem field_fam :
    F.Variation σ (w-toll F.k) (fun a => field (F.strip a) (σ a) (g a) (c a)) :=
  ((m.mono (by unfold toll; linarith only [d.cool.cost])).dsnap d.cool (h.trial d)).mono
    (by unfold toll; linarith only [d.cool.cost])

theorem output :
    F.Load (w - 20000*F.k - 30*F.k) (fun a => out (F.strip a) (σ a) (g a) (c a)) :=
  ((m.mono (by unfold toll; linarith only [d.cool.cost])).dReport d.cool (h.trial d)).load

end

theorem price {σ g c} (d : P.Run k σ) (m : P.Metric k σ (toll k) g) (h : P.Load k w c) :
    PriceC (w+1) (feedback P.s σ g c) := by
  have l := echo_floor.trans d.valid.lower
  have i := (m.replace_empty d.cool (by unfold toll; linarith only [l])
    d.slow (h.repair d.valid)).1
  rw [Prod.fst_sub, h.base d.valid] at i
  exact i.mono (by unfold toll; linarith only [l])

theorem feeds {σ g} (d : F.Run σ) (m : F.Metric σ (toll F.k) g) (w) :
    F.Feeds w (fun a => feedback (F.strip a) (σ a) (g a)) :=
  fun _ h => ((output d m h).sub ((h.baseline d.valid).mono
    (by linarith only [d.cool.cost]))).reprice
    (fun a ha => price (d.eval a ha) (m.eval a ha) (h.eval a ha))

theorem floats {σ g} (d : P.Run k σ) (m : P.Metric k σ (toll k) g) (w) :
    P.Floats k w (feedback P.s σ g) :=
  ⟨d.valid, feeds d.single m.single _, fun q => feeds (d.reel q) (m.fixed _) _⟩

theorem works {σ g t} (d : F.Run σ) (m : F.Metric σ (toll F.k) g) (a : F.Load w t) :
    F.Variation σ (w-toll F.k) (fun x => fill (F.strip x) (σ x) (g x) (t x)) :=
  field_fam d m ((feeds d m _).lands d.valid
    (fun x hx => floats (d.eval x hx) (m.eval x hx) _) a)

variable {σ τ : Speed} {g g' : LabTen} (d : P.Run k σ) (m : P.Metric k σ (toll k) g)
include d m

theorem field_plan {c} (h : P.Load k w c) :
    P.Variation k σ (w-toll k) (field P.s σ g c) :=
  (field_fam d.single m.single h.single).eval () (Set.mem_univ _)

theorem laws {t} (c : Vac σ g) (a : P.Load k w t) :
    CleanVar σ.ν g (fill P.s σ g t) ∧ Reached k σ g t (dReadout σ g (fill P.s σ g t)) := by
  obtain ⟨h, i⟩ := (floats d m _).lands a
  let q := land (feedback P.s σ g) t
  have j : CleanVar σ.ν (snap P.s σ g) (field P.s σ g q) :=
    cleanVar_dsnap d.valid.strip m.ready.toFitG d.cool.freq (h.trial d).ready.toFitH
  rw [snap_clean _ _ c.clean] at j
  have e : dReadout σ g (fill P.s σ g t) = out P.s σ g q := by
    rw [out, snap_clean _ _ c.clean]; rfl
  refine ⟨j, e.symm ▸ h.reached d m a
    ((output d.single m.single h.single).eval () (Set.mem_univ _)) i ?_⟩
  rw [← e]
  exact c.lin_compat m.ready.toFitG (field_plan d m h).ready.toFitH j

theorem sync [KShellTheory] {t t'}
    (a : P.Load k w t) (d' : Q.Run l τ) (m' : Q.Metric l τ (toll l) g') (a' : Q.Load l z t')
    (i : P.s = Q.s) (j : Relation σ τ r) (g0 : MatchT r g g') (e : MatchC r t t') :
    MatchT r (fill P.s σ g t) (fill Q.s τ g' t') := by
  have n := g0.duet m.ready.toSmoothT m'.ready.toSmoothT
  have s := (n.snap j i).duet
    (m.snap d.cool (by unfold toll; linarith only [d.cool.cost])).ready.toSmoothT
    (m'.snap d'.cool (by unfold toll; linarith only [d'.cool.cost])).ready.toSmoothT
  have fm {c c'} (h : P.Load k w c) (h' : Q.Load l z c') (u : MatchC r c c') :
      MatchT r (field P.s σ g c) (field Q.s τ g' c') :=
    n.dsnap ((u.trial j i).duet (h.trial d).ready.toSmoothT (h'.trial d').ready.toSmoothT) j i
  have f := floats d m w
  have f' := floats d' m' z
  exact fm (f.lands a).1 (f'.lands a').1 (f.sync a f' a' e fun h h' u =>
    (s.dReadout ((fm h h' u).duet (field_plan d m h).ready.toSmoothT
      (field_plan d' m' h').ready.toSmoothT) j).sub (u.baseline j i d.valid d'.valid h h'))

end TangentFill

end

/-!
## Drive bound and kernel; conclusion of fill theorem

Our actual solvers already handle both nonlinear and forced tangent
equations. We now also need quantitative information about *all*
solutions, not just the ones constructed.

* For small vacuum perturbations we bound the drive by comparison
  with a linearized solution at zero speed.
* For kernel, we show a ghost (homogeneous Jacobi field with stationary
  momentum) is approximated strictly by an empty ghost, which in turn is
  empty pure gauge. Thus an actual gauge move improves the ghost. Iteration
  proves pure gauge.

Both comparisons work by pushing to empty, snapping the variation,
and subtracting a repair using the empty solver.

ADS qecho.
-/

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom]

namespace Plan

variable {P : Plan} {k w v : ℝ} {g h : LabTen} {σ : Speed}

/-! ### Two empty-background estimates -/

abbrev test (h) := dReadout 0 (bgT 0) h

structure Bench (P : Plan) (k w : ℝ) (h : LabTen) : Prop where
  var : P.Variation k 0 w h
  clean : CleanVar 0 (bgT 0) h

variable [LinearTheory]

abbrev calibrated (P : Plan) := dsnap P.s 0 (bgT 0)

theorem Valid.calibration (d : P.Valid k) (h) :
    (dReport P.s 0 (bgT 0) h).1 = test (P.calibrated h) := by
  rw [dReport, d.cold.snap_bg]

variable [PhasePaletteTheory] [PaletteTheory] [ArcTheory] [KmanTheory]
    [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory]

theorem Bench.load (i : P.Bench k w h) (d : P.Valid k) :
    P.Load k (w-12*k) (test h) :=
  ((d.cold.bg _).single.dReadout d.cold.single (fun _ _ => d.cold.bg_clean)
    i.var.single (fun _ _ => i.clean)).eval () (Set.mem_univ _)

variable [EmptyTheory]

namespace Bench

variable (i : P.Bench k w h) (d : P.Valid k)
include i d

/-- Approximating by an empty Jacobi field, also allowing a momentum correction. -/
theorem correct {p} (e : PriceT v (test h).1) (m : P.Signal k v p) (a : w ≤ v-20000*k) :
    ∃ j, P.Variation k 0 (v-20000*k) j ∧ P.Variation k 0 w (h-j) ∧
      Jacobi 0 (bgT 0) (h-j) ∧ (test (h-j)).2 = (test h).2 - p := by
  let q : Cargo := ((test h).1, p)
  have b : P.Load k v q := ⟨{ (i.load d).source with price := e }, m⟩
  have r := b.repair d
  have l := EmptyTheory.laws d b
  have u := i.var.ready.toFitH
  have y := r.ready.toFitH
  have bg := (d.cold.bg 0).ready.toFitG
  have t := dReadout_sub bg u y
  refine ⟨_, r, i.var.sub (r.mono a), ⟨i.clean.sub l.clean u y, ?_⟩, t.2.trans
    (congrArg (_ - ·) l.mom)⟩
  have s : SameT (stillD q.1) 0 := d.cold.vac.lin_compat bg u i.clean
  refine t.1.trans (PriceT.same fun z => ?_)
  rw [sub_zero, ← add_sub_cancel_right z (1008*k)]
  exact (l.price (PriceT.zero.congr s.symm)).sub_symm

theorem drive (e : PriceT v (test h).1) (a : w ≤ v-20000*k) :
    Price (v - 20000*k) (dDrive 0 h) := by
  obtain ⟨j, r, b, c, _⟩ := i.correct d e .zero a
  have t := EmptyTheory.drive d b c
  rw [dDrive_sub, sub_eq_zero] at t
  rw [t]
  have s := d.cold.single
  exact (r.single.dDrive s.valid s.speed s.cost).face.price () (Set.mem_univ _)

theorem gauge (e : PriceC v (test h)) (a : w ≤ v-20000*k) :
    ∃ Y, P.Gauge k (w-1006*k) Y ∧ PriceT (v-20000*k) (h - shift 0 (bgT 0) Y) := by
  obtain ⟨j, r, b, c, t⟩ := i.correct d e.1 { (i.load d).signal with price := e.2 } a
  obtain ⟨Y, y, u⟩ := EmptyTheory.kernel d ⟨b, c, t.trans (sub_self _)⟩
  have z : PriceT (v-20000*k) (h - (h-j)) := (sub_sub_cancel h j).symm ▸ r.price
  exact ⟨Y, y, z.congr ((SameT.refl _).sub u.symm)⟩

end Bench

/-! ### Using the estimates -/

variable [Box.StepTheory] [WAction.Theory] [FG.Theory] [FG.FixTheory]

omit [EmptyTheory] in
theorem Variation.bench (r : P.Variation k 0 w h) (d : P.Valid k) :
    P.Bench k (w-10*k) (P.calibrated h) := by
  have s := d.cold
  have e := cleanVar_dsnap d.strip (s.bg 0).ready.toFitG s.freq r.ready.toFitH
  rw [s.snap_bg] at e
  exact ⟨(s.bg _).dsnap s r, e⟩

theorem Metric.unforced (m : P.Metric k σ w g) (c : Vac σ g)
    (d : P.Run k σ) (hw : toll k ≤ w) (hs : Price w σ) :
    Price (2*w - toll k) (drive σ g) := by
  have l := d.cool.cost
  unfold toll at hw
  have a := m.diff.push d.cool
  have i := ((d.cool.bg w).replace_empty_sec d.cool (by linarith only [l, hw]) hs a le_rfl).1
  rw [pull_push d.pos, add_sub_cancel, Prod.fst_sub, Prod.fst_sub, d.valid.calibration,
    report, report, d.cool.snap_bg, snap_clean _ _ c.clean] at i
  let h := pushT σ (g - bgT σ)
  have b : PriceT (w+w-60*k) (test (P.calibrated h)).1 := by
    have z := i.1
    rw [← sub_zero (test (P.calibrated h)).1, ← sub_self (0 : LabTen)]
    exact z.sub_symm.congr ((SameT.refl _).sub (c.res.sub d.cool.vac.res))
  have e := (a.bench d.valid).drive d.valid b (by linarith only [l, hw])
  rw [calibrated, dDrive_dsnap d.valid.strip a.ready.toFitH, ← pull_dDrive d.pos,
    pull_push d.pos, ← drive_sub, bg_drive d.pos, sub_zero] at e
  exact e.mono (by unfold toll; linarith only [l])

theorem Ghost.step (i : P.Ghost k σ g w h)
    (m : P.Metric k σ (toll k) g) (c : Vac σ g) (d : P.Run k σ) :
    ∃ Y, P.Gauge k (w-toll k) Y ∧ PriceT (w+1) (h - shift σ.ν g Y) := by
  have l := echo_floor.trans d.valid.lower
  have b := i.var.push d.cool
  let t := P.calibrated (pushT σ h)
  obtain ⟨a, u⟩ := m.replace_empty d.cool (by unfold toll; linarith only [l]) d.slow b
  rw [pull_push d.pos, Prod.fst_sub, d.valid.calibration, dReport,
    snap_clean _ _ c.clean, dsnap_clean _ _ c.clean i.jac.clean] at a
  rw [pull_push d.pos, dReport, dsnap_clean _ _ c.clean i.jac.clean] at u
  have e : PriceC (w+toll k-50*k) (test t) := by
    rw [← sub_zero (test t)]
    exact a.sub_symm.congr ((SameC.of_eq rfl).sub ⟨i.jac.linRes, i.zero⟩)
  have v : PriceT (w+toll k-50*k) (h-t) := u.1
  obtain ⟨Y, y, r⟩ := (b.bench d.valid).gauge d.valid e (by unfold toll; linarith only [l])
  obtain ⟨m0, p⟩ := Family.bulk_singleton.mp (m.single.unit d.single.valid
    (.const d.high.price) d.valid.toll_pos.le)
  obtain ⟨m1, q⟩ := Family.bulk_singleton.mp
    ((d.valid.cold.bg 0).single.unit d.single.valid .zero le_rfl)
  have j := y.shift_lip d.valid d.cool.freq (show Price 0 (0 : Phase) from Price.zero)
    m0 m1 p q (by rw [sub_zero]; exact (Speed.price_iff.mp d.slow).2.2) (m.from_empty d)
  exact ⟨Y, y.mono (by unfold toll; linarith only [l]),
    ((v.mono (by unfold toll; linarith only [l])).sub_trans
      (r.mono (by unfold toll; linarith only [l]))).sub_trans
        (j.sub_symm.mono (by unfold toll; linarith only [l]))⟩

theorem Ghost.kernel (i : P.Ghost k σ g w h)
    (m : P.Metric k σ (toll k) g) (c : Vac σ g) (d : P.Run k σ)
    (vol : VolumeFact) :
    dDrive σ h = 0 ∧ ∃ Y, P.Gauge k (w-toll k) Y ∧ SameT (shift σ.ν g Y) h :=
  i.pure_gauge (m.mono d.valid.toll_pos.le) d c vol fun _ _ j => j.step m c d

end Plan

/-! ### The full theorem -/

theorem Plan.Run.twice {P : Plan} {k σ} (d : P.Run k σ) : toll k ≤ 2*toll k := by
  linarith only [d.valid.toll_pos]

variable [RingerTheory] [EmptyTheory]

@[instance_reducible]
def makeSolverOps : SolverOps where
  solve := Filling.fill
  jac s σ g f p := TangentFill.fill s σ g (f, p)
  deltaW := peal

attribute [local instance] makeSolverOps

variable [LinearTheory] [PhasePaletteTheory] [PaletteTheory] [ArcTheory] [KmanTheory]
    [DetuneTheory] [Cal.ZoomTheory] [Collar.Theory] [Box.StepTheory]
    [WAction.Theory] [FG.Theory] [FG.FixTheory]

theorem makeProtocol {X R : Type} [Reps X R] {F : Family X} {σ} (d : F.Run σ) :
    F.Protocol σ :=
  have c := d.cool
  have k := c.cost
  have six : 6*F.k ≤ toll F.k := by unfold toll; linarith only [k]
  have ten : 10*F.k ≤ toll F.k := by unfold toll; linarith only [k]
  {
    bg_bulk := (c.bg 0).unit d.valid (c.speed.mono k.le) le_rfl
    bg_metric := c.bg
    metric_add m h e := m.add h c.high e
    drive m := m.drive d.valid c.speed k
    dDrive h := h.dDrive d.valid c.speed k
    mom e m := (m.mom d.valid c.speed k (d.valid.toll_pos.trans_le e)).mono
      (by unfold toll; linarith only [k])
    dmom m h := (m.dmom d.valid c.speed k six h).mono (by linarith only [six])
    snap e m := (m.snap c (ten.trans e)).mono (by unfold toll; linarith only [k])
    dsnap m h := ((m.mono ten).dsnap c h).mono (by unfold toll; linarith only [k])
    res e m a := (m.res c (le_trans (by unfold toll; linarith only [k]) e) a).mono
      (by unfold toll; linarith only [k])
    linRes m a h b := ((m.mono (by linarith only [k, six])).linRes d.valid c.speed k a h b).mono
      (by unfold toll; linarith only [k])
    solve := Filling.works d
    jac m _ f p := TangentFill.works d (m.mono (by linarith only [d.valid.toll_pos])) ⟨f, p⟩
  }

theorem makeLaws {P : Plan} {k σ} (d : P.Run k σ) : P.Laws k σ :=
  have vol : VolumeFact := fun a => a.isVolumeAt
  have t := d.cool.taylor (show 60*k ≤ toll k by unfold toll; linarith only [d.cool.cost])
  {
    bg_vac := d.cool.vac
    bg_drive := bg_drive d.pos
    bg_mom := bg_mom d.pos
    solve_eqs := Filling.laws d
    solve_zero := Filling.dry ..
    jac_eqs {_ _ u v} m c f p :=
      let e := TangentFill.laws (t := (u, v)) d (m.mono d.twice) c ⟨f, p⟩
      ⟨e.1, e.2.wall⟩
    jac_price {_ _ u v _} m c f p :=
      (TangentFill.laws (t := (u, v)) d (m.mono d.twice) c ⟨f, p⟩).2.cost
    kernel m c h j e := Plan.Ghost.kernel ⟨h, j, e⟩ (m.mono d.twice) c d vol
    drive_vac_price e hs m c := m.unforced c d (d.twice.trans e) hs
    dDrive_bg e := by subst σ; exact EmptyTheory.drive d.valid
    snap_clean m := clean_snap d.valid.strip m.ready.toFitG d.cool.freq
    snap_drive m := drive_snap d.valid.strip m.ready.toFitG
    dsnap_clean m h := cleanVar_dsnap d.valid.strip m.ready.toFitG d.cool.freq h.ready.toFitH
    dsnap_drive _ h := dDrive_dsnap d.valid.strip h.ready.toFitH _
    snap_taylor :=
      ⟨fun a b e => (t.lip a b e).2.1, fun a b e h => (t.dlip a b e h).2.1,
        fun a b e h v w => (t.sec a b e h v w).2.1⟩
    mom_taylor :=
      ⟨fun a b e => (t.lip a b e).2.2, fun a b e h => (t.dlip a b e h).2.2,
        fun a b e h v w => (t.sec a b e h v w).2.2⟩
    snap_mom_taylor :=
      ⟨fun a b e => (t.lip a b e).1.2, fun a b e h => (t.dlip a b e h).1.2,
        fun a b e h v w => (t.sec a b e h v w).1.2⟩
    snap_res_taylor :=
      ⟨fun a b e => (t.lip a b e).1.1, fun a b e h => (t.dlip a b e h).1.1,
        fun a b e h v w => (t.sec a b e h v w).1.1⟩
  }

variable [SecNorm] [TuneTheory] [KShellTheory]
    [Hyp.ZoomAPI] [Ward.CurlbackTheory] [TT.KTheory]

theorem makeSolverTheory : SolverTheory where
  fam := makeProtocol
  laws := makeLaws
  fam_deltaW d h := (h.peal d).mono (by unfold toll; linarith only [echo_cost d.lower])
  deltaW_match d h _ := TuneTheory.pairing h d _
  sync d d' i j := {
    solve := Filling.sync d d' i j
    jac {_ _ u v _ _ u' v'} m _ f p m' _ f' p' g e w :=
      TangentFill.sync (t := (u, v)) (t' := (u', v')) d (m.mono d.twice) ⟨f, p⟩
        d' (m'.mono d'.twice) ⟨f', p'⟩ i j g ⟨e, w⟩
  }
  sync_deltaW d d' h h' e := by
    intro θ φ r
    have b := h.responds d θ
    rw [e r] at b
    exact b.unique (h'.responds d' φ)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Echo.makeSolverOps SmoothBranching.ADS.Echo.makeSolverTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
