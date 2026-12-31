module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Path
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI

/-!
# Weaving paths and overlap covers

Tools for paths and reachability during activation and waste placement;
then a construction of covers.

Build a `Receipt` from `Visa` conditions. For the first layer we exploit
the priority structure: on an overlap we can move along an orbit of one
slot in such a direction that the second slot cannot lose its apron.
For the second layer, the overlaps are already within a slot and its
orbit automatically serves both pens.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty

set_option autoImplicit false

noncomputable section

open Ultra ZoomCalc Canals D.Geo Set

variable [Zoom]

/-! ## Paths -/

public theorem Cruise.trail [StairTheory] {h a b : K} {f : K → KV 4}
    (q : Cruise h f a b) (p : h ∈ Ioc 0 1)
    {U : Set (KV 4)} {s t : K} (i : uIcc s t ⊆ Icc a b)
    (m : MapsTo f (uIcc s t) U) :
    Trail h U (f s) (f t) 1e5 := by
  obtain ⟨lift, L, Lp, span, lip, c, brief⟩ := q
  have side {x y} (g : uIcc x y ⊆ uIcc s t) (k : x ⊔ y ≤ c ∨ c ≤ x ⊓ y) :
      Trail h U (f x) (f y) 30000 := by
    have e := g.trans i
    refine StairTheory.trail p (by norm_num) Lp (lift.mono e)
      (m.mono_left g) (fun _ l _ r => lip _ (e r) _ (e l)) ?_ ?_
    · have ex := e left_mem_uIcc
      have ey := e right_mem_uIcc
      have xy : |y - x| ≤ b - a :=
        abs_sub_le_iff.mpr ⟨sub_le_sub ey.2 ex.1, sub_le_sub ex.2 ey.1⟩
      exact (mul_le_mul_of_nonneg_left xy Lp.le).trans (span.trans (by rw [map_ofNat]; norm_num))
    · have u : 1000 * K.sqrt (K.sqrt h) ≤
          K.real 30000 * K.sqrt (K.sqrt h) / 10 := by
        rw [map_ofNat]
        linarith only [K.sqrt_nonneg (K.sqrt h)]
      intro v l w r hv hw
      rcases le_total v w with d|d
      · rw [abs_of_nonneg (sub_nonneg.mpr d)]
        exact (brief _ (e l) _ (e r) d (k.imp r.2.trans (fun g => g.trans l.1)) hv hw).trans u
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr d)]
        exact (brief _ (e r) _ (e l) d (k.imp l.2.trans (fun g => g.trans r.1)) hw hv).trans u
  by_cases e : s ⊔ t ≤ c ∨ c ≤ s ⊓ t
  · exact (side (Subset.refl _) e).raise (by norm_num)
  push Not at e
  have ct : c ∈ uIcc s t := ⟨e.2.le, e.1.le⟩
  exact ((side (uIcc_subset_uIcc_left ct)
          ((le_total s c).imp (fun g => sup_le g le_rfl) (fun g => le_inf g le_rfl))).trans
    (side (uIcc_subset_uIcc_right ct)
      ((le_total t c).imp (sup_le le_rfl) (le_inf le_rfl)))).raise (by norm_num)

/-- We can reach the destination, following the marked lane if necessary. -/
@[expose] public def Ferry (h : K) (mark dest : Set (KV 4)) (x : KV 4) : Prop :=
  x ∈ dest ∨ ∃ f a b s t, Cruise h f a b ∧ s ∈ Icc a b ∧ t ∈ Icc a b ∧
    f s = x ∧ f t ∈ dest ∧ ∀ u ∈ uIcc s t, f u ∈ mark ∨ f u ∈ dest

public theorem Ferry.mono {h : K} {mark mark' dest dest' : Set (KV 4)} {x : KV 4}
    (f : Ferry h mark dest x) (m : mark ⊆ mark') (d : dest ⊆ dest') :
    Ferry h mark' dest' x := by
  rcases f with u|⟨_,_,_,_,_,c,s,t,e,r,p⟩
  · exact Or.inl (d u)
  · exact Or.inr ⟨_,_,_,_,_,c,s,t,e,d r,fun z h => (p z h).imp (fun h => m h) (fun h => d h)⟩

set_option genSizeOf false in
set_option genInjectivity false in
/-- A plan to travel in order of decreasing stage. -/
public structure Course where
  h : K
  dock : Set (KV 4)
  zone : ℕ → Set (KV 4)

namespace Course

variable (d : Course)

private def through : ℕ → Set (KV 4)
  | 0 => d.dock
  | i+1 => {x | Ferry d.h (d.zone i) (through i) x}

private theorem grows : Monotone d.through :=
  monotone_nat_of_le_succ <| fun i _ h => by
    rw [through]; exact Or.inl h

/-- Reach the dock from here in stages, starting at stage at most `i`. -/
public def reach (i : ℕ) : Set (KV 4) := d.through (i+1)

@[expose] public def before (i : ℕ) : Set (KV 4) :=
  {x | x ∈ d.dock ∨ ∃ j < i, x ∈ d.reach j}

private theorem before_eq (i : ℕ) : d.before i = d.through i := by
  ext x; constructor
  · rintro (g|⟨j,h,g⟩)
    · apply d.grows (Nat.zero_le i); rwa [through]
    · exact d.grows (Nat.succ_le_of_lt h) g
  · cases i with
    | zero => rw [through]; exact Or.inl
    | succ i => exact fun g => Or.inr ⟨i, Nat.lt_succ_self _, g⟩

public theorem reach_iff {i : ℕ} {x : KV 4} :
    x ∈ d.reach i ↔ Ferry d.h (d.zone i) (d.before i) x := by
  rw [reach, before_eq, through]
  rfl

/-- Reachability by a stage: via travel in the zone of this stage to the
region for earlier stages. -/
public theorem via {i : ℕ} {x : KV 4} :
    Ferry d.h (d.zone i) (d.before i) x → x ∈ d.reach i :=
  d.reach_iff.mpr

public theorem before_zero : d.before 0 = d.dock := by rw [before_eq, through]

public theorem before_succ (i : ℕ) : d.before (i+1) = d.reach i := d.before_eq _

public theorem promote {i : ℕ} {x : KV 4} (e : x ∈ d.before i) : x ∈ d.reach i :=
  d.via (.inl e)

public theorem before_mono : Monotone d.before := by
  rw [funext d.before_eq]; exact d.grows

public theorem reach_mono : Monotone d.reach :=
  fun _ _ h => d.grows (Nat.succ_le_succ h)

end Course

/-! ## Positive crossing -/

private theorem faces {x y s e : K} (h : x ∈ uIcc s e) (g : y ∈ uIcc x s) :
    x ∈ uIcc y e := by
  rcases le_total s e with l|l
  · rw [uIcc_of_le l] at h
    rw [uIcc_of_ge h.1] at g
    exact mem_uIcc_of_le g.2 h.2
  · rw [uIcc_of_ge l] at h
    rw [uIcc_of_le h.2] at g
    rw [uIcc_comm]
    exact mem_uIcc_of_le h.1 g.1

public theorem Inclines.prevent [SolveAPI.Basic] {live : K → Prop} {g : K → K}
    {c s e t : K} (i : Inclines live g c s e)
    (l : LiftsOn g (uIcc s e)) (a : c ≤ g s)
    (h : t ∈ uIcc s e) (m : ∀ u ∈ uIcc s t, live u) :
    c ≤ g t := by
  by_contra! r
  have sub : uIcc t s ⊆ uIcc s e := uIcc_subset_uIcc h left_mem_uIcc
  obtain ⟨u, hu, eq, z⟩ := SolveAPI.Basic.first_exit
    ((l.mono sub).sub (.const c)) (sub_nonpos.mpr r.le) (sub_nonneg.mpr a)
  rw [uIcc_comm] at m
  have p := sub_eq_zero.mp eq
  have tu : t ≠ u := fun tu => (tu ▸ r).ne p
  obtain ⟨v, hv, vg⟩ := i u (sub hu) (m _ hu) p t (faces h hu) tu
  rw [uIcc_comm] at hv
  exact vg.not_ge (sub_nonpos.mp (z _ hv))

/-! ## A small buffering calculus for marker bands -/

variable {R : Node → Node → Prop} {a : ℝ}

private def Buffer (R : Node → Node → Prop) (a : ℝ) (A B : Node → Prop) :=
  ∃ f : Node → K, Marker R f ∧
    (∀ x, A x → ∀ y ∈ disc a x, 0.8 ≤ f y) ∧
    ∀ x, 0.5 ≤ f x → B x

private theorem Buffer.fixed (p : Prop) :
    Buffer R a (fun _ => p) (fun _ => p) := by
  by_cases h : p
  · exact ⟨fun _ => 1, ⟨.const _, fun _ => rfl⟩,
      fun _ _ _ _ => by norm_num, fun _ _ => h⟩
  · exact ⟨fun _ => 0, ⟨.const _, fun _ => rfl⟩, fun _ g => (h g).elim,
      fun _ g => ((show (0:K) < 0.5 by norm_num).not_ge g).elim⟩

private theorem Buffer.and {A A' B B' : Node → Prop} (h : Buffer R a A B)
    (k : Buffer R a A' B') :
    Buffer R a (fun x => A x ∧ A' x) (fun x => B x ∧ B' x) :=
  let ⟨f, m, u, v⟩ := h
  let ⟨g, n, s, t⟩ := k
  ⟨fun x => min (f x) (g x),
    ⟨m.lifts.min n.lifts, fun e => congrArg₂ min (m.fixed e) (n.fixed e)⟩,
    fun x b y d => le_min (u x b.1 y d) (s x b.2 y d),
    fun x p => (le_min_iff.mp p).imp (v x) (t x)⟩

private theorem Buffer.all {ι : Type} {A B : ι → Node → Prop} (s : Finset ι)
    (h : ∀ i ∈ s, Buffer R a (A i) (B i)) :
    Buffer R a (fun x => ∀ i ∈ s, A i x) (fun x => ∀ i ∈ s, B i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    exact Buffer.fixed True
  | @insert i s _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (h i (Finset.mem_insert_self ..)).and
      (ih (fun j m => h j (Finset.mem_insert_of_mem m)))

private theorem Buffer.ramp {f : Node → K} (m : Marker R f) {l u : K} (lt : l < u)
    {A B : Node → Prop} (p : ∀ x, A x → ∀ y ∈ disc a x, u ≤ f y)
    (q : ∀ x, l < f x → B x) :
    Buffer R a A B := by
  have d := inv_pos.mpr (sub_pos.mpr lt)
  refine ⟨fun x => (f x - l) * (u - l)⁻¹,
    ⟨(m.lifts.sub (.const _)).mul (.const _), fun e => by rw [m.fixed e]⟩, ?_, ?_⟩
  · intro x h y g
    apply le_trans (by norm_num : (0.8:K) ≤ 1)
    beta_reduce
    rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr lt), one_mul]
    exact sub_le_sub (p _ h _ g) le_rfl
  · exact fun x h => q x (sub_pos.mp (pos_of_mul_pos_left
      ((show (0:K) < 0.5 by norm_num).trans_le h) d.le))

private theorem Durable.high {f : Node → K} (m : Durable R a f)
    {l u : ℝ} (hu : u ∈ Icc (0:ℝ) 8) (lt : l < u) :
    Buffer R a (fun x => AtLeast (f x) u) (fun x => AtLeast (f x) l) :=
  let ⟨_, lc, cu⟩ := exists_between lt
  .ramp m.toMarker (K.real_strictMono lc)
    (fun _ h _ d => m.stable hu d h _ cu)
    (fun _ h => AtLeast.of_le h.le)

private theorem Durable.low {f : Node → K} (m : Durable R a f)
    {l u : ℝ} (hl : l ∈ Icc (0:ℝ) 8) (lt : l < u) :
    Buffer R a (fun x => ¬ AtLeast (f x) l) (fun x => ¬ AtLeast (f x) u) := by
  obtain ⟨_, lc, cu⟩ := exists_between lt
  have n : Marker R (fun x => -f x) := ⟨m.lifts.neg, fun e => congrArg Neg.neg (m.fixed e)⟩
  refine .ramp n (neg_lt_neg (K.real_strictMono lc))
    (fun _ h _ d => neg_le_neg (le_of_not_gt fun g =>
      h (m.stable hl (mem_disc.mp d).sub_symm (AtLeast.of_le g.le)))) ?_
  exact fun _ h => AtLeast.not_of_lt (neg_lt_neg_iff.mp h).le cu

private def Escape (a : ℝ) (h : K) (stop : Set Node)
    (x : Node) (A B : Node → Prop) :=
  ∃ z : KV 4, (∀ y ∈ disc a (x.1, z), y ∈ stop) ∧
    Trail h {w | A (x.1,w) ∧ B (x.1,w)} x.2 z 1e5

private theorem Escape.symm {h : K} {stop : Set Node} {x : Node} {A B : Node → Prop}
    (e : Escape a h stop x A B) :
    Escape a h stop x B A :=
  let ⟨z, p, t⟩ := e
  ⟨z, p, t.mono (fun _ ab => And.symm ab)⟩

private theorem build {h : K} {stop demand : Set Node} {I : Type}
    {target : I → Set Node} {A B C D : I → Node → Prop}
    (badge : ∀ i, Buffer R a (A i) (B i))
    (apron : ∀ i, Buffer R a (C i) (D i))
    (thru : ∀ i x, D i x → x ∈ target i)
    (pair : ∀ i x, B i x → C i x)
    (cover : ∀ x ∈ demand, ∃ i, A i x)
    (paths : ∀ i j x, i ≠ j → B i x → B j x → Escape a h stop x (C i) (C j)) :
    ∃ b e, Openings R a h stop demand target b e := by
  choose b bm bs bw using badge
  choose e em es ew using apron
  refine ⟨b, e, bm, em, fun i x hx => thru _ _ (ew _ _ hx),
    fun i x hx => es _ _ (pair _ _ (bw _ _ hx)) x mem_disc_self, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, g⟩ := cover x hx
    exact ⟨i, bs i x g⟩
  · intro i j x ne _ hi hj
    obtain ⟨z, p, t⟩ := paths _ _ x ne (bw _ _ hi) (bw _ _ hj)
    exact ⟨z, p, t.mono (fun _ g _ d => ⟨es _ _ g.1 _ d, es _ _ g.2 _ d⟩)⟩

private theorem Buffer.guard {A B : Node → Prop} {p : Prop} (h : p → Buffer R a A B) :
    Buffer R a (fun x => p ∧ A x) (fun x => p ∧ B x) := by
  by_cases q : p
  · exact (Buffer.fixed p).and (h q)
  · simp only [q, false_and]
    exact Buffer.fixed False

/-! ## Score table -/

set_option genSizeOf false in
set_option genInjectivity false in
/-- Inputs for the overlap covers, for one step in rank. -/
public structure Table (P : Type) where
  R : Node → Node → Prop
  a : ℝ
  h : K
  prior : Node → K
  full : Node → K
  slots : Finset ℕ
  uses : ℕ → P → Prop
  retired : Set Node
  value : ℕ → Node → K
  apron : ℕ → Node → K
  gate : P → Node → K
  spans : P → Set (KV 4) → Node → Prop
  small : h ∈ Ioc 0 1
  keep : Durable R a prior
  released {x} : x ∈ retired → 9 ≤ prior x
  update {x} {v : ℝ} : v ∈ Ioo 0 1 →
    (AtLeast (full x) v ↔
      AtLeast (prior x) v ∨ ∃ i ∈ slots, AtLeast (value i x) v)
  apron_durable {i} : i ∈ slots → Durable R a (apron i)
  gate_durable {i p} : i ∈ slots → uses i p → Durable R a (gate p)
  valid (v : K) :
    Visa h slots uses {x | (v,x) ∈ retired}
      (fun i x => value i (v,x)) (fun i x => apron i (v,x))
      (fun p x => gate p (v,x)) (fun p V x => spans p V (v,x))

namespace Table

variable {P : Type} (T : Table P)

private theorem exact_lt {x : K} {t : ℝ} (h : ¬ AtLeast x t) :
    x < K.real t := lt_of_not_ge fun g => h (AtLeast.of_le g)

private theorem pos {x : K} {t : ℝ} (h : AtLeast x t) (p : 0 < t) : 0 < x :=
  map_zero K.real ▸ h.strict p

private theorem at_two {t : ℝ} (h : t ≤ 2) :
    AtLeast (2:K) t := map_ofNat K.real 2 ▸ AtLeast.real_iff.mpr h

private theorem at_one {t : ℝ} (h : t ≤ 1) :
    AtLeast (1:K) t := map_one K.real ▸ AtLeast.real_iff.mpr h

private theorem high {x : Node} {t : ℝ} (p : t ≤ 9) (r : x ∈ T.retired) :
    AtLeast (T.prior x) t :=
  (AtLeast.real_iff.mpr p).mono ((map_ofNat K.real 9).trans_le (T.released r))

private theorem live {x : Node} {t : ℝ} (n : ¬ AtLeast (T.prior x) t) (p : t ≤ 9) :
    x ∉ T.retired :=
  fun r => n (T.high p r)

variable [SolveAPI.Basic] [StairTheory]

private theorem escape {stop : Set Node} (stopper : ∀ y, 2 ≤ T.prior y → y ∈ stop)
    {x : Node} {A B : Node → Prop} {p q : ℝ} (l : 2 < p) (pq : p < q) (r : q ≤ 8)
    (low : ¬ AtLeast (T.prior x) p)
    {f : K → KV 4} {a b s e : K} (cru : Cruise T.h f a b)
    (I : uIcc s e ⊆ Icc a b) (start : f s = x.2) (last : (x.1,f e) ∈ T.retired)
    (pass : ∀ t ∈ uIcc s e, ¬ AtLeast (T.prior (x.1,f t)) q →
      (∀ u ∈ uIcc s t, (x.1,f u) ∉ T.retired) →
      A (x.1,f t) ∧ B (x.1,f t)) :
    Escape T.a T.h stop x A B := by
  have r' : q ≤ 9 := r.trans (by norm_num)
  have lift := T.keep.lifts.comp
    ((LiftsOn.const x.1).pair (cru.1.mono I)) (mapsTo_univ ..)
  obtain ⟨z, ze, eq, pre⟩ := SolveAPI.Basic.first_exit
    (lift.sub (.const (K.real p)))
    (sub_nonpos.mpr (by rw [start]; exact (exact_lt low).le))
    (sub_nonneg.mpr (T.high r' last p pq))
  have sub := uIcc_subset_uIcc_left ze
  have n t (ht : t ∈ uIcc s z) : ¬ AtLeast (T.prior (x.1,f t)) q :=
    AtLeast.not_of_lt (sub_nonpos.mp (pre _ ht)) pq
  refine ⟨f z, ?_, ?_⟩
  · intro y d
    apply stopper
    have bot : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 2).trans l.le
    rw [← map_ofNat K.real 2]
    exact T.keep.stable ⟨bot, pq.le.trans r⟩ d
      (AtLeast.of_le (sub_eq_zero.mp eq).ge) _ l
  · rw [← start]
    exact cru.trail T.small (sub.trans I) (fun t ht =>
      pass t (sub ht) (n t ht) (fun w hw => T.live (n w (uIcc_subset_uIcc_left ht hw)) r'))

private def mark (i : ℕ) (m p : ℝ) (x : Node) :=
  AtLeast (T.apron i x) m ∧ ¬ AtLeast (T.prior x) p

omit [SolveAPI.Basic] [StairTheory] in
private theorem buffer {i : ℕ} (hi : i ∈ T.slots) {m n p q : ℝ}
    (hm : m ∈ Icc (0:ℝ) 8) (hp : p ∈ Icc (0:ℝ) 8)
    (nm : n < m) (pq : p < q) :
    Buffer T.R T.a (T.mark i m p) (T.mark i n q) :=
  ((T.apron_durable hi).high hm nm).and (T.keep.low hp pq)

private theorem inner {i : ℕ} (hi : i ∈ T.slots)
    {u m : ℝ} (hu : 0 < u) (um : u < m) (hm : m < 1)
    {stop : Set Node} (stopper : ∀ y, 2 ≤ T.prior y → y ∈ stop)
    {I : Type} (label : I → P)
    (surj : ∀ p, T.uses i p → ∃ j, label j = p)
    {target : I → Set Node}
    (accept : ∀ j x V, T.uses i (label j) →
      T.spans (label j) V x → (∀ z ∈ V, AtLeast (T.full (x.1,z)) u) →
      x ∈ target j) :
    ∃ b e, Openings T.R T.a T.h stop {x | T.mark i m 5 x} target b e := by
  obtain ⟨n, un, nm⟩ := exists_between um
  let M (s t w : ℝ) (j : I) (x : Node) :=
    T.uses i (label j) ∧ AtLeast (T.gate (label j) x) w ∧ T.mark i s t x
  have m8 := hm.le.trans (by norm_num : (1:ℝ) ≤ 8)
  have n0 := hu.trans un
  have n2 := (nm.trans hm).le.trans (by norm_num : (1:ℝ) ≤ 2)
  refine build (A := M m 5 1) (B := M n 6 (1/2)) (C := M n 7 (1/2)) (D := M u 8 (1/4))
    (fun j => .guard (fun p =>
      ((T.gate_durable hi p).high (by norm_num) (by norm_num)).and
        (T.buffer hi ⟨(hu.trans um).le, m8⟩ (by norm_num) nm (by norm_num))))
    (fun j => .guard (fun p =>
      ((T.gate_durable hi p).high (by norm_num) (by norm_num)).and
        (T.buffer hi ⟨n0.le, nm.le.trans m8⟩ (by norm_num) un (by norm_num))))
    ?_
    (fun _ _ b => ⟨b.1, b.2.1, b.2.2.1, fun h => b.2.2.2 (h.weaken (by norm_num))⟩)
    ?_ ?_
  · rintro j x ⟨p, g, ax, low⟩
    refine accept j x _ p ((T.valid x.1).span (x := x.2) hi p
      (T.live low (by norm_num)) (pos ax hu).le (pos g (by norm_num))) ?_
    intro z h
    apply (T.update ⟨hu, um.trans hm⟩).mpr
    by_cases r : (x.1,z) ∈ T.retired
    · exact .inl (T.high (un.le.trans (n2.trans (by norm_num))) r)
    · exact .inr ⟨i, hi,
        (AtLeast.min_iff.mpr ⟨at_two (un.le.trans n2), ax⟩).mono (h r)⟩
  · rintro x ⟨ax, low⟩
    obtain ⟨p, used, g⟩ := (T.valid x.1).gate_cover (x := x.2) hi
      (T.live low (by norm_num)) (pos ax (hu.trans um)).le
    obtain ⟨j, rfl⟩ := surj p used
    exact ⟨j, used, (at_one le_rfl).mono g, ax, low⟩
  · rintro j k x _ ⟨pj, gj, ax, low⟩ ⟨pk, gk, _⟩
    obtain ⟨f, a, b, s, hs, fx, cru, last, _, keep, _⟩ :=
      (T.valid x.1).orbit (x := x.2) hi (T.live low (by norm_num)) (pos ax n0).le
    have sub : uIcc s a ⊆ Icc a b := uIcc_subset_Icc hs ⟨le_rfl, hs.1.trans hs.2⟩
    refine T.escape stopper (q := 7) (by norm_num) (by norm_num) (by norm_num)
      low cru sub fx last ?_
    intro t ht low' ok
    obtain ⟨ap, guard⟩ := keep t (sub ht) (ok t right_mem_uIcc)
    have mark' : T.mark i n 7 (x.1,f t) :=
      ⟨(AtLeast.min_iff.mpr ⟨at_two n2, ax⟩).mono ap, low'⟩
    have one {j} (p : T.uses i (label j)) (g : AtLeast (T.gate (label j) x) (1/2)) :
        M n 7 (1/2) j (x.1,f t) :=
      ⟨p, (AtLeast.min_iff.mpr ⟨at_one (by norm_num), g⟩).mono
        (guard _ p (pos g (by norm_num))), mark'⟩
    exact ⟨one pj gj, one pk gk⟩

/-- Two weak badges with priorities `i < j`:
use the orbit of the higher-priority slot and choose a way
for which the other apron inclines. -/
private theorem paired {stop : Set Node} (stopper : ∀ y, 2 ≤ T.prior y → y ∈ stop)
    {i j : ℕ} (hi : i ∈ T.slots) (hj : j ∈ T.slots) (ij : i < j)
    {n : ℝ} (posn : 0 < n) (n2 : n ≤ 2) {x : Node}
    (ai : AtLeast (T.apron i x) n) (low : ¬ AtLeast (T.prior x) 3)
    (shallow : ∀ k ∈ T.slots, k < j → T.apron k x ≤ 2)
    (stronger : T.apron i x < T.apron j x) :
    Escape T.a T.h stop x (T.mark i n 4) (T.mark j n 4) := by
  obtain ⟨f, a, b, s, hs, fx, cru, l, r, keep, both⟩ :=
    (T.valid x.1).orbit (x := x.2) hi (T.live low (by norm_num)) (pos ai posn).le
  have way := both (shallow i hi ij)
    (fun k hk ki => shallow k hk (ki.trans ij)) j hj ij stronger
  obtain ⟨e, he, last, incline⟩ :
      ∃ e ∈ Icc a b, (x.1,f e) ∈ T.retired ∧
        Inclines (fun t => (x.1,f t) ∉ T.retired)
          (fun t => T.apron j (x.1,f t)) (T.apron i x) s e := by
    rcases way with l'|r'
    · exact ⟨a, ⟨le_rfl, hs.1.trans hs.2⟩, l, l'⟩
    · exact ⟨b, ⟨hs.1.trans hs.2, le_rfl⟩, r, r'⟩
  have sub := uIcc_subset_Icc hs he
  refine T.escape stopper (q := 4) (by norm_num) (by norm_num) (by norm_num)
    low cru sub fx last ?_
  intro t ht low' ok
  have ap := (keep t (sub ht) (ok _ right_mem_uIcc)).1
  have lift := (T.apron_durable hj).lifts.comp
    ((LiftsOn.const x.1).pair (cru.1.mono sub)) (mapsTo_univ ..)
  have start : T.apron i x ≤ T.apron j (x.1,f s) := by rw [fx]; exact stronger.le
  exact ⟨⟨(AtLeast.min_iff.mpr ⟨at_two n2, ai⟩).mono ap, low'⟩,
    ai.mono (incline.prevent lift start ht ok), low'⟩

private theorem outer {stop demand : Set Node} (stopper : ∀ y, 2 ≤ T.prior y → y ∈ stop)
    {m v : ℝ} (m0 : 0 < m) (mv : m < v) (v1 : v < 1)
    (init : ∀ x ∈ demand, AtLeast (T.full x) v ∧ ¬ AtLeast (T.prior x) v) :
    ∃ b e, Openings T.R T.a T.h stop demand
      (fun i : T.slots => {x | T.mark i m 5 x}) b e := by
  obtain ⟨n, mn, nv⟩ := exists_between mv
  have n0 := m0.trans mn
  have v2 := v1.le.trans (by norm_num : (1:ℝ) ≤ 2)
  have v8 := v2.trans (by norm_num : (2:ℝ) ≤ 8)
  have n2 := nv.le.trans v2
  -- Three thresholds per slot; the bands are disjoint and increasing.
  obtain ⟨t, mono, band, _⟩ := exists_seq_strictMono_tendsto' nv
  let l i := t (3*i)
  let d i := t (3*i+1)
  let r i := t (3*i+2)
  have d8 i : d i ∈ Icc (0:ℝ) 8 :=
    ⟨(n0.trans (band _).1).le, (band _).2.le.trans v8⟩
  let prev (i : ℕ) := T.slots.filter (· < i)
  let badge (a b : ℕ → ℝ) (p : ℝ) (i : T.slots) (x : Node) :=
    T.mark i (a i) p x ∧ ∀ k ∈ prev i, ¬ AtLeast (T.apron k x) (b k)
  refine build (A := badge d d 2) (B := badge l r 3)
    (C := fun i => T.mark i n 4) (D := fun i => T.mark i m 5)
    (fun i => (T.buffer i.2 (d8 _) (by norm_num)
      (mono (Nat.lt_succ_self _)) (by norm_num)).and
        (.all _ (fun k hk =>
          (T.apron_durable (Finset.mem_filter.mp hk).1).low (d8 _) (mono (Nat.lt_succ_self _)))))
    (fun i => T.buffer i.2 ⟨n0.le, nv.le.trans v8⟩ (by norm_num) mn (by norm_num))
    (fun _ _ => id)
    (fun _ _ b => ⟨b.1.1.weaken (band _).1.le, fun h => b.1.2 (h.weaken (by norm_num))⟩)
    ?_ ?_
  · intro x hx
    obtain ⟨full, low⟩ := init x hx
    have v0 := m0.trans mv
    have hit : ∃ i ∈ T.slots, AtLeast (T.apron i x) (d i) := by
      obtain ⟨i, hi, val⟩ := ((T.update ⟨v0, v1⟩).mp full).resolve_left low
      obtain ⟨j, hj, g⟩ := (T.valid x.1).cover (x := x.2) hi
        (T.live low (v8.trans (by norm_num))) (pos val v0).le
      exact ⟨j, hj, ((AtLeast.min_iff.mpr ⟨at_two v2, val⟩).mono g).weaken (band _).2.le⟩
    classical
    obtain ⟨hi, g⟩ := Nat.find_spec hit
    refine ⟨⟨_, hi⟩, ⟨g, fun h => low (h.weaken v2)⟩, fun k hk h => ?_⟩
    exact Nat.find_min hit (Finset.mem_filter.mp hk).2 ⟨(Finset.mem_filter.mp hk).1, h⟩
  · intro i j x ne bi bj
    have split {i j : T.slots} (ij : i.val < j.val) (p : badge l r 3 i x)
        (q : badge l r 3 j x) :
        Escape T.a T.h stop x (T.mark i n 4) (T.mark j n 4) := by
      have prev_lt k (hk : k ∈ T.slots) (kj : k < j.val) :
          T.apron k x < K.real (r k) :=
        exact_lt (q.2 k (Finset.mem_filter.mpr ⟨hk, kj⟩))
      apply T.paired stopper i.2 j.2 ij n0 n2 (p.1.1.weaken (band _).1.le) p.1.2
      · exact fun k hk kj => (prev_lt k hk kj).le.trans ((at_two v2) _ (band _).2)
      · exact (prev_lt _ i.2 ij).trans_le (q.1.1 _ (mono (by omega)))
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun g => ne (Subtype.ext g)) with ij|ji
    · exact split ij bi bj
    · exact (split ji bj bi).symm

/-- Two tiers of overlap covers are available between any two levels. -/
public theorem receipt {adm : P → Prop} {wing : P → K → Wing K}
    (admit : ∀ i ∈ T.slots, ∀ p, T.uses i p → adm p)
    (span : ∀ p x V, adm p → T.spans p V x → Span (wing p x.1) V x.2) :
    Receipt T.R T.a T.h adm wing T.prior T.full := by
  intro u v u0 uv v1 I label surj demand target stop init accept stopper
  obtain ⟨m, um, mv⟩ := exists_between uv
  refine ⟨T.slots, _, T.outer stopper (u0.trans um) mv v1 init, fun i =>
    T.inner i.2 u0 um (mv.trans v1) stopper label
      (fun p g => surj p (admit i i.2 _ g)) ?_⟩
  intro j x V g sp good
  have h := admit i i.2 _ g
  apply accept j x h
  obtain ⟨p, pos, shine, canvas, thru⟩ := span _ _ _ h sp
  exact ⟨p, pos, shine, canvas, fun t ht => good _ (thru t ht)⟩

end Table

/-! ## A helper to verify `Inclines` -/

private theorem slope_close {g : K → K} {t d : K} (h : HasDifZ g t 1 d) (p : d ≠ 0) :
    ∃ δ > (0:K), ∀ u, u ≠ 0 → |u| ≤ δ →
      |u⁻¹ * (g (t+u)-g t) - d| < |d| := by
  obtain ⟨q, low⟩ := exists_low p
  obtain ⟨r, step⟩ := h (q+1)
  refine ⟨mon r, mon_pos _, fun u z small => ?_⟩
  have v := ((step u (.of_mon small) z).high (lt_add_one q)).abs_lt low
  rwa [smul_eq_mul, smul_eq_mul, mul_one] at v

public theorem rises_right {g : K → K} {t u d : K}
    (h : HasDifZ g t 1 d) (p : 0 < d) (tu : t < u) :
    ∃ v ∈ uIcc t u, g t < g v := by
  obtain ⟨δ, dp, step⟩ := slope_close h p.ne'
  let e := min δ (u-t)
  have ep : 0 < e := lt_min dp (sub_pos.mpr tu)
  have s := step e ep.ne' ((abs_of_pos ep).trans_le (min_le_left ..))
  rw [abs_of_pos p, abs_lt] at s
  rw [uIcc_of_le tu.le]
  refine ⟨t+e, ⟨le_add_of_nonneg_right ep.le, ?_⟩, ?_⟩
  · exact (add_le_add le_rfl (min_le_right ..)).trans_eq (add_sub_cancel _ _)
  · exact sub_pos.mp (pos_of_mul_pos_right
      ((neg_add_cancel d).symm.trans_lt (lt_sub_iff_add_lt.mp s.1)) (inv_pos.mpr ep).le)

public theorem rises_left {g : K → K} {t u d : K}
    (h : HasDifZ g t 1 d) (p : d < 0) (ut : u < t) :
    ∃ v ∈ uIcc t u, g t < g v := by
  obtain ⟨δ, dp, step⟩ := slope_close h p.ne
  let e := min δ (t-u)
  have ep : 0 < e := lt_min dp (sub_pos.mpr ut)
  have small : |-e| ≤ δ := by rw [abs_neg, abs_of_pos ep]; exact min_le_left ..
  have s := step (-e) (neg_ne_zero.mpr ep.ne') small
  rw [abs_of_neg p, abs_lt] at s
  rw [uIcc_of_ge ut.le]
  refine ⟨t+ -e, ⟨?_, add_le_of_nonpos_right (neg_nonpos.mpr ep.le)⟩, ?_⟩
  · rw [← sub_eq_add_neg]; exact le_sub_comm.mp (min_le_right ..)
  · by_contra! r
    exact ((sub_lt_iff_lt_add.mp s.2).trans_eq (neg_add_cancel d)).not_ge
      (mul_nonneg_of_nonpos_of_nonpos
        (inv_nonpos.mpr (neg_nonpos.mpr ep.le)) (sub_nonpos.mpr r))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty
