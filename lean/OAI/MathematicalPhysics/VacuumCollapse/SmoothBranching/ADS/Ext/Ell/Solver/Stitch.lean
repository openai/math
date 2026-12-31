module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Tie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportCovK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Stress tie at zoom

Solve by a contraction in the Y scale. Use the path operator to correct
in general, the terminal operator for one part supported at the end.
The change-of-geometry error is a price-small zeroth order term. To pass
motions through the contraction we will use sliding on the intervening
metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Stitch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open ZoomCalc Ultra AxK EE.Spot Filter KTie
open scoped Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

section

/-! ## Path assumptions on nominal geometry -/

private theorem ok [Respond] [RawTheory] {h : K} {hr : Hy ℝ} (m : Reads h hr)
    (hp : 0 < h) (g : High 0 h) : Ev (RawOK hr) := by
  obtain ⟨b, hb, mB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp RawTheory.eventually_ok
  have h' : h < K.real b := lt_of_abs_lt (by
    simpa only [abs_of_nonneg ((Reads.real b).nonneg (.of_forall hb.le))] using
      g.abs_lt (ExactPrice.real hb.ne').low)
  exact ((m.ev_pos hp).and (m.ev_lt (.real b) h')).mono fun e => mB e

/-- Bring a path metric into the working class; one supplies nondegeneracy. -/
theorem zone [Respond] [RawTheory] [AxK.Theory] [TransferTheory]
    {h a : K} {e : ℝ} {W D : Hy (Set (V 4))} {gd : KFieldM}
    (z : PathZone h a e W D gd) (n : ∀ x ∈ kBelt, ND (gd x)) :
    Low e h ∧ hull D ⊆ hull W ∧ Ward e gd := by
  obtain ⟨ep, hp, hi, hr, ar, θ, g, H, -, ⟨t, T, ex⟩, ev, M, R⟩ := z
  have b := ok H hp hi
  have le : t ≤ h := T.le H ((ev.and b).mono fun i =>
    i.1.1.small.trans (pow_le_of_le_one i.2.pos.le i.2.lt_one.le (by decide)))
  have pos := T.nonneg (ev.mono fun i => i.1.clearance.le)
  refine ⟨ex.low.of_abs_le (by rwa [abs_of_nonneg pos, abs_of_pos hp]),
    fun _ ⟨y, r, d⟩ => ⟨y, r, (ev.and d).mono fun i => i.1.1.sub i.2⟩, ?_⟩
  have s (x : KV 4) (hx : x ∈ kBelt) :
      (gd x).IsSymm ∧ ToricAt gd x ∧ ReversibleAt gd x := by
    have xr := Reads.rep x
    have m := M hx xr
    have E : Ev ((g (rep x)).IsSymm ∧ Ax.ToricAt g (rep x) ∧ Ax.ReversibleAt g (rep x)) := by
      refine ((ev.and b).and (kBelt_belt xr hx)).mono ?_
      intro i hi
      obtain ⟨Λ, S, H, d, k⟩ := hi.1.1.2.safe
      rw [k]
      have r := hi.1.2.sol d
      exact ⟨(r.metric _ hi.2).isSymm, r.toric _ hi.2, r.rev _ hi.2⟩
    refine ⟨?_, ⟨fun t => ?_, fun z => ?_⟩, ?_⟩
    · exact m.eq (y := (g (rep x))ᵀ) (fun i j => m j i)
        (E.mono fun i => i.1.symm) |>.symm
    · exact (M ((kBelt_shiftT t).mpr hx)
        (model_shiftT (Set.mem_univ _) ((Reads.rep t).pair xr))).eq m
          (E.mono fun i => i.2.1.time _)
    · have rz := model_rotM (Set.mem_univ _) (Reads.rep z)
      have rt : Reads (rotM z)ᵀ (Ax.rotM (rep z))ᵀ := fun i j => rz j i
      exact (M ((kBelt_rot z).mpr hx)
        (model_rot (Set.mem_univ _) ((Reads.rep z).pair xr))).eq
          ((rz.mul m).mul rt) (E.mono fun i => i.2.1.axial _)
    · exact (M (kBelt_rev.mpr hx) (model_rev (Set.mem_univ _) xr)).eq
        ((reads_revM.mul m).mul reads_revM) (E.mono fun i => i.2.2)
  exact ⟨ep.le, fun hx => (M.mono (discB ep.le hx)).hol_of_rate (R.mono (discB ep.le hx)),
    ⟨_, M⟩, fun hx => n _ hx, fun hx => (s _ hx).1, fun hx => (s _ hx).2.1, fun hx => (s _ hx).2.2⟩

end

/-! ## Shuttle term -/

open Cal

variable {g g' g₀ S T : KFieldM} {f t : KFieldV} {h : K} {w p q r : ℝ} {x : KV 4}
  {U : Set (KV 4)}

theorem sv_sub (a : KSymV f) (b : KSymV t) : KSymV (f-t) where
  time x s := congrArg₂ (· - ·) (a.time x s) (b.time x s)
  axial z x := by simp only [Pi.sub_apply, a.axial, b.axial, Matrix.mulVec_sub]
  rev x := by simp only [Pi.sub_apply, a.rev, b.rev, Matrix.mulVec_sub]

theorem zero_m : KSourceM w 0 where
  symm _ := rfl
  toric _ := ⟨fun _ => rfl, by simp⟩
  rev _ := by simp [ReversibleAt]
  lifts := .const _
  hol _ := .const _
  support := by simp

theorem add_supp (a : Function.support S ⊆ U) (b : Function.support T ⊆ U) :
    Function.support (S+T) ⊆ U :=
  (Function.support_add _ _).trans (Set.union_subset a b)

theorem add_m [ArcTheory] (a : KSourceM w S) (b : KSourceM w T) : KSourceM w (S+T) where
  symm x := (a.symm x).add (b.symm x)
  toric x := ⟨fun t => congrArg₂ (· + ·) ((a.toric x).time t) ((b.toric x).time t),
    by intro z; simp only [Pi.add_apply, (a.toric x).axial, (b.toric x).axial, mul_add, add_mul]⟩
  rev x := by
    simp only [ReversibleAt, Pi.add_apply, show S (rev x) = _ from a.rev x,
      show T (rev x) = _ from b.rev x, mul_add, add_mul]
  lifts := a.lifts.add b.lifts
  hol x := (a.hol x).add (b.hol x)
  support := add_supp a.support b.support

/-- A vector stress input with localized support. -/
def Port (w : ℝ) (U : Set (KV 4)) (f : KFieldV) : Prop :=
  KSourceV w f ∧ Function.support f ⊆ U

theorem Port.sub [ArcTheory] (a : Port w U f) (b : Port w U t) : Port w U (f-t) :=
  ⟨⟨sv_sub a.1.toKSymV b.1.toKSymV, a.1.lifts.sub b.1.lifts,
      fun x => (a.1.hol x).sub (b.1.hol x),
      (Function.support_sub _ _).trans (Set.union_subset a.1.support b.1.support)⟩,
    (Function.support_sub _ _).trans (Set.union_subset a.2 b.2)⟩

theorem neat (a : KSourceM w S) (x) : niceM S x :=
  niceM_zoom.mpr ((a.hol x).atZ (.disc ..))

theorem div_add [Cal.ZoomTheory] (a : KSourceM w S) (b : KSourceM w T) (g) :
    divDen g (S+T) = divDen g S + divDen g T := by
  funext x i
  have d : dm (S+T) x = dm S x + dm T x := dm_add (neat a x) (neat b x)
  simp only [divDen, EE.divDen, d, Pi.add_apply,
    Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem shuttle : kDiffConn g g₀ S =
    fun x i => ∑ j, ∑ k, (christ g x - christ g₀ x) i j k * S x j k := by
  funext x i
  simp only [kDiffConn, divDen, EE.divDen, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib, add_sub_add_left_eq_sub]

theorem shuttle_supp : Function.support (kDiffConn g g₀ S) ⊆ Function.support S := by
  intro x h n
  exact h (by ext; simp [shuttle, n])

theorem shuttle_arc {y : K → KV 4} (m : Arc fun s => christ g (y s))
    (n : Arc fun s => christ g₀ (y s)) (a : Arc fun s => S (y s)) :
    Arc (fun s => kDiffConn g g₀ S (y s)) := by
  rw [shuttle]
  exact fun i => .sum fun j _ => .sum fun k _ => .mul ((m.sub n) i j k) (a j k)

theorem port [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
    [AxK.Theory] [EE.Theory] (m : Ward w g) (n : Ward w g₀)
    (a : KSourceM w S) (u : Function.support S ⊆ U) : Port w U (kDiffConn g g₀ S) := by
  have z := fun x (hx : x ∉ kSourceAnn) =>
    offAnn ((shuttle_supp (g := g) (g₀ := g₀)).trans a.support) hx
  have d {g} (b : Ward w g) := Transport.KBody.sym_div
    ⟨fun _ => b.metric, fun _ => b.toric, fun _ => b.rev⟩ a.toKSymM (neat a) a.support
  refine ⟨⟨sv_sub (d m) (d n), extend_lifts ?_ z,
    extend_hol m.width (fun _ hx _ b h => shuttle_arc
      (m.hol_conn hx b h) (n.hol_conn hx b h) (a.hol _ b h)) z,
    shuttle_supp.trans a.support⟩, shuttle_supp.trans u⟩
  have b := m.lift_conn.sub n.lift_conn
  rw [shuttle]
  exact .pi fun i => .sum fun j _ => .sum fun k _ =>
    (((b.apply i).apply j).apply k).mul ((a.lifts.mono (Set.subset_univ _)).entry j k)

theorem shuttle_pair : kDiffConn g g₀ (S+T) = kDiffConn g g₀ S + kDiffConn g g₀ T := by
  ext
  simp only [shuttle, Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem shuttle_change :
    kDiffConn g g₀ S - kDiffConn g' g₀ S = kDiffConn g g' S :=
  sub_sub_sub_cancel_right ..

theorem shuttle_shift :
    kDiffConn g g₀ S - kDiffConn g' g₀ T =
      kDiffConn g g₀ (S-T) + kDiffConn g g' T := by
  rw [← shuttle_change (g₀ := g₀) (g := g) (g' := g'), ← add_sub_assoc, ← shuttle_pair, sub_add_cancel]

/-! ## Estimates -/

section

variable {E : Type} [Prices E] [AddCommGroup E] [PriceGroup E]
  {u v : KV 4 → E}

theorem plus (a : KY h p u) (b : KY h p v) : KY h p (u+v) :=
  fun _ hx _ e => (a _ hx _ e).add (b _ hx _ e)

theorem minus (a : KY h p u) (b : KY h p v) : KY h p (u-v) :=
  fun _ hx _ e => (a _ hx _ e).sub (b _ hx _ e)

theorem blank : KY h p (0 : KV 4 → E) := fun _ _ _ _ => .zero

omit [AddCommGroup E] [PriceGroup E] in
theorem loosen (a : KY h p u) (e : q ≤ p) : KY h q u :=
  fun _ hx _ r => (a _ hx _ r).mono (sub_le_sub_right e _)

end

def Gap (p : ℝ) (g g₀ : KFieldM) : Prop :=
  ∀ x ∈ kBelt, Price p (christ g x - christ g₀ x)

theorem Gap.symm (a : Gap p g g₀) : Gap p g₀ g := fun _ hx => (a _ hx).sub_symm

theorem Gap.trans (a : Gap p g g₀) (b : Gap p g₀ g') : Gap p g g' :=
  fun _ hx => (a _ hx).sub_trans (b _ hx)

theorem Gap.mono (a : Gap p g g₀) (e : q ≤ p) : Gap q g g₀ :=
  fun _ hx => (a _ hx).mono e

theorem Gap.pay (a : Gap p g g₀) (t : KY h q S) (e : r ≤ p + q) :
    KY h r (kDiffConn g g₀ S) := by
  refine loosen ?_ e
  rw [shuttle]
  intro x hx q R
  rw [add_sub_assoc]
  exact fun i => .sum fun j _ => .sum fun k _ =>
    (a x hx i j k).mul (t x hx q R j k)

section

variable [ArcTheory] [AxK.Theory] [KerrK.Theory] [Cal.ZoomTheory] [KRespond] [LightTheory]
  {a Λ : K} {H : KFieldV} (l : Light w h a Λ S H)
include l

theorem gap_light (hp : 0 < p) (m : Ward w g) (c : KX h p (kcr h a Λ S H - g)) :
    Gap p (kcr h a Λ S H) g := by
  apply Gap.symm
  let b := kcr h a Λ S H
  have n : Ward w b := .response l
  intro x hx
  obtain ⟨_, R⟩ := Radius.total l.pos x
  have d : Price 0 (dm b x) := fun i => by
    rw [dm_eq (n.holAt hx)]
    exact (light_toll l hx R).first i
  have e : Price p (dm b x - dm g x) := by
    have e : dm (b-g) x = dm b x - dm g x :=
      dm_sub (n.metric hx).nice (m.metric hx).nice
    have hg : HolAt (b-g) x := (n.holAt hx).sub (m.holAt hx)
    rw [← e]
    intro i
    rw [dm_eq hg]
    exact (c.der i).bound _ hx
  exact (christ_jump hp (n.nd hx) d (c.bound x hx).sub_symm
    (e.sub_symm.mono (add_zero _).le)).mono (add_zero _).ge

theorem gap_lip (l' : Light w h a Λ T H) (hp : 0 < p) (t : KY h p (S-T)) :
    Gap p (kcr h a Λ S H) (kcr h a Λ T H) := by
  refine gap_light l hp (.response l') (LightTheory.lip l l'
    (by rw [sub_self]; exact .zero) t ?_)
  rw [sub_self]
  refine ⟨fun _ _ => .zero, fun _ _ _ _ _ => ?_⟩
  rw [D_zoom, Pi.zero_def, difZ_const]
  exact .zero

end

/-! ## Motions -/

variable {m : K → KV 4 → KV 4}

theorem glide_conn [ArcTheory] [Cal.ZoomTheory] [AxK.Theory]
    (a : Ward w g) (h : Glides p x m g)
    (hp : 0 ≤ p) (hx : x ∈ kBelt) (s : Slide p x m) :
    Moves p x m (christ g) := by
  intro y hy
  have b t (ht : t ∈ delta) := discB hp hx (slide_mem s ht hy)
  refine (christ_bill ⟨h.moves y hy, fun _ ht => a.nd (b _ ht)⟩
    ⟨?_, fun _ ht => a.dm_pay (b _ ht)⟩).arc
  intro i
  refine (h.jet 1 (fun _ => Pi.single i 1) y hy).congr fun t ht => ?_
  dsimp only
  rw [dm_eq (a.holAt (b _ ht)), iterZ_one]
  rfl

theorem move_far [ArcTheory] (s : Slide p x m) (a : Function.support S ⊆ U)
    (d : Disjoint (disc p x) U) : Moves p x m S :=
  fun _ hy => (Arc.const 0).congr fun _ ht =>
    Eq.symm (not_ne_iff.mp fun n => Set.disjoint_left.mp d (slide_mem s ht hy) (a n))

/-! ## Contraction in Y -/

variable {a : K}

theorem toY [AxK.Theory] (d : LightCore w h a) (u : Price p S) : KY h p S :=
  fun _ hx _ R => (u _).mono (sub_le_self _ (div_nonneg
    (Radius.nonneg R d.pos.le hx d.high.price) (by norm_num)))

theorem payY (d : LightCore w h a) (s : KSourceM w S) (t : KSourceM w T)
    (u : KY h p (S-T)) (e : q+w ≤ p) : Price q (S-T) := by
  intro x
  by_cases hx : x ∈ kSourceAnn
  · obtain ⟨_, R⟩ := Radius.total d.pos x
    apply (u x (kSourceAnn_subset hx) _ R).mono
    linarith only [R.le_of_low d.pos.le d.width, d.high.lt d.width, e]
  · rw [Pi.sub_apply, offAnn s.support hx, offAnn t.support hx, sub_self]
    exact .zero

open Function

theorem iterateY [AxK.Theory] {A : Set KFieldM} {F : KFieldM → KFieldM}
    (d : LightCore w h a) (c : CompleteZ A) (z : 0 ∈ A) (hq : 0 < q)
    (src : ∀ S ∈ A, KSourceM w S) (pay : ∀ S ∈ A, KY h q S) (m : Set.MapsTo F A A)
    (hr : 0 < r) (lip : ∀ S ∈ A, ∀ T ∈ A, ∀ p > 0,
      KY h p (S-T) → KY h (p+r) (F S - F T)) :
    ∃ S ∈ A, F S = S := by
  have mem n := m.iterate n z
  have close (n : ℕ) : KY h (q+n*r) (F^[n+1] 0 - F^[n] 0) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact minus (pay _ (mem _)) (pay _ (mem _))
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      simpa only [← iterate_succ_apply'] using
        lip _ (mem _) _ (mem _) _ (add_pos_of_pos_of_nonneg hq (by positivity)) ih
  have hc : PriceCauchy (fun n => F^[n] 0) := by
    apply priceCauchy_of_succ
    intro p
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((p+w-q)/r))] with n hn
    exact payY d (src _ (mem _)) (src _ (mem _)) (close n)
      (sub_le_iff_le_add'.mp ((div_le_iff₀ hr).mp hn))
  obtain ⟨S, s, h⟩ := c mem hc
  have lim : Convs (fun n => F (F^[n] 0)) (F S) := by
    intro p
    filter_upwards [h (max q (p+w))] with n e
    exact payY d (src _ (m (mem n))) (src _ (m s))
        (lip _ (mem n) _ s _ (hq.trans_le (le_max_left ..)) (toY d e))
        ((le_max_right ..).trans (le_add_of_nonneg_right hr.le))
  refine ⟨S, s, lim.uniq ?_⟩
  simpa only [iterate_succ_apply'] using (h.limZ.comp (tendsto_add_atTop_nat 1)).convs

/-! ## The invariant set -/

variable {d : KTie.Data}

def tax (d : KTie.Data) : ℝ := tieLoss * d.e

structure Pose (d : KTie.Data) (p : ℝ) (x : KV 4) (m : K → KV 4 → KV 4) : Prop where
  belt : x ∈ kBelt
  size : tax d ≤ p
  away : Disjoint (disc p x) (hull d.D)
  slide : Slide p x m
  small : ∀ t ∈ delta, ∀ y ∈ disc p x, Price (p+tax d) (m t y)
  moveT : Moves p x m d.T
  moveH : Moves p x m d.H
  moveP : Moves p x m d.P
  moveF : Moves p x m d.f

/-- Invariant stress set. -/
structure Turn (d : KTie.Data) (S : KFieldM) : Prop where
  source : KSourceM d.w S
  support : Function.support S ⊆ hull d.W
  pay : KY d.h (d.q - tax d) S
  move : ∀ {p x m}, Pose d p x m → Moves p x m S

theorem seed (d) : Turn d 0 :=
  ⟨zero_m, by simp, blank, fun _ _ _ => .const _⟩

theorem complete [ArcTheory] (d) : CompleteZ {S | Turn d S} :=
  .of_closed fun _ _ t h =>
    ⟨lim_source h (fun n => (t n).source), lim_support h (fun n => (t n).support),
      fun x hx _ R => (h.limZ.apply x).convs.price (.of_forall (fun n => (t n).pay x hx _ R)),
      fun s _ hy => arc_of_convs (fun n => (t n).move s _ hy) (fun _ _ => h.limZ.apply _)⟩

open Transport

variable [KRespond]

def pack (d : KTie.Data) (S : KFieldM) : KFieldV :=
  d.f - kDiffConn (d.corrected S) d.gd S - kDiffConn (d.corrected S) d.anchor d.P

def cap (d : KTie.Data) (S : KFieldM) : KFieldV :=
  kDiffConn d.anchor (d.corrected S) d.Vt

def pass (d : KTie.Data) (I J : KOp) (S : KFieldM) : KFieldM :=
  I (pack d S) + J (cap d S)

variable [Respond]

/-- Packaged setup (r is our desired price gain). The path consumes
half of `tax`, much less than afforded by the small `P` and the
small geometry gap. `Vt` may be larger, but it goes through the
terminal operator without loss. -/
structure Rig (d : KTie.Data) (I J : KOp) (r : ℝ) : Prop extends KTie.Valid d where
  path : KPath d.h d.e d.w d.W d.D d.gd I
  term : KWorks d.h 0 d.w d.D d.gd J
  low : Low (tax d) d.h
  reach : hull d.D ⊆ hull d.W
  nominal : Ward (tax d) d.gd
  safe : Ward d.w d.anchor
  gap : Gap (2 * tax d) d.anchor d.gd
  payP : KY d.h (2 * tax d) d.P
  payV : KY d.h r d.Vt
  big : 2 * tax d ≤ d.q - tax d
  pos : 0 < r
  gain : r ≤ tax d

namespace Rig

variable {I J : KOp} (b : Rig d I J r)
include b

theorem gd : Ward d.w d.gd := b.nominal.mono b.width

theorem cost : 0 < tax d := b.pos.trans_le b.gain

theorem high : 0 < d.q - tax d := (mul_pos (by norm_num) b.cost).trans_le b.big

variable [ArcTheory]

theorem light (s : Turn d S) : Light d.w d.h d.a d.Λ (d.T + S) d.H :=
  let ⟨_, p, t⟩ := b.anchor.highS
  ⟨b.anchor.toLightCore, add_m b.anchor.sourceS s.source, b.anchor.sourceH, b.anchor.cosmo,
    ⟨_, lt_min p b.high, plus (loosen t (min_le_left ..)) (loosen s.pay (min_le_right ..))⟩,
    b.anchor.highH⟩

variable [KerrK.Theory] [Cal.ZoomTheory] [LightTheory]

theorem corrected (s : Turn d S) : Ward d.w (d.corrected S) := .response (b.light s)

variable [AxK.Theory]

theorem span (s : Turn d S) : Gap (d.q-tax d) (d.corrected S) d.anchor :=
  gap_lip (b.light s) b.anchor b.high (by simpa using s.pay)

theorem grip (s : Turn d S) : Gap (2*tax d) (d.corrected S) d.gd :=
  ((b.span s).mono b.big).trans b.gap

theorem shift (s : Turn d S) (t : Turn d T) (hp : 0 < p) (f : KY d.h p (S-T)) :
    Gap p (d.corrected S) (d.corrected T) :=
  gap_lip (b.light s) (b.light t) hp (by simpa using f)

theorem pack_moves [SlideTheory] (s : Turn d S) (v : Pose d p x m) : Moves p x m (pack d S) := by
  have hp := b.cost.le.trans v.size
  have u : Patch d.h p x :=
    .inl (b.low.mono (v.size.trans (le_mul_of_one_le_left hp (by norm_num))))
  have z := hub_moves v.slide ((b.nominal.mono v.size).hol_conn v.belt)
  have ma := glide_conn b.safe (SlideTheory.glides b.anchor hp v.belt u v.slide v.moveT v.moveH)
    hp v.belt v.slide
  have mc := glide_conn (b.corrected s)
    (SlideTheory.glides (b.light s) hp v.belt u v.slide
      (fun _ hy => (v.moveT _ hy).add (s.move v _ hy)) v.moveH) hp v.belt v.slide
  intro y hy
  exact ((v.moveF y hy).sub (shuttle_arc (mc y hy) (z y hy) (s.move v y hy))).sub
    (shuttle_arc (mc y hy) (ma y hy) (v.moveP y hy))

/-! ### Bounds on path and endcap terms -/

theorem pack_price (s : Turn d S) : KY d.h d.q (pack d S) :=
  minus (minus b.smallF ((b.grip s).pay s.pay (by linarith only [b.cost])))
    ((b.span s).pay b.payP (by linarith only [b.cost]))

theorem cap_price (s : Turn d S) : KY d.h (d.q-tax d) (cap d S) :=
  (b.span s).symm.pay b.payV (le_add_of_nonneg_right b.pos.le)

theorem loss (s : Turn d S) (t : Turn d T) (hp : 0 < p) (f : KY d.h p (S-T)) :
    KY d.h (p + 2 * tax d) (pack d S - pack d T) ∧
    KY d.h (p+r) (cap d S - cap d T) := by
  have g := b.shift s t hp f
  constructor
  · rw [pack, pack, sub_sub_sub_comm, shuttle_change, sub_sub_sub_comm (a := d.f),
      sub_self, shuttle_shift]
    exact minus (minus blank (plus ((b.grip s).pay f (add_comm ..).le)
      (g.pay t.pay (by gcongr; exact b.big)))) (g.pay b.payP le_rfl)
  · rw [cap, cap, kDiffConn, kDiffConn, sub_sub_sub_cancel_left]
    exact g.symm.pay b.payV le_rfl

variable [EE.Theory] [TransferTheory] [FilterTheory]

theorem pack_port (s : Turn d S) : Port d.w (hull d.W) (pack d S) :=
  (Port.sub ⟨b.sourceF, b.supportF⟩ (port (b.corrected s) b.gd s.source s.support)).sub
    (port (b.corrected s) b.safe b.sourceP b.supportP)

theorem cap_port (s : Turn d S) : Port d.w (hull d.D) (cap d S) :=
  port b.safe (b.corrected s) b.sourceVt b.supportVt

/-! ### Invariance and contraction -/

theorem next_turn [SlideTheory] (s : Turn d S) : Turn d (pass d I J S) := by
  have p := b.pack_port s
  have c := b.cap_port s
  obtain ⟨sI, hI, -⟩ := b.path.solves p.1 p.2
  obtain ⟨sJ, hJ, -⟩ := b.term.solves c.1 c.2
  refine ⟨add_m sI sJ, add_supp hI (hJ.trans b.reach), ?_, ?_⟩
  · refine plus (loosen (b.path.bound p.1 p.2 (b.pack_price s)) ?_)
      (loosen (b.term.bound c.1 c.2 (b.cap_price s)) (by simp))
    change _ ≤ d.q - tax d / 2
    linarith only [b.cost]
  · exact fun v _ hy =>
      (b.path.move p.1 p.2 v.size v.belt v.away v.slide v.small (b.pack_moves s v) _ hy).add
        (move_far v.slide hJ v.away _ hy)

theorem contract (s : Turn d S) (t : Turn d T) (hp : 0 < p) (f : KY d.h p (S-T)) :
    KY d.h (p+r) (pass d I J S - pass d I J T) := by
  have u := (b.pack_port s).sub (b.pack_port t)
  have v := (b.cap_port s).sub (b.cap_port t)
  have l := b.loss s t hp f
  rw [pass, pass, add_sub_add_comm, ← map_sub, ← map_sub]
  refine plus (loosen (b.path.bound u.1 u.2 l.1) ?_)
    (loosen (b.term.bound v.1 v.2 l.2) (by simp))
  change _ ≤ _ - tax d / 2
  linarith only [b.gain, b.cost]

theorem balance (s : Turn d S) (e : pass d I J S = S) :
    divDen (d.corrected S) S = d.f - kDiffConn (d.corrected S) d.anchor (d.P + d.Vt) := by
  have p := b.pack_port s
  have c := b.cap_port s
  obtain ⟨sI, -, i⟩ := b.path.solves p.1 p.2
  obtain ⟨sJ, -, j⟩ := b.term.solves c.1 c.2
  calc
    _ = kDiffConn (d.corrected S) d.gd S + divDen d.gd S := (sub_add_cancel ..).symm
    _ = kDiffConn (d.corrected S) d.gd S + (pack d S + cap d S) :=
      congrArg₂ (· + ·) rfl ((congrArg _ e.symm).trans ((div_add sI sJ _).trans (congrArg₂ _ i j)))
    _ = _ := by
      rw [pack, cap, shuttle_pair, ← add_assoc, ← add_sub_assoc, add_sub_cancel,
        sub_add_eq_sub_sub]
      simp only [kDiffConn, sub_eq_add_neg, neg_add_rev, neg_neg]

theorem tie [SlideTheory] : ∃ B, KTie.Goal d B :=
  let ⟨B, s, e⟩ := iterateY b.anchor.toLightCore (complete d) (seed d) b.high
    (fun _ => Turn.source) (fun _ => Turn.pay) (fun _ => b.next_turn) b.pos
    (fun _ s _ t _ => b.contract s t)
  have t : Turn d B := s
  ⟨B, t.source, t.support, t.pay, b.light t, b.balance t e,
    fun hx hp ha m z i j k f => t.move ⟨hx, hp, ha, m, z, i, j, k, f⟩⟩

end Rig

/-! ## Using the path geometry -/

variable [ArcTheory] [AxK.Theory] [KerrK.Theory] [Cal.ZoomTheory] [LightTheory]
  [TransferTheory] [RawTheory] [KTransportTheory]

theorem rig (v : KTie.Valid d) : ∃ I J r, Rig d I J r := by
  have ep := v.zone.1
  have te : d.e ≤ tax d :=
    le_mul_of_one_le_left ep.le (by norm_num [tieLoss])
  have tp := ep.trans_le te
  have bp : 0 < 5 * tieLoss * d.e := by rw [mul_assoc]; exact mul_pos (by norm_num) tp
  have le : 2 * tax d ≤ 5 * tieLoss * d.e := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) tp.le
  have big : 2 * tax d ≤ d.q - tax d := by
    have h : 10 * tax d ≤ d.q := (mul_assoc ..).ge.trans v.enough
    linarith only [h, tp]

  have m : Ward d.w d.anchor := .response v.anchor
  obtain ⟨low, hull, n⟩ := zone v.zone fun _ hx =>
    (m.nd hx).move ((v.close.bound _ hx).high bp).sub_symm

  obtain ⟨I, i⟩ := KTransportTheory.path v.zone
  obtain ⟨J, j⟩ := KTransportTheory.endcap v.zone
  obtain ⟨r, rp, s⟩ := v.smallVt
  exact ⟨I, J, min r (tax d), v, i v.width, j v.width, low.mono te, hull, n.mono te, m,
    (gap_light v.anchor bp (n.mono (te.trans v.width)) v.close).mono le,
    loosen v.smallP le, loosen s (min_le_left ..), big, lt_min rp tp, min_le_right ..⟩

omit [Zoom] in
theorem makeTie [FilterTheory] [EE.Theory] [SlideTheory] : TieTheory where
  tie _ v :=
    let ⟨_, _, _, b⟩ := rig v
    b.tie

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.Stitch.makeTie

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Stitch
