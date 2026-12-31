module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Grain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Wax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BEETop

/-!
# Pulling the slot equations from the hearth

* Take coefficients supported at one seat label each. Use synthesis
  in these sub-angles to identify the Cartesian fields frozen at a
  pulse and relate to the Ward and sub-angle fields.
* Pull the frozen equations and linear identifications into pen
  coordinates, using receipt hypotheses on the slot geometry. Strip
  phases and identify the pilot equations.
* Off-slot check: if proper fields miss a leaf, full density agrees
  with the linear side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Aurora Ext.Raw Aurora.Raw
open scoped Matrix ArrayFast Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book}
variable {o : Office b} {s : Show o.toJar} {m : Menu}
variable {σ : Type}

/-- Freeze pulse, set all other angles to zero. -/
def still (v : Air) (θ : K) (f : Packet m) : MF :=
  freeze (f v) (enc 0 0 θ)

/-- Common seat label. -/
structure Stripe (o : Office b) (s : Show o.toJar) (l : Label b.page)
    (f : Packet b.page) : Prop where
  has : (o.house s .warm).Has f
  cart : CartInt l
  label {d k} : CartInt k → f.seats d k ≠ 0 → k = l
  symm : f.FSymm

namespace Stripe
variable {l : Label b.page} {f : Packet b.page} (h : Stripe o s l f)
include h

theorem canvas : s.canvas.HasMatrix (fun z => f z.1 z.2) :=
  fun i j => (h.has i j).1
theorem film : Film.Regular o.wide (fun z => f z.1 z.2) :=
  h.canvas.regular

theorem uniform (v k) : UniformZ o.wide (freeze (f v) k) where
  lifts := h.film.width.lifts.comp (.pair (.const v) (.pair (.const k) .id))
    (fun _ _ => Set.mem_univ _)
  hol x g hg hg' := h.film.width.hol (v, k, x)
    (.pair (.const _) (.pair (.const _) hg)) (fun _ ht => by
      apply High.pair
      · simp
      · apply High.pair
        · simp
        · exact hg' ht)

theorem smooth (v θ) : UniformZ o.wide (still v θ f) :=
  h.uniform v (enc 0 0 θ)

variable [FourierTheory] [IntegrationTheory]

theorem at_slot (v θ x) (z : Label b.page) :
    f v (enc z.1 z.2 θ, x) = waveZ l z • f.seats (v, θ, x) l := by
  refine (congrFun (h.film.synth_seat (v,θ,x)).symm z).trans ?_
  change synthZ (f.seats (v,θ,x)) z = _
  rw [synthZ_apply]
  apply gridZ_eq_single h.cart
  intro k hk ne
  rw [not_ne_iff.mp (ne.imp (h.label hk)), smul_zero]

theorem seat_eq (v θ x) :
    f.seats (v,θ,x) l = still v θ f x := by
  have e := h.at_slot v θ x 0
  rw [waveZ_zero_right, one_smul] at e
  exact e.symm

/-- The seat evaluation of a linearized density agrees with the
linearized density taken on one frozen slice. -/
theorem libra_eq [Cal.ZoomTheory] (v θ x) :
    (libra o.rig f).seats (v,θ,x) l =
      L o.oracle.Λ (o.oracle.venue v) (still v θ f) x := by
  let b₀ := L o.oracle.Λ (o.oracle.venue v) (still v θ f) x
  have e : (fun z : Label b.page => libra o.rig f v (enc z.1 z.2 θ, x)) =
      (fun z => waveZ l z • b₀) := by
    funext z
    have ey : freeze (f v) (enc z.1 z.2 θ) =
        (fun y => waveZ l z • still v θ f y) := by
      funext y
      rw [← h.seat_eq]
      exact h.at_slot v θ y z
    change L _ _ (freeze _ _) x = _
    rw [ey]
    apply (EE.Spot.linDensity_linear ..).smul
    intro i j
    exact ⟨o.wide, fun _ hg hg' => (h.smooth v θ).hol x hg hg' i j⟩
  change fourierCoeffZ (fun z : Label b.page => libra o.rig f v (enc z.1 z.2 θ, x)) l = _
  rw [e, fourierCoeffZ_waveZ_smul b₀ h.cart h.cart, ite_eq_left rfl]

end Stripe

namespace Nugget

variable [Finite σ] {w : σ → Label b.page}

/-- Full fields generating the density, at a clock. -/
def board (o : Office b) (p : Sample b.page σ) (v : Air) (k : Spool b.page) (I : Finset σ) : MF :=
  (Butterfly.slot (o.oracle.venue, 0) (fun i => (0, p.seed i)) I).1 v +
    freeze ((p.grit o.rig I).y v) k

variable {p : Sample b.page σ} {I : Finset σ} (h : Nugget o s p w)

omit [Socket] [Finite σ] in
theorem board_pos (ne : I.Nonempty) (v k) :
    board o p v k I = freeze ((p.grit o.rig I).y v) k := by
  unfold board Butterfly.slot
  rw [dite_eq_left ne]
  split <;> exact zero_add _

include h

theorem word (I) : CartInt (∑ i ∈ I, w i) :=
  Finset.sum_induction _ _ (fun _ _ => CartInt.add) CartInt.zero fun i _ => h.cart i

theorem stripes (ne : I.Nonempty) :
    Stripe o s (∑ i ∈ I, w i) (p.grit o.rig I).y ∧
    Stripe o s (∑ i ∈ I, w i) (p.grit o.rig I).F := by
  have fee : ∃ v, (o.house s .warm).Feedback (o.rig.furnace p.t)
      v (p.grit o.rig I).y (p.grit o.rig I).F := by
    rcases (show 1 ≤ I.card from ne.card_pos).eq_or_lt with h1 | h2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1.symm
      exact ⟨_, h.fee _ _ ne (.inl ⟨i,rfl,rfl⟩)⟩
    · exact ⟨_, h.fee _ _ ne (.inr ⟨h2, rfl⟩)⟩
  obtain ⟨_, f⟩ := fee
  exact ⟨⟨f.wave.has, h.word I, (h.met ne).label, (h.met ne).symm⟩,
    ⟨f.has, h.word I, (h.den ne).label, (h.den ne).symm⟩⟩

theorem board_zero (v k) : board o p v k ∅ = o.oracle.venue v := by
  rw [board, Butterfly.slot_empty, h.dc]
  exact add_zero _

theorem push (v k I) (c : Forge.Frame) (hl : c.Λ = o.oracle.Λ) :
    c.push (board o p v k) I = freeze ((p.grit o.rig I).F v) k := by
  rw [Forge.Frame.push]
  rw [hl]
  have e : Series.squarefree (board o p v k) =
      Butterfly.fullSeries (o.oracle.venue, 0) (fun i => (0, p.seed i)) (p.grit o.rig) v k := rfl
  rw [e]
  exact (h.glass.F I v k).symm

variable (hv : o.oracle.Valid)
include hv

theorem board_smooth (v k I x) :
    HolAt (board o p v k I) x ∧ NearZ x {z | (board o p v k I z).IsSymm} := by
  rcases I.eq_empty_or_nonempty with rfl | ne
  · rw [h.board_zero]
    exact ⟨⟨_, (hv.patch v x).hol⟩, ⟨_, (hv.patch v x).symm⟩⟩
  rw [board_pos ne]
  exact ⟨⟨_, ((h.stripes ne).1.uniform v k).hol x⟩,
    ⟨0, fun _ _ => (h.met ne).symm _ _⟩⟩

theorem singleton [Forge.Smith] (i : σ) :
    (p.grit o.rig {i}).F = libra o.rig (p.grit o.rig {i}).y := by
  ext v ⟨k,x⟩ : 2
  let c : Forge.Frame := ⟨0,0,o.oracle.venue v,0,o.oracle.Λ⟩
  have neg : ((c.g x).det).re < 0 := by
    simpa [c] using (hv.patch v x).pos
  change freeze _ k x = L o.oracle.Λ _ _ x
  rw [← h.push v k {i} c rfl]
  rw [(Forge.Smith.peel c).single _ (h.board_zero v k) x
      (fun I => (h.board_smooth hv v k I x).2)
      (fun I => (h.board_smooth hv v k I x).1)
      neg i, board_pos (Finset.singleton_nonempty i)]

end Nugget

/-! ## Slot pullback -/

namespace Pose

variable (a : Pose o)

/-- Fixed pulse, before yaw. -/
def pulse :=
  o.a.pulse a.c a.n.job - o.a.lamp.χ (Glass.center (o.a.y a.c)) -
    o.a.lamp.M * a.tv 0

abbrev J (q) := o.a.paneJac a.c (a.p q)

def frame : Forge.Frame where
  φ := a.X
  J := a.J
  g := o.oracle.venue a.sky
  u := o.a.paneUnit a.c
  Λ := o.oracle.Λ

/-- Slot regularity hypotheses. -/
structure Clear (s : Show o.toJar) (w : ℝ) : Prop where
  valid : o.oracle.Valid
  fits : a.frame.Fits a.space
  yaw {q} : q ∈ a.S → IntK ((a.d q).2.1 - a.pulse)
  pos : 0 < w
  wide (q) : q ∈ a.S → disc w q ⊆ a.S
  motion (q) : q ∈ a.S → ∀ {r}, Arc r → Set.MapsTo r delta (disc w q) →
    s.ZoomPose s.day (a.d ∘ r)

  hol (q) : q ∈ a.S → Hol a.space.g (disc w q)
  price (q) : q ∈ a.S → Price 0 (a.space.g q)
  metric (q) : q ∈ a.S → EE.IsMetric (a.space.g q)
  det (q) : q ∈ a.S → Price (w/100) ((a.space.g q).det + 1)
  lam : Price (-w) a.space.Λ

  jac (q) : q ∈ a.S →
    Hol a.J (disc w q) ∧ Hol (fun u => (a.J u)⁻¹) (disc w q) ∧
      Hol (fun u => |(a.J u).det|) (disc w q)
  depth : ∃ r, ∀ q ∈ a.S,
    Price r (a.J q) ∧ Price r (a.J q)⁻¹ ∧ Price r |(a.J q).det|

open scoped ComplexConjugate

/-- Fee regularity hypothesis. -/
structure Washed (s : Show o.toJar) (w : ℝ) (t : Row b.page) : Prop where
  unit (q) : q ∈ a.S → conj (s.dye (a.d q) t.key) * s.dye (a.d q) t.key = 1
  ratio (q) : q ∈ a.S →
    Hol (fun u => s.dye (a.d u) t.key * KC.phase (t.phi u)) (disc w q)

/-- Stripping rules for a whole transaction. -/
structure Printed (s : Show o.toJar) (w : ℝ) (t : σ → Row b.page) : Prop where
  wash (I) (hne : I.Nonempty) : a.Washed s w (∑ i ∈ I, t i)
  chord (i) : a.space.Chord (t i).hz (t i).phi
  stamp (i q) (hq : q ∈ a.S) : Hol (t i).hz (disc w q)

namespace Row
section
variable (t : σ → Row m) (I : Finset σ)

omit [E.Size] [Place.Socket]
theorem key_sum : (∑ i ∈ I, t i).key = ∑ i ∈ I, (t i).key := by
  simp only [key, Prod.fst_sum]
theorem phi_sum : (∑ i ∈ I, t i).phi = ∑ i ∈ I, (t i).phi := by
  simp only [phi, Prod.fst_sum, Prod.snd_sum]
theorem hz_sum : (∑ i ∈ I, t i).hz = ∑ i ∈ I, (t i).hz := by
  simp only [hz, Prod.fst_sum, Prod.snd_sum]
theorem coin_sum : (∑ i ∈ I, t i).coin = ∑ i ∈ I, (t i).coin := by
  simp only [coin, Prod.snd_sum]

end
end Row

theorem take_phase (k t f q) :
    KC.phase (t.phi q) • a.take k t f q =
      k.toGlass o.a a.c (a.p q) (f.seats (a.d q) t.key) := by
  rw [take, smul_smul, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_smul]

theorem take_strip (k t f q) :
    a.take k t f q =
      k.toGlass o.a a.c (a.p q) (KC.phase (-t.phi q) • f.seats (a.d q) t.key) := by
  cases k <;> dsimp only [take, Form.toGlass] <;>
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

namespace Clear
variable {a} {w : ℝ} (h : a.Clear s w)
include h

omit [Socket] in
theorem jac_inv {q} (hq : q ∈ a.S) :
    (a.frame.jac q)⁻¹ = ((a.J q)⁻¹).map KC.ofK := by
  have det : (a.J q).det ≠ 0 := h.fits.det _ hq
  apply Matrix.inv_eq_right_inv
  change ((a.J q).map (algebraMap K KC)) * (((a.J q)⁻¹).map (algebraMap K KC)) = 1
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
    Matrix.map_one _ (map_zero _) (map_one _)]

variable {t : Row b.page} {f : Packet b.page} (hf : Stripe o s t.key f)
include hf

theorem strip_hol (wash : a.Washed s w t) {q} (hq : q ∈ a.S) :
    Hol (fun u => KC.phase (-t.phi u) • f.seats (a.d u) t.key) (disc w q) := by
  intro r hr hr'
  have dr : Arc (fun z => s.dye (a.d (r z)) t.key • f.seats (a.d (r z)) t.key) := by
    have mem : s.motion (a.d ∘ r) ∈ s.canvas.scans :=
      .inl ⟨_, ⟨s.day, rfl, h.motion q hq hr hr'⟩, rfl⟩
    intro i j
    exact hf.canvas.tunes mem i j t.key hf.cart
  have ratio := wash.ratio q hq hr hr'
  have ir : Arc (fun z => conj (s.dye (a.d (r z)) t.key * KC.phase (t.phi (r z)))) := by
    rw [arc_kc_iff]; simp only [KC.conj_re, KC.conj_im]
    exact ⟨ratio.re, ratio.im.neg⟩
  refine (ir.smul' dr).congr fun z hz => ?_
  dsimp only
  rw [map_mul, KC.conj_phase, mul_comm, smul_smul, mul_assoc,
    wash.unit _ (h.wide q hq (hr' hz)), mul_one]

theorem take_hol (wash : a.Washed s w t) {q} (hq : q ∈ a.S) (k) :
    Hol (a.take k t f) (disc w q) := by
  intro r hr hr'
  simp only [take_strip]
  have sr := h.strip_hol hf wash hq hr hr'
  obtain ⟨j, i, d⟩ := h.jac q hq
  cases k
  · have mr : Arc (fun z => (a.J (r z)).map KC.ofK) :=
      fun u v => (j hr hr' u v).ofK
    have tr : Arc (fun z => ((a.J (r z)).map KC.ofK)ᵀ) :=
      fun u v => mr v u
    exact Arc.smul' (.const _) ((tr.mul sr).mul mr)
  · have mr : Arc (fun z => ((a.J (r z))⁻¹).map KC.ofK) :=
      fun u v => (i hr hr' u v).ofK
    have tr : Arc (fun z => (((a.J (r z))⁻¹).map KC.ofK)ᵀ) :=
      fun u v => mr v u
    exact Arc.smul' (d hr hr').ofK ((mr.mul sr).mul tr)

variable [FourierTheory] [IntegrationTheory]

theorem turn {q} (hq : q ∈ a.S) :
    still a.sky (a.d q).2.1 f = still a.sky a.pulse f := by
  funext x
  rw [← hf.seat_eq, ← hf.seat_eq]
  have per : PeriodicZ (fun θ => f.seats (a.sky, θ, x) t.key) :=
    periodic_seat hf.film.loop a.sky x _
  simpa only [add_sub_cancel] using per a.pulse _ (cartInt_k.mpr (h.yaw hq))

theorem seat_eq {q} (hq : q ∈ a.S) :
    f.seats (a.d q) t.key = still a.sky a.pulse f (a.X q) := by
  rw [← h.turn hf hq]
  exact hf.seat_eq _ _ _

theorem take_sized (k) {r} (hr : Price r f) :
    ∃ e, PriceOn a.S e (a.take k t f) := by
  obtain ⟨p, pj⟩ := h.depth
  obtain ⟨u, pu⟩ := exists_price ((o.a.paneUnit a.c ^ 2)⁻¹)
  cases k
  · refine ⟨0 + (u + (p + r + p)), fun q hq => ?_⟩
    rw [take, h.seat_eq hf hq]
    have j : Price p ((a.J q).map KC.ofK) := fun v w => ((pj q hq).1 v w).ofK
    have tr : Price p ((a.J q).map KC.ofK)ᵀ := fun v w => j w v
    exact (Price.phase _).smul (pu.ofK.smul ((tr.mul (hr _ _)).mul j))
  · refine ⟨0 + (p + (p + r + p)), fun q hq => ?_⟩
    rw [take, h.seat_eq hf hq]
    have j : Price p (((a.J q)⁻¹).map KC.ofK) := fun v w => ((pj q hq).2.1 v w).ofK
    have tr : Price p (((a.J q)⁻¹).map KC.ofK)ᵀ := fun v w => j w v
    exact (Price.phase _).smul ((pj q hq).2.2.ofK.smul ((j.mul (hr _ _)).mul tr))

theorem take_symm (k) {q} (hq : q ∈ a.S) : (a.take k t f q).IsSymm := by
  rw [take, h.seat_eq hf hq]
  have sym : (still a.sky a.pulse f (a.X q)).IsSymm := hf.symm _ _
  apply Matrix.IsSymm.smul
  cases k <;> apply Matrix.IsSymm.smul <;>
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, sym.eq, Matrix.mul_assoc]

theorem met :
    a.space.Sounds t.phi (a.take .metric t f)
      (a.frame.metric (still a.sky a.pulse f)) := by
  intro q hq
  rw [take_phase, h.seat_eq hf hq, Forge.Frame.metric, ← KC.ofK_pow, ← KC.ofK_inv]
  rfl

theorem den :
    a.space.Sounds t.phi (a.take .density t f)
      (a.frame.density (still a.sky a.pulse f)) := by
  intro q hq
  rw [take_phase, h.seat_eq hf hq, Forge.Frame.density, h.jac_inv hq]
  rfl

variable [Forge.Smith]

theorem lin [Cal.ZoomTheory] (hp : a.space.Chord t.hz t.phi) :
    Set.EqOn (a.space.lin t.hz (a.take .metric t f))
      (a.take .density t (libra o.rig f)) a.S := by
  intro q hq
  have smooth (q : K4) : a.frame.Smooth (still a.sky a.pulse f) q :=
    ⟨⟨_, (hf.smooth _ _).hol _⟩, ⟨0, fun _ _ => hf.symm _ _⟩⟩
  have slot : (libra o.rig f).seats (a.d q) t.key =
      L o.oracle.Λ (o.oracle.venue a.sky) (still a.sky a.pulse f) (a.X q) := by
    rw [← h.turn hf hq]
    exact hf.libra_eq _ _ _
  apply smul_right_injective KM (KC.phase_ne_zero (t.phi q))
  dsimp only
  rw [take_phase, (Forge.Smith.rules h.fits).lin hp (h.met hf)
        (fun q _ => smooth q) q hq, slot, Forge.Frame.density, h.jac_inv hq]
  rfl

theorem div (hp : a.space.Chord t.hz t.phi) (hd : divNom o.rig f = 0) {q} (hq : q ∈ a.S) :
    a.space.div t.hz (a.take .density t f) q = 0 := by
  apply (Forge.Smith.rules h.fits).div hp (h.den hf) _ _ hq
  · exact congrFun (congrFun hd a.sky) (enc 0 0 a.pulse, a.X q)
  · exact fun _ _ => ⟨⟨_, (hf.smooth _ _).hol _⟩, ⟨0, fun _ _ => hf.symm _ _⟩⟩

end Clear

namespace Printed

variable [Finite σ] {a} {w : ℝ} {t : σ → Row b.page} {p : Sample b.page σ}
variable {I : Finset σ}
variable (clear : a.Clear s w) (h : a.Printed s w t)
variable (g : Nugget o s p (fun i => (t i).key))
include g

theorem stripes (ne : I.Nonempty) :
    Stripe o s (∑ i ∈ I, t i).key (p.grit o.rig I).y ∧
    Stripe o s (∑ i ∈ I, t i).key (p.grit o.rig I).F := by
  rw [Row.key_sum]
  exact g.stripes ne

variable [FourierTheory] [IntegrationTheory]
include clear h

theorem hot : (a.bar p t).Hot w where
  pos := clear.pos
  disc := clear.wide
  hol := clear.hol
  price := clear.price
  metric := clear.metric
  det := clear.det
  lam := clear.lam
  stamped := h.stamp
  wave hi _ hq :=
    ⟨clear.take_hol (stripes g hi).1 (h.wash _ hi) hq _,
     clear.take_hol (stripes g hi).2 (h.wash _ hi) hq _⟩
  depth hi := by
    obtain ⟨_, py⟩ := (g.met hi).size
    obtain ⟨_, pf⟩ := (g.den hi).size
    obtain ⟨r, pr⟩ := clear.take_sized (stripes g hi).1 .metric py
    obtain ⟨s, ps⟩ := clear.take_sized (stripes g hi).2 .density pf
    exact ⟨min r s, fun _ hq => (pr _ hq).mono (min_le_left ..),
      fun _ hq => (ps _ hq).mono (min_le_right ..)⟩
  symm hi _ hq := clear.take_symm (stripes g hi).2 _ hq
  fields hi _ hq := clear.take_symm (stripes g hi).1 _ hq

theorem strikes :
    a.frame.Strikes (a.bar p t) (Nugget.board o p a.sky (enc 0 0 a.pulse))
      (fun i => (t i).phi) where
  fits := clear.fits
  smooth I _ _ := by
    obtain ⟨hol, near⟩ := g.board_smooth clear.valid a.sky (enc 0 0 a.pulse) I _
    exact ⟨hol, near⟩
  dc := g.board_zero ..
  chord := h.chord
  metric hi := by
    rw [Nugget.board_pos hi, ← Row.phi_sum]
    exact clear.met (stripes g hi).1
  density hi := by
    rw [g.push _ _ _ a.frame rfl, ← Row.phi_sum]
    exact clear.den (stripes g hi).2

variable [Forge.Smith]

theorem equations : (a.bar p t).Equations := Forge.Smith.strike (strikes clear h g)

theorem estimates : (a.bar p t).Estimates w :=
  Forge.Smith.estimates (equations clear h g) (hot clear h g)

end Printed

theorem take_sub (k t) (f g : Packet b.page) (q) :
    a.take k t (f-g) q = a.take k t f q - a.take k t g q := by
  have sub : (f-g).seats = f.seats - g.seats :=
    seat_sub (fun z => f z.1 z.2) (fun z => g z.1 z.2)
  unfold take
  rw [sub, Pi.sub_apply, Pi.sub_apply]
  cases k <;> dsimp only [Form.toGlass] <;> rw [mul_sub, sub_mul, smul_sub, smul_sub]

abbrev Bent (t : Row b.page) := a.space.Chord t.hz t.phi

variable [ArcTheory] {a}

section
omit [Socket]

omit [ArcTheory] in
theorem Bent.zero : a.Bent 0 where
  hol _ _ := .const 0
  grad x _ v := by
    change difZ (fun _ => (0 : K)) x v = 0 ⬝ᵥ v
    simp

theorem Bent.add {t u} (ht : a.Bent t) (hu : a.Bent u) : a.Bent (t+u) where
  hol x hx := (ht.hol x hx).add (hu.hol x hx)
  grad x hx v :=
    ((ht.hol x hx).difZ_add (hu.hol x hx) v).trans (by
      change _ = (t.hz x + u.hz x) ⬝ᵥ v
      rw [add_dotProduct, ht.grad x hx, hu.grad x hx])

theorem Bent.sum {t : σ → Row b.page} (h : ∀ i, a.Bent (t i)) (I) :
    a.Bent (∑ i ∈ I, t i) :=
  Finset.sum_induction _ a.Bent (fun _ _ => Bent.add) Bent.zero (fun i _ => h i)

end

theorem Printed.pre_eq [Finite σ] [IntegrationTheory] [FourierTheory] [Cal.ZoomTheory]
    [Forge.Smith] {w} {p : Sample b.page σ} {t : σ → Row b.page}
    (clear : a.Clear s w) (h : a.Printed s w t) (g : Nugget o s p (fun i => (t i).key))
    {I} (hn : I.Nonempty) {q} (hq : q ∈ a.S) :
    (a.bar p t).pre I q = a.take .density (∑ i ∈ I, t i)
      ((p.grit o.rig I).F - libra o.rig (p.grit o.rig I).y) q := by
  rw [take_sub, Forge.Bar.pre, Pi.sub_apply,
    ← clear.lin (stripes g hn).1 (Bent.sum h.chord I) hq, Row.hz_sum]
  rfl

end Pose

end

open ZoomCalc Place Aurora Ext.Raw Aurora.Raw
open scoped Matrix ArrayFast Classical

/-! ## Off-slot lemma -/

variable {σ : Type} [Finite σ]

namespace Miss

open Series

section

variable {R : Type} [CommRing R]

def hush (i : σ) (f : Series σ R) : Series σ R :=
  ⟨fun n => if n i = 0 then f n else 0⟩

omit [Finite σ] in
theorem hush_apply (i : σ) (f : Series σ R) (n : MI σ) :
    hush i f n = if n i = 0 then f n else 0 := rfl

def hushHom (i : σ) : Series σ R →+* Series σ R where
  toFun := hush i
  map_zero' := by ext; rw [hush_apply]; split <;> rfl
  map_add' x y := by ext; simp only [hush_apply, Series.add_apply]; split; rfl; rw [zero_add]
  map_one' := by ext n; simp only [hush_apply, one_apply]; by_cases n = 0 <;> simp [*]
  map_mul' x y := by
    ext n
    rw [hush_apply, mul_apply, mul_apply, Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [hush_apply, ← MI.mem_split.mp hz, Pi.add_apply, Nat.add_eq_zero_iff]
    by_cases h : z.1 i = 0 <;> simp [h]

variable {ι : Type} {i : σ} {n : MI σ}

theorem soft (g : Matrix ι ι (Series σ R)) (m) :
    mat (g.map (hushHom i)) m = if m i = 0 then mat g m else 0 := by
  ext a b
  rw [mat_apply, Matrix.map_apply]
  change (if m i = 0 then (g a b) m else 0) = _
  split <;> rfl

def Mute (i : σ) (n : MI σ) (g : Matrix ι ι (Series σ R)) : Prop :=
  ∀ m, m < n → m i ≠ 0 → mat g m = 0

theorem Mute.agree {g : Matrix ι ι (Series σ R)} (h : Mute i n g) :
    Agree {m | m < n} (mat g) (mat (g.map (hushHom i))) := by
  intro m hm
  rw [soft]
  split
  · rfl
  · exact h m hm ‹_›

theorem hush_C (i : σ) (a : R) : hushHom i (C a) = C a := by
  ext n
  rw [show hushHom i (C a) n = _ from hush_apply .., C_apply]
  by_cases n = 0 <;> simp [*]

/-- If a leaf misses every proper term, the density there is just the
linearized density. Use the top coefficient theorem after muting that
leaf. Here stated for arbitrary powers of variables. -/
theorem missing [Fintype ι] [DecidableEq ι] [Algebra ℚ R] (Λ : R)
    {g : Matrix ι ι (Series σ R)} {dg : ι → Matrix ι ι (Series σ R)}
    {ddg : ι → ι → Matrix ι ι (Series σ R)} {μ : Series σ R}
    (hit : n i ≠ 0) (ha : EE.IsMetric (mat g 0))
    (h : Mute i n g) (hd : ∀ j, Mute i n (dg j)) (hdd : ∀ j k, Mute i n (ddg j k))
    (he : μ * μ = -1 * g.det) (hu : IsUnit (μ 0)) :
    mat (EE.density (C Λ) μ g g⁻¹ dg ddg) n =
      EE.linDensity Λ (μ 0) (mat g 0) (mat g 0)⁻¹
        (fun a => mat (dg a) 0) (fun a b => mat (ddg a b) 0)
        (mat g n) (fun a => mat (dg a) n) (fun a b => mat (ddg a b) n) := by
  have n0 : n ≠ 0 := fun e => hit (by rw [e]; rfl)
  have he' : hushHom i μ * hushHom i μ = -1 * (g.map (hushHom i)).det := by
    rw [← map_mul, he, map_mul, map_neg, map_one, RingHom.map_det]
    rfl
  have c0 : μ 0 = hushHom i μ 0 := by
    change _ = if (0 : MI σ) i = 0 then μ 0 else 0
    simp
  have j := EE.density_top n0 h.agree ha
    (fun j => (hd j).agree) (fun j k => (hdd j k).agree) he he' hu c0 (C Λ)
  have e := EE.map_density (hushHom i) (C Λ) μ g g⁻¹ dg ddg
  rw [hush_C, ← EE.inv_map _ ((unit_mat_iff g).mpr ha.isUnit_det)] at e
  rw [← e] at j
  simpa only [soft, ite_eq_right hit, sub_zero, C_zero] using j

end

open EE.Formal

variable [Zoom] [Cal.ZoomTheory]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem peeled (Λ : KC) {g : Tensor σ ι K KC} {x : ι → K} {i : σ} {n : MI σ}
    {v : (ι → K) → KC}
    (hit : n i ≠ 0)
    (sym : (g 0 x).IsSymm) (det : (g 0 x).det ≠ 0) (sq : v x ^ 2 = -(g 0 x).det)
    (ne : ∀ m, m < n → m i ≠ 0 → NearZ x {z | g m z = 0}) :
    density (C Λ) (EE.Formal.vol g v) g n x =
      EE.Spot.linDensity Λ v (g 0) (g n) x := by
  let p := EE.Formal.pack (EE.Formal.vol g v) x
  have dc : p 0 = v x := congrFun (vol_zero ..) x
  have unit : IsUnit (p 0) := isUnit_iff_ne_zero.mpr <| by
    rw [dc]
    exact fun e => det (by simpa [e] using sq.symm)
  have sq' : p * p = -1 * (packM g x).det := by
    rw [neg_one_mul, ← pow_two]
    exact pack_vol_sq det sq
  have atM (g : Tensor σ ι K KC) : mat (packM g x) n = g n x := rfl
  rw [← atM]
  rw [packM_density, upper_eq_inv det]
  have nice : Cal.niceM (fun _ => (0 : Matrix ι ι KC)) x := fun _ _ => show HolAt _ x from .const _
  have eq (m) (lt : m < n) (ms : m i ≠ 0) : (fun _ => 0) =ᶠ[Cal.hood x] g m :=
    Filter.EventuallyEq.symm (ne m lt ms)
  have dm (j) : Mute i n (packDM g x j) := by
    intro m lt ms
    change EE.Spot.dm (g m) x j = 0
    rw [← EE.Spot.dm_linear.congr nice (eq m lt ms), EE.Spot.dm_linear.zero]
    rfl
  have ddm (j k) : Mute i n (packDDM g x j k) := by
    intro m lt ms
    change EE.Spot.ddm (g m) x j k = 0
    rw [← EE.Spot.ddm_linear.congr nice (eq m lt ms), EE.Spot.ddm_linear.zero]
    rfl
  have ym : Mute i n (packM g x) := fun m lt ms => (ne m lt ms).mem
  have mtr : EE.IsMetric (mat (packM g x) 0) := ⟨sym, isUnit_iff_ne_zero.mpr det⟩
  have result := missing Λ hit mtr ym dm ddm sq' unit
  rw [dc] at result
  exact result

end Miss

open EE.Formal Series

variable [Zoom] [Cal.ZoomTheory]

/-- At a squarefree index. -/
theorem vacant (Λ : KC) {Y : Finset σ → MF} {x : K4} {I} {i} (hi : i ∈ I)
    (sym : (Y ∅ x).IsSymm) (pos : 0 < (-(Y ∅ x).det).re)
    (ne : ∀ J, J ⊂ I → i ∈ J → NearZ x {z | Y J z = 0}) :
    let g := squarefree Y
    density (C Λ) (EE.Formal.vol g (Raw.vol (g 0))) g (MI.mark I) x =
      L Λ (Y ∅) (Y I) x := by
  intro g
  have m (J) : g (MI.mark J) = Y J := squarefree_mark ..
  have dc : g 0 = Y ∅ := by simpa using m ∅
  rw [← dc] at sym pos ⊢
  have det : (g 0 x).det ≠ 0 := fun e => by simp [e] at pos
  have sq : Raw.vol (g 0) x ^ 2 = -(g 0 x).det := KC.sq_sqrt pos
  have hit : MI.mark I i ≠ 0 := by simp [MI.mark_apply, hi]
  rw [Miss.peeled Λ hit sym det sq]
  · rw [m]; rfl
  intro d lt hit
  obtain ⟨J, sub, rfl⟩ := MI.exists_mark lt.le
  rw [m]
  exact ne J ⟨sub, fun e => lt.not_ge (MI.mark_le_mark.mpr e)⟩ (by
    by_contra nz; simp [MI.mark_apply, nz] at hit)

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] {b : Book}
variable [FourierTheory] [IntegrationTheory]

namespace Nugget

variable {o : Office b} {s : Show o.toJar} {p : Sample b.page σ} {w : σ → Label b.page}
variable (h : Nugget o s p w) (hv : o.oracle.Valid)
include h hv

/-- In a pilot sample, a leaf miss in all proper coefficients
locally implies that the density is just linear response. -/
theorem miss {x v θ I i} (hi : i ∈ I)
    (misses : ∀ J, J ⊂ I → i ∈ J → NearZ x
      {z | Packet.seats (p.grit o.rig J).y (v,θ,z) (∑ j ∈ J, w j) = 0}) :
    Packet.seats (p.grit o.rig I).F (v,θ,x) (∑ j ∈ I, w j) =
      (libra o.rig (p.grit o.rig I).y).seats (v,θ,x) (∑ j ∈ I, w j) := by
  have ne : I.Nonempty := ⟨i, hi⟩
  obtain ⟨y, f⟩ := h.stripes ne
  rw [y.libra_eq, f.seat_eq]
  let c : Forge.Frame := ⟨0,0,o.oracle.venue v,0,o.oracle.Λ⟩
  have e (J : Finset σ) (hJ : J.Nonempty) :
      board o p v (enc 0 0 θ) J = still v θ (p.grit o.rig J).y := board_pos hJ ..
  rw [← e _ ne, ← h.board_zero v (enc 0 0 θ), still, ← h.push _ _ _ c rfl]
  apply vacant _ hi
  · rw [h.board_zero]; exact (hv.patch v x).symm _ mem_disc_self
  · rw [h.board_zero]; exact (hv.patch v x).pos
  intro J sub ji
  have hJ : J.Nonempty := ⟨i, ji⟩
  rw [e J hJ]
  obtain ⟨r, hz⟩ := misses J sub ji
  exact ⟨r, fun z zmem => ((h.stripes hJ).1.seat_eq v θ z).symm.trans (hz zmem)⟩

end Nugget

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
