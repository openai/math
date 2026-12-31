module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Hamiltonian flows with small motion

We wrap the general theory of ODEs over K for a regime important to
averaging: a family of Hamiltonians with an evolution time parameter
`s` in the disc of price zero (the homotopy clock). They are regular on
some width and have vector field smaller in price than this width.
Thus we get integral curves without having to shrink width. We prove
symplecticity via differentiation with respect to `s`, using the mean
value theorem (all quantities involved lift).

* `Thin`: general vector field. We allow a spectator parameter.
* `ThinGenerator`: Hamiltonian case.
* `ThinGenerator.hcanon`: preservation of Liouville for homogeneous generators.
* `ThinGenerator.traces`: effect on an evolving Hamiltonian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Set

variable [Zoom]

variable {n : ℕ} {z y : Phase n} {U : Set (Phase n)}
variable {v a b t : K} {w d : ℝ}

/-! ## Clock -/

@[expose] def clock : Set K := {s | Price 0 s}

namespace Clock

theorem ord : (clock : Set K).OrdConnected where
  out' a ha b hb t ht := by
    have h : Price 0 (t - a) :=
      (Price.sub hb ha).of_le (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a)
    exact (sub_add_cancel t a) ▸ h.add ha

theorem disc_subset (ha : Price 0 a) (hw : 0 ≤ w) : disc w a ⊆ clock :=
  fun t ht => (sub_add_cancel t a) ▸ ((mem_disc.mp (disc_anti hw ht)).price.add ha)

theorem near (ha : Price 0 a) : NearZ a clock := ⟨0,disc_subset ha le_rfl⟩

theorem integral [GenericTheory] [IntegrationTheory] {f : K → Phase n} (hf : LiftsOn f clock)
    (hp : ∀ t ∈ clock, Price d (f t)) (ha : Price 0 a) (hb : Price 0 b) :
    Price d (∫ᶻ t in a..b, f t) := by
  have hs : (boxZ a b).set ⊆ clock := by
    rw [boxZ_set_k]
    exact ord.uIcc_subset ha hb
  rw [← zero_add d]
  exact price_integralZ_finite (by rw [boxZ_mass_k]; exact hb.sub ha) (hf.mono hs)
    fun _ ht => hp _ (hs ht)

end Clock

section
variable [IntegrationTheory] {f f' : K → K}

/-- Closed interval variant that works even on a singleton. -/
theorem intermediate (hf : LiftsOn f (uIcc a b))
    (h : ∀ t ∈ uIcc a b, HasDifZ f t 1 (f' t)) :
    ∃ t ∈ uIcc a b, f b - f a = f' t * (b-a) := by
  have pos {a b} (hab : a < b) (hf : LiftsOn f (uIcc a b))
      (h : ∀ t ∈ uIcc a b, HasDifZ f t 1 (f' t)) :
      ∃ t ∈ uIcc a b, f b - f a = f' t * (b-a) := by
    rw [uIcc_of_le hab.le] at hf h ⊢
    obtain ⟨t, ht, he⟩ := mean_valueZ hab hf (fun t ht => h t (Ioo_subset_Icc_self ht))
    exact ⟨t,Ioo_subset_Icc_self ht,he⟩
  rcases lt_trichotomy a b with l|rfl|l
  · exact pos l hf h
  · exact ⟨a,left_mem_uIcc,by simp⟩
  rw [uIcc_comm] at hf h ⊢
  obtain ⟨t,ht,e⟩ := pos l hf h
  exact ⟨t,ht,by rw [← neg_sub a b, mul_neg, ← e, neg_sub]⟩

theorem equal_end (hf : LiftsOn f (uIcc a b))
    (h : ∀ t ∈ uIcc a b, HasDifZ f t 1 0) :
    f b = f a := by
  obtain ⟨_,_,e⟩ := intermediate (f' := fun _ => 0) hf h
  exact sub_eq_zero.mp (e.trans (zero_mul _))

theorem Clock.equal (hf : LiftsOn f clock)
    (h : ∀ t ∈ clock, HasDifZ f t 1 0) (ha : Price 0 a) (hb : Price 0 b) :
    f b = f a :=
  equal_end (hf.mono (ord.uIcc_subset ha hb)) (fun t ht => h t (ord.uIcc_subset ha hb ht))

end

/-! ## Hypotheses -/

/-- In order: spectator, clock, phase. -/
@[expose] def jointly {A : Type} (f : K → K → Phase n → A)
    (x : K × K × Phase n) : A := f x.1 x.2.1 x.2.2

@[expose] def region (U : Set (Phase n)) := (@univ K) ×ˢ (clock ×ˢ U)

/-- A regular ODE with motion thinner than the width. -/
structure Thin (w d : ℝ) (U : Set (Phase n)) (F : K → K → Phase n → Phase n) : Prop where
  width : 0 ≤ w
  gap : w < d
  thick {z : _} : z ∈ U → disc w z ⊆ U
  hol (x) : x ∈ region U → Hol (jointly F) (disc w x)
  lifts : LiftsOn (jointly F) (region U)
  price (v : K) {t : K} {z : _} : Price 0 t → z ∈ U → Price d (F v t z)

variable {F : K → K → Phase n → Phase n}

/-! ## Existence and bounds -/

namespace Thin

theorem hol_slice (h : Thin w d U F) (v : K) (ht : Price 0 t) (hz : z ∈ U) :
    Hol (F v t) (disc w z) :=
  (h.hol (v,t,z) ⟨trivial,ht,hz⟩).comp
    ((Hol.const v).pair ((Hol.const t).pair .id)) fun y hy => by
      rw [disc_prod, disc_prod]
      exact ⟨mem_disc_self,mem_disc_self,hy⟩

variable [ArcTheory] [GenericTheory]

theorem soft (h : Thin w d U F) (v : K) (hz : z ∈ U) :
    ∃ L, FlowSoftZ (F v) clock (fun _ => disc w z) L := by
  obtain ⟨p,hp,hpd⟩ := exists_between (sub_pos.mpr h.gap)
  refine ⟨fun _ => mon p, FlowSoftZ.of_limited ?_ ?_ (.const _) (fun _ _ => (mon_pos _).le) ?_⟩
  · exact h.lifts.comp ((LiftsOn.const v).pair .id)
      (fun _ hx => ⟨trivial,hx.1,h.thick hz hx.2⟩)
  · intro t ht
    exact ((h.hol_slice v ht hz).priceLip_disc (fun _ hx => h.price v ht (h.thick hz hx))).sizeLip
      hpd (mon_pos p).le (ExactPrice.mon p).low
  intro a b hab
  use 1
  rw [map_one, integralZ_const_boxZ, Cart.content_k, smul_eq_mul]
  have h0 : Price 0 (b - a) := Price.sub (hab right_mem_uIcc) (hab left_mem_uIcc)
  have ht : High 0 ((b - a)*mon p) := (h0.mul (.mon p)).high (by simpa using hp)
  simpa using ht.abs_lt_mon.le

end Thin

/-- Endpoint flow map at a fixed starting time, varying spectator,
ending time and initial phase point. -/
@[expose] def transit (F : K → K → Phase n → Phase n)
    (a v b : K) (z : Phase n) := flowZ (F v) a z b

theorem transit_same (F : K → K → Phase n → Phase n) (a v : K) :
    transit F a v a = fun z => z :=
  funext fun _ => (flowZ_self ..)

namespace Thin

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [SolveTheory]

private theorem start (h : Thin w d U F) (v : K) (ha : Price 0 a) (hz : z ∈ U) :
    FlowZ (F v) (flowZ (F v) a z) clock ∧
      ∀ t ∈ clock, transit F a v t z ∈ disc w z := by
  obtain ⟨L,hL⟩ := h.soft v hz
  refine hL.ivp_disc Clock.ord ha (.const z) ?_
  intro t ht
  rw [defectZ, sub_self, zero_sub]
  have hf := hL.lifts_rhs (.const z) (fun _ _ => mem_disc_self)
  exact ((Clock.integral hf (fun _ hs => h.price v hs hz) ha ht).high h.gap).neg

theorem flow (h : Thin w d U F) (v : K) (ha : Price 0 a) (hz : z ∈ U) :
    FlowZ (F v) (flowZ (F v) a z) clock :=
  (h.start v ha hz).1

theorem disc_transit (h : Thin w d U F) (v : K) (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U) :
    transit F a v b z ∈ disc w z :=
  (h.start v ha hz).2 b hb

theorem land (h : Thin w d U F) (v : K) (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U) :
    transit F a v b z ∈ U :=
  h.thick hz (h.disc_transit v ha hb hz)

theorem move (h : Thin w d U F) (v : K) (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U) :
    Price d (transit F a v b z - z) := by
  have hf := h.flow v ha hz
  have e := hf.sub (Clock.ord.uIcc_subset ha hb)
  rw [flowZ_self] at e
  rw [transit, e]
  exact Clock.integral hf.lifts_rhs (fun _ ht => h.price v ht (h.land v ha ht hz)) ha hb

theorem step (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (ht : Price 0 t) (hz : z ∈ U) :
    transit F a v b z = transit F t v b (transit F a v t z) :=
  ((h.flow v ha hz).flow_eq (Clock.ord.uIcc_subset ht hb)).symm

theorem back (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U) :
    transit F b v a (transit F a v b z) = z :=
  (h.step v ha ha hb hz).symm.trans (flowZ_self ..)

theorem deriv (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (ht : Price 0 t) (hz : z ∈ U) :
    HasDifZ (fun s => transit F a v s z) t 1 (F v t (transit F a v t z)) :=
  (h.flow v ha hz).toSolvesZ.hasDifZ (Clock.near ht)

/-- Identify the path given liftability, domain and evolution
throughout the clock. Useful for showing two flows intertwinable. -/
theorem follow (h : Thin w d U F) (v : K) (ha : Price 0 a) (hb : Price 0 b)
    {p : K → Phase n} (hl : LiftsOn p clock) (hm : MapsTo p clock U)
    (hd : ∀ t ∈ clock, HasDifZ p t 1 (F v t (p t))) :
    transit F a v b (p a) = p b := by
  have hs : SolvesZ (F v) p clock := .of_hasDifZ hl
    (h.lifts.comp ((LiftsOn.const v).pair (LiftsOn.id.pair hl))
      (fun _ ht => ⟨trivial,ht,hm ht⟩))
    (fun _ ht => hd _ ht.mem)
  have hab := Clock.ord.uIcc_subset ha hb
  exact ((h.flow v ha (hm ha)).unique hab (hs.mono hab) (flowZ_self ..).symm).symm

theorem still (h : Thin w d U F) (v : K) (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    (hs : ∀ t ∈ clock, F v t z = 0) :
    transit F a v b z = z :=
  h.follow v ha hb (.const z) (fun _ _ => hz) fun t ht => by
    rw [hs t ht]
    exact HasDifZ.const z

/-! ## Joint regularity -/

theorem lifts_transit (h : Thin w d U F) (ha : Price 0 a) :
    LiftsOn (jointly (transit F a)) (region U) := by
  have sub {x} (hx : x ∈ region U) : uIcc a x.2.1 ⊆ clock :=
    Clock.ord.uIcc_subset ha hx.2.1
  refine liftsOn_flowZ (y := fun x s => transit F a x.1 s x.2.2)
    (D := fun x _ => disc w x.2.2)
    (fun x hx => (h.flow x.1 ha hx.2.2).mono (sub hx))
    ?_ ?_ (.const a) ?_ (LiftsOn.id.snd.fst)
  · exact h.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx =>
      ⟨trivial,sub hx.1 hx.2.1,h.thick hx.1.2.2 hx.2.2⟩)
  · exact fun x hx => .room_disc (fun _ ht => h.disc_transit x.1 ha (sub hx ht) hx.2.2)
  exact LiftsOn.id.snd.snd.congr (fun _ _ => (flowZ_self ..).symm)

/-- Analytic on every disc of the same width. -/
theorem hol_transit (h : Thin w d U F) (ha : Price 0 a) (x) (hx : x ∈ region U) :
    Hol (jointly (transit F a)) (disc w x) := by
  obtain ⟨v,b,z⟩ := x
  obtain ⟨_,hb,hz⟩ := hx
  change Price 0 b at hb
  intro g hg hm
  rw [disc_prod,disc_prod] at hm
  have land {p} (hp : p ∈ delta) : (g p).2.2 ∈ U := h.thick hz (hm hp).2.2
  have sub {p} (hp : p ∈ delta) : uIcc a (g p).2.1 ⊆ clock :=
    Clock.ord.uIcc_subset ha (Clock.disc_subset hb h.width (hm hp).2.1)
  refine arc_solution_moving (y := fun p s => transit F a (g p).1 s (g p).2.2)
    (c := fun p _ => (g p).2.2) (d := w)
    (fun p hp => (h.flow (g p).1 ha (land hp)).toSolvesZ.mono (sub hp))
    (fun p hp => ?_) (fun p _ => .const _) (fun p hp t ht =>
      h.disc_transit _ ha (sub hp ht) (land hp)) (fun _ _ => hg.snd.snd)
    ?_ (hg.snd.snd.congr (fun _ _ => (flowZ_self ..).symm))
  · obtain ⟨L,hL⟩ := h.soft (g p).1 (land hp)
    exact ⟨L,hL.restrict_time (sub hp)⟩
  intro u hu z' hz' hm'
  have hu0 : Price 0 u := Price.one.of_le hu.1 hu.2
  have ht : Price 0 (a + u*(b-a)) := ha.add (by simpa using hu0.mul (hb.sub ha))
  have hr := hg.snd.fst.sub (.const a)
  refine hr.smul (h.hol (v,_,z) ⟨trivial,ht,hz⟩
    (hg.fst.pair (((Arc.const a).add ((Arc.const u).mul hr)).pair hz')) ?_)
  rw [disc_prod,disc_prod]
  intro p hp
  refine ⟨(hm hp).1,?_,disc_subset (hm hp).2.2 (hm' p hp)⟩
  rw [mem_disc]
  simp only [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right]
  simpa using hu0.mul_high (mem_disc.mp (hm hp).2.1)

theorem hol_slice_transit (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (ht : Price 0 t) (hz : z ∈ U) :
    Hol (transit F a v t) (disc w z) :=
  (h.hol_transit ha (v,t,z) ⟨trivial,ht,hz⟩).comp
    ((Hol.const v).pair ((Hol.const t).pair .id)) fun y hy => by
      rw [disc_prod,disc_prod]
      exact ⟨mem_disc_self,mem_disc_self,hy⟩

theorem holAt_transit (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (ht : Price 0 t) (hz : z ∈ U) :
    HolAt (Function.uncurry (transit F a v)) (t,z) :=
  ((h.hol_transit ha (v,t,z) ⟨trivial,ht,hz⟩).atZ (.disc ..)).comp ((HolAt.const v).pair .id)

end Thin

/-! ## Interlude on partial derivatives -/

section
variable {A B C : Type} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [Prices C]

variable [Arcs C] [Cart C]

/-- Partial derivative seen as a direction; no regularity needed. -/
theorem difZ_left (f : A × B → C) (x : A) (y : B) (u) :
    difZ f (x,y) (u,0) = difZ (fun x => f (x,y)) x u :=
  difZ_congr_line (.of_forall fun _ => by congr 1; exact Prod.ext rfl (by simp))

theorem difZ_right (f : A × B → C) (x : A) (y : B) (u) :
    difZ f (x,y) (0,u) = difZ (fun y => f (x,y)) y u :=
  difZ_congr_line (.of_forall fun _ => by congr 1; exact Prod.ext (by simp) rfl)

variable [Prices A] [Arcs A] [Cart A] [Prices B] [Arcs B] [Cart B] [ArcTheory]
variable {f : A × B → C} {x : A}

theorem difZ_split {y : B} (hf : HolAt f (x,y)) (u r) :
    difZ f (x,y) (u,r) =
      difZ (fun x => f (x,y)) x u + difZ (fun y => f (x,y)) y r := by
  rw [← difZ_left, ← difZ_right, ← hf.difZ_dir_add]
  simp

theorem hasDifZ_right_left {y : B} (hf : HolAt f (x,y)) (u r) :
    HasDifZ (fun x => difZ (fun y => f (x,y)) y r) x u
      (difZ (fun y => difZ (fun x => f (x,y)) x u) y r) := by
  have h := (hf.holAt_difZ_const (0,r)).hasDifZ (u,0)
  rw [hf.difZ_comm, difZ_right] at h
  simp only [difZ_left] at h
  refine h.congr_line (.of_forall fun c => ?_)
  rw [← difZ_right, show (x,y) + c • (u,(0 : B)) = (x+c • u,y) from
    Prod.ext rfl (by simp)]

end

/-! ## Variational fields and symplecticity -/

theorem lifts_omega {p q : K → Phase n} {I : Set K} (hp : LiftsOn p I) (hq : LiftsOn q I) :
    LiftsOn (fun t => omega (p t) (q t)) I :=
  (LiftsOn.sum fun i _ => (hp.snd.apply i).mul (hq.fst.apply i)).sub
    (LiftsOn.sum fun i _ => (hp.fst.apply i).mul (hq.snd.apply i))

namespace Thin
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [SolveTheory]

theorem variation (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (ht : Price 0 t) (hz : z ∈ U) (u) :
    HasDifZ (fun s => difZ (transit F a v s) z u) t 1
      (difZ (F v t) (transit F a v t z) (difZ (transit F a v t) z u)) := by
  have hf : HolAt (F v t) (transit F a v t z) := ⟨w,h.hol_slice v ht (h.land v ha ht hz)⟩
  refine (hasDifZ_right_left (h.holAt_transit v ha ht hz) 1 u).congr_value ?_
  rw [← hf.difZ_comp ⟨w,h.hol_slice_transit v ha ht hz⟩]
  exact difZ_congr (Filter.mem_of_superset (NearZ.disc w z)
    fun _ hx => (h.deriv v ha ht (h.thick hz hx)).difZ) _

variable [TransferTheory] [FilterTheory]

theorem lifts_variation (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (hz : z ∈ U) (u) :
    LiftsOn (fun t => difZ (transit F a v t) z u) clock :=
  LiftsOn.difZ_family
    ((h.lifts_transit ha).comp ((LiftsOn.const v).pair .id)
      (fun _ hx => ⟨trivial,hx.1,h.thick hz hx.2⟩))
    (fun _ ht => h.hol_slice_transit v ha ht hz) (.const z) (.const u)

theorem canon_of_symp (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    (hs : ∀ t ∈ clock, ∀ x ∈ U, ∀ u r,
      omega (difZ (F v t) x u) r + omega u (difZ (F v t) x r) = 0) :
    CanonAt (transit F a v b) z := by
  refine ⟨⟨w,h.hol_slice_transit v ha hb hz⟩,fun u r => ?_⟩
  have hl := lifts_omega (h.lifts_variation v ha hz u) (h.lifts_variation v ha hz r)
  refine (Clock.equal hl (fun t ht => ?_) ha hb).trans ?_
  · exact ((h.variation v ha ht hz u).bilinear (h.variation v ha ht hz r) omegaₗ).congr_value
      (hs _ ht _ (h.land v ha ht hz) _ _)
  rw [transit_same, difZ_id, difZ_id]

theorem hcanon_of_symp (h : Thin w d U F) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    (hs : ∀ t ∈ clock, ∀ x ∈ U, ∀ u r,
      omega (difZ (F v t) x u) r + omega u (difZ (F v t) x r) = 0)
    (he : ∀ t ∈ clock, ∀ x ∈ U, difZ (F v t) x (euler x) = euler (F v t x)) :
    HCanonAt (transit F a v b) z := by
  refine (h.canon_of_symp v ha hb hz hs).hCanon fun u => ?_
  rw [← omega_euler, ← omega_euler]
  have hl := lifts_omega ((h.flow v ha hz).lifts.linear eulerₗ) (h.lifts_variation v ha hz u)
  refine (Clock.equal hl (fun t ht => ?_) ha hb).trans ?_
  · have hv := ((h.deriv v ha ht hz).linear eulerₗ).bilinear (h.variation v ha ht hz u) omegaₗ
    refine hv.congr_value ?_
    have H := h.land v ha ht hz
    rw [eulerₗ_apply, ← he _ ht _ H]
    exact hs _ ht _ H _ _
  rw [flowZ_self, transit_same, difZ_id]
  rfl

end Thin

/-! ## Hamiltonian flow -/

theorem price_basis (i : Fin n) : Price 0 (Pi.single i 1 : Fin n → K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

@[expose] def vectorField (G : K → K → Phase n → K) (v t : K) := X (G v t)

/-- Thinness criterion at the level of generating Hamiltonians. -/
structure ThinGenerator (w m : ℝ) (U : Set (Phase n)) (G : K → K → Phase n → K) : Prop where
  width : 0 ≤ w
  gap : w < m - w
  thick {z : _} : z ∈ U → disc w z ⊆ U
  hol (x) : x ∈ region U → Hol (jointly G) (disc w x)
  lifts : LiftsOn (jointly G) (region U)
  price (v : K) {t : K} {z : _} : Price 0 t → z ∈ U → Price m (G v t z)

variable {m : ℝ} {G : K → K → Phase n → K}

namespace ThinGenerator

theorem hol_slice (h : ThinGenerator w m U G) (v : K) (ht : Price 0 t) (hz : z ∈ U) :
    Hol (G v t) (disc w z) :=
  (h.hol (v,t,z) ⟨trivial,ht,hz⟩).comp
    ((Hol.const v).pair ((Hol.const t).pair .id)) fun y hy => by
      rw [disc_prod, disc_prod]
      exact ⟨mem_disc_self,mem_disc_self,hy⟩

private theorem right (u : Phase n) (y : K × K × Phase n) :
    difZ (jointly G) y (0,0,u) = difZ (G y.1 y.2.1) y.2.2 u := by
  obtain ⟨_,_,_⟩ := y
  rw [difZ_right,difZ_right]
  rfl

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem thin (h : ThinGenerator w m U G) : Thin w (m-w) U (vectorField G) where
  width := h.width
  gap := h.gap
  thick := h.thick
  hol x hx := by
    have hD u : Hol (fun y => difZ (G y.1 y.2.1) y.2.2 u) (disc w x) :=
      ((h.hol x hx).hol_difZ_const (.disc ..) (0,0,u)).congr (fun y _ => right u y)
    exact (hol_pi_iff.mpr fun _ => hD _).pair
      (hol_pi_iff.mpr fun _ => hD _).neg
  lifts := by
    have hl := h.lifts.difZ_local (fun x hx => ⟨by
      rw [disc_prod, disc_prod]
      exact fun _ hy =>
        ⟨trivial,Clock.disc_subset hx.2.1 h.width hy.2.1,h.thick hx.2.2 hy.2.2⟩,
      h.hol x hx⟩)
    have hD u : LiftsOn (fun y => difZ (G y.1 y.2.1) y.2.2 u) (region U) :=
      (hl.comp (LiftsOn.id.pair (.const (0,0,u))) (fun _ hx => ⟨hx,trivial⟩)).congr
        (fun y _ => right u y)
    exact (LiftsOn.pi fun _ => hD _).pair
      (LiftsOn.pi fun _ => hD _).neg
  price v _ _ ht hz := by
    have hD u (hu : Price 0 u) := (h.hol_slice v ht hz).price_difZ_disc
      (fun _ hx => h.price _ ht (h.thick hz hx)) mem_disc_self hu
    rw [add_zero] at hD
    exact ⟨fun i => hD _ ⟨.zero,price_basis i⟩,
      fun i => (hD _ ⟨price_basis i,.zero⟩).neg⟩

variable [GenericTheory] [IntegrationTheory] [SolveTheory]

theorem canon (h : ThinGenerator w m U G) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U) :
    CanonAt (transit (vectorField G) a v b) z :=
  h.thin.canon_of_symp v ha hb hz
    (fun _ ht _ hx => difZ_X_symp ⟨w,h.hol_slice v ht hx⟩)

theorem hcanon (h : ThinGenerator w m U G) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    (he : ∀ t ∈ clock, ∀ x ∈ U, difZ (G v t) x (euler x) = G v t x) :
    HCanonAt (transit (vectorField G) a v b) z :=
  h.thin.hcanon_of_symp v ha hb hz
    (fun _ ht _ hx => difZ_X_symp ⟨w,h.hol_slice v ht hx⟩)
    (fun _ ht _ hx => difZ_X_euler ⟨⟨w,h.hol_slice v ht hx⟩,
      Filter.mem_of_superset (NearZ.disc w _) fun _ hy =>
        (he _ ht _ (h.thick hx hy)).trans (one_smul K _).symm⟩)

/-- Action, including variation of the ending time. -/
theorem liouville_moving (h : ThinGenerator w m U G) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    (he : ∀ t ∈ clock, ∀ x ∈ U, difZ (G v t) x (euler x) = G v t x) (r u) :
    let φ := transit (vectorField G) a v
    liouville (φ b z) (difZ (Function.uncurry φ) (b,z) (r,u)) =
      r * G v b (φ b z) + liouville z u := by
  intro φ
  have haφ := h.thin.holAt_transit v ha hb hz
  have hy : φ b z ∈ U := h.thin.land v ha hb hz
  have ht : difZ (fun t => φ t z) b r = r • X (G v b) (φ b z) := by
    have h1 : HolAt (fun t => φ t z) b :=
      haφ.comp (f := fun t => (t,z)) (HolAt.id.pair (.const z))
    have h2 : difZ (fun t => φ t z) b 1 = X (G v b) (φ b z) := (h.thin.deriv v ha hb hz).difZ
    rw [h1.difZ_eq_smul,h2]
  rw [difZ_split haφ, ← liouvilleₗ_apply, map_add]
  change _ + liouville (φ b z) (difZ (φ b) z u) = _
  rw [(h.hcanon v ha hb hz he).liouville]
  change liouvilleₗ (φ b z) (difZ (fun t => φ t z) b r) + _ = _
  rw [ht,map_smul,liouvilleₗ_apply,
    liouville_X ⟨w,h.hol_slice v hb hy⟩, he b hb _ hy, smul_eq_mul]

/-- Comparison along a flow line.

`L` is an evolving Hamiltonian. At a selected precision, the test for
its homotopy equation need only hold along this line. -/
theorem traces (h : ThinGenerator w m U G) (v : K)
    (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    {L : K → Phase n → K} (hl : LiftsOn (Function.uncurry L) (clock ×ˢ U))
    (hr : ∀ x ∈ clock ×ˢ U, HolAt (Function.uncurry L) x)
    (ht : ∀ t ∈ uIcc a b, let y := transit (vectorField G) a v t z
      Price d (difZ (fun s => L s y) t 1 + br (G v t) (L t) y)) :
    Price d (L b (transit (vectorField G) a v b z) - L a z) := by
  have hab := Clock.ord.uIcc_subset ha hb
  let f (t) := transit (vectorField G) a v t z
  have hm : MapsTo f clock U := fun _ ht => h.thin.land v ha ht hz
  have hf : LiftsOn (fun t => L t (f t)) clock :=
    hl.comp (LiftsOn.id.pair (h.thin.flow v ha hz).lifts) (fun _ ht => ⟨ht,hm ht⟩)
  have hd t (ht' : t ∈ uIcc a b) := hr (t,f t) ⟨hab ht',hm (hab ht')⟩
  obtain ⟨t,ht',e⟩ := intermediate (hf.mono hab) (fun t h' =>
    (HasDifZ.id.pair (h.thin.deriv v ha (hab h') hz)).comp (hd t h'))
  rw [difZ_split (hd t ht'), show f a = z from flowZ_self ..] at e
  change Price d (L b (f b) - L a z)
  rw [e, ← add_zero d]
  exact (ht t ht').mul (hb.sub ha)

end ThinGenerator

/-! ## Intertwining the flow -/

variable [ArcTheory] {f : Phase n → Phase n} {c : K}

theorem difZ_X_of_conformal (hf : HolAt f z)
    (hc : c ≠ 0) (hfω : ∀ u r, omega (difZ f z u) (difZ f z r) = c * omega u r)
    {g k : Phase n → K} (hg : HolAt g z) (hk : HolAt k (f z))
    (he : ∀ᶠ x in nhdsZ z, k (f x) = c • g x) :
    difZ f z (X g z) = X k (f z) := by
  have hin : Function.Injective (difZ f z) := fun _ _ e => ext_omega fun r =>
    mul_left_cancel₀ hc (by rw [← hfω,← hfω,e])
  have hsur : Function.Surjective (difZ f z) :=
    LinearMap.surjective_of_injective (f := hf.difZLinear) hin
  refine ext_omega fun u => ?_
  obtain ⟨u,rfl⟩ := hsur u
  rw [hfω, omega_X hg, omega_X hk, ← hk.difZ_comp hf, difZ_congr he, hg.difZ_const_smul, mul_neg]
  rfl

variable [GenericTheory] [IntegrationTheory] [SolveTheory] [TransferTheory] [FilterTheory]

/-- Compatibility, applicable also to dilation (not just canonical
transformations). -/
theorem ThinGenerator.intertwines (h : ThinGenerator w m U G)
    {L : K → K → Phase n → K} (hL : ThinGenerator w m U L)
    (v : K) (ha : Price 0 a) (hb : Price 0 b) (hz : z ∈ U)
    (hl : LiftsOn f U) (hr : ∀ x ∈ U, HolAt f x) (hm : MapsTo f U U)
    (hc : c ≠ 0)
    (hfω : ∀ x ∈ U, ∀ u r, omega (difZ f x u) (difZ f x r) = c * omega u r)
    (he : ∀ t ∈ clock, ∀ x ∈ U, L v t (f x) = c * G v t x) :
    transit (vectorField L) a v b (f z) = f (transit (vectorField G) a v b z) := by
  have hu : MapsTo (flowZ (vectorField G v) a z) clock U :=
    fun _ ht => h.thin.land v ha ht hz
  have hf := hl.comp (h.thin.flow v ha hz).lifts hu
  refine Eq.trans ?_ (hL.thin.follow v ha hb hf (hm.comp hu) (fun t ht => ?_))
  · rw [flowZ_self]
  refine ((h.thin.deriv v ha ht hz).comp (hr _ (hu ht))).congr_value ?_
  exact difZ_X_of_conformal (hr _ (hu ht)) hc (hfω _ (hu ht))
    ⟨w,h.hol_slice v ht (hu ht)⟩ ⟨w,hL.hol_slice v ht (hm (hu ht))⟩
    (Filter.mem_of_superset (NearZ.disc w _) fun _ hx => he _ ht _ (h.thick (hu ht) hx))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK
