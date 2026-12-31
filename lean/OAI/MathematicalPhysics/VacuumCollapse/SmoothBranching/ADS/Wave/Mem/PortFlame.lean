module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortKindling

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Tangent diagram for release

Reflecting proof. (ADS hcell.) Compare the KKT linearization to the cell Jacobian.
The main lemma `Seat.Burn.identity` differentiates through moving readout,
including constraint rows and the dilation lock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Engine Filter

/-! ## Calculus preliminaries -/

section
variable [Zoom]

theorem port_delta : ∀ᶠ t in nhdsZ (0:K), t ∈ delta := by
  simpa only [mem_delta, sub_zero] using eventually_high_nhdsZ (x := (0:K)) 0

variable {E F : Type} [AddCommGroup E] [Module K E] [Prices E]

theorem port_dif {f : K → E} {x} (z : f 0 = 0) :
    HasDifZ f 0 1 x ↔ LimZ (puncturedZ 0) (fun t : K => t⁻¹ • f t) x := by
  simp only [hasDifZ_iff_limZ, smul_eq_mul, mul_one, zero_add, z, sub_zero]

theorem port_limit [ArcTheory] [Arcs E] [Gauze E] {p} {f : K → E}
    (h : Arc f) (b : ∀ t ∈ delta, Price p (f t)) :
    LimZ (puncturedZ 0) f (f 0) := by
  intro q
  refine Eventually.filter_mono puncturedZ_le ?_
  filter_upwards [port_delta, eventually_high_nhdsZ (q-p)] with t ht d
  refine Gauze.price fun e => ?_
  rw [e.sub]
  exact ((e.arc h).price_sub (fun _ ht => e.price (b _ ht)) ht zero_mem_delta d.price).mono
    (by linarith)

theorem port_direct [ArcTheory] [Arcs E] [Gauze E] {p} {f : K → E}
    (h : Arc f) (b : ∀ t ∈ delta, Price p (f t)) :
    HasDifZ (fun t => t • f t) 0 1 (f 0) :=
  (port_dif (f := fun t => t • f t) (zero_smul ..)).mpr ((port_limit h b).congr
    (eventually_ne_puncturedZ.mono fun _ ht => (inv_smul_smul₀ ht _).symm))

variable [AddCommGroup F] [Module K F] [Prices F] [PriceGroup F]

/-- Differentiation through moving readout, at a zero of the input. -/
theorem port_read {L : K → E →ₗ[K] F} {u : K → E} {a} (d : HasDifZ u 0 1 a) (z : u 0 = 0)
    (l : LimZ (puncturedZ 0) (fun t => L t a) (L 0 a)) (cost)
    (b : ∀ t ∈ delta, ∀ q, Price q (t⁻¹ • u t - a) →
      Price (q-cost) (L t (t⁻¹ • u t - a))) :
    HasDifZ (fun t => L t (u t)) 0 1 (L 0 a) := by
  refine (port_dif (by rw [z, map_zero])).mpr ?_
  intro p
  filter_upwards [l p, (port_dif z).mp d (p+cost), port_delta.filter_mono puncturedZ_le]
    with t h g ht
  rw [← map_smul, ← sub_add_sub_cancel _ (L t a), ← map_sub]
  exact ((b t ht _ g).mono (by linarith)).add h

end

variable [Request] [Design] [Block] [Loom]

theorem slots_dif {u : K → Word} {g : K → GeoVec} {b : K → K} {x y z}
    (h : HasDifZ u 0 1 x) (k : HasDifZ g 0 1 y) (l : HasDifZ b 0 1 z) :
    HasDifZ (fun t => slots (u t) (g t) (b t)) 0 1 (slots x y z) := by
  refine hasDifZ_iff_limZ.mpr ?_
  intro p
  filter_upwards [h.limZ p, k.limZ p, l.limZ p] with t ht kt lt
  rw [Vars.price_iff]
  simp only [Vars.sub_m, Vars.sub_f, Vars.sub_u, Vars.sub_nu, Vars.sub_b, Vars.sub_geo,
    Vars.sub_harm, Vars.smul_m, Vars.smul_f, Vars.smul_u, Vars.smul_nu, Vars.smul_b,
    Vars.smul_geo, Vars.smul_harm, slots, Vars.zero_m, Vars.zero_f, Vars.zero_u,
    Vars.zero_harm, sub_self, smul_zero]
  exact ⟨Price.zero, Price.zero, Price.zero, ht, lt, kt, Price.zero⟩

theorem rod_arc_price {m : K → Stem} {g : K → GeoVec}
    (h : Arc (fun t => (m t).geoCol)) (k : Arc g) {p q}
    (f : ∀ t ∈ delta, Price p (m t).geoCol) (e : ∀ t ∈ delta, Price q (g t))
    [ArcTheory] :
    HasDifZ (fun t => (m t).rod (t • g t)) 0 1 ((m 0).rod (g 0)) := by
  have u (t) : (m t).rod (t • g t) = t • (m t).rod (g t) := by
    simp only [Stem.rod_eq, Pi.smul_apply, smul_assoc, Finset.smul_sum]
  simp only [u]
  refine port_direct (p := q+p) (Seat.rod_arc h k) ?_
  intro t ht
  rw [Stem.rod_eq]
  exact Price.sum fun _ _ => Price.sum fun _ _ => (e _ ht _ _).smul (f _ ht _ _)

theorem Carried.dif {A : Type} [AddCommGroup A] [Module K A]
    {C : Canopy} {f : A → Sheaf} {x a y}
    (h : HasDifZ f x a y) (k : ∀ᶠ t : K in nhdsZ 0, Carried C (f (x+t • a))) :
    Carried C y :=
  fun w e => ((h.apply w).congr_line (g := fun _ => 0) (y := x) (w := a)
    (k.mono fun _ b => b w e)).uniq (.const _)

variable [Through]

/-!
## Dress and encode

Tangent inputs, encoding output and some algebra.
-/

namespace Stem

variable (m : Stem) (lock : Bool)

/-- Encoded level slot. -/
def bias (a : Aux) : K :=
  if lock then (budPair m.lam a.y.X m.X.rDil - a.y.b) / m.σ else a.y.b

omit [Through] in
theorem bias_add (a b) : m.bias lock (a+b) = m.bias lock a + m.bias lock b := by
  cases lock
  · rfl
  · simp [bias, budPair_bilinear.add_left, add_sub_add_comm, add_div]

omit [Through] in
theorem bias_smul (t : K) (a) : m.bias lock (t • a) = t • m.bias lock a := by
  cases lock
  · rfl
  · simp [bias, budPair_bilinear.smul_left, ← mul_sub, mul_div_assoc]

theorem port_lam (a) : (m.out lock a).y.lam = a.y.lam := by cases lock <;> rfl
theorem port_w (a) : (m.out lock a).y.w = a.y.w := by cases lock <;> rfl
theorem port_W (a) : (m.out lock a).y.W = a.y.W := by cases lock <;> rfl
theorem port_X (a) : (m.out lock a).y.X = m.dG a.y + m.cols a := by cases lock <;> rfl
theorem port_b (a) : (m.out lock a).y.b = if lock then a.geo 1 1 else a.y.b := by cases lock <;> rfl

open Classical

theorem port_nu (a i) : (m.out lock a).y.nu i =
    if m.Active i then m.dEars a.y i else a.y.nu i := by cases lock <;> rfl
theorem port_geo (a i) : (m.out lock a).geo i =
    if m.Pin i then m.dPins a.y i else a.geo i := by cases lock <;> rfl
theorem port_phase (a i) : (m.out lock a).phase i =
    if m.Active i then m.phaseTest a.y.X i else a.phase i := by cases lock <;> rfl

omit [Through] in
theorem port_rod {a : Aux} (e : a.phase = 0) : m.cols a = m.rod a.geo := by
  simp [cols, e, rod_eq]

variable [FitKit.Core]

theorem Exam.port_sub {m : Stem} {ext p} (h : m.Exam ext p)
    (lock) {a b : Aux} (ha : a.Fits m.can ext p) (hb : b.Fits m.can ext p) :
    m.out lock (a-b) = m.out lock a - m.out lock b := by
  rw [← sub_add_cancel a b, h.out_add _ (ha.sub hb) hb, add_sub_cancel_right,
    add_sub_cancel_right]

theorem Exam.port_zero {m : Stem} {ext p} (h : m.Exam ext p) (lock) :
    m.out lock 0 = 0 := by simpa using h.out_smul lock .zero 0
end Stem

namespace Stem

/-- Reduced pure-sector vector ignoring external parameters. -/
structure Trim (m : Stem) (p : ℝ) (a : Aux) : Prop where
  fits : a.Fits m.can false p
  w : a.y.w = 0
  W : a.y.W = 0
  clear : Carried m.can a.y.X
  nu {i} : ¬m.Active i → a.y.nu i = 0
  geo {i} : ¬m.Pin i → a.geo i = 0
  phase {i} : ¬m.Active i → a.phase i = 0

structure Input (m : Stem) (p : ℝ) (a : Aux) : Prop extends m.Trim p a where
  phase_zero : a.phase = 0

structure Output (m : Stem) (p : ℝ) (a : Aux) : Prop extends m.Trim p a where
  tap (i) : phaseTap 0 a.y.X m.X i = 0

end Stem

namespace Seat

def wrap (s : Seat) (z : Vars) : GeoVec →ₗ[K] GeoVec where
  toFun x i := (s.gain z i / s.ell) • x i
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' t a := funext fun i => smul_comm _ t (a i)

def dress (s : Seat) (z : Vars) (a : K × Vars) : Aux :=
  ⟨s.whiff z a, s.wrap z a.2.geo, 0⟩

omit [Through] in
theorem wrap_i (s : Seat) (z g i) : (s.wrap z g) i = (s.gain z i / s.ell) • g i := rfl

section
variable (s : Seat) (primary : Bool) (z : Vars) (lock : Bool)

/-- Encoding on the pure sector (ignoring phase rows). -/
def ticket : Aux →ₗ[K] Vars where
  toFun a := s.rows (s.atZ z) a.y.X +
    slots a.y.nu (s.wrap z a.geo) ((s.ember primary z).bias lock a)
  map_add' a b := by
    have m : s.rows (s.atZ z) (a+b).y.X = _ := map_add (s.channel _) a.y.X b.y.X
    rw [m, Stem.bias_add, Aux.add_geo, map_add,
      add_add_add_comm (s.rows _ _) _ (s.rows _ _)]
    congr 1
    apply Vars.ext <;> simp [slots]
  map_smul' t a := by
    have m : s.rows (s.atZ z) (t • a).y.X = _ := map_smul (s.channel _) t a.y.X
    rw [m, Stem.bias_smul, RingHom.id_apply, Aux.smul_geo, map_smul, smul_add]
    congr 1
    apply Vars.ext <;> simp [slots]

omit [Through] in
theorem ticket_apply (a) :
    s.ticket primary z lock a = s.rows (s.atZ z) a.y.X +
      slots a.y.nu (s.wrap z a.geo) ((s.ember primary z).bias lock a) := rfl

end

/-!
## Whiffs and smoke

Small-ball variation and fixed roof transport.
-/

variable {s : Seat} {primary : Bool} {r sat : ℝ} {z : Vars}
local notation "x" => s.atZ z
local notation "E" => s.ember primary z

theorem Hot.match_close (h : s.Hot primary r sat z) {z' : Vars}
    (k : Price 300 (z' - z)) :
    (s.roof primary (s.atZ z')).Matched (s.roof primary x) where
  flag := by rw [roof_flag, roof_flag]
  frame := by rw [roof_frm, roof_frm, sub_self]; exact Price.zero
  time _ _ := by rw [roof_τ, roof_τ, sub_self]; exact Price.zero
  radius _ _ := by rw [roof_b, roof_b, sub_self]; exact Price.zero
  freq i _ ψ := by
    cases primary
    · let f (z : Vars) j := z.f i j ψ
      let a := s.base
      change Price 10 (((f a 0 + f z' 0) + (f a 1 + f z' 1))/2/s.ell^2 -
        ((f a 0 + f z 0) + (f a 1 + f z 1))/2/s.ell^2)
      rw [← sub_div, ← sub_div, add_sub_add_comm, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
      exact ((((k.2.1 i 0 ψ).add (k.2.1 i 1 ψ)).div two_exact.low).div
        (h.ell.pow 2).low).mono (by push_cast; linarith [h.top_r, port_top])
    · change Price _ (s.board.f i ψ - s.board.f i ψ)
      rw [sub_self]
      exact Price.zero

/-- Testing at a width p at least the nominal width of the cell. -/
structure Stove (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (p : ℝ) : Prop
    extends s.Kindling primary r sat z where
  lo : r ≤ p
  hi : p ≤ auxTop

def puff (s : Seat) (a : K × Vars) : Bud :=
  s.bud a.1 (s.atZ a.2)

def socket (s : Seat) (primary : Bool) (z : Vars) (a : K × Vars) : Stem :=
  (s.ember primary z).put (s.puff a)

-- Restoring the fixed roof changes frequencies only, so
-- it doesn't affect the pin measurements or force columns.

omit [Through] in
private theorem fixed (m : Stem) (f) :
    let n := {m with can := {m.can with f}}
    n.ears = m.ears ∧ n.pins = m.pins ∧ n.rod = m.rod :=
  ⟨rfl, rfl, rfl⟩

omit [Through] in
private theorem fixed_socket (s : Seat) (primary : Bool) (z a) :
    let n := s.socket primary z a
    let m := s.form primary a.1 (s.atZ a.2)
    n.ears = m.ears ∧ n.pins = m.pins ∧ n.rod = m.rod := by
  have eq : s.socket primary z a =
      let m := s.form primary a.1 (s.atZ a.2)
      {m with can := {m.can with f := (s.ember primary z).can.f}} := by
    cases primary <;> rfl
  rw [eq]
  exact fixed _ _

variable {p : ℝ}
local notation "v" => s.venue r sat p
local notation "S" => s.satchel r sat p
local notation "o" => ((0, z) : K × Vars)
local notation "D" => Wallet.ball S 300 o

namespace Stove
variable {q} (h : s.Stove primary r sat z p)
include h

theorem start : s.Stop primary r sat p z := h.spot_up h.lo h.hi

theorem gap : s.Opening primary r sat p z p :=
  ⟨le_rfl, h.start.panorama.ge.trans h.start.panorama.le, .inr (h.normal_up h.lo)⟩

theorem ready_up : (E).Ready primary p := h.ready.up h.lo h.hi

theorem deck : DeckOK (E).can primary p := h.ready_up.deck

theorem bed : (E).can.Buffered false p := h.deck.buffered (Bool.false_le _)

variable {a : K × Vars}

def jar [CellarTheory] (h : s.Stove primary r sat z p) : Wallet Bud :=
  ⟨_, (CellarTheory.sky h.deck (Bool.false_le _)).cash⟩

variable [RibbonTheory] [IntegrationTheory] [GenericTheory]

theorem tie (k : a ∈ D) : (s.roof primary (s.atZ a.2)).Matched (E).can :=
  h.match_close (Wallet.diff_mem k Wallet.ball_self).price.2

variable [ArcTheory]
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]

theorem note (k : a ∈ D) : s.Ledger primary r sat p a.2 a.1 :=
  h.start.log k

theorem shelf (k : a ∈ D) : (s.form primary a.1 (s.atZ a.2)).Buffer primary p :=
  (h.note k).buffer ((h.start.persist k).2 h.gap)

theorem seat (k : a ∈ D) : (s.roof primary (s.atZ a.2)).Buffered false p :=
  (h.shelf k).deck.buffered (Bool.false_le _)

theorem clear_far (k : a ∈ D) : Carried (E).can (s.puff a).X :=
  fun _ u => not_not.mp fun nz => u (ember_pure.symm ▸ (h.note k).view.pure nz)

variable [FitKit.Core]

theorem socket_buf (k : a ∈ D) : (s.socket primary z a).Buffer primary p where
  deck := h.deck
  fits := (h.shelf k).fits.transport (h.seat k) h.bed (h.tie k)
  price := ⟨(h.shelf k).price.1, h.buffer.price.2⟩
  mass hi := (h.shelf k).mass (by
    change (E).Active _ at hi
    rw [form_active]
    rwa [ember_active] at hi)
  pin := h.ready.pin_one

variable [CellarTheory] [ElemTheory]

theorem cloud : OnBall S h.jar 300 (-120) s.puff o :=
  .of_bound (fun _ e k => (h.start.course e k).bud)
    (fun _ k => ⟨(h.socket_buf k).fits, (h.note k).form.1⟩)

local notation "fog" => s.whiff z

theorem did (k : (S).Has a) : HasDifZ s.puff o a (fog a) :=
  h.cloud.hasDifZ Wallet.ball_self k

theorem spray (k : S q a) : h.jar (q-420) (fog a) :=
  (h.cloud.derivative Wallet.ball_self k).mono (by linarith)

theorem holds (k : (S).Has a) : (fog a).Fits (E).can false p :=
  k.elim fun _ t => (h.spray t).1

theorem whiff_smul (k : (S).Has a) (t : K) : fog (t • a) = t • fog a :=
  h.cloud.difZ_smul Wallet.ball_self k t

theorem whiff_zero : fog 0 = 0 := by
  simpa using h.whiff_smul Wallet.Has.zero 0

theorem whiff_lam (k : (S).Has a) : (fog a).lam = a.1 :=
  (Bud.eye_lam.hasDifZ (h.did k)).uniq (HasDifZ.id («x» := o)).fst

theorem whiff_w (k : (S).Has a) : (fog a).w = 0 :=
  (Bud.eye_w.hasDifZ (h.did k)).uniq (.const _)

theorem whiff_W (k : (S).Has a) : (fog a).W = 0 :=
  (Bud.eye_W.hasDifZ (h.did k)).uniq (.const _)

theorem whiff_b (k : (S).Has a) : (fog a).b = a.2.b := by
  have l : HasDifZ (fun t : K × Vars => t.2.b) o a a.2.b :=
    Vars.eye_b.hasDifZ (HasDifZ.id («x» := o)).snd
  have m := (HasDifZ.const s.base.b).add l
  rw [zero_add] at m
  exact (Bud.eye_b.hasDifZ (h.did k)).uniq m

theorem whiff_nu (k : (S).Has a) : (fog a).nu = (s.ell^2)⁻¹ • a.2.nu := by
  have l : HasDifZ (fun t : K × Vars => t.2.nu) o a a.2.nu :=
    Vars.eye_nu.hasDifZ (HasDifZ.id («x» := o)).snd
  have m := (HasDifZ.const s.base.nu).add l
  rw [zero_add] at m
  exact (Bud.eye_nu.hasDifZ (h.did k)).uniq (m.const_smul _)

theorem whiff_clear (k : (S).Has a) : Carried (E).can (fog a).X := by
  refine .dif (Bud.eye_X.hasDifZ (h.did k)) ?_
  obtain ⟨t, k⟩ := k
  filter_upwards [eventually_high_nhdsZ («x» := (0:K)) (300-t)] with u hu
  rw [sub_zero] at hu
  exact h.clear_far (Wallet.add_mem_ball Wallet.ball_self ((k.smul hu.price).mono (by linarith)))

theorem flicker {lam y} (b : (v).Fit y) (c : lam ≠ 0 → s.Active 0 ∧ sat ≤ p) :
    s.Flicker primary p z lam y where
  fits := h.holds (sup_has b c)
  occ := h.whiff_lam (sup_has b c)
  path t k := by
    let a := t • (lam, y)
    have m := sup_has b c
    have d := carry ((toll_solid _).smul c t) (b.smul t) k
    let F (u : K) := o + u • a
    have f : Set.MapsTo F delta D := fun _ hu => Wallet.add_mem_ball Wallet.ball_self
      ((d.smul (mem_delta.mp hu).price).mono (by norm_num))
    have eq : (fun u => s.bud (u*t*lam) (s.atZ (z + (u*t) • y))) = (fun u => s.puff (F u)) := by
      funext u
      rw [show F u = (u*t*lam, z+(u*t) • y) by simp [F, a, smul_smul, mul_assoc]]
      rfl
    rw [eq, ← h.whiff_smul m]
    refine ⟨(h.did d.has).congr_line ?_, h.cloud.hol (.gline _ _) f,
      fun _ hu => (h.socket_buf (f hu)).fits, fun _ hu => ?_⟩
    · exact .of_forall fun u => by rw [zero_add, smul_eq_mul, mul_one]
    · exact (h.note (f hu)).form.1.mono (by price [])

theorem dressed (k : (S).Has a) : (E).Input p (s.dress z a) := by
  have f : (v).Fit a.2 := k.elim fun _ b => b.2.1
  exact {
    fits := h.holds k
    w := h.whiff_w k
    W := h.whiff_W k
    clear := h.whiff_clear k
    phase := fun _ => rfl
    phase_zero := rfl
    nu := by
      intro i hi
      rw [ember_active] at hi
      change (s.whiff z a).nu i = 0
      rw [h.whiff_nu k, Pi.smul_apply, (f.off hi).2.2.2, smul_zero]
    geo := by
      intro i hi
      rw [ember_pin] at hi
      change s.wrap z a.2.geo i = 0
      rw [wrap_i, f.geo hi, smul_zero]
  }

theorem dress_smul (k : (S).Has a) (t : K) :
    s.dress z (t • a) = t • s.dress z a := by
  refine Aux.ext (h.whiff_smul k t) (map_smul _ t _) (smul_zero t).symm

theorem dress_zero : s.dress z 0 = 0 := by
  simpa using h.dress_smul .zero 0

variable [BarTheory]

theorem both_did (k : (S).Has a) (lock) :
    HasDifZ (s.both lock) o a (s.trueJac lock 0 z a.2 + a.1 • s.fuel lock z) := by
  obtain ⟨t, m⟩ := k
  have b := h.start.onBall h.gap lock
  have u : (v).Fit a.2 := m.2.1
  have g : toll (s.Active 0 ∧ sat ≤ p) a.1 := m.1.1
  have l : difZ (s.both lock) o (a.1, 0) = a.1 • s.fuel lock z := by
    by_cases e : a.1 = 0
    · rw [e, zero_smul]
      exact (HasDifZ.dir_zero _ _).difZ
    have gt : (S).Has (1, 0) := sup_has .zero fun _ => g e
    rw [← h.start.occ (g e).1 (g e).2, ← b.difZ_smul Wallet.ball_self gt]
    simp
  rw [← h.start.jac u, ← l, ← b.difZ_add Wallet.ball_self (has_zero u) (sup_has .zero g)]
  rw [Prod.mk_add_mk, zero_add, add_zero]
  exact b.hasDifZ Wallet.ball_self m.has

theorem slope (lock) : s.Slopes r sat p z lock :=
  h.start.slopes (h.normal_up h.lo) lock

end Stove

/-!
## Differentiating through the chart

Along a small chart displacement, entries before taking row readout.
-/

/-- Hot at a Dial; store silent background, but no inversion estimates yet. -/
structure Burn (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (p : ℝ) : Prop
    extends s.Stove primary r sat z p where
  geo_clear : z.geo = 0
  solved : (s.ember primary z).G = 0

theorem Burn.knobs_zero (h : s.Burn primary r sat z p) : s.knobs x = 0 :=
  h.silent.mpr h.geo_clear

theorem Burn.raw_zero (h : s.Burn primary r sat z p) : s.raw 0 x = 0 := by
  rw [s.form_raw primary, h.knobs_zero]
  change (E).G + (E).rod 0 = 0
  simp [h.solved, Stem.rod_eq]

variable [RibbonTheory] [IntegrationTheory] [GenericTheory]

structure Wick (s : Seat) (primary : Bool) (r sat : ℝ) (z : Vars) (p : ℝ) (a : K × Vars) : Prop
    extends s.Burn primary r sat z p where
  small : (s.satchel r sat p) 300 a

variable {lock : Bool} {a : K × Vars}
local notation "path(" t ")" => o + (t : K) • a
local notation "b(" t ")" => s.socket primary z path(t)
local notation "zz(" t ")" => s.atZ (path(t)).2
local notation "F(" t ")" => s.form primary (path(t)).1 zz(t)
local notation "R(" t ")" => s.raw (path(t)).1 zz(t)

local notation "A" => s.dress z a
local notation "U" => Stem.dG E (Aux.y A) + Stem.cols E A
local notation "out" => Stem.out E lock
local notation "B" => out A

namespace Wick
variable (h : s.Wick primary r sat z p a)
include h

theorem maps : Set.MapsTo (fun t => path(t)) delta D :=
  fun _ ht => Wallet.add_mem_ball Wallet.ball_self
    ((h.small.smul (mem_delta.mp ht).price).mono (by norm_num))

theorem small_path {t} (ht : t ∈ delta) : (path(t)) ∈ D := h.maps ht

omit h [RibbonTheory] [IntegrationTheory] [GenericTheory] [Through] in
theorem here : b(0) = E := by rw [zero_smul, add_zero]; rfl

end Wick

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [FitKit.Core] [ElemTheory] [CellarTheory]
variable [ArcTheory] [BarTheory]
variable [HighCellarTheory]

namespace Wick

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable (h : s.Wick primary r sat z p a)
include h

theorem course : Course (fun _ => s) primary r sat p
    (fun t => (path(t)).2) (fun t => (path(t)).1) :=
  h.start.course (.gline ..) h.maps

theorem smoke : Arc (fun t => (b(t)).toBud) := h.course.bud

theorem socket : Arc (fun t => b(t)) :=
  ⟨h.smoke, .const ((E).mark.2)⟩

theorem puff : HasDifZ (fun t => (b(t)).toBud) 0 1 (A).y :=
  hasDifZ_line_iff.mpr (h.did h.small.has)

theorem buf {t} (ht : t ∈ delta) : (b(t)).Buffer primary p :=
  h.socket_buf (h.maps ht)

theorem shelf {t} (ht : t ∈ delta) : (F(t)).Buffer primary p :=
  h.toStove.shelf (h.maps ht)

theorem geoCol : Arc (fun t => (b(t)).geoCol) :=
  (BarTheory.arc (fun _ ht => ⟨h.buf ht, (h.buf ht).fits⟩) h.socket).2.2.1

theorem wave {t} (ht : t ∈ delta) (i) : (b(t)).wave i = s.pack zz(t) i :=
  (h.note (h.maps ht)).wave i

theorem motion_mass : Arc (fun t i => waveMass ((b(t)).wave i)) :=
  (BarTheory.arc (fun _ ht => ⟨h.buf ht, (h.buf ht).fits⟩) h.socket).2.2.2.2.2

theorem pins_deriv :
    HasDifZ (fun t => (b(t)).pins) 0 1 ((E).dPins (A).y) :=
  BarTheory.chain h.ready_up (congrArg Stem.toBud here)
    (fun _ ht => h.buf ht) h.smoke h.puff

theorem chain : Bud.Chain (fun t => (b(t)).toBud) (A).y :=
  HighCellarTheory.chain h.deck (Bool.false_le _) (fun _ ht => (h.buf ht).fits)
    h.smoke (fun _ ht => (h.buf ht).price.1) h.puff

local notation "cost(" t "," i ")" => waveMass (Stem.wave b(t) i) / s.ell

theorem weight (i) : Arc (fun t => cost(t, i)) := by
  simp only [div_eq_mul_inv]
  exact (h.motion_mass i).mul (.const _)

theorem weight_zero (i) : cost(0, i) = s.gain z i / s.ell := by
  rw [here, h.gain_eq]

theorem weight_cost {t} (ht : t ∈ delta) (i) : Price (-2) cost(t, i) := by
  rw [h.wave ht]
  exact (h.note (h.maps ht)).weight i

theorem knobs {t} (ht : t ∈ delta) :
    s.knobs zz(t) = t • (fun i => cost(t, i) • a.2.geo i) := by
  funext i
  rw [Seat.knobs, Pi.smul_apply, h.wave ht]
  have y : (zz(t)).geo = t • a.2.geo := by
    change s.base.geo + (z.geo + t • a.2.geo) = _
    rw [h.geo, h.geo_clear, zero_add, zero_add]
  rw [y, Pi.smul_apply, smul_comm t]

theorem read (t) :
    R(t) = (b(t)).G + (b(t)).rod (s.knobs zz(t)) := by
  rw [s.form_raw primary, (s.fixed_socket primary z _).2.2]
  rfl

theorem raw_deriv : HasDifZ (fun t => R(t)) 0 1 U := by
  let g (t) : GeoVec := fun i => cost(t, i) • a.2.geo i
  have k : Arc g := fun i => (h.weight i).gsmul (.const _)
  obtain ⟨p, xp⟩ := exists_price a.2.geo
  have y : g 0 = (A).geo := by
    funext i
    change cost(0, i) • _ = s.wrap z a.2.geo i
    rw [h.weight_zero, wrap_i]
  have d := rod_arc_price h.geoCol k (fun _ ht => (BarTheory.rack (h.buf ht)).price.2.2.1)
    (fun _ ht i => (h.weight_cost ht i).smul (xp i))
  rw [here, y, ← Stem.port_rod _ (by rfl)] at d
  have l := h.chain.G
  rw [here] at l
  refine (l.add d).congr ?_
  filter_upwards [port_delta] with t ht
  rw [h.read, h.knobs ht]
  rfl

theorem raw_fit {t} (ht : t ∈ delta) :
    Sheaf.Fits (E).can false p R(t) := by
  rw [h.read]
  have k := h.buf ht
  exact ((CellarTheory.sky k.deck (Bool.false_le _)).G k.fits).add ((BarTheory.rack k).rod _)

theorem U_fit : Sheaf.Fits (E).can false p U := by
  rw [← Stem.port_X _ false]
  exact ((CellarTheory.exam h.ready_up (Bool.false_le _)).out _ (h.dressed h.small.has).fits).X

theorem lane {P} (f : Sheaf.Fits (E).can false p P) {t} (ht : t ∈ delta) :
    s.Strand primary r sat p (path(t)).2 1.1 P where
  stop := h.course.stop _ ht
  hole := (h.course.stop _ ht).panorama
  packet := ⟨false, Bool.false_le _, (f.transport h.bed (h.seat (h.maps ht))
    (h.tie (h.maps ht)).symm).mono h.deck.tier.2⟩

theorem lane_limit {P} (f : Sheaf.Fits (E).can false p P) :
    LimZ (puncturedZ 0) (fun t => s.rows zz(t) P) (s.rows zz(0) P) := by
  obtain ⟨_, g⟩ := (Sheaf.solid_fits h.bed).priced f
  exact port_limit (Shuttle.rows
    ⟨h.course, .const _, fun _ ht => (h.lane f ht).packet⟩)
    (fun _ ht => (h.lane f ht).price g)

theorem rows_deriv : HasDifZ (fun t => s.rows zz(t) R(t)) 0 1 (s.rows x U) := by
  change HasDifZ (fun t => s.channel zz(t) R(t)) 0 1 (s.channel x U)
  have w : zz(0) = x := by rw [zero_smul, add_zero]
  have g : R(0) = 0 := by rw [zero_smul, add_zero]; exact h.raw_zero
  rw [← w]
  exact port_read h.raw_deriv g (h.lane_limit h.U_fit) 150
    (fun _ ht _ => (h.lane (((h.raw_fit ht).smul _).sub h.U_fit) ht).price)

/-!
## The tangent identity

Differentiation of constraints and row tests yields the exact diagram
comparing the cell Jacobian to the KT operator.
-/

variable [WardLaw]

theorem input : (E).Input p A := h.dressed h.small.has

theorem ears_deriv :
    HasDifZ (fun t => (b(t)).ears) 0 1 (B).y.nu := by
  have m := h.chain.ears E
  change HasDifZ (fun t => (b(t)).ears) 0 1 ((b(0)).dEars (A).y) at m
  rw [here] at m
  refine hasDifZ_pi_iff.mpr fun i => ?_
  rw [Stem.port_nu]
  split_ifs with g
  · exact m.apply i
  · rw [h.input.nu g]
    exact (HasDifZ.const 0).congr (port_delta.mono fun _ ht =>
      ((BarTheory.rack (h.buf ht)).ear g).symm)

theorem pin_deriv (i) :
    HasDifZ (fun t => (b(t)).pins i) 0 1 ((B).geo i) := by
  rw [Stem.port_geo]
  split_ifs with g
  · exact h.pins_deriv.apply i
  · rw [h.input.geo g]
    refine (HasDifZ.const 0).congr (.of_forall fun t => ?_)
    have e : ¬ (b(t)).Pin i := g
    funext k
    change 0 = (b(t)).pins i k
    rw [Stem.pins, ite_eq_right e]

theorem wrap_deriv :
    HasDifZ (fun t i => cost(t, i) • (b(t)).pins i) 0 1 (s.wrap z (B).geo) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  exact (((h.weight i).hasDifZ zero_mem_delta 1).smul
    (h.pin_deriv (lock := lock) i)).congr_value (by
      rw [wrap_i, h.weight_zero, here, h.pins, Pi.zero_apply, smul_zero, zero_add])

theorem virial_out (e : primary = false) :
    budPair (E).lam U (E).X.rDil =
      difZ Bud.virial (E).toBud (A).y + (A).geo 1 1 := by
  have τ : (E).can.τ = 0 := by cases primary <;> exact h.central e
  rw [budPair_bilinear.add_left,
    (WardLaw.echoes h.ready_up (Bool.false_le _) h.solved).dil h.input.fits,
    Stem.port_rod _ h.input.phase_zero, h.ready.dil_rod e τ]

theorem bias_deriv (g : lock ≤ !primary) :
    HasDifZ (fun t => if lock then (b(t)).virial / (b(t)).σ else (b(t)).b - s.base.b)
      0 1 ((E).bias lock B) := by
  cases lock
  · have u := (Bud.eye_b.hasDifZ h.puff).sub (HasDifZ.const s.base.b)
    rw [sub_zero] at u
    exact u
  · have e : primary = false := by cases primary; rfl; exact (Bool.noConfusion (g rfl))
    have d : (E).σ ≠ 0 := h.sigma.2.ne_zero
    have m := h.chain.virial.div h.chain.σ (by dsimp only [Function.comp_apply]; rwa [here])
    simp only [Function.comp_apply, here, h.virial e, zero_mul, sub_zero, sq,
      mul_div_mul_right _ _ d] at m
    rw [Stem.bias, ite_eq_left rfl, Stem.port_b, ite_eq_left rfl, Stem.port_X,
      h.virial_out e, add_sub_cancel_right]
    exact m

theorem ctl_deriv (g : lock ≤ !primary) :
    HasDifZ (fun t => s.control lock (path(t)).1 zz(t)) 0 1
      (slots (B).y.nu (s.wrap z (B).geo) ((E).bias lock B)) := by
  have e := (h.ears_deriv (lock := lock)).sub (HasDifZ.const s.base.energy)
  rw [sub_zero] at e
  apply (slots_dif e h.wrap_deriv (h.bias_deriv g)).congr
  filter_upwards [port_delta] with t ht
  obtain ⟨ears, pins, _⟩ := s.fixed_socket primary z path(t)
  simp only [h.wave ht, ears, pins, (h.note (h.maps ht)).control lock]
  rfl

theorem identity (g : lock ≤ !primary) :
    s.trueJac lock 0 z a.2 + a.1 • s.fuel lock z =
      s.ticket primary z lock B + s.excess a.2 := by
  have d : HasDifZ (fun t => s.excess (path(t)).2) 0 1 (s.excess a.2) := by
    change HasDifZ (fun t => s.spill (z + t • a.2)) 0 1 (s.spill a.2)
    simp only [map_add, map_smul, show s.spill z = 0 from h.excess, zero_add]
    refine (port_dif ?_).mpr ?_
    · exact zero_smul ..
    · exact (LimZ.const _).congr (eventually_ne_puncturedZ.mono fun _ ht =>
        (inv_smul_smul₀ ht _).symm)
  rw [ticket_apply, Stem.port_X]
  have w := hasDifZ_line_iff.mpr (h.both_did h.small.has lock)
  simp only [both, eqn] at w
  have model := (h.rows_deriv.add (h.ctl_deriv g)).add d
  exact w.uniq model

end Wick

variable [WardLaw]

theorem Burn.identity (h : s.Burn primary r sat z p)
    (k : (S).Has a) (g : lock ≤ !primary) :
    s.trueJac lock 0 z a.2 + a.1 • s.fuel lock z =
      s.ticket primary z lock B + s.excess a.2 := by
  obtain ⟨q, k⟩ := k
  let t := mon (300-q)
  have b : S 300 (t • a) := (k.smul (Price.mon _)).mono (by linarith)
  have d := Wick.identity ⟨h, b⟩ g
  have e := CellarTheory.exam h.ready_up (Bool.false_le _)
  have z : s.excess (t • a.2) = t • s.excess a.2 := map_smul s.spill t _
  rw [Prod.smul_fst, Prod.smul_snd, (h.slope _).smul k.2.1, smul_assoc,
    h.dress_smul k.has, e.out_smul _ (h.dressed k.has).fits, map_smul, z,
    ← smul_add, ← smul_add] at d
  exact smul_right_injective _ (mon_pos _).ne' d

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
