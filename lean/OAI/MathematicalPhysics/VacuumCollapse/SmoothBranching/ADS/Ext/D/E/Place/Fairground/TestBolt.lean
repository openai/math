module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground.TestPace

/-!
# Collecting the probes

Placement construction (ADS annuli, F.D3, F.D5).

* Chirp in the chamber
* Shears, rounding
* Tempest tests: anchoring, shift estimates
* Assembly

# The chirp in the chamber

We use the universal score.
Full band right inverse is narrowed to each prefix; panel-preserving
inverses also give panel preservation of the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc

open Dim Place.Bazaar Voltage Filter Finset
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {n : Node b.page} {P H : ℕ} {O : Type}

open MvPolynomial

abbrev Step (k : Kind) := dims.Seat k × dims.Channel
abbrev Rig (k : Kind) := Matrix (Leg k) (dims.Beat k) K
abbrev Staff (k : Kind) := Song.Setup (Leg k) (Step k) K
abbrev Melody (k : Kind) := Leg k → Fin dims.tall → dims.Peak → K

variable {k l : Kind} {m : ℕ}

/-- Clamp a power (only used within the cap). -/
def clef (m : ℕ) : dims.Peak := Fin.ofNat _ m

omit [Forecast] [Zoom] in
lemma clef_val (le : m ≤ Song.cap height) : (clef m).val = m :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)

def jump (i : Step k × Fin (m + 1)) : dims.Beat k := (i.1, clef i.2.val)

def prefixRig (R : Rig k) (m : ℕ) := R.submatrix id (jump (m := m))

omit [Forecast] [Zoom] in
lemma inject_jump (le : m ≤ Song.cap height) : Function.Injective (jump (k := k) (m := m)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  obtain ⟨rfl, h⟩ := Prod.mk.inj e
  have := congrArg Fin.val h
  rw [clef_val ((Nat.le_of_lt_succ i.isLt).trans le),
    clef_val ((Nat.le_of_lt_succ j.isLt).trans le)] at this
  rw [Fin.ext this]

def rise (r : ℕ) : Fin dims.tall := Fin.ofNat _ r

omit [Forecast] [Zoom] in
lemma rise_val (le : m ≤ height) : (rise m).val = m :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)

def pad (v : Step k × Fin (m + 1) → K) (i : dims.Beat k) :=
  if h : i.2.val < m + 1 then v (i.1, ⟨_, h⟩) else 0

omit [Forecast] in
lemma prefix_action (le : m ≤ Song.cap height) (R : Rig k) v :
    prefixRig R m *ᵥ v = R *ᵥ pad v := by
  unfold Matrix.mulVec
  funext i
  symm
  unfold dotProduct
  rw [← sum_subset (s₁ := univ.image (jump (k := k) (m := m))) (subset_univ _) (by
    rintro ⟨a, j⟩ _ h
    rw [pad]; split
    next g =>
      exact (h (mem_image.mpr ⟨(a, ⟨j.val, g⟩), mem_univ _,
        Prod.ext rfl (Fin.ext (clef_val ((Nat.le_of_lt_succ g).trans le)))⟩)).elim
    rw [mul_zero])]
  rw [sum_image (inject_jump le).injOn]
  apply sum_congr rfl
  rintro ⟨a, j⟩ _
  simp [pad, jump, clef_val ((Nat.le_of_lt_succ j.isLt).trans le), prefixRig]
  omega

omit [Forecast] in
lemma borrow (a : dims.Panel k l) (R : Rig k) (L : Rig l)
    (loc : ∀ y, (R *ᵥ y) ∘ a.leg = L *ᵥ (y ∘ a.beat))
    (le : m ≤ Song.cap height) v :
    ∃ w, (prefixRig R m *ᵥ v) ∘ a.leg = prefixRig L m *ᵥ w := by
  refine ⟨fun j => v ((a.seat j.1.1, j.1.2), j.2), ?_⟩
  rw [prefix_action le, prefix_action le, loc]; rfl

structure Orchestra (k : Kind) where
  x : Leg k → K
  z : Leg k → K
  g : Song.Form K
  w : dims.Channel → Leg k → K
  q : Step k → Song.Line K
  R : Rig k
  note : Melody k

namespace Orchestra
omit [Forecast]
variable (o : Orchestra k)

def staff : Staff k where
  x := o.x
  z := o.z
  g := o.g
  B := Matrix.of fun a i => if dims.On a.1.val i then o.w a.2 i else 0
  q r a := o.q a r
  rig := prefixRig o.R
  free r m i := o.note i (rise r) (clef m)

lemma staff_sum (a) (v : Leg k → Glass.XS K) :
    ∑ i, o.staff.B a i • v i = dims.bill (fun i => o.w a.2 i • v i) a.1.val := by
  simp [staff, ite_smul, bill_eq]

lemma right (inv : band o.x o.w * o.R = 1) (le : m ≤ Song.cap height) v :
    o.staff.mat m *ᵥ (o.staff.rig m *ᵥ v) = v := by
  have prod : o.staff.mat m * o.staff.rig m = 1 := by
    ext i j
    have entry l : o.staff.mat m i l = band o.x o.w (jump i) l := by
      change _ = o.staff.B _ _ * (-o.x l) ^ ((clef i.2.val).val)
      rw [clef_val ((Nat.le_of_lt_succ i.2.isLt).trans le)]
      rfl
    rw [Matrix.mul_apply]
    simp_rw [entry]
    change (band o.x o.w * o.R) _ (jump j) = _
    simp only [inv, Matrix.one_apply, (inject_jump le).eq_iff]
  rw [Matrix.mulVec_mulVec, prod, Matrix.one_mulVec]

def localize (a : dims.Panel k l) (L : Rig l) : Orchestra l where
  x := o.x ∘ a.leg
  z := o.z ∘ a.leg
  g := o.g
  w γ := o.w γ ∘ a.leg
  q i := o.q (a.seat i.1, i.2)
  R := L
  note := o.note ∘ a.leg

lemma panel [Chirp] (good : o.staff.Good height) {u} (hu : o.staff.Solved height u)
    (a : dims.Panel k l) (L : Rig l)
    (inv : band (o.x ∘ a.leg) (fun γ => o.w γ ∘ a.leg) * L = 1)
    (loc : ∀ y, (o.R *ᵥ y) ∘ a.leg = L *ᵥ (y ∘ a.beat))
    (v : Leg l → Song.Line K)
    (deg : ∀ i r, 1 ≤ r → r ≤ height → (v i r).totalDegree ≤ Song.cap r)
    (null : ∀ i r, r ≤ height → Song.eik o.g (o.x (a.leg i)) (o.z (a.leg i)) (v i) r = 0)
    (paid : ∀ γ (e : dims.Seat l) r, 1 ≤ r → r ≤ height →
      dims.bill (fun i => o.w γ (a.leg i) • v i r) e.val = o.q (a.seat e, γ) r)
    (data : ∀ i r m, 1 ≤ r → r ≤ height → m ≤ Song.cap r →
      o.note (a.leg i) (rise r) (clef m) = (v i r).coeff (Finsupp.single 0 m)) :
    ∀ i r, 1 ≤ r → r ≤ height → u (a.leg i) r = v i r := by
  let p := o.localize a L
  have gp : p.staff.Good height :=
    ⟨good.flat, fun h => good.deg_g h, fun h e _ => good.deg_q h e _, fun h => p.right inv h⟩
  have hv : p.staff.Solved height v := by
    refine ⟨fun i => deg i _, fun i => null i _, ?_, ?_⟩
    · rintro r h g ⟨e, γ⟩; rw [staff_sum]
      exact paid γ e r h g
    · intro r h g m le; refine ⟨0, fun i => ?_⟩
      rw [Matrix.mulVec_zero, Pi.zero_apply, add_zero]
      exact (data i r m h g le).symm

  have hu' : p.staff.Solved height (u ∘ a.leg) := by
    refine ⟨fun i => hu.degree _, fun i => hu.null _, ?_, ?_⟩
    · rintro r h g ⟨e, γ⟩; rw [staff_sum]
      have eq := hu.payment h g (a.seat e, γ)
      rw [staff_sum] at eq
      change dims.bill _ (a.edge _) = _ at eq
      rw [a.bill] at eq; exact eq
    · intro r h g m le
      obtain ⟨y, hy⟩ := hu.data h g le
      obtain ⟨z, hz⟩ := borrow a o.R L loc (le.trans (by unfold Song.cap; omega)) y
      refine ⟨z, fun i => ?_⟩
      rw [Function.comp_apply, hy]
      exact congrArg (_ + ·) (congrFun hz i)
  intro i r h g
  exact ((Chirp.sound _ _).unique gp hu' i h g).symm.trans
    ((Chirp.sound _ _).unique gp hv i h g)

end Orchestra

variable (s : Scene b n P H O) (p : Hand n.kind)

/-! ## Routed targets -/

def chirpGoal (γ : dims.Channel) (e : Edge n.kind) : Song.Line K :=
  fun r => target b (fun d => s.kays.cutChirp d e r) (s.kays.bidChirp e r) γ

lemma chirpGoal_zero (h : n.kind ≠ .cut) (γ e) (he : ¬ dims.Feature e) :
    chirpGoal s γ e = 0 :=
  funext fun r => target_zero _ _
    (fun _ => congrFun (s.ok.kays.cut_zero _ _ (mt And.left h)).2 r)
    (congrFun (s.ok.kays.bid_zero e he).2 r) _

lemma chirpGoal_fee (γ e) (g : 1 ≤ m) (h : m ≤ height) :
    (chirpGoal s γ e m).totalDegree ≤ Song.cap m ∧
    ∀ v, Price 0 ((chirpGoal s γ e m).coeff v) := by
  let cheap (x : Glass.XS K) :=
    x.totalDegree ≤ Song.cap m ∧ ∀ v, Price (0.5 * b.i 16) (x.coeff v)
  have free : cheap 0 := by simp [cheap]
  have cut d : cheap (s.kays.cutChirp d e m) :=
    ⟨(s.ok.kays.cut_curve d e g h).1,
      fun _ => ((s.ok.kays.cut_curve d e g h).2 _).mono (by eprice [s.pos])⟩
  have sent : cheap (send (fun d => s.kays.cutChirp d e m) (s.kays.bidChirp e m) γ) := by
    cases γ; case bid => exact s.ok.kays.bid_curve e g h
    all_goals first | exact free | exact cut _
  refine ⟨(totalDegree_smul_le _ _).trans sent.1, fun v => ?_⟩
  rw [chirpGoal, target, coeff_smul, smul_eq_mul]
  ezprice [s.pos, sent.2 v, (volume_price s.pos γ).2]

variable {α β : Type} [Reps α β]

lemma Reads.chirpGoal {s : α → Scene b n P H O} (h : Reads s) (γ e m v) :
    Lifts fun c => (Fairground.chirpGoal (s c) γ e m).coeff v := by
  simp only [Fairground.chirpGoal, target, coeff_smul, smul_eq_mul]
  refine LiftsOn.mul (.const _) ?_
  cases γ; case bid => exact h.kays.bidChirp e m v
  all_goals first | exact .const _ | exact h.kays.cutChirp _ e m v

def bandstand : Orchestra n.kind where
  x := p.x
  z i := thin b * p.z i
  g := s.g
  w := weights s p
  q a := chirpGoal s a.2 a.1.val
  R := p.ladder (thin b) (due s)
  note := p.note

def InTune := (bandstand s p).staff.Good height

lemma inTune_of (low : p.toll (thin b) (due s) ≠ 0) : InTune s p :=
  ⟨s.ok.flat, fun h _ _ => (s.ok.coeff _ _ _ h).1, fun g h _ => (chirpGoal_fee s _ _ g h).1,
   fun le => Orchestra.right _ (via_mul low) le⟩

lemma input_fee (hp : Accepted s p) (i) :
    Price (-b.i 8) ((bandstand s p).staff.reads height i) := by
  have g : -b.i 8 ≤ 0 := by eprice [s.pos]
  cases i <;> simp only [Song.Setup.reads, bandstand, Orchestra.staff, Matrix.of_apply]
  case x => exact (hp.x _).mono g
  case z i => ezprice [s.pos, hp.priceH, hp.z i]
  case g =>
    split
    · exact ((s.ok.coeff _ _ _ ‹_›).2 _).mono (by eprice [s.pos])
    · exact .zero
  case B =>
    split
    · exact (hp.toOpen.wtPrice hp.cheap _ _).mono g
    · exact .zero
  case q =>
    split
    next h => exact ((chirpGoal_fee s _ _ h.1 h.2).2 _).mono g
    exact .zero
  case rig =>
    split
    · exact hp.toOpen.ladderPrice hp.cheap hp.tollLow _ _
    · exact .zero
  case free =>
    split
    · exact (hp.note _ _ _).mono g
    · exact .zero

variable {s p}

def sheet {s : α → Scene b n P H O} (h : Reads s) :
    Page α (dims.Handle n.kind) K (dFull n.kind) :=
  finalPage (thin b) (g := fun c => due (s c)) h.due

lemma Writes.pass {s : α → Scene b n P H O} (h : Reads s) {f}
    (hf : Writes (page (thin b) univ) m f) : Writes (sheet h) m f :=
  hf.extend (write_toll (thin b) (g := fun c => due (s c)) h.due)

lemma Reads.write_input {s : α → Scene b n P H O} (h : Reads s) (i) :
    Writes (sheet h) (dInput n.kind)
      (fun w => (bandstand (s w.1) (unpack w.2)).staff.reads height i) := by
  have le : 1 ≤ dInput n.kind := by unfold dInput; omega
  cases i <;> simp only [Song.Setup.reads, bandstand, Orchestra.staff, Matrix.of_apply]
  case x => exact (Writes.coord _).mono le
  case z => exact .scale (.const _) ((Writes.coord _).mono le)
  case g => exact .cond (fun _ => .backdrop (h.g ..)) (fun _ => .const _)
  case B =>
    refine .cond (fun _ => ?_) (fun _ => .const _)
    exact ((write_wt (thin b) univ (g := fun c => Fairground.due (s c))
      h.due _ (mem_univ _) _).pass h).mono (by unfold dInput; omega)
  case q => exact .cond (fun _ => .backdrop (h.chirpGoal ..)) (fun _ => .const _)
  case rig m i j =>
    refine .cond (fun _ => ?_) (fun _ => .const _)
    exact (write_ladder (thin b) (g := fun c => Fairground.due (s c))
      h.due i (jump j)).mono (by unfold dInput; omega)
  case free => exact .cond (fun _ => (Writes.coord _).mono le) (fun _ => .const _)

variable [Chirp]

def curve (s : Scene b n P H O) (p : Hand n.kind) :=
  (Chirp.score _ _).tune (bandstand s p).staff height

lemma Reads.write_curve {s : α → Scene b n P H O} (h : Reads s) (i m v) :
    Writes (sheet h) (Song.cost m * dInput n.kind)
      (fun w => (curve (s w.1) (unpack w.2) i m).coeff v) := by
  simp only [curve, Song.Score.tune, coeff_map]
  exact Writes.aeval _ ((Chirp.score _ _).bound i m v) h.write_input

lemma curve_price (hp : Accepted s p) (le : m ≤ height) (i v) :
    Price (-b.i 10) ((curve s p i m).coeff v) := by
  apply (Chirp.price _ (by eprice [s.pos]) (input_fee s p hp) i m v).mono
  unfold Song.cost; unfold height at le
  eprice [s.pos, le]

lemma solves (h : InTune s p) :
    (bandstand s p).staff.Solved height (curve s p) :=
  (Chirp.sound _ _).solve h

lemma solved (hp : Accepted s p) :
    (bandstand s p).staff.Solved height (curve s p) :=
  solves (inTune_of s p hp.tollLow.ne_zero)

lemma paid_curve (hp : Accepted s p) (g : 1 ≤ m) (h : m ≤ height) (j e) :
    dims.bill (fun i => level s p i j • curve s p i m) e = s.kays.curve j e m := by
  have each γ : dims.bill (fun i => weights s p γ i • curve s p i m) e = chirpGoal s γ e m := by
    have bal : dims.Balanced (fun e => chirpGoal s γ e m) := by
      refine routed_balance _ ?_
      intro k e he; rw [chirpGoal_zero _ k _ _ he]; rfl
    refine seats bal ?_ e
    intro a
    have eq := (solved hp).payment g h (a, γ)
    rw [Orchestra.staff_sum] at eq; exact eq
  simp_rw [level, bill_merge, each]
  simp only [Kays.curve, Pi.add_apply, ite_apply, Pi.zero_apply, Pi.smul_apply]
  exact routed s _ _ (fun d z => congrFun (s.ok.kays.cut_zero d e z).2 m) _ _

lemma curve_support (s : Scene b n P H O) (p : Hand n.kind) (i m v)
    (h : v ∉ ((Chirp.score (Leg n.kind) (Step n.kind)).term i m).support) :
    (curve s p i m).coeff v = 0 := by
  simp only [mem_support_iff, not_not] at h
  simp [curve, Song.Score.tune, coeff_map, h]

end

/-!
# Shears

Chamber construction for packet placements (ADS annuli, F.D3, F.D5). Use
the momentum keys also to solve the axial/shear payments,
with a second use to make the rounding correction.
-/

section

open ZoomCalc

open Dim Place.Bazaar Voltage Filter Finset
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {n : Node b.page} {P H : ℕ} {O : Type}

variable {k l : Kind}

abbrev Skew (k : Kind) := Fin 2 → Leg k → K
abbrev Rent (k : Kind) := Fin 3 → Edge k → K

variable (b) (p : Hand k)

def shear (v : Skew k) (i : Leg k) : Fin 3 → K :=
  ![v 0 i, v 1 i, -tuneNote b p i 3 * v 0 i - p.x i * v 1 i]

def collect : Skew k →ₗ[K] Rent k where
  toFun v j := dims.bill (fun i => shear b p v i j)
  map_add' u v := by
    funext j e; simp only [Pi.add_apply, bill, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    fin_cases j <;> simp [shear]
    ring
  map_smul' a v := by
    funext j e; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, bill, mul_sum]
    apply sum_congr rfl; intro i _
    fin_cases j <;> simp [shear]
    ring

/-- Row request for the momentum key. -/
def petition (y : Rent k) (t : Fin 2) : dims.Row k → K
  | .inl (a, j) =>
      if j = 0 then y (Fin.castSucc t) a.val
      else if j = 2 ∧ t = 1 then y 2 a.val else 0
  | .inr _ => 0

omit [Forecast] in
lemma petition_add (x y : Rent k) : petition (x + y) = petition x + petition y := by
  funext t r
  rcases r with ⟨_, _⟩ | _ <;> simp [petition]
  split_ifs <;> simp

omit [Forecast] in
lemma petition_smul (a : K) (x : Rent k) : petition (a • x) = a • petition x := by
  funext t r
  rcases r with ⟨_, _⟩ | _ <;> simp [petition]

def grant (γ : dims.Channel) : Rent k →ₗ[K] Skew k where
  toFun y t := shutter γ (p.key (thin b) γ *ᵥ petition y t)
  map_add' x y := by
    funext t i
    simp [petition_add, Matrix.mulVec_add, shutter]
    split <;> simp
  map_smul' a x := by
    funext t i
    rw [petition_smul, Pi.smul_apply, Matrix.mulVec_smul]
    simp [shutter]

/-- A grant for the along component requires no axial change. -/
lemma grant_last (γ) (y : Rent k) (zero : y 0 = 0) :
    grant b p γ y 0 = 0 := by
  have : petition y 0 = 0 := by
    funext r
    rcases r with ⟨_, _⟩ | _ <;> simp [petition, zero]
  funext i; simp [grant, this, shutter]

lemma grant_hidden (γ) (y : Rent k) t : Shows γ (grant b p γ y t) :=
  fun _ h => ite_eq_right h

def Consistent (y : Rent k) := ∀ j, dims.Balanced (y j)

lemma consistent (v) : Consistent (collect b p v) := fun j =>
  dims.balanced_bill (fun i => shear b p v i j)

omit [Forecast] in
lemma Consistent.sub {x y : Rent k} (hx : Consistent x) (hy : Consistent y) :
    Consistent (x - y) := by
  intro j f
  simp only [Pi.sub_apply, sum_sub_distrib, hx j f, hy j f]

variable {b p}

lemma collect_grant (hp : Floats b p) (γ) {y} (hy : Consistent y) :
    collect b p (grant b p γ y) = y := by
  let v := grant b p γ y
  have eq t : p.M (thin b) γ *ᵥ v t = petition y t := by
    change _ *ᵥ shutter _ _ = _
    rw [mat_shutter, Matrix.mulVec_mulVec, hp.right, Matrix.one_mulVec]

  funext j
  apply ((consistent b p v) j).eq (hy j); intro e he
  let a : dims.Seat k := ⟨e, he⟩
  have bill t r : dims.bill (fun i => v t i * tuneNote b p i r) e =
      petition y t (.inl (a, r)) :=
    (mat_seat (thin b) p.x p.z γ (grant_hidden b p γ y t) a r).symm.trans
      (congrFun (eq t) _)
  change dims.bill (fun i => shear b p v i j) e = _
  fin_cases j
  · simpa [shear, tuneNote, note, petition, a] using bill 0 0
  · simpa [shear, tuneNote, note, petition, a] using bill 1 0
  calc
    _ = -dims.bill (fun i => v 0 i * tuneNote b p i 3) e +
      dims.bill (fun i => v 1 i * tuneNote b p i 2) e := by
        simp only [Dim.bill, ← sum_neg_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro
        simp [shear, tuneNote, note]; ring
    _ = _ := by simp [bill, petition, a]

lemma grant_price (hp : Floats b p) (γ) {r y} (hy : Price r y) :
    Price r (grant b p γ y) := by
  intro t
  have h : Price r (petition y t) := by
    rintro (⟨_, _⟩ | _)
    · rw [petition]; split_ifs <;> first | exact hy _ _ | exact .zero
    · exact .zero
  exact shutter_price (((hp.keyPrice γ).mulVec h).mono (by simp)) _

lemma collect_price (hp : Floats b p) {r v} (hv : Price r v) :
    Price r (collect b p v) := by
  have fee i j : Price r (shear b p v i j) := by
    fin_cases j
    · exact hv _ _
    · exact hv _ _
    · simp [shear]
      zprice [hp.x i, note_price hp i 3, hv 0 i, hv 1 i]
  intro j e
  change Price _ (dims.bill (fun i => shear b p v i j) e)
  exact .sum fun _ _ => fee _ j

/-- Promotional key property, weaker form for grants. -/
def LocalKey (a : dims.Panel k l) (T : Matrix (Leg k) (dims.Row k) K) :=
  ∀ y, (∀ i, y (a.row i) = 0) → ∀ i, (T *ᵥ y) (a.leg i) = 0

lemma grant_inside (a : dims.Panel k l) (γ)
    (loc : LocalKey a (p.key (thin b) γ)) (y : Rent k)
    (dead : ∀ j e, y j (a.edge e) = 0) (t i) :
    grant b p γ y t (a.leg i) = 0 := by
  have hz : ∀ j, petition y t (a.row j) = 0 := by
    rintro (⟨e, j⟩ | _)
    · change petition y t (.inl (a.seat e, j)) = 0
      rw [petition]; split_ifs <;> first | rfl | exact dead _ _
    · rfl
  simp [grant, shutter, loc _ hz]

section
variable {α β : Type} [Reps α β] (b)

lemma write_collect {m} {v : α × Knob k K → Skew k}
    (hv : ∀ t i, Writes (page (thin b) univ) m (fun w => v w t i)) j e :
    Writes (page (thin b) univ) (2 + m) (fun w => collect b (unpack w.2) (v w) j e) := by
  simp only [collect, LinearMap.coe_mk, AddHom.coe_mk, Dim.bill]
  apply Writes.sum; intro i _
  fin_cases j
  · exact (hv ..).mono (by omega)
  · exact (hv ..).mono (by omega)
  · exact .sub (.mul (.neg (.note (.coord _) (.coord _) _ _)) (hv _ _))
      (.mul ((Writes.coord _).mono (by decide)) (hv _ _))

lemma write_grant (γ) {m} {y : α × Knob k K → Rent k}
    (hy : ∀ j e, Writes (page (thin b) univ) m (fun w => y w j e)) t i :
    Writes (page (thin b) univ) (dims.dM k + 3 + m)
      (fun w => grant b (unpack w.2) γ (y w) t i) := by
  refine Writes.cond (fun _ => ?_) (fun _ => .const _)
  apply Writes.mv (write_key (thin b) univ γ (mem_univ _))
  rintro (⟨_, _⟩ | _)
  · exact .cond (fun _ => hy _ _) (fun _ => .cond (fun _ => hy _ _) (fun _ => .const _))
  · exact .const _

end

def heat (b : Book) (n : Node b.page) := -(((n.date.val : ℝ) + 1)) * b.i 16

lemma heat_exact (b : Book) (n : Node b.page) :
    ExactPrice (heat b n) (b.boost n.date) := .mon _

lemma heat_le (hb : 0 < b.f) : heat b n ≤ -b.i 16 :=
  (heat_exact b n).price.le (boost hb n.date).2

lemma boost_ne (b : Book) (n : Node b.page) : b.boost n.date ≠ 0 := (heat_exact b n).ne_zero

variable (s : Scene b n P H O) (p : Hand n.kind)

def debit (j : Index b.page) : Rent n.kind :=
  ![s.kays.a j, s.kays.u j, s.kays.s j]

def cashAt (j : Index b.page) (r : Fin 3) :=
  if j = (n.date, .cash) ∧ r = 0 then s.cash else 0

lemma debit_fabric (j r f a) : debit s j r (dims.stitch f a) = cashAt s j r := by
  obtain ⟨h, g, k⟩ := s.ok.kays.fabric j f a
  fin_cases r <;> simp [debit, h, g, k, cashAt]

lemma debit_consistent (j) : Consistent (debit s j) := by
  intro r f; simp_rw [debit_fabric]

lemma debit_fee (j) : Price (heat b n) (debit s j) := by
  intro r e
  have : Price (0.5 * b.i 16) (debit s j r e / b.boost n.date) := by
    fin_cases r
    · exact s.ok.kays.price_a j e
    · exact s.ok.kays.price_u j e
    · exact s.ok.kays.price_s j e
  have h := (this.mono (q := 0) (by eprice [s.pos])).mul (heat_exact b n).price
  rwa [div_mul_cancel₀ _ (boost_ne b n), zero_add] at h

lemma debit_absent (j) (h : ¬n.Live j) : debit s j = 0 := by
  funext r e
  obtain ⟨a, u, l⟩ := s.ok.kays.absent j e h
  fin_cases r <;> simp [debit, a, u, l]

omit [Request] [Design] [Forecast] [Zoom] in
lemma Slanted.notCut (h : Slanted k) : k ≠ .cut := by rcases h with rfl | rfl <;> decide
omit [Request] [Design] [Forecast] [Zoom] in
lemma Slanted.notStar (h : Slanted k) : k ≠ .star := by rcases h with rfl | rfl <;> decide

lemma debit_cash (h : Slanted n.kind) (j r e) (he : ¬dims.Feature e) :
    debit s j r e = cashAt s j r := by
  obtain ⟨f, t, rfl⟩ := dims.edge_fill e h.notCut h.notStar he
  exact debit_fabric ..

lemma debit_foil (h : Slanted n.kind) (t) : debit s (n.date, .foil t) = 0 := by
  funext r e
  by_cases he : dims.Feature e
  · obtain ⟨a, u, l⟩ := s.ok.kays.foil t e (dims.feature_kind he)
    fin_cases r <;> assumption
  rw [debit_cash s h _ _ _ he]; simp [cashAt]

def route {m : Menu} (n : Node m) (j) := (tagAt n.date j).elim Dim.Channel.head Dim.Channel.foil

omit [Zoom] in
lemma route_sees {m : Menu} (n : Node m) (i j) : (n.ray i).Sees j ↔
    n.Live j ∧ dims.Holds (dims.part i) (route n j) := by
  rw [sees, route]; cases tagAt n.date j <;> rfl

def stake (b : Book) (n : Node b.page) (p : Hand n.kind) : Skew n.kind :=
  b.boost n.date • ![p.a, p.u]

def initial (b : Book) (n : Node b.page) (p : Hand n.kind) (j) :=
  if j = (n.date, Dot.head) then stake b n p else 0

def swivel (j : Index b.page) : Skew n.kind :=
  initial b n p j + grant b p (route n j) (debit s j - collect b p (initial b n p j))

lemma swivel_absent (j) (h : ¬n.Live j) : swivel s p j = 0 := by
  have : j ≠ (n.date, .head) := by rintro rfl; exact h le_rfl
  simp [swivel, initial, this, debit_absent s j h]

lemma swivel_hidden (i j) (h : ¬(n.ray i).Sees j) (t) : swivel s p j t i = 0 := by
  by_cases l : n.Live j
  · rw [route_sees] at h
    have ht := fun e => h ⟨l, e⟩
    have : j ≠ (n.date, .head) := by rintro rfl; exact ht trivial
    simp [swivel, initial, this]
    exact grant_hidden _ _ _ _ _ _ ht
  rw [swivel_absent _ _ _ l]; rfl

lemma swivel_paid (hp : Floats b p) (j) : collect b p (swivel s p j) = debit s j := by
  rw [swivel, map_add, collect_grant hp, add_sub_cancel]
  exact (debit_consistent s j).sub (consistent _ _ _)

lemma swivel_price (hp : Floats b p) (j) : Price (heat b n) (swivel s p j) := by
  have hi : Price (heat b n) (initial b n p j) := by
    have : Price 0 ![p.a, p.u] := by intro t; fin_cases t; exact hp.a; exact hp.u
    unfold initial; split
    · exact ((heat_exact b n).price.smul this).mono (by simp)
    · exact .zero
  exact hi.add (grant_price hp _ ((debit_fee s j).sub (collect_price hp hi)))

lemma swivel_foil (h : Slanted n.kind) (t) : swivel s p (n.date, .foil t) = 0 := by
  simp [swivel, initial, debit_foil s h]

lemma swivel_slant (h : Slanted n.kind) (j) :
    swivel s p j = initial b n p j + grant b p .head
      (debit s j - collect b p (initial b n p j)) := by
  cases v : tagAt n.date j
  · rw [swivel, route, v]; rfl
  · rw [tagAt_some.mp v, swivel_foil _ _ h, debit_foil s h]; simp [initial]

def taxBill (x : Chit b.page K) := ∑ j, x j • debit s j
def spin (x : Chit b.page K) := ∑ j, x j • swivel s p j

lemma spin_eq (h : Slanted n.kind) (x) (hx : x (n.date, .head) = 1) :
    spin s p x = stake b n p + grant b p .head (taxBill s x - collect b p (stake b n p)) := by
  have eq : ∑ j, x j • initial b n p j = stake b n p := by simp [initial, hx]
  rw [← eq]
  simp only [spin, taxBill, map_sum, ← sum_sub_distrib, map_smul, ← smul_sub,
    swivel_slant s p h, smul_add, sum_add_distrib]

lemma tax_fabric (h : Slanted n.kind) (x : Chit b.page K)
    (j e) (he : ¬dims.Feature e) :
    taxBill s x j e = if j = 0 then s.cash * x (n.date, .cash) else 0 := by
  simp only [taxBill, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, debit_cash s h _ _ _ he, cashAt]
  by_cases e : j = 0 <;> simp [e, mul_comm]

lemma tax_foil (h : Slanted n.kind) {x x'}
    (eq : ∀ j, tagAt n.date j = none → x j = x' j) :
    taxBill s x = taxBill s x' := by
  apply sum_congr rfl; intro j _
  cases v : tagAt n.date j
  · rw [eq _ v]
  · rw [tagAt_some.mp v, debit_foil s h]; simp

lemma spin_inside (h : Slanted n.kind) (x) (hx : x (n.date, .head) = 1)
    (a : dims.Panel n.kind l)
    (loc : LocalKey a (p.key (thin b) .head))
    (eq : ∀ j e, collect b p (stake b n p) j (a.edge e) = taxBill s x j (a.edge e))
    (t i) :
    spin s p x t (a.leg i) = stake b n p t (a.leg i) := by
  rw [spin_eq s p h x hx, Pi.add_apply, Pi.add_apply, grant_inside a _ loc, add_zero]
  intro j e; simp [eq]

namespace Reads
variable {α β : Type} [Reps α β]

lemma debit {s : α → Scene b n P H O} (h : Reads s) (j t e) :
    Lifts fun c => Fairground.debit (s c) j t e := by
  fin_cases t
  · exact h.kays.a _ _
  · exact h.kays.u _ _
  · exact h.kays.s _ _

lemma write_initial (j t i) :
    Writes (A := α) (page (thin b) univ) 1 (fun w => initial b n (unpack w.2) j t i) := by
  by_cases h : j = (n.date, .head)
  · simp only [initial, ite_eq_left h, stake, Pi.smul_apply, smul_eq_mul]
    apply Writes.scale (.const _)
    fin_cases t <;> exact .coord _
  simp only [initial, ite_eq_right h]; exact .const _

lemma write_swivel {s : α → Scene b n P H O} (h : Reads s) (j t i) :
    Writes (page (thin b) univ) (dims.dW n.kind)
      (fun w => swivel (s w.1) (unpack w.2) j t i) := by
  apply Writes.add
  · exact (write_initial ..).mono (by unfold Dim.dW; omega)
  apply Writes.mono
  · refine write_grant _ _ (fun v e => Writes.sub (.backdrop (h.debit ..))
      (write_collect _ (write_initial j) v e)) t i
  · unfold Dim.dW; omega

end Reads

/-! ## Rounding post-launch

Round the axial datum per digit. Integer back-substitution restores
the edge totals; then pay any remaining along discrepancy using
the momentum key. We use detection and choice to lift such a small
correction. -/

omit [Forecast] in
lemma round_axial {γ} (bag : dims.Bag k γ.tag) (u : Leg k → K)
    (vis : Shows γ u) (hu : ∀ e, IntK (dims.bill u e)) :
    ∃ v, Price 0 v ∧ Shows γ v ∧ dims.bill v = 0 ∧ ∀ i, IntK (u i + v i) := by
  let q i := if dims.Holds (dims.part i) γ then (u i).floor - u i else 0
  have iv i : IntK (u i + q i) := by
    unfold q; split
    · simpa using IntK.floor (u i)
    · rw [vis i ‹_›, add_zero]; exact .zero
  have fee : Price 0 q := by
    intro i; unfold q; split
    · have le : |(u i).floor - u i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(u i).floor_le, (u i).lt_floor_add_one]
      zprice + sign [le]
    · exact .zero
  have bill e : IntK (dims.bill q e) := by
    have h : IntK (dims.bill u e + dims.bill q e) := by
      simp only [Dim.bill, ← sum_add_distrib]
      exact int_sum (fun _ _ => iv _)
    simpa using h.sub (hu e)
  obtain ⟨r, hr, pay⟩ := bag.strips .clear
  let w i := ∑ e, r e i • dims.bill q e
  have bw : dims.bill w = dims.bill q :=
    pay _ (dims.balanced_bill _) (fun _ h => False.elim h)
  refine ⟨q - w, fee.sub ?_, ?_, ?_, ?_⟩
  · intro i; apply Price.sum; intro e _
    rw [zsmul_eq_mul]
    have f : Price 0 (dims.bill q e) := .sum fun _ _ => fee _
    zprice [f]

  · intro i h
    have z e : r e i = 0 := by_contra fun hi =>
      h ((Channel.vis ..).mp (bag.visible i (hr e hi).1))
    simp [w, z, q, h]
  · funext e
    simp only [Dim.bill, Pi.sub_apply, sum_sub_distrib]
    change dims.bill q e - dims.bill w e = 0
    rw [bw, sub_self]
  · intro i
    rw [Pi.sub_apply, ← add_sub_assoc]
    apply (iv i).sub
    apply int_sum; intro e _; rw [zsmul_eq_mul]
    exact (IntK.intCast _).mul (bill _)

def dues (j) (i) :=
  (s.ω * level s p i j * (1 - s.τ ^ 3 * (thin b * p.z i)) / s.τ ^ 13 + swivel s p j 0 i) / s.coin

lemma dues_hidden (i j) (h : ¬(n.ray i).Sees j) : dues s p j i = 0 := by
  simp [dues, level_hidden s p _ _ h, swivel_hidden s p _ _ h]

lemma dues_bill (hp : Floats b p) (j e) : IntK (dims.bill (dues s p j) e) := by
  have a : s.kays.a j e = dims.bill (swivel s p j 0) e :=
    congrFun (congrFun (swivel_paid s p hp j).symm 0) e
  convert s.ok.kays.lattice j e using 1
  rw [a, ← paid_level s hp]
  simp only [Dim.bill, Finset.sum_apply, mul_sum, ← sum_add_distrib, sum_div]
  apply sum_congr rfl; intro i _
  simp [dues, raw, Dim.pitch]
  ring

def Rebate (j) (v : Skew n.kind) :=
  Price (-b.i 2) v ∧ collect b p v = 0 ∧
  (∀ t i, ¬(n.ray i).Sees j → v t i = 0) ∧
  (∀ i, KC.wave (dues s p j i + v 0 i / s.coin) = 1)

lemma rebate [Lace] (hp : Floats b p) (j) : ∃ v, Rebate s p j v := by
  by_cases live : n.Live j
  swap
  · refine ⟨0, .zero, map_zero _, fun _ _ _ => rfl, fun i => ?_⟩
    simp [dues_hidden _ _ i j (fun h => live h.1)]
  let γ := route n j
  have vis : Shows γ (dues s p j) := fun _ e =>
    dues_hidden _ _ _ _ (fun h => e ((route_sees ..).mp h).2)
  obtain ⟨bag, _⟩ := spare n.kind γ.tag ∅ (by simp)
  obtain ⟨v, hv, showV, bv, iv⟩ := round_axial bag _ vis (dues_bill s p hp j)
  let f : Skew n.kind := ![v, 0]
  let y := collect b p f
  have y0 : y 0 = 0 := bv
  refine ⟨s.coin • (f - grant b p γ y), ?_, ?_, ?_, ?_⟩
  · have hf : Price 0 f := by intro t; fin_cases t; exact hv; exact .zero
    exact (s.ok.coin.smul (hf.sub (grant_price hp _ (collect_price hp hf)))).mono (by simp)
  · rw [map_smul, map_sub, collect_grant hp γ (consistent b p f), sub_self, smul_zero]
  · intro t i h
    have e : ¬dims.Holds (dims.part i) γ := fun g => h ((route_sees ..).mpr ⟨live, g⟩)
    simp [grant_hidden _ _ γ _ _ i e]
    fin_cases t <;> simp [f, showV i e]
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, grant_last _ _ γ y y0,
      sub_zero, mul_div_cancel_left₀ _ s.ok.coin_ne]
    exact (iv i).wave_eq_one

/-! ## After the draw -/

abbrev Return (b : Book) (n : Node b.page) := Index b.page → Skew n.kind

def Refund (d : Return b n) := ∀ j, Rebate s p j (d j)

variable {α β : Type} [Reps α β]

structure Take (s : α → Scene b n P H O) (u : α → Knob n.kind K) : Prop
    extends Reads s where
  draw : Lifts u
  day : Lifts fun c => ((s c).τ ^ 13)⁻¹
  accept (c) : Accepted (s c) (unpack (u c))

namespace Take
variable {s : α → Scene b n P H O} {u : α → Knob n.kind K}

lemma x (r : Take s u) (i) : Lifts (fun c => (unpack (u c)).x i) :=
  r.draw.apply (.x i)

lemma z (r : Take s u) (i) : Lifts (fun c => (unpack (u c)).z i) :=
  r.draw.apply (.z i)

lemma first (r : Take s u) {f m} (h : Writes (page (thin b) univ) m f) :
    Lifts fun c => f (c, u c) :=
  h.read (LiftsOn.id.pair r.draw) (fun _ => (r.accept _).toOpen.bill_ne univ)

lemma pilot (r : Take s u) (i) : Lifts (fun c => pilot b (unpack (u c)) i) :=
  r.first (write_wt (thin b) univ (g := fun _ => 0) (given _) .head (mem_univ _) i)

lemma level (r : Take s u) (i j) :
    Lifts (fun c => level (s c) (unpack (u c)) i j) :=
  r.first (r.toReads.write_level i j)

lemma swivel (r : Take s u) (j t i) :
    Lifts (fun c => swivel (s c) (unpack (u c)) j t i) :=
  r.first (r.toReads.write_swivel j t i)

lemma curve [Chirp] (r : Take s u) (i m v) :
    Lifts (fun c => (curve (s c) (unpack (u c)) i m).coeff v) :=
  (r.toReads.write_curve i m v).read (w := fun c => (c, u c)) (LiftsOn.id.pair r.draw)
    (fun c => by rw [sheet, late_val]; exact (r.accept c).secure)

lemma dues (r : Take s u) (j i) :
    Lifts (fun c => dues (s c) (unpack (u c)) j i) := by
  simp only [Fairground.dues]
  refine LiftsOn.div (LiftsOn.add ?_ (r.swivel ..)) r.coin (fun _ _ => (s _).ok.coin_ne)
  simp only [div_eq_mul_inv]
  exact (((r.ω.mul (r.level ..)).mul
    (.sub (.const _) ((r.τ.pow _).mul (.mul (.const _) (r.z i))))).mul r.day)

lemma note (r : Take s u) (i) :
    Lifts (fun c => tuneNote b (unpack (u c)) i 3) :=
  by
  exact r.first (f := fun w => Dim.note (thin b) (w.2 (.x i)) (w.2 (.z i)) 3)
    (Writes.note (.coord _) (.coord _) _ _)

lemma amt (t : Fin 2) (i : Leg n.kind) :
    Lifts (fun a : α × Skew n.kind => a.2 t i) :=
  let q : Lifts (fun a : α × Skew n.kind => a.2) := LiftsOn.id.snd
  (q.apply t).apply i

lemma collected (r : Take s u) :
    Lifts (fun a : α × Skew n.kind => collect b (unpack (u a.1)) a.2) := by
  refine LiftsOn.pi fun j => .pi fun e => ?_
  simp only [collect, LinearMap.coe_mk, AddHom.coe_mk, bill]
  apply LiftsOn.sum; intro i _
  have v t : Lifts (fun a : α × Skew n.kind => a.2 t (dims.hit e i)) :=
    amt (n := n) t _
  fin_cases j
  · exact v _
  · exact v _
  · exact .sub ((LiftsOn.id.fst.post (r.note _)).neg.mul (v _))
      ((LiftsOn.id.fst.post (r.x _)).mul (v _))

lemma detect (r : Take s u) (j) :
    DetectOn Set.univ (fun a : α × Skew n.kind =>
      ¬Rebate (s a.1) (unpack (u a.1)) j a.2) := by
  simp only [Rebate, not_and_or, not_forall]
  refine DetectOn.or (.not_price LiftsOn.id.snd _) (.or (.ne r.collected (.const _)) ?_)
  refine .or (.exists_countable fun t => .exists_countable fun i => ?_)
    (.exists_countable fun i => ?_)

  · simp only [exists_prop]
    exact .and (.const _) (.ne (amt (n := n) t i) (.const _))
  · exact .ne ((LiftsOn.id.fst.post (r.dues j i)).add
      ((amt (n := n) 0 i).div (LiftsOn.id.fst.post r.coin)
        (fun _ _ => (s _).ok.coin_ne))).wave (.const _)

lemma rounded [DiscreteZ α] [Lace] (r : Take s u) (j) :
    ∃ v, Lifts v ∧ ∀ c, Rebate (s c) (unpack (u c)) j (v c) := by
  let curry : (Fin 2 × Leg n.kind → K) → Skew n.kind := Function.curry
  have lift : Lifts curry := .pi (fun _ => .pi (fun _ => LiftsOn.id.apply _))
  obtain ⟨v, g, h⟩ := select
    (P := fun c x => Rebate (s c) (unpack (u c)) j (curry x))
    ((r.detect j).comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post lift)) (fun _ _ => trivial))
    (-b.i 2) (fun c => by
      obtain ⟨w, h⟩ := rebate (s c) _ (r.accept c).toOpen j
      exact ⟨Function.uncurry w, fun _ => h.1 _ _, h⟩)
  exact ⟨_, g.post lift, h⟩

theorem refund [DiscreteZ α] [Lace] (r : Take s u) :
    ∃ d, Lifts d ∧ ∀ c, Refund (s c) (unpack (u c)) (d c) := by
  choose v g h using r.rounded
  exact ⟨fun c j => v j c, .pi g, fun c j => h j c⟩

end Take

/-! ## Final lines -/

def net (d : Return b n) j := swivel s p j + d j

variable [Chirp]

def lines (d : Return b n) (extra tick : Word n) : Lines n := fun i =>
  { vZ := thin b * p.z i
    vX := p.x i
    pilot := pilot b p i
    curve := curve s p i
    level := level s p i
    shearA := fun j => net s p d j 0 i
    shearX := fun j => net s p d j 1 i
    extra := extra i
    tick := tick i }

lemma Take.readable {s : α → Scene b n P H O} {u : α → Knob n.kind K}
    (r : Take s u) {d} (hd : Lifts d) :
    Bazaar.Readable (fun c => lines (s c) (unpack (u c)) (d c) 0 0) :=
  ⟨r.x, fun i => .mul (.const _) (r.z i), r.pilot, r.curve, r.level,
   fun i j => (r.swivel j 0 i).add (((hd.apply j).apply 0).apply i),
   fun i j => (r.swivel j 1 i).add (((hd.apply j).apply 1).apply i)⟩

variable (d : Return b n) (extra tick : Word n)

lemma track : Track s p (lines s p d extra tick) :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩

def Stormproof :=
  ∀ d, Refund s p d → ∀ extra tick,
    s.storm.Stable b s.τ n.date (lines s p d extra tick) s.g s.cash

variable {s p d}

omit [Chirp] in
lemma net_paid (h : Refund s p d) (hp : Floats b p) (j) :
    collect b p (net s p d j) = debit s j := by
  rw [net, map_add, (h j).2.1, add_zero, swivel_paid s p hp]

omit [Chirp] in
lemma net_price (h : Refund s p d) (hp : Floats b p) (j t i) :
    Price 0 (net s p d j t i / b.boost n.date) := by
  have f := (swivel_price s p hp j).add
    ((h j).1.mono ((heat_le s.pos).trans (by eprice [s.pos])))
  exact ((f t i).div (heat_exact b n).low).mono (by simp)

lemma payments (hp : Accepted s p) (h : Refund s p d) :
    s.kays.Paid (lines s p d extra tick) s.τ s.ω s.coin := by
  have t := track s p d extra tick
  have c := net_paid h hp.toOpen
  constructor
  · intro j e
    simp only [t.level, t.mom]
    exact paid_level s hp.toOpen j e
  · exact fun j e _ g l => paid_curve hp g l j e
  · exact fun j e => congrFun (congrFun (c j) 0) e
  · exact fun j e => congrFun (congrFun (c j) 1) e
  · intro j e
    simp only [Line.shearS, t.cost]
    exact congrFun (congrFun (c j) 2) e
  · intro i j
    simp only [lines, net, Pi.add_apply]
    rw [← add_assoc, add_div]
    exact KC.wave_eq_one_iff.mp ((h j).2.2.2 i)

theorem placed (hp : Accepted s p) (hl : Launched s p) (pace : Pace s p)
    (screen : ∀ L, Uses b p L → s.screen.Tuned b L)
    (storm : Stormproof s p) (h : Refund s p d) :
    s.toCask.Placed b s.τ s.ω s.q s.charge (lines s p d extra tick) := by
  have t := track s p d extra tick
  obtain ⟨speed, older⟩ := pace _ t
  refine ⟨hl.box, hp.x, ?_, dry_price hp.toOpen .head, t.conserved hp.toOpen, close s p hp.toOpen,
    fun _ _ => net_price h hp.toOpen _ _ _, fun _ _ => net_price h hp.toOpen _ _ _, ?_, ?_,
    fun i _ => (solved hp).null i, payments _ _ hp h, t.optic hl, speed, older, screen _ t.uses,
    storm _ h _ _⟩
  · exact fun i => ((Price.mon _).mul (hp.z i)).mono (by simp)
  · intro i j invis
    simp [lines, level_hidden s p i j invis, net, swivel_hidden s p i j invis,
      (h j).2.2.1 _ i invis]
  · exact fun i _ g l => ⟨(solved hp).degree i g l, curve_price hp l i⟩

end

/-!
# Tempest

Determinant tests for filler packets and final placement
(ADS annuli, F.D3, F.D5). A Tempest seed can be embedded into the chart
by the panel ticket service. As well as nonvanishing / price
transfer, we need relative shift estimates. Here we transfer
both changes in foil digits and actual rounding onto chart knobs.
-/

section

open ZoomCalc
section
open Dim Place.Bazaar Voltage Filter Finset
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {n : Node b.page} {P H : ℕ} {O : Type}

open Voltage.Tempest Function

variable {k : Kind}

/-! ## Rebasing the head channel -/

section
variable (z : dims.Channel → K)
variable {V : Type} [AddCommGroup V] [Module K V]

def rebase (v : dims.Channel → V) (γ : dims.Channel) : V :=
  if γ = .head then ∑ δ, z δ • v δ else v γ

def unbase (v : dims.Channel → V) (γ : dims.Channel) : V :=
  if γ = .head then (z .head)⁻¹ • (v .head - ∑ δ ∈ univ.erase (.head), z δ • v δ) else v γ

omit [Forecast]

lemma rebase_head (hz : z .head ≠ 0) (v : dims.Channel → V) :
    ∑ δ, z δ • unbase z v δ = v .head := by
  rw [← add_sum_erase _ _ (mem_univ .head), unbase, ite_eq_left rfl,
    smul_inv_smul₀ hz, sub_add]
  rw [sub_eq_self]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ h => by rw [unbase, ite_eq_right (mem_erase.mp h).1])

lemma unbase_map {U : Type} [AddCommGroup U] [Module K U]
    (L : V →ₗ[K] U) (v : dims.Channel → V) γ :
    L (unbase z v γ) = unbase z (fun i => L (v i)) γ := by
  unfold unbase; split <;> simp

lemma unbase_rebase (hz : z .head ≠ 0) (v : dims.Channel → V) γ :
    unbase z (rebase z v) γ = v γ := by
  have u : ∑ δ ∈ univ.erase (.head), z δ • rebase z v δ =
      ∑ δ ∈ univ.erase (.head), z δ • v δ :=
    sum_congr rfl fun _ h => by rw [rebase, ite_eq_right (mem_erase.mp h).1]
  rw [unbase]; split
  · subst γ; rw [u, rebase, ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ .head),
      add_sub_cancel_right, inv_smul_smul₀ hz]
  · exact ite_eq_right ‹_›

lemma unbase_ker {U : Type} [AddCommGroup U] [Module K U] (L : V →ₗ[K] U)
    (v : dims.Channel → V) (h : ∀ γ, L (v γ) = 0) γ :
    L (unbase z v γ) = 0 := by rw [unbase_map]; simp [h, unbase]

end

section
omit [Forecast]
variable {V : Type} [AddCommGroup V] [Module K V]

def billMap (dt : Leg k → V) (e : Edge k) : (Leg k → K) →ₗ[K] V where
  toFun u := dims.bill (fun i => u i • dt i) e
  map_add' _ _ := by simp [bill, add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [bill, mul_smul, smul_sum]

lemma band_unbase (z : dims.Channel → K) (x : Leg k → K)
    (w : dims.Channel → Leg k → K) (v) (e γ r) :
    (band x (unbase z w) *ᵥ v) ((e, γ), r) =
      unbase z (fun δ => (band x w *ᵥ v) ((e, δ), r)) γ := by
  simp only [band_apply, mul_assoc]
  exact unbase_map z (billMap (fun i => (-x i) ^ r.val * v i) e.val) _ _

end

variable (s : Scene b n P H O)

/-- Direct rebasing uses the actual weight combination. -/
def coeff (y : Chit b.page K) γ := b.boost n.date * (y ⬝ᵥ piece s 0 γ)

variable {y : Chit b.page K}

lemma coeff_head (hy : RequestOK b n.date y) :
    coeff s y .head = b.boost n.date := by
  rw [coeff, dot_head, hy.head, mul_one]

lemma coeff_ne (hy : RequestOK b n.date y) :
    coeff s y .head ≠ 0 := by rw [coeff_head s hy]; exact boost_ne b n

lemma coeff_fee (hy : RequestOK b n.date y) :
    Price (-b.i 20) (coeff s y) := by
  intro γ
  exact (((boost s.pos n.date).1).mul
    (dot_price (show Price _ y from hy.size) (piece_price s .zero γ))).mono (by eprice [s.pos])

abbrev Witness (s : Scene b n P H O) (y : Chit b.page K) (v : Seed k) :=
  v.Witness b s.g (s.cash * y (n.date, .cash))

variable {s} {v : Seed k}

def inner (s : Scene b n P H O) (y : Chit b.page K) (v : Seed k) :=
  unbase (coeff s y) v.w

lemma inner_price (hy : RequestOK b n.date y) (hv : Witness s y v) :
    Price (-b.i 21) (inner s y v) := by
  have fee : Price (-b.i 5) v.w := hv.price_w
  intro γ
  rw [inner, unbase]; split
  · have f := Price.sum (s := univ.erase (.head))
      (fun i _ => Price.smul (coeff_fee s hy i) (fee i))
    rw [coeff_head s hy]
    have low := (boost s.pos n.date).2
    exact (low.inv.smul (((fee .head).mono (by eprice [s.pos])).sub f)).mono (by eprice [s.pos])
  · exact Price.mono (fee γ) (by eprice [s.pos])

lemma inner_vis (hv : Witness s y v) (γ) : Shows γ (inner s y v γ) := by
  rw [inner, unbase]; split
  · subst γ; exact open_shows (γ := .head) (fun _ => trivial) _
  · exact fun i => hv.visible i γ

lemma inner_mom (hv : Witness s y v)
    {z : Leg k → K} (ez : (fun i => thin b * z i) = v.z)
    (γ) : mat (thin b) v.x z γ *ᵥ inner s y v γ = 0 := by
  have single δ : mat (thin b) v.x z δ *ᵥ v.w δ = 0 := by
    apply moment_zero; rw [ez]; exact hv.momentum _
  by_cases h : γ = .head
  · subst γ
    apply unbase_ker _ (mat (thin b) v.x z .head).mulVecLin
    intro δ
    exact (mat_any _ _ _ _ δ (open_shows (γ := .head) (fun _ => trivial) _)
      (fun i => hv.visible i δ)).trans
      (single δ)
  rw [inner, unbase, ite_eq_right h]; exact single γ

lemma inner_curve (hv : Witness s y v) (γ e) {m} (g : 1 ≤ m) (h : m ≤ height) :
    dims.bill (fun i => inner s y v γ i • v.curve i m) e = 0 :=
  unbase_ker _ (billMap (fun i => v.curve i m) e) _ (fun _ => hv.payment _ e g h) γ

lemma inner_band (hy : RequestOK b n.date y) (hv : Witness s y v) :
    ∃ L : Rig k, band v.x (inner s y v) * L = 1 ∧ Price (-b.i 21) L := by
  obtain ⟨T, inv, hT⟩ := hv.joint
  change band v.x v.w * T = 1 at inv
  change Price _ T at hT
  have solve (u : dims.Beat k → K) (hu : Price 0 u) :
      ∃ a, band v.x (inner s y v) *ᵥ a = u ∧ Price (-b.i 21) a := by
    let z := coeff s y
    let m (i : dims.Beat k) := rebase z (fun δ => u ((i.1.1, δ), i.2)) i.1.2
    have fee : Price (-b.i 20) m := by
      intro i; unfold m rebase; split
      · exact .sum (fun _ _ => ((coeff_fee s hy _).smul (hu _)).mono (by simp))
      · exact Price.mono (hu _) (by eprice [s.pos])
    refine ⟨T *ᵥ m, ?_, (hT.mulVec fee).mono (by eprice [s.pos])⟩
    funext ⟨⟨e, γ⟩, r⟩
    rw [inner, band_unbase, Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
    exact unbase_rebase z (coeff_ne s hy) _ _
  choose a pay fee using fun j => solve (Pi.single j 1)
    (fun i => by rw [Pi.single_apply]; split; exact .one; exact .zero)
  refine ⟨Matrix.of (fun i j => a j i), ?_, fun _ _ => fee _ _⟩
  ext i j; change (band _ _ *ᵥ a j) i = _
  rw [pay, Pi.single_apply, Matrix.one_apply]

/-! ## Chart witness around a panel -/

structure Filler {l : Kind} (a : dims.Panel l k) : Prop where
  slant : Slanted l
  dead (e) : ¬ dims.Feature (a.edge e)

variable {a : dims.Panel n.kind k}

structure Pierces (s : Scene b n P H O) (a : dims.Panel n.kind k)
    (y : Chit b.page K) (v : Seed k) (L : Rig k) (p : Hand n.kind) : Prop where
  fee : Deck.Budget (-b.i 30) p
  key (γ) : p.M (thin b) γ * p.t γ = 1
  band : p.bandMat (thin b) (due s) * p.r = 1
  rank : Dim.band v.x (inner s y v) * L = 1
  localMat : LocalKey a (p.t .head)
  localBand (z) : (p.r *ᵥ z) ∘ a.leg = L *ᵥ (z ∘ a.beat)
  x : p.x ∘ a.leg = v.x
  z : (fun i => thin b * p.z (a.leg i)) = v.z
  w : (fun γ => weights s p γ ∘ a.leg) = inner s y v
  turn : p.turn = 0
  stakeA : stake b n p 0 ∘ a.leg = v.shearA
  stakeX : stake b n p 1 ∘ a.leg = v.shearX
  note (i r m) : 1 ≤ r → r ≤ height → m ≤ Song.cap r →
    p.note (a.leg i) (rise r) (clef m) = (v.curve i r).coeff (Finsupp.single 0 m)

private lemma due_panel (s : Scene b n P H O) (f : Filler a) γ :
    due s γ ∘ a.row = 0 := by
  funext i; rcases i with ⟨e, j⟩ | star
  · change momGoal s γ (a.edge e.val) j / gauge b j = 0
    rw [momGoal_zero _ f.slant.notCut _ _ (f.dead _), Pi.zero_apply, zero_div]
  · exact (f.slant.notStar (a.star.mpr star.2)).elim

private lemma arm (hb : 0 < b.f) (a : dims.Panel n.kind k) {A} (hA : Price (-b.i 5) A) :
    ∃ u : Leg n.kind → K, Price (-b.i 30) u ∧
      (b.boost n.date • u) ∘ a.leg = A := by
  have fee : Price (-b.i 30) ((b.boost n.date)⁻¹ • A) :=
    ((boost hb n.date).2.inv.smul hA).mono (by eprice [hb])
  refine ⟨_, price_extend a.leg fee .zero, ?_⟩
  funext i
  rw [Function.comp_apply, Pi.smul_apply, a.leg.injective.extend_apply, Pi.smul_apply,
    smul_inv_smul₀ (boost_ne b n)]

private lemma sing (a : dims.Panel n.kind k) (hv : Witness s y v) :
    ∃ u : Melody n.kind, Price (-b.i 30) u ∧
      ∀ i r m, 1 ≤ r → r ≤ height → m ≤ Song.cap r →
        u (a.leg i) (rise r) (clef m) = (v.curve i r).coeff (Finsupp.single 0 m) := by
  let g (r m) i := if 1 ≤ r ∧ r ≤ height
    then (v.curve i r).coeff (Finsupp.single 0 m) else 0
  have fee (r m) : Price (-b.i 30) (g r m) := by
    intro i; unfold g; split
    next h => exact (hv.price_curve i h.1 h.2 _).mono (by eprice [s.pos])
    exact .zero
  refine ⟨fun i r m => extend a.leg (g r.val m.val) 0 i,
    fun i _ _ => price_extend a.leg (fee _ _) .zero i, ?_⟩
  intro i r m gr h le
  dsimp only
  rw [a.leg.injective.extend_apply, rise_val h,
    clef_val (le.trans (by unfold Song.cap; omega))]
  exact ite_eq_left ⟨gr, h⟩

theorem pierce [Lace] (f : Filler a) (hy : RequestOK b n.date y) (hv : Witness s y v) :
    ∃ L p, Pierces s a y v L p := by
  have hb := s.pos
  obtain ⟨x, z, ⟨t⟩, fx, fz, px, pz⟩ := extend_box hb a hv.price_x hv.price_z (by eprice [hb])
  have pm (γ) : Price (-b.i 7) (mat (thin b) x z γ) :=
    (mat_price (thin_price hb) (px.mono (by eprice [hb])) pz (by eprice [hb]) γ).mono
      (by eprice [hb])
  have trial γ : ∃ T : Matrix (Leg n.kind) (dims.Row n.kind) K,
      Price (-b.i 30) T ∧ mat (thin b) x z γ * T = 1 ∧ LocalKey a T := by
    obtain ⟨M, m, fee⟩ := hv.full γ
    obtain ⟨N, inv, cost⟩ := moment_rank hb (x := x ∘ a.leg) (z := z ∘ a.leg)
      (γ := γ) (L := M) (by rw [fx]; simp only [Function.comp_apply, fz]; exact m) fee
    obtain ⟨T, g, h, loc⟩ := t.upMat inv (by eprice [hb]) (by eprice [hb]) (pm γ) cost
    refine ⟨T, h.mono (by eprice [hb]), g, fun u hu i => ?_⟩
    change ((T *ᵥ u) ∘ a.leg) i = 0
    rw [loc, show u ∘ a.row = 0 from funext hu, Matrix.mulVec_zero, Pi.zero_apply]
  choose T pt inv narrow using trial
  have pay γ : mat (thin b) (x ∘ a.leg) (z ∘ a.leg) γ *ᵥ inner s y v γ =
      due s γ ∘ a.row := by
    rw [fx, due_panel s f]
    exact inner_mom hv fz γ
  choose w vis pay pw inside pledge using fun γ => t.upWeight _ γ (pay γ)
    (inner_vis hv γ) (by eprice [hb]) (by eprice [hb]) (pm γ) (inner_price hy hv γ)
    (Price.mono (due_price s γ) (by eprice [hb]))

  have fee : Price (-b.i 23) (band x w) := by
    apply (band_price px pw (by eprice [hb])).mono
    rw [Fintype.card_fin]
    simp only [dims]
    eprice [hb]
  obtain ⟨L, rank, low⟩ := inner_band hy hv
  obtain ⟨R, rank', feeR, localR⟩ := t.upBand pledge
    (by rw [fx, funext inside]; exact rank) (by eprice [hb]) (by eprice [hb]) fee low
  obtain ⟨A, pa, ea⟩ := arm hb a hv.price_A
  obtain ⟨X, pu, eu⟩ := arm hb a hv.price_X
  obtain ⟨N, pn, sings⟩ := sing a hv
  let p : Hand n.kind := ⟨x, z, w, T, 0, R, A, X, N⟩
  have fix : p.wt (thin b) (due s) = w :=
    funext fun γ => p.fixed _ _ γ (vis γ) (pay γ)
  refine ⟨L, p, ?_, inv, ?_, rank, narrow _, localR, fx, fz, ?_, rfl, ea, eu, sings⟩
  · exact ⟨px.mono (by eprice [hb]), pz.mono (by eprice [hb]),
      Price.mono pw (by eprice [hb]), pt, .zero, feeR.mono (by eprice [hb]), pa, pu, pn⟩
  · rw [Deck.bandMat, fix]; exact rank'
  · unfold weights; rw [fix]; exact funext inside

namespace Pierces
variable {p : Hand n.kind} {L : Rig k}

lemma toll (g : Pierces s a y v L p) : p.toll (thin b) (due s) = 1 := by
  rw [Deck.toll, g.band, Matrix.det_one]

lemma emerald (g : Pierces s a y v L p) : late b (due s) p = 1 := by
  have h : early b univ p = 1 := p.free _ _ (fun _ _ => g.key _)
  simp [late, h, g.toll]

lemma aim_x (g : Pierces s a y v L p) (i) : p.x (a.leg i) = v.x i := congrFun g.x _
lemma aim_z (g : Pierces s a y v L p) (i) :
    thin b * p.z (a.leg i) = v.z i := congrFun g.z _
lemma weigh (g : Pierces s a y v L p) (i γ) :
    weights s p γ (a.leg i) = inner s y v γ i := congrFun (congrFun g.w _) _

lemma head (g : Pierces s a y v L p) (hy : RequestOK b n.date y) (i) :
    b.boost n.date * (y ⬝ᵥ level s p (a.leg i)) = v.w .head i := by
  rw [level, dot_merge, g.turn, mul_sum]
  simp_rw [g.weigh, ← mul_assoc]
  have h := congrFun (rebase_head (coeff s y) (coeff_ne s hy) v.w) i
  simp only [Finset.sum_apply] at h; exact h

lemma rings [Chirp] (g : Pierces s a y v L p) (f : Filler a) (hv : Witness s y v) :
    ∀ i r, 1 ≤ r → r ≤ height → curve s p (a.leg i) r = v.curve i r := by
  have good := inTune_of s p (by rw [g.toll]; exact one_ne_zero)
  apply (bandstand s p).panel good (solves good) a L

  · simp only [bandstand, g.x, g.w]; exact g.rank
  · simp only [bandstand, Deck.ladder, via_id g.band]; exact g.localBand
  · exact fun i _ => hv.degree i
  · simp only [bandstand, g.aim_x, g.aim_z]
    exact fun i _ => hv.null i
  · intro γ e r h l
    simp only [bandstand, g.weigh, inner_curve hv _ _ h l]
    symm; exact congrFun (chirpGoal_zero s f.slant.notCut γ (a.edge e.val) (f.dead _)) r
  · exact g.note

lemma spin_stake (g : Pierces s a y v L p) (f : Filler a)
    (hy : RequestOK b n.date y) (hv : Witness s y v) (t i) :
    spin s p y t (a.leg i) = stake b n p t (a.leg i) := by
  apply spin_inside s p f.slant _ hy.head a
  · rw [Deck.key, via_id (g.key _)]; exact g.localMat
  intro j e; rw [tax_fabric s f.slant _ _ _ (f.dead _)]
  have a0 i : stake b n p 0 (a.leg i) = v.shearA i := congrFun g.stakeA _
  have a1 i : stake b n p 1 (a.leg i) = v.shearX i := congrFun g.stakeX _
  fin_cases j <;> simp [collect, a.bill, shear, tuneNote, Dim.note, g.aim_x, g.aim_z,
    Function.comp_def, a0, a1]
  · exact hv.axial e
  · exact hv.across e
  · simpa [Function.comp_def, Strike.shearS, Seed.strike, Dim.bill] using hv.along e

end Pierces

section
variable [Chirp]

def flash (s : Scene b n P H O) (a : dims.Panel n.kind k) (y : Chit b.page K)
    (p : Hand n.kind) : Strike k where
  x i := p.x (a.leg i)
  z i := thin b * p.z (a.leg i)
  weight i := b.boost n.date * (y ⬝ᵥ level s p (a.leg i))
  curve i := curve s p (a.leg i)
  shearA i := spin s p y 0 (a.leg i)
  shearX i := spin s p y 1 (a.leg i)

/-- Witness for Tempest tests. -/
lemma anchor [Lace] (f : Filler a) (hy : RequestOK b n.date y) (hv : Witness s y v) :
    ∃ p, Deck.Budget (-b.i 30) p ∧ late b (due s) p = 1 ∧
      (flash s a y p).coords s.τ = v.strike.coords s.τ := by
  obtain ⟨_, p, g⟩ := pierce f hy hv
  refine ⟨p, g.fee, g.emerald, ?_⟩
  funext i
  cases i <;> simp only [Strike.coords, Seed.strike, flash, g.aim_x, g.aim_z, g.head hy,
    g.spin_stake f hy hv]
  · split
    next h => rw [g.rings f hv _ _ h.1 h.2]
    rfl
  · exact congrFun g.stakeA _
  · exact congrFun g.stakeX _

end

/-! ## Swivelling requests -/

variable (s) (p : Hand n.kind) (d : Return b n)
variable {y' : Chit b.page K}

def exhaust (x : Chit b.page K) := ∑ j, x j • d j

lemma exhaust_cost (hx : RequestOK b n.date y) (hd : Refund s p d) :
    Price (-(2 * b.i 4)) (exhaust d y) :=
  Price.sum (fun _ _ => ((hx.size _).smul (hd _).1).mono (by eprice [s.pos]))

lemma exhaust_clean (hd : Refund s p d) :
    collect b p (exhaust d y) = 0 := by
  simp [exhaust, map_sum, (hd _).2.1]

def bend (y y' : Chit b.page K) : Hand n.kind :=
  let E := (b.boost n.date)⁻¹ • exhaust d y'
  { p with
    a := p.a + E 0
    u := p.u + E 1
    turn := fun t => p.turn t +
      (y' (n.date, .foil t) - y (n.date, .foil t)) * mon (b.i 14) / mon (b.i 13) }

lemma bend_price (hy : RequestOK b n.date y) (hy' : RequestOK b n.date y')
    (hd : Refund s p d) :
    Price (2 * b.i 13) ((bend p d y y').pack - p.pack) := by
  have fee : Price (2 * b.i 13) ((b.boost n.date)⁻¹ • exhaust d y') :=
    ((boost s.pos n.date).2.inv.smul (exhaust_cost s p d hy' hd)).mono (by eprice [s.pos])
  intro i; cases i <;> simp only [Deck.pack, bend, Pi.sub_apply, Pi.add_apply,
    add_sub_cancel_left, sub_self]
  case turn t =>
    ezprice [s.pos, hy.size (n.date, .foil t), hy'.size (n.date, .foil t)]
  case a => exact fee 0 _
  case u => exact fee 1 _
  all_goals exact .zero

lemma bend_spin (h : Slanted n.kind) (hy : y (n.date, .head) = 1)
    (eq : ∀ j, tagAt n.date j = none → y j = y' j) (hd : Refund s p d) :
    spin s (bend p d y y') y = ∑ j, y' j • net s p d j := by
  simp only [net, smul_add, sum_add_distrib]
  change _ = spin s p y' + exhaust d y'
  have e : stake b n (bend p d y y') = stake b n p + exhaust d y' := by
    funext t; fin_cases t <;> simp [stake, bend, smul_add, smul_inv_smul₀ (boost_ne b n)]
  rw [spin_eq _ _ h _ hy, e, tax_foil s h eq, spin_eq _ _ h _ ((eq _ rfl).symm.trans hy)]
  change _ + grant b p _ (_ - collect b p _) = _
  rw [map_add, exhaust_clean s p d hd, add_zero, add_right_comm]

lemma bend_weight (h : Slanted n.kind) (hy : y (n.date, .head) = 1)
    (eq : ∀ j, tagAt n.date j = none → y j = y' j) (i) :
    y ⬝ᵥ level s (bend p d y y') i = y' ⬝ᵥ level s p i := by
  simp only [level, dot_merge]
  apply sum_congr rfl; intro γ hγ
  suffices y ⬝ᵥ piece s (bend p d y y').turn γ = y' ⬝ᵥ piece s p.turn γ by rw [this]; rfl
  rw [dot_slip n.date eq]
  simp_rw [piece_foil]
  cases γ
  case foil t =>
    have inj (u : Tag) : (Channel.foil t : dims.Channel) = .foil u ↔ t = u :=
      ⟨by intro e; cases e; rfl, by rintro rfl; rfl⟩
    simp [piece, dotProduct_add, dot_here, hy, slant, h, bend, inj]
    have := (mon_pos (b.i 13)).ne'
    field_simp; ring
  all_goals simp [piece]

variable [Chirp]

lemma bend_flash (a : dims.Panel n.kind k) (f : Filler a) (hy : RequestOK b n.date y)
    (eq : ∀ j, tagAt n.date j = none → y j = y' j) (hd : Refund s p d) (extra tick) :
    flash s a y (bend p d y y') =
    actual b n.date (lines s p d extra tick ∘ a.leg) y' := by
  simp only [flash, actual, lines, Function.comp_apply, bend_weight s p d f.slant hy.head eq,
    bend_spin s p d f.slant hy.head eq hd, Finset.sum_apply]
  rfl

variable {s p d}

/-! ## Tempest trials -/

def bolt (s : Scene b n P H O) (a : dims.Panel n.kind k) (t : Tempest k H) (i) (y) p :=
  t.eval s.τ i (y (n.date, .cash)) (flash s a y p)

abbrev Medal (s : Scene b n P H O) (a : dims.Panel n.kind k)
    (t : Tempest k H) (i) (y) :=
  Prize b (b.i 30) (b.i 31) (late b (due s)) (bolt s a t i y)

lemma shines [Lace] (f : Filler a) (hy : RequestOK b n.date y)
    {t i} (win : Medal s a t i y p)
    (hv : Witness s y v)
    {r} (low : Low r (t.eval s.τ i (y (n.date, .cash)) v.strike)) :
    Low (r + b.i 31) (bolt s a t i y p) := by
  obtain ⟨p', fee, e, eq⟩ := anchor f hy hv
  exact win.low _ fee e (by rwa [bolt, Tempest.eval, eq])

omit [Request] [Design] [Forecast] [Chirp] in
lemma factor {u v : K} {r} (h : ∀ q, Price q u → Price (q + r) (v - u)) :
    ∃ x, Price r x ∧ v = (1 + x) * u := by
  by_cases z : u = 0
  · subst u; refine ⟨0, .zero, ?_⟩
    rw [mul_zero]
    apply PriceGroup.sep; intro q
    simpa using h (q - r) .zero
  obtain ⟨q, e⟩ := exists_exact z
  refine ⟨(v - u) / u, ?_, ?_⟩
  · exact ((h _ e.price).div e.low).mono (by linarith)
  · rw [add_mul, one_mul, div_mul_cancel₀ _ z]; abel

lemma jumps (f : Filler a) (hy : RequestOK b n.date y)
    {t i} (win : Medal s a t i y p)
    (hd : Refund s p d) (extra tick) (hy' : RequestOK b n.date y')
    (eq : ∀ j, tagAt n.date j = none → y j = y' j) :
    ∃ z, Price (b.i 13) z ∧
      t.test b s.τ n.date (lines s p d extra tick ∘ a.leg) i y' =
      (1 + z) * bolt s a t i y p := by
  rw [test, ← bend_flash s p d a f hy eq hd, ← eq _ rfl]
  exact factor fun r h => win.shift r h _ (bend_price s p d hy hy' hd) rfl

omit [Chirp] in
lemma trim (hy : RequestOK b n.date y) :
    ∃ x, Small b x ∧ RequestOK b n.date x ∧
      ∀ j, tagAt n.date j = none → x j = y j := by
  let x j := if tagAt n.date j = none then y j else 0
  have h : Small b x := by
    intro j; unfold x; split
    · exact ⟨hy.int _ ‹_›, hy.size _⟩
    · exact ⟨.zero, .zero⟩
  exact ⟨x, h, ⟨(ite_eq_left rfl).trans hy.head, fun _ => (h _).2, fun _ _ => (h _).1⟩,
    fun _ e => ite_eq_left e⟩

lemma stable [Lace] (f : Filler a) {t}
    (win : ∀ i x, Small b x → Medal s a t i x p)
    (hd : Refund s p d) (extra tick) :
    t.Stable b s.τ n.date (lines s p d extra tick ∘ a.leg) s.g s.cash := by
  have hb := s.pos
  constructor
  · intro i y hy v hv r low
    obtain ⟨x, small, hx, e⟩ := trim (n := n) hy
    rw [← e _ rfl] at hv low
    have lt := shines f hx (win i _ small) hv low
    obtain ⟨z, fee, eq⟩ := jumps f hx (win i _ small) hd extra tick hy e
    rw [eq]
    have one : Low 0 (1 + z) := by ezprice [fee, hb]
    apply (one.mul lt).mono
    rw [zero_add]; exact add_le_add le_rfl (by eprice [hb])
  · intro i y y' hy hy' e
    obtain ⟨x, small, hx, q⟩ := trim (n := n) hy
    obtain ⟨z, fee, eq⟩ := jumps f hx (win i _ small) hd extra tick hy q
    obtain ⟨z', fee', eq'⟩ := jumps f hx (win i _ small) hd extra tick hy'
      (fun j h => (q j h).trans (e j h))
    rw [eq, eq']
    have one : Low 0 (1 + z) := by ezprice [fee, hb]
    refine ⟨(z' - z) / (1 + z), ((fee'.sub fee).div one).mono (by eprice [hb]), ?_⟩
    rw [← mul_assoc]
    congr 1
    rw [add_mul, one_mul, div_mul_cancel₀ _ one.ne_zero]; ring

variable (a)

lemma active :
    ∃ u : Finset (dims.Dial k), ∀ s : Scene b n P H O, ∀ x p,
      ∀ j ∉ u, (flash s a x p).coords s.τ j = 0 := by
  classical
  let g := Chirp.score (Leg n.kind) (Step n.kind)
  let cv := univ.biUnion fun i => (Icc 1 height).biUnion fun r =>
    (g.term (a.leg i) r).support.image (Dial.curve i r)
  let u : Finset (dims.Dial k) :=
    insert .tau (univ.image Dial.velocity ∪ univ.image Dial.shearA ∪
      univ.image Dial.shearX ∪ cv)
  refine ⟨u, fun s x p j h => ?_⟩
  cases j
  case curve i r v =>
    rw [Strike.coords]; split
    swap; rfl
    apply curve_support
    intro e
    have : Dial.curve i r v ∈ cv :=
      mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr
        ⟨r, mem_Icc.mpr ‹_›, mem_image.mpr ⟨v, e, rfl⟩⟩⟩
    exact h (mem_insert_of_mem (mem_union_right _ this))
  all_goals simp [u] at h

variable {α β : Type} [Reps α β]

lemma Reads.write_flash {s : α → Scene b n P H O} (h : Reads s)
    {x : α → Chit b.page K} (hx : ∀ i, Lifts fun c => x c i) (j) :
    Writes (sheet h) (dStrike n.kind) (fun w =>
      (flash (s w.1) a (x w.1) (unpack w.2)).coords (s w.1).τ j) := by
  have sh (t i) : Writes (sheet h) (dStrike n.kind)
      (fun w => spin (s w.1) (unpack w.2) (x w.1) t i) := by
    simp only [spin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Writes.sum; intro j _
    exact .scale (.backdrop (hx j))
      (((h.write_swivel j t i).pass h).mono (by unfold dStrike dInput; omega))
  cases j <;> simp only [Strike.coords, flash]
  case tau => exact .backdrop h.τ
  case shearA => exact sh ..
  case shearX => exact sh ..

  case velocity v =>
    have le : 1 ≤ dStrike n.kind := by unfold dStrike dInput; omega
    obtain ⟨i, j⟩ := v; fin_cases j
    · exact (Writes.coord _).mono le
    · exact .scale (.const _) ((Writes.coord _).mono le)
    · apply Writes.scale (.const _)
      apply Writes.sum; intro j _
      exact .scale (.backdrop (hx j)) (((h.write_level _ _).pass h).mono
        (by unfold dStrike dInput; omega))
  case curve i r v =>
    refine .cond (fun hr => (h.write_curve _ _ _).mono ?_) (fun _ => .const _)
    exact (Nat.mul_le_mul_right _ (show Song.cost r ≤ Song.cost height from
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hr.2) _))).trans
      (Nat.le_add_left _ _)

lemma Reads.write_bolt {s : α → Scene b n P H O} (h : Reads s)
    {t : α → Tempest k H} (ht : Tempest.Readable t) (ok : ∀ c, (t c).Valid)
    (i) {x : α → Chit b.page K} (hx : ∀ j, Lifts fun c => x c j) :
    writesAt (sheet h) (dDelta n.kind) (fun c => bolt (s c) a (t c) i (x c)) := by
  obtain ⟨u, off⟩ := active (P := P) (H := H) (O := O) a
  exact Writes.subst (fun c => (t c).delta i (x c (n.date, .cash))) (fun _ => (ok _).delta ..)
    (fun v => (LiftsOn.id.pair (hx _)).post (ht.delta i v))
    (fun w => (flash (s w.1) a (x w.1) (unpack w.2)).coords (s w.1).τ)
    u (fun _ => off _ _ _) (h.write_flash a hx)

variable {a}
open scoped ZoomCalc.Tablet
variable {C : Tablet} {l : Filter (Board C n.kind)}
variable {s : C → Scene b n P H O}

theorem Play.stable [Lace] (pl : Play b C n.kind l) (h : Reads s)
    (f : Filler a) {t : C → Tempest k H} (ht : Tempest.Readable t)
    (ok : ∀ c, (t c).Valid) :
    ∀ᶠ w in l, Accepted (s w.1) (unpack w.2) →
      ∀ d, Refund (s w.1) (unpack w.2) d → ∀ extra tick,
      (t w.1).Stable b (s w.1).τ n.date
        (lines (s w.1) (unpack w.2) d extra tick ∘ a.leg)
        (s w.1).g (s w.1).cash := by
  have r : Reads (fun u : C × PoolN b n => s u.1) := h.pull (f := Prod.fst) LiftsOn.id.fst
  have prize := eventually_all.mpr fun i =>
    pl.final (g := fun u => due (s u.1)) r.due
      (fun u => bolt (s u.1) a (t u.1) i (getX u.2))
      (r.write_bolt a (t := fun u => t u.1) (pull_tempest ht (f := Prod.fst) LiftsOn.id.fst)
        (fun _ => ok _) _ (fun j => LiftsOn.id.snd.post (decode_read _)))
  filter_upwards [prize] with w r hp d hd extra tick
  apply Fairground.stable f _ hd
  intro i x small
  obtain ⟨z, rfl, -⟩ := encode_words pl.pos small (y := (0 : Word n)) (fun _ => small_zero b)
  exact r i z hp

omit [Forecast] [Zoom] [Chirp] in
lemma whole_filler : Filler (Panel.whole dims .loom) :=
  ⟨Or.inr rfl, fun _ => id⟩

omit [Forecast] [Zoom] [Chirp] in
lemma pair_filler (f : dims.Fiber .pair) : Filler (Panel.cloth f) :=
  ⟨Or.inl rfl, fun _ => dims.not_feature_stitch _ _⟩

theorem Play.storm [Lace] (pl : Play b C n.kind l) (h : Reads s) :
    ∀ᶠ w in l, Accepted (s w.1) (unpack w.2) → Stormproof (s w.1) (unpack w.2) := by
  cases n with
  | mk job k date node =>
    cases k
    case loom =>
      exact pl.stable h whole_filler h.storm.1 (fun _ => (s _).ok.storm.1)
    case pair =>
      have all := eventually_all.mpr fun f =>
        pl.stable h (pair_filler f) h.storm.2 (fun _ => (s _).ok.storm.2)
      filter_upwards [all] with _ g hp d hd e t f
      exact g f hp d hd e t
    all_goals exact Eventually.of_forall (fun _ _ _ _ _ _ => trivial)

variable [Lace] [Finite O]

theorem fair (ready : Ready b n.kind) (h : Reads s)
    (day : Lifts (fun c => ((s c).τ ^ 13)⁻¹)) :
    ∃ L, Bazaar.Readable L ∧ ∀ (c : C) extra tick,
      (s c).toCask.Placed b (s c).τ (s c).ω (s c).q (s c).charge
        (Bazaar.write (L c) extra tick) := by
  obtain ⟨l, pl, ok⟩ := enter h ready
  have screen := pl.screen h.screen (fun _ => (s _).ok.screen)
  obtain ⟨u, draw, all⟩ := pl.draw.realize _ (ok.and
    ((pl.pace h).and (screen.and (pl.storm h))))
  have hp c := (all c).1.2
  have take : Take s u := ⟨h, draw, day, hp⟩
  obtain ⟨d, hd, refund⟩ := take.refund
  refine ⟨_, take.readable hd, fun c extra tick => ?_⟩
  obtain ⟨⟨hl, hp⟩, pace, screen, storm⟩ := all c
  exact placed extra tick hp hl pace screen (storm hp) (refund c)

end

open Place.Bazaar
variable [Request] [Design] [Forecast]

theorem result [Funded] [Lace] [Chirp] : Test where
  light := light
  single := single
  place := by
    classical
    intro _ b hb n τ ω q ne tiny charge small C active ha P H O _ x read ok
    by_cases h : ∃ c, active c
    swap
    · refine ⟨fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ?_, fun c g => (h ⟨c, g⟩).elim⟩
      constructor <;> intros <;> exact .const _
    obtain ⟨c, hc⟩ := h
    let f d := if active d then d else c
    have lift : Lifts f := by
      exact ⟨fun x => if ha.model x then x else rep c, fun {d} hd {x} hx => by
        have chosen : ZoomCalc.Reads (f d) (if active d then x else rep c) := by
          unfold f; split; exact hx; exact .rep c
        exact chosen.congr ((ha.models hd hx).ev_standard.mono fun e =>
          if_congr (Iff.of_eq e.symm) rfl rfl)⟩
    have ready : Ready b n.kind := ⟨Funded.enough .., hb⟩
    let s (d : C) : Scene b n P H O :=
      ⟨x (f d), ready, τ, ω, q, ne, tiny, charge, small,
        ok _ (by unfold f; split <;> assumption)⟩
    have r : Reads s :=
      ⟨pull_cask (f := f) read lift, .const _, .const _, .const _, fun _ => .const _⟩
    obtain ⟨L, g, p⟩ := fair ready r (.const ((τ ^ 13)⁻¹))
    refine ⟨L, g, fun d h e t => ?_⟩
    simpa [s, f, h] using p d e t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.Fairground.result

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground
