module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension

/-!
# Tools for iteration

Shared tools for the nonlinear bootstrap and stability arguments:

* `SecondJet`: centering the Einstein acceleration at a trial field. In
  `F` for the corrected field, we can isolate the tt derivative and principal
  term of the correction; what remains uses at most the first jet of the
  correction and is (up to sign) our `drive`. See `correction`.
* Getting joint jet bounds and ellipticity (`QBound`) from coefficient
  convergence; keeping bounds under periodicity and shifts.
* Cap-only channels: formulas for freezing (repeated or not); spatial
  room in channel support conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate
open Set Filter Topology

open ER Torus
open Wave hiding tube
open Cyl (tube rad ball)

variable {a L R M : ℝ} {n : ℕ}

/-! ## Centering the Einstein acceleration at a trial second jet -/

abbrev FirstJet := Option (Fin 4) → Ten ℝ
abbrev Slots := Slot IdS → ℝ

/-- Second jet: wave slots paired with the tt slot. -/
abbrev SecondJet := Slots × Ten ℝ

namespace SecondJet

def word (i : Slot IdS) : List (Fin 4) :=
  i.1.elim Option.toList (fun p => [p.1.succ, p.2])

theorem length (i) : ((word i).length : ℕ∞) ≤ 2 := by
  rcases i with ⟨(_ | _) | _, _⟩ <;> simp [word]

def atPoint (g : TenF) (x : X 4) : SecondJet :=
  (fun i => pds (word i) g x i.2, pds [0, 0] g x)

def lo (H : SecondJet) : FirstJet := Slot.lower H.1
def value (H : SecondJet) := H.lo none

variable {g w : TenF} {x : X 4}

theorem fst (g x) : (atPoint g x).1 = slots g (pd 0 g) x := by
  funext i
  rcases i with ⟨(_ | i) | ⟨_, i⟩, _⟩
  · rfl
  · cases i using Fin.cases <;> rfl
  · cases i using Fin.cases <;> rfl

@[simp] theorem lo_atPoint (g x) : (atPoint g x).lo = jet g (pd 0 g) x := by
  rw [lo, fst, Slot.lower_slots]

@[simp] theorem value_atPoint (g x) : (atPoint g x).value = g x := rfl

theorem congr (he : JEq x 2 g w) : atPoint g x = atPoint w x :=
  Prod.ext (funext fun i => congrFun (he.jets _ (length i)) _) (he.jets _ (by simp))

@[simp] theorem zero (x) : atPoint 0 x = 0 :=
  Prod.ext (funext fun i => congrFun (pds_zero (word i)) _) (pds_zero _)

theorem add (hg : CAt 2 g x) (hw : CAt 2 w x) :
    atPoint (g+w) x = atPoint g x + atPoint w x :=
  Prod.ext (funext fun i =>
    congrFun (pds_add _ (hg.lower (length i)) (hw.lower (length i))) _) (pds_add _ hg hw)

variable {k : ℕ∞}

theorem at_cAt (hg : CAt (k+2) g x) : CAt k (atPoint g) x :=
  (CAt.pi_iff.mpr fun i =>
    CAt.pi_iff.mp (hg.pds _ (by gcongr; exact length i)) _).prodMk
    (hg.pds _ (by simp))

theorem periodic (h : Cyl.Periodic g L) : Cyl.Periodic (atPoint g) L :=
  fun x => Prod.ext
    (funext fun i => congrFun (periodic_pds h (word i) x) _)
    (periodic_pds h _ x)

def plus (H : SecondJet) (j : FirstJet) : Slots := H.1 + Slot.make j 0

/-- Acceleration lower term for the correction. -/
def drive (H : SecondJet) (d : Data ℝ) (j : FirstJet) :=
  qsym.rhs d (H.plus j) - H.2

/-- Equation value in slots (full second jet). -/
def F (H : SecondJet) (d : Data ℝ) := H.2 - qsym.rhs d H.1

theorem frozen (s : Frozen) (ht : Temporal (unpack (g x))) (hg : CAt 2 g x) :
    s.F g x = (atPoint g x).F (s.data x) := by
  rw [s.F_eq_acc ht hg, F, fst, QSym.acc, ← QSym.rhs_slots]
  rfl

variable (H : SecondJet) (d : Data ℝ)

theorem lower_plus (j : FirstJet) : Slot.lower (H.plus j) = H.lo + j := rfl

theorem drive_zero : H.drive d 0 = -H.F d := by
  have : Slot.make (0 : FirstJet) 0 = 0 := Slot.make_eta 0
  simp [drive, plus, this, F]

theorem rhs_add (u : Slots) :
    qsym.rhs d (H.1 + u) - H.2 =
      (wp (H.value + Slot.lower u none)).rhs u + H.drive d (Slot.lower u) := by
  let p := wp (H.value + Slot.lower u none)
  have rz : p.rhs (Slot.make (Slot.lower u) 0) = 0 := by simp [WP.rhs]
  let l := qsym.low (d, H.lo + Slot.lower u)
  change p.rhs _ + l - H.2 = p.rhs u + (p.rhs (H.1 + Slot.make (Slot.lower u) 0) + l - H.2)
  rw [p.rhs_add, p.rhs_add, rz]; abel

theorem correction (w x) :
    (H + atPoint w x).F d = pds [0, 0] w x -
      ((wp (H.value + w x)).vel w (pd 0 w) x + H.drive d (jet w (pd 0 w) x)) := by
  rw [F, Prod.fst_add, Prod.snd_add, add_comm H.2, add_sub_assoc,
    ← neg_sub, rhs_add, fst, WP.rhs_slots, Slot.lower_slots, ← sub_eq_add_neg]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → SecondJet} {z : E}

@[elab_without_expected_type]
theorem lo_cAt (h : CAt k G z) : CAt k (fun y => (G y).lo) z :=
  CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ => CAt.pi_iff.mp h.fst _

@[elab_without_expected_type]
theorem value_cAt (h : CAt k G z) : CAt k (fun y => (G y).value) z :=
  CAt.pi_iff.mp (lo_cAt h) _

@[elab_without_expected_type]
theorem drive_cAt {D : E → Data ℝ} {j : E → FirstJet}
    (hg : CAt k G z) (hd : CAt k D z) (hj : CAt k j z)
    (ht : Temporal (unpack ((G z).value + j z none))) :
    CAt k (fun y => (G y).drive (D y) (j y)) z := by
  have hu : CAt k (fun y => (G y).plus (j y)) z := by
    refine hg.fst.add (CAt.pi_iff.mpr ?_)
    rintro ⟨(_ | _), _⟩
    · exact CAt.pi_iff.mp (CAt.pi_iff.mp hj _) _
    · exact CAt.const 0
  exact (CAt.thenPost (hd.prodMk hu)
    ((qsym_reg ht _).rhs (u := (G z).plus (j z)) |>.lower le_top)).sub hg.snd

end SecondJet

open scoped Wave.Nested

variable {x : X 4}
variable {k : ℕ∞} {s : Settings} {g : TenF}

theorem SecondJet.F_cAt {H : SecondJet} (ht : Temporal (unpack H.value)) (D : Data ℝ) :
    CAt k (Function.uncurry F) (H, D) := by
  have i : CAt k (fun x => x) (H, D) := contDiffAt_id
  exact i.fst.snd.sub (CAt.thenPost (i.snd.prodMk i.fst.fst)
    (((qsym_reg ht D).rhs (u := H.1)).lower le_top))

theorem SecondJet.at_cv {w : ℋ TenF} {y : ℋ (X 4)} (h : CvJet (k+2) w y g x) :
    CvJet k (atPoint w) y (atPoint g) x :=
  (CvJet.pi fun i : Slot IdS =>
    (h.pds (word i) (l := k) (by gcongr; exact length i)).apply i.2).prodMk
    (h.pds [0, 0] (by simp))

/-! ## Uniform QBound -/

/-- Compact convergence of equation coefficients (tested at a possibly
moving target pair `y,z`) gives a uniform bound there. Here it's convenient
to use any hyperreal tending to +∞ as the bound to avoid extra underspills
in uniformity arguments. -/
theorem qbound_cv
    {Q : ℋ (QEq IdS)} {Q₀ : QEq IdS}
    {y : ℋ (X 4)} {z : ℋ FirstJet} {j : FirstJet} {D : ℋ ℝ}
    (hw : CvJet n Q.wp (y, z none) Q₀.wp (x, j none))
    (hl : CvJet n Q.low (y, z) Q₀.low (x, j))
    (hg : (Q₀.wp (x, j none)).Good) (he : Ev ((Q.wp (y, z none)).Good))
    (hD : Tendsto @D curU atTop) :
    Ev (QBound n Q y z D) := by
  obtain ⟨u, hu, us, M, _, hm⟩ :=
    exists_quad_bound_open (isCompact_singleton (x := Q₀.wp (x, j none)))
      (by simpa using hg.2)
  have m := hw.val.ev (hu.mem_nhds (us rfl))
  evt [hw.jetBound hD, hl.jetBound hD, m, he, hD.eventually (eventually_ge_atTop M)]
    with hw hl m he le
  exact ⟨hw, hl, he, fun ξ => (hm _ m ξ).trans
    (mul_le_mul_of_nonneg_right le (he.quad_nonneg ξ))⟩

theorem jet_move {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : X 4 × E → F} {d : X 4} {z : E}
    (h : JetBound n f (x+d, z) M)
    (he : ∀ᶠ y in 𝓝 x, ∀ t, g (y, t) = f (y+d, t)) :
    JetBound n g (x, z) M := by
  have h' : JetBound n f ((x, z) + (d, 0)) M := by simpa
  refine h'.translate.congr ?_
  filter_upwards [(continuous_fst.tendsto (x, z)).eventually he] with ⟨y, t⟩ e
  simpa using e t

theorem qbound_move {Q R : QEq IdS} {d : X 4} {z : FirstJet}
    (h : QBound n R (x+d) z M)
    (he : ∀ᶠ y in 𝓝 x,
      (∀ t, Q.wp (y, t) = R.wp (y+d, t)) ∧ (∀ j, Q.low (y, j) = R.low (y+d, j))) :
    QBound n Q x z M :=
  ⟨jet_move h.wp (he.mono fun _ e => e.1), jet_move h.low (he.mono fun _ e => e.2),
    (he.self_of_nhds.1 _).symm ▸ h.good, (he.self_of_nhds.1 _).symm ▸ h.elliptic⟩

/-! ## Cap channels -/

def addCap (d : Data ℝ) (c : Ten ℝ) := d + Data.mk 0 0 0 c

@[elab_without_expected_type]
theorem addCap_cAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E → Data ℝ} {c : E → Ten ℝ} {z : E} (hd : CAt k d z) (hc : CAt k c z) :
    CAt k (fun y => addCap (d y) (c y)) z := by
  refine hd.add (CAt.pi_iff.mpr ?_)
  rintro (_ | _ | _ | _)
  · exact CAt.const 0
  · exact CAt.const 0
  · exact CAt.const 0
  · exact CAt.pi_iff.mp hc _

@[simp] theorem addCap_zero (d) : addCap d 0 = d := by
  have : (Data.mk 0 0 0 0 : Data ℝ) = 0 := by funext i; cases i <;> rfl
  simp [addCap, this]

theorem plus_f (j : Frozen) (u : TenF) (x) :
    ({ j with f := j.f + u } : Frozen).data x = addCap (j.data x) (u x) := by
  funext i
  cases i <;> first | rfl | exact (add_zero _).symm

namespace CapOnly

variable (h : CapOnly s)
include h

theorem aux_empty : s.auxCh = [] := by simp [Settings.auxCh, h.gauge, h.scale]

theorem law (u) :
    s.law.freeze u = { s.base with f := s.base.f + response s.cap u } := by
  simp [Settings.law, Law.freeze, Law.pre, h.aux_empty, h.scale, h.constraint, response_nil]

/-- Repeated analogue with explicit cap response (a spelling of `CapOnly.freeze`). -/
theorem repeated (u) :
    (s.repeated a L).freeze u = { s.base with f := s.base.f + responseRep a L s.cap u } :=
  h.freeze a L u

end CapOnly

theorem interior_box :
    interior (box R a L) = {x | x 0 ∈ Ioo a (a+L) ∧ rad x < R} := by
  rw [box, interior_cyl, Cyl.ball_interior]; rfl

theorem capRepeat {d}
    (h : s.Channels k (interior (box R a L)) d) (hL : 0 < L) :
    RepeatOn k (interior (box R a L)) d a L s.cap := by
  rw [interior_box] at h ⊢
  exact ⟨h.cap_on, hL, fun _ e => e.1,
    fun c m _ e => ((h.cap c m).actSupp e).1⟩

theorem shrink_compact {K} (hc : IsCompact K) (h : K ⊆ interior (box R a L)) :
    ∀ᶠ r in 𝓝 R, K ⊆ interior (box r a L) := by
  simp only [interior_box] at h ⊢
  rcases K.eq_empty_or_nonempty with e | hne
  · simp [e]
  obtain ⟨x, hx, m⟩ := hc.exists_isMaxOn hne Cyl.continuous_rad.continuousOn
  filter_upwards [lt_mem_nhds (h hx).2] with r hr y hy
  exact ⟨(h hy).1, (m hy).trans_lt hr⟩

theorem CapOnly.shrink {d} (hs : CapOnly s) (h : s.Channels k (interior (box R a L)) d) :
    ∀ᶠ r in 𝓝 R, s.Channels k (interior (box r a L)) d := by
  have t : ∀ᶠ r in 𝓝 R, ∀ c ∈ s.cap, c.Good k (interior (box r a L)) d := by
    apply (eventually_all_finite s.cap.finite_toSet).mpr
    intro c hc
    have u := h.cap c hc
    filter_upwards [shrink_compact u.sensorCompact u.sensorSupp,
      shrink_compact u.actCompact u.actSupp] with r h₁ h₂
    exact { u with sensorSupp := h₁, actSupp := h₂ }
  filter_upwards [t] with r hr
  exact ⟨by simp [hs.gauge], by simp [hs.constraint], hr, by simp [hs.scale]⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
