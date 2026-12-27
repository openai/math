module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tip.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Strip

/-!
# The logarithmic total space at the tip

Pull the family back to a logarithmic half-plane covering
the punctured disk. Then the tube gives a map from the central
fiber to this log-total space: choose continuously on each point
a small enough q-parameter.

We present this and its homotopies here, without cohomology yet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic
open scoped Real

namespace Log

variable {L : Latch}

/-- Parameter on punctured plane. -/
def line (L : Latch) : Param L.R L.U :=
  .of L.minus.atPoint L.minus.continuous_atPoint_apply

variable (t : Tip L.U)

/-- The half-plane, presented with the punctured point as a field
for strict choices of fibers. -/
abbrev Base := {w : L.U × t.half // t.chart w.2 = w.1}

/-- Projection of half-plane to punctured plane. -/
def proj (b : Base t) : L.U := b.1.1

/-- Half-plane coordinate. -/
def z (b : Base t) : ℂ := b.1.2

lemma lt_z (b : Base t) : t.floor < (z t b).im := b.1.2.2

lemma val_proj (b : Base t) : (proj t b : ℂ) = qexp (z t b) :=
  congrArg Subtype.val b.2.symm

lemma cont : Continuous (proj t) := continuous_subtype_val.fst

lemma continuous_z : Continuous (z t) := by unfold z; fun_prop

def homeo : Base t ≃ₜ t.half where
  toFun b := b.1.2
  invFun b := ⟨(_, b), rfl⟩
  left_inv b := Subtype.ext (Prod.ext b.2 rfl)
  right_inv _ := rfl

lemma injective_z : Function.Injective (z t) := fun _ _ h ↦
  (homeo t).injective (Subtype.ext h)

def of (u : ℂ) (hu : t.floor < u.im) : Base t :=
  (homeo t).symm ⟨u, hu⟩

lemma continuous_iff {D : Type} [TopologicalSpace D] (f : D → Base t) :
    Continuous f ↔ Continuous (z t ∘ f) := by
  rw [(homeo t).isInducing.continuous_iff, continuous_induced_rng]
  rfl

def base : Base t := of t _ t.zbase_lt

lemma contractible : ContractibleSpace (Base t) :=
  letI := t.convex_half.contractibleSpace ⟨_, t.zbase_lt⟩
  (homeo t).contractibleSpace

def step (b : Base t) : Base t :=
  ⟨(proj t b, ⟨z t b+1, by
    change t.floor < (z t b + 1).im; simpa using lt_z t b⟩), Subtype.ext (by
    change qexp (z t b+1) = proj t b; rw [qexp_add_one, val_proj])⟩

lemma continuous_step : Continuous (step t) :=
  (continuous_iff ..).mpr <| (continuous_z t).add (continuous_const (y := (1 : ℂ)))

open BSD.Common.TruncPath

lemma mark_eq (b : Base t) (p : Path (base t) b) :
    t.mark (z t b) = ⟨proj t b, .mk (p.map (cont t))⟩ :=
  t.mark_path (p.map (continuous_z t)) (fun _ ↦ lt_z t _) (p.map (cont t)) (fun _ ↦ val_proj t _)

lemma path_turn (p : Path (base t) (step t (base t))) :
    Path.Homotopic.Quotient.mk (p.map (cont t)) = Loop.arc t.turn := by
  have h := mark_eq t _ p
  have : z t (step t (base t)) = t.zbase + 1 := rfl
  rw [this, t.mark_add_one t.zbase_lt, t.mark_zbase,
      Univ.smul_mk, smul_def, Path.Homotopic.Quotient.trans_refl] at h
  exact eq_of_heq (Univ.mk.inj h.symm).2

/-! ## High enough in the half-plane -/

def High (r : ℝ) : Set (Base t) :=
  {b | ‖(proj t b : ℂ)‖ < r}

def floor (r : ℝ) : ℝ :=
  max t.floor (-(Real.log r) / (2 * π))

lemma mem_high {r : ℝ} (hr : 0 < r) {b : Base t} :
    b ∈ High t r ↔ floor t r < (z t b).im := by
  change ‖(proj t b : ℂ)‖ < _ ↔ _
  rw [floor, max_lt_iff, and_iff_right (lt_z t b), val_proj, norm_qexp,
      ← Real.lt_log_iff_exp_lt hr, neg_lt, div_lt_iff₀' (by positivity : 0 < 2*π)]

def high (r : ℝ) : Base t :=
  of t (↑(floor t r + 1) * Complex.I) (by
    have : t.floor ≤ floor t r := le_max_left ..
    simp; linarith)

lemma high_mem {r : ℝ} (hr : 0 < r) : high t r ∈ High t r :=
  (mem_high t hr).mpr <| by
    change _ < (↑(floor t r + 1) * Complex.I).im
    simp

lemma continuous_high {D : Type} [TopologicalSpace D] {r : D → ℝ}
    (hr : Continuous r) (hp : ∀ x, 0 < r x) :
    Continuous (fun x ↦ high t (r x)) := by
  apply (continuous_iff ..).mpr
  change Continuous fun x ↦ (↑(floor t (r x) + 1) * Complex.I)
  have : Continuous fun x ↦ Real.log (r x) := hr.log fun _ ↦ (hp _).ne'
  unfold floor
  fun_prop

open scoped unitInterval

def lineSeg (b c : Base t) (u : I) : Base t :=
  of t (z t b + (u : ℝ) • (z t c - z t b))
    (t.convex_half.add_smul_sub_mem (lt_z t b) (lt_z t c) u.2)

lemma lineSeg_zero (b c : Base t) : lineSeg t b c 0 = b :=
  injective_z t <| by
    change z t b + (0 : ℝ) • _ = _
    simp

lemma lineSeg_one (b c : Base t) : lineSeg t b c 1 = c :=
  injective_z t <| by
    change z t b + (1 : ℝ) • _ = _
    simp

lemma lineSeg_mem {r : ℝ} (hr : 0 < r) {b c : Base t}
    (hb : b ∈ High t r) (hc : c ∈ High t r) (u : I) : lineSeg t b c u ∈ High t r :=
  (mem_high t hr).mpr <|
    (convex_halfSpace_gt Complex.imCLM.isLinear (floor t r)).add_smul_sub_mem
      ((mem_high t hr).mp hb) ((mem_high t hr).mp hc) u.2

lemma continuous_lineSeg {D : Type} [TopologicalSpace D] {b c : D → Base t} {u : D → I}
    (hb : Continuous b) (hc : Continuous c) (hu : Continuous u) :
    Continuous fun d ↦ lineSeg t (b d) (c d) (u d) :=
  (continuous_iff ..).mpr <| ((continuous_z t).comp hb).add <|
    (continuous_subtype_val.comp hu).smul
      (((continuous_z t).comp hc).sub ((continuous_z t).comp hb))

abbrev param : Param L.R (Base t) := (line L).pull (proj t) (cont t)

lemma const (b : Base t) :
    (param t b).comp L.minus.C = L.σ :=
  RingHom.ext (L.minus.atPoint_C (proj t b))

lemma var (b : Base t) : param t b L.minus.z = (proj t b : ℂ) :=
  L.minus.atPoint_z _

variable (Y : QP L.R)

abbrev total := Y.space.total (param t)
abbrev baseProj := Y.space.projTotal (param t)

/-- Translation on logarithmic total space. -/
def shift (x : total t Y) : total t Y := ⟨step t x.1, x.2⟩

lemma continuous_shift : Continuous (shift t Y) :=
  Y.space.continuous_pullTotal (param t) (step t) (continuous_step t)

end Log

namespace Model

open scoped unitInterval

variable {L : Latch} {Y : QP L.R} {A : QP L.K} (m : Model L Y A)
variable (t : Tip L.U)

abbrev fromLog := m.lower (Log.param t) (Log.const t)

lemma logSq : TopPB (m.fromLog t) (Log.baseProj t Y) m.p
    (fun b ↦ (Log.proj t b : ℂ)) :=
  m.lower_sq _ _ (Log.var t)

/-- Lift over a small log parameter. -/
def atLog (a : A.space.pt L.σ) (b : Log.Base t) (h : b ∈ Log.High t (m.T.radius a)) :
    Log.total t Y :=
  ⟨b, m.sectionAt _ ⟨a, h⟩⟩

lemma from_atLog (a : A.space.pt L.σ) (b : Log.Base t)
    (h : b ∈ Log.High t (m.T.radius a)) :
    m.fromLog t (m.atLog t a b h) = m.T.τ ⟨(a, Log.proj t b), h⟩ :=
  m.into_sectionAt _ _ _

lemma step_atLog (a : A.space.pt L.σ) (b : Log.Base t) (h) :
    m.atLog t a (Log.step t b) h = Log.shift t Y (m.atLog t a b h) := rfl

lemma atLog_congr (a : A.space.pt L.σ) {b c : Log.Base t} {hb hc}
    (e : b = c) : m.atLog t a b hb = m.atLog t a c hc := by
  subst c; rfl

variable {D : Type} [TopologicalSpace D]

lemma continuous_atLog {a : D → A.space.pt L.σ} {b : D → Log.Base t}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ d, b d ∈ Log.High t (m.T.radius (a d))) :
    Continuous fun d ↦ m.atLog t (a d) (b d) (h d) := by
  refine (m.logSq t).continuous ?_ hb
  simp only [Function.comp_def, from_atLog]
  exact m.T.continuous_τ.comp <|
    (ha.prodMk (continuous_subtype_val.comp ((Log.cont t).comp hb))).subtype_mk _

abbrev pickBase (a : A.space.pt L.σ) := Log.high t (m.T.radius a)

lemma continuous_pickBase : Continuous (m.pickBase t) :=
  Log.continuous_high t m.T.continuous_radius m.T.radius_pos

lemma pick_mem (a) : m.pickBase t a ∈ Log.High t (m.T.radius a) :=
  Log.high_mem t (m.T.radius_pos _)

/-- Choose a sufficiently high logarithmic parameter depending continuously on
the point of `A`; map into the logarithmic total space via the tube. -/
def pick (a : A.space.pt L.σ) : Log.total t Y :=
  m.atLog t a (m.pickBase t a) (m.pick_mem t a)

lemma continuous_pick : Continuous (m.pick t) :=
  m.continuous_atLog t continuous_id (m.continuous_pickBase t) _

lemma from_pick (a) :
    m.fromLog t (m.pick t a) =
      m.T.τ ⟨(a, Log.proj t (m.pickBase t a)), m.pick_mem t a⟩ :=
  m.from_atLog t _ _ _

lemma pick_homotopic {a : D → A.space.pt L.σ} {b : D → Log.Base t}
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ d, b d ∈ Log.High t (m.T.radius (a d))) :
    ContinuousMap.Homotopic
      ⟨m.pick t ∘ a, (m.continuous_pick t).comp ha⟩
      ⟨fun d ↦ m.atLog t (a d) (b d) (h d), m.continuous_atLog t ha hb h⟩ :=
  ⟨{ toFun := fun w ↦
       m.atLog t (a w.2) (Log.lineSeg t (m.pickBase t (a w.2)) (b w.2) w.1)
         (Log.lineSeg_mem t (m.T.radius_pos _) (m.pick_mem t _) (h _) _)
     continuous_toFun := m.continuous_atLog t
       (ha.comp continuous_snd)
       (Log.continuous_lineSeg t ((m.continuous_pickBase t).comp (ha.comp continuous_snd))
         (hb.comp continuous_snd) continuous_fst) _
     map_zero_left := fun _ ↦ m.atLog_congr t _ (Log.lineSeg_zero t _ _)
     map_one_left := fun _ ↦ m.atLog_congr t _ (Log.lineSeg_one t _ _) }⟩

lemma pick_shift :
    ContinuousMap.Homotopic
      ⟨m.pick t, m.continuous_pick t⟩
      ⟨Log.shift t Y ∘ m.pick t, (Log.continuous_shift t Y).comp (m.continuous_pick t)⟩ :=
  m.pick_homotopic t continuous_id ((Log.continuous_step t).comp (m.continuous_pickBase t))
    (fun a ↦ m.pick_mem t a)

lemma pick_fiber (b : Log.Base t) :
    ContinuousMap.Homotopic
      ⟨m.pick t ∘ Subtype.val, (m.continuous_pick t).comp continuous_subtype_val⟩
      ⟨Y.space.incl (Log.param t) b ∘ m.sectionAt (Log.proj t b),
       (Y.space.continuous_incl _ _).comp (m.continuous_sectionAt _)⟩ :=
  m.pick_homotopic t continuous_subtype_val (continuous_const (y := b))
    (fun a : m.T.domain (Log.proj t b) ↦ a.2)

end Model
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
