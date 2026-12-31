module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Place
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Pricing track programs on the patch
-/

open Lift Slope Chart

variable {J I : Type} [Index J] [Index I]

section Jet

open Box (jet)

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {U P : Set X} {V Q : Set Y} {A B : ℝ}

theorem bill_jet {f : J → X → 𝓡} (hf : Store U f) (pos : 0 ≤ A)
    (h : ∀ i, ∀ x ∈ U, JetBound P (f i) x A) :
    Bill (jet U P) f A :=
  ⟨hf, fun i => .of_jet (hf.slice i) pos (h i)⟩

theorem bill_comp [ModelVectorSpace Y Y₀] {f : J → X → Y} {g : J → Y → 𝓡}
    (hg : Bill (jet V Q) g A)
    (hf : Store U f) (hm : ∀ i, MapsTo (f i) U V)
    (h : ∀ i, ∀ x ∈ U, PositiveOrderJetBound P (f i) x Q) :
    Bill (jet U P) (fun i x => g i (f i x)) A :=
  bill_jet (hg.store.comp hf hm) hg.nonneg fun i _ hx =>
    ((hg.tab i).jet_cjet (hm i hx)).comp (h i _ hx)

theorem bill_after {f : J → X → 𝓡} {g : 𝓡 → 𝓡}
    (hg : Tab (jet univ (band A)) g B)
    (hf : Store U f) (h : ∀ i, ∀ x ∈ U, CJetOffset P (f i) x A) :
    Bill (jet U P) (fun i x => g (f i x)) B :=
  bill_comp (.const hg) hf (fun _ => mapsTo_univ ..) fun i _ hx => (h i _ hx).toMap

end Jet

variable [p : Params]

/-- Working within one spatial station (patch): its geometry as
viewed in one inclination. Track planning takes place in each
inclination, on each side. -/
structure Station where
  c : Chart
  I : Set 𝓡
  stage : Stage c I
  k : Fin 2

namespace Station
variable (s : Station)

abbrev pod (x : AsymptoticVector3) (hx : x ∈ s.c.U) : Pod := ⟨⟨s.c, s.I, s.stage, x, hx⟩, s.k⟩
abbrev T (t : 𝓡) (x : AsymptoticVector3) := s.c.clock s.k x t
abbrev shape (t : 𝓡) (x : AsymptoticVector3) := s.c.g s.k x t
abbrev anchor (x : AsymptoticVector3) := (s.shape (hand 0) x).η

abbrev workspace (v) := s.c.axesBox v
abbrev patch := Book.box s.c
abbrev patchMask := Box.jet s.c.U coarse

variable [Separated p]

lemma env : DiscRegion 𝓡 s.c.U tight :=
  ⟨steps_nhds, fun _ _ hx hv => s.stage.region.add_smul hx (tight_strong hv)⟩

lemma space (v : Speed) : DiscRegion 𝓡 (axis s.c) (axes v) := by
  refine ⟨prod_mem_nhds ?_ steps_nhds, fun _ _ hx hv _ hz =>
    ⟨trivial, s.env.add_smul hx.2 hv.2 hz⟩⟩
  exact (continuous_norm.continuousAt.eventually
    (ge_mem_nhds (norm_zero.trans_lt (resolution_pos v))))

lemma static (v : Speed) {f : J → AsymptoticVector3 → 𝓡} {A : ℝ} (hf : Bill s.patch f A) :
    Bill (s.workspace v) (fun i z => f i z.2) A :=
  bill_comp hf (.const RegularOn.id.snd) (fun _ _ h => h.2) (fun _ y _ => lab v y)

omit [Separated p] in
/-- Read a program at a spatially varying sample. -/
lemma scan {v} {F : J → FieldOn 𝓡} {A : ℝ} (hf : Bill (s.workspace v) F A)
    {z : J → AsymptoticVector3 → 𝓡} (hz : Store s.c.U z)
    (mv : ∀ i, ∀ x ∈ s.c.U, CJetOffset tight (z i) x (resolution v)) :
    Bill s.patch (fun i x => F i (z i x, x)) A :=
  bill_comp hf (hz.prod (.const .id)) (fun _ _ hx => ⟨trivial, hx⟩)
    (fun i _ hx => (mv i _ hx).toMap.prod (.id steps_zero Subset.rfl))

lemma anchorTab : Tab (Box.jet s.c.U strong) s.anchor (high 0.84) :=
  s.stage.eta_tab s.k _ hand0_wide

lemma Ttab {t} (ht : t ∈ s.c.tape) :
    Tab (Box.jet s.c.U strong) (s.T t) (high 0.83) :=
  s.stage.clock_tab s.k t ht

lemma move_anchor {x} (hx : x ∈ s.c.U) : CJetOffset coarse s.anchor x clear :=
  slight (s.anchorTab.jet_cjet hx)

lemma move_T {t} (ht : t ∈ s.c.tape) {x} (hx : x ∈ s.c.U) :
    CJetOffset coarse (s.T t) x clear :=
  slight (((s.Ttab ht).jet_cjet hx).mono (by tfast))

/-! ### Echo corrections -/

variable {v : Speed} {F : J → FieldOn 𝓡} {A : ℝ}

lemma delay (hf : Bill (s.workspace v) F A) {d : J → 𝓡} (hd : Varies d) :
    Bill (s.workspace v) (fun j y => F j (y.1 - d j, y.2)) A :=
  bill_comp hf
    (.prod (.sub (.const RegularOn.id.fst) hd.store) (.const RegularOn.id.snd))
    (fun _ _ h => ⟨trivial, h.2⟩)
    (fun j y _ => ((lab_time v y).sub_const (d j)).toMap.prod (lab v y))

lemma echoes_bill (hf : Bill (s.workspace v) F A) :
    Bill (s.workspace v) (fun j y => echoes (fun z => F j (z, y.2)) y.1) A := by
  have d : Varies (fun i : J × (Asymptotic.Quad.Node q) => δ * (Asymptotic.Quad.val q) i.2) :=
    (Varies.const _).mul ((Asymptotic.Quad.varVal q).pull Change.id.snd)
  have fee : Bill (s.workspace v)
    (fun i : J × (Asymptotic.Quad.Node q) => fun _ => Asymptotic.Quad.wt q i.2) 1 :=
    .varies ((Asymptotic.Quad.varWt q).pull Change.id.snd) fun _ => Asymptotic.Quad.norm_wt q _
  have h := hf.sub
    ((fee.mul (s.delay (hf.pull Change.id.fst) d)).total (s.space v).isOpen)
  rw [show ‖Index.size (Asymptotic.Quad.Node q)‖ =
    1 from q.norm_count, one_mul, one_mul, max_self] at h
  exact h.congr (s.space v).isOpen fun j y _ =>
    congrArg (_ - ·) (Asymptotic.Quad.apply_pair q (fun z => F j (y.1 - δ * z, y.2))).symm

lemma tate (hf : Bill (s.workspace v) F A) (j : J) {x} (hx : x ∈ s.c.U)
    (z d) (hd : ‖d‖ ≤ ‖Slope.radius v‖) : IsTate (fun u => F j (z + d * u, x)) := by
  let e := cpowN (-p.S 207.9)
  have de : ‖d / e‖ ≤ resolution v := by
    cases v <;> unfold resolution <;> unfold Slope.radius at hd <;> trop [hd]
  have dir : (d / e, 0) ∈ axes v := ⟨de, steps_zero⟩
  have y : (z, x) ∈ axis s.c := ⟨trivial, hx⟩
  have id (u) : e * u * (d / e) = d * u := by
    rw [mul_right_comm, mul_div_cancel₀ _ (cpowN_pos _).ne']
  simpa [Prod.mk_add_mk, id] using
    (hf.tab j).jet_disc (s.space v) y dir e (by tfast)

end Station

/-! ## Weak-slot masks -/

open ShearTransfer
attribute [local instance] organ

omit p in
lemma stepTab : Tab (Box.jet univ (band 1)) cstep 1 :=
  .of_jet regular_cstep zero_le_one fun x _ => cjet_cstep x

namespace Station
variable (s : Station) {x : AsymptoticVector3} {i : Button}

abbrev point (i : Button) (x : AsymptoticVector3) := Slope.sample (s.anchor x) i

/-- Weak-slot mask (at the key). -/
def keyMask (i : Button) :=
  if speed i = .high then (fun x => cstep (s.point i x - s.T (hand 3) x))
  else fun _ => 1

def mask (i : Step) := s.keyMask i.1

lemma mask_mem (i x) : s.mask i x ∈ Icc 0 1 := by
  unfold mask keyMask
  split
  · exact ⟨cstep_nonneg _, cstep_le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma key_pilot (x) : s.keyMask pilot x = 1 := rfl

variable [Separated p]

lemma mask_low (hx : x ∈ s.c.U) {i : Step} (nz : s.mask i x ≠ 0) :
    (triple s.k i).Low s.c x := by
  refine (s.pod x hx).low (fun high => ?_) _
  rw [mask, keyMask, ite_eq_left high] at nz
  exact le_of_not_gt fun h => nz (cstep_zero_of_nonpos (sub_nonpos.mpr h.le))

omit [Separated p] in
private lemma three : hand 3 ∈ dwell := tick_dwell (by norm_num) (by norm_num)

lemma key_full (hx : x ∈ s.c.U) (ha : (s.pod x hx).Accepts 5 i) : s.keyMask i x = 1 := by
  unfold keyMask
  split
  next h =>
    obtain ⟨l, sep, -⟩ := (s.pod x hx).separates (s.stage.wide_tape (dwell_wide three))
      le_rfl (ha h) (by norm_num)
    exact cstep_one_of_one_le
      (col_lt (sub_nonneg.mpr l) (lt_of_lt_of_le (by tfast) sep)).le
  · rfl

lemma point_store {u : I → Button} (h : Change u) :
    Store s.c.U (fun j => s.point (u j)) := by
  unfold point
  simp only [Slope.sample, div_eq_mul_inv]
  exact (varZ.pull h).store.sub ((Store.const s.anchorTab.reg).mul (var_invL.pull h).store)

lemma move_point (hx : x ∈ s.c.U) (i : Button) :
    CJetOffset coarse (s.point i) x clear :=
  (((s.move_anchor hx).div_const _).const_sub _).mono (by trop [(slope i).1])

lemma mask_bill {u : I → Step} (h : Change u) :
    Bill s.patchMask (fun j => s.mask (u j)) 1 := by
  have t := s.stage.wide_tape (dwell_wide three)
  refine ((speed_sel.pull h.fst).map (· = .high)).bill_ite ?_
    (.const ((Tab.const 1).mono (by simp)))
  refine bill_after stepTab
    ((s.point_store h.fst).sub (.const (s.Ttab t).reg))
    fun j _ hx =>
      ((s.move_point hx (u j).1).sub (s.move_T t hx)).mono (by tfast)

end Station

/-!
## Programming
-/

/-- A two-speed program (indexed, on the spatial patch). -/
abbrev Broadcast (J : Type) := Speed → J → FieldOn 𝓡

/-- Total, both speeds. -/
def voice (F : Broadcast J) (j : J) (y : Event) := F .low j y + F .high j y

/-- Frequency-wise data at one point. -/
abbrev tuneIn (F : Broadcast J) (j : J) (x : AsymptoticVector3) (v : Speed) (z : 𝓡) := F v j (z, x)

namespace Station
variable (s : Station)

/-- Coefficients on keys for this program. -/
def dial (F : Broadcast J) (j : J) (x : AsymptoticVector3) : Button → 𝓡 :=
  coeff (tuneIn F j x) (s.anchor x)

/-- Program f is aired as the sum of the two-speed broadcast F
on the axis domain with timing support and workspace pricing. -/
structure Airs (F : Broadcast J) (f : J → FieldOn 𝓡) (A : ℝ) : Prop where
  bill : ∀ v, Bill (s.workspace v) (F v) A
  air : ∀ v j, ∀ x (hx : x ∈ s.c.U), (s.pod x hx).OnAir v (tuneIn F j x v)
  eq : ∀ j, EqOn (f j) (voice F j) (axis s.c)

variable {s} {F : Broadcast J} {f g r : J → FieldOn 𝓡} {A : ℝ}

abbrev cap := high 0.83

namespace Airs
variable [Separated p] (h : s.Airs F f A)
include h

section Score
variable (j : J) {x : AsymptoticVector3} (hx : x ∈ s.c.U)
include hx

lemma bound (v) {z} (nz : F v j (z, x) ≠ 0) : ‖z‖ ≤ cap := by
  have len := (h.air v j x hx _ nz).length
  let P := s.pod x hx
  change ‖z - P.T (hand 0)‖ ≤ _ at len
  trop [len, P.cap (s.stage.wide_tape hand0_wide)]

omit [Separated p] in
lemma piece (v : Speed) : Regular (tuneIn F j x v) :=
  ((h.bill v).tab j).reg.holdRight hx

lemma ink (v : Speed) : Ink v (tuneIn F j x v) := by
  have g := s.echoes_bill (h.bill v)
  refine ⟨(h.piece j hx v).ni, fun z nz => ?_, (g.tab j).reg.ni.holdRight hx, s.tate g j hx⟩
  exact (h.bound j hx v nz).trans_lt (by tfast)

omit [Separated p] in
lemma voice_eq : (fun z => f j (z, x)) = (fun z => voice F j (z, x)) :=
  funext fun _ => h.eq j ⟨trivial, hx⟩

omit [Separated p] in
lemma tune : Regular (fun z => f j (z, x)) := by
  rw [h.voice_eq j hx]
  exact (h.piece j hx _).add (h.piece j hx _)

/-- Machine score: slope identity and analytic prerequisites hold. -/
lemma score (b : Bool) :
    let P := s.pod x hx; letI := P.blade
    ShearTransfer.Score (P.scene b s.k) (s.dial F j x) (fun z => f j (z, x)) := by
  intro P; let := P.blade
  refine ⟨coeff_var (h.ink j hx), h.tune j hx, ?_⟩
  rw [h.voice_eq j hx]
  exact P.tuned b (h.ink j hx) (fun v => h.air v j x hx)

/-- Mask is fully open for a sounding key. -/
lemma full {i} (ne : s.dial F j x i ≠ 0) : s.keyMask i x = 1 :=
  s.key_full hx ((s.pod x hx).accepts (fun v => h.air v j x hx) ne)

end Score

variable {d : I → J} {u : I → Button}

/-- Price of the coefficients. -/
lemma price (hd : Change d) (hu : Change u) :
    Bill s.patch (fun i x => s.dial F (d i) x (u i)) A := by
  have sample (v : Speed) :=
    s.scan ((s.echoes_bill (h.bill v)).pull hd) (s.point_store hu)
      (fun i _ hx =>
        ((s.move_point hx (u i)).mono_set tight_coarse).mono (by cases v <;> tfast))
  exact ((Bill.varies (stamp_var.pull hu) (fun i => stamp_bound (u i))).mul
    ((speed_sel.pull hu).bill sample)).mono (one_mul A).le

end Airs

/-! ### Price and mask rule for derived weights -/

abbrev rate := cost 800.95
abbrev unitPrice := rate * cost 801
abbrev fee := unitPrice * unitPrice

variable (s)

/-- Price and mask rule for weights on triples. -/
structure Ticket (w : J → AsymptoticVector3 → Step → 𝓡) : Prop where
  price : Bill s.patch (fun i : J × Step => fun x => w i.1 x i.2) unitPrice
  full {j x i} : x ∈ s.c.U → w j x i ≠ 0 → s.mask i x = 1

def Both (x : AsymptoticVector3) (i : StepPair) := s.mask i.1 x = 1 ∧ s.mask i.2 x = 1

/-- As above for weights on pairs of triples. -/
structure Safe (w : J → AsymptoticVector3 → StepPair → 𝓡) : Prop where
  price : Bill s.patch (fun i : J × StepPair => fun x => w i.1 x i.2) fee
  full {j x i} : x ∈ s.c.U → w j x i ≠ 0 → s.Both x i

def code (F G H : Broadcast J) (j : J) (x : AsymptoticVector3) :=
  ShearTransfer.code (s.dial F j x) (s.dial G j x) (s.dial H j x)

variable {s}

lemma Ticket.tensor {v w : J → AsymptoticVector3 → Step → 𝓡} (hv : s.Ticket v) (hw : s.Ticket w) :
    s.Safe (fun j x => tensor (v j x) (w j x)) where
  price := (hv.price.pull (Change.id.fst.prod Change.id.snd.fst)).mul
    (hw.price.pull (Change.id.fst.prod Change.id.snd.snd))
  full hx ne := ⟨hv.full hx (left_ne_zero_of_mul ne), hw.full hx (right_ne_zero_of_mul ne)⟩

lemma Safe.sub {v w : J → AsymptoticVector3 → StepPair → 𝓡} (hv : s.Safe v) (hw : s.Safe w) :
    s.Safe (fun j x => v j x - w j x) where
  price := (hv.price.sub hw.price).mono (max_le le_rfl le_rfl)
  full {j x i} hx ne := by
    by_cases h : v j x i = 0
    · exact hw.full hx (j := j) fun e => ne (sub_eq_zero.mpr (h.trans e.symm))
    · exact hv.full hx h

lemma Airs.mono (h : s.Airs F f A) {B} (l : A ≤ B) : s.Airs F f B :=
  ⟨fun v => (h.bill v).mono l, h.air, h.eq⟩

variable [Separated p]

lemma Airs.ticket (h : s.Airs F f rate) : s.Ticket (fun j x => ask (s.dial F j x)) where
  price := (h.price Change.id.fst Change.id.snd.fst).mul
    (.varies (var_take.pull Change.id.snd.snd) (fun i => by
      unfold ShearTransfer.take; trop [kick_norm, Asymptotic.Quad.norm_wt rack i.2.2]))
  full hx ne := h.full _ hx (left_ne_zero_of_mul ne)

variable (s)

lemma pad : s.Ticket (fun (_ : J) _ => pad) where
  price := .varies (var_pad.pull Change.id.snd) (fun i => by
    unfold ShearTransfer.pad tensor spike
    split
    · unfold ShearTransfer.read
      trop [Asymptotic.Quad.norm_wt rack i.2.2, Asymptotic.Quad.norm_val rack i.2.2]
    · rw [zero_mul, norm_zero]; tfast)
  full _ ne := by
    unfold ShearTransfer.pad tensor spike at ne
    split at ne
    · next h => rw [mask, h, key_pilot]
    · exact False.elim (ne (zero_mul _))

lemma hold : s.Safe (fun (_ : J) _ => hold) := s.pad.tensor s.pad

variable {s}

lemma safe {G H : Broadcast J}
    (hf : s.Airs F f rate) (hg : s.Airs G g rate) (hh : s.Airs H r rate) :
    s.Safe (s.code F G H) :=
  ((hf.ticket.tensor hg.ticket).sub (hg.ticket.tensor hf.ticket)).sub (s.pad.tensor hh.ticket)

end Station

/-!
## Programming the compensator

`settle` is `compensation` fiberwise. Need a two-speed
broadcast for this too, to get the machine score at each
label with the prices and weak-slot mask. `Airs` separates
the program itself from its split into speeds. We can charge
for mass working at the faster resolution; multiply it by
program derivative computed speed-by-speed.
-/

namespace Station
variable (s : Station)

section algebra
variable (o : J → AsymptoticVector3 → 𝓡) (f g : J → FieldOn 𝓡)

def over (j : J) (y : Event) := (y.1 - o j y.2) * f j y
def prime (j : J) (y : Event) := deriv (fun z => f j (z, y.2)) y.1

def tally (j : J) (x : AsymptoticVector3) :=
  intervalIntegral s.c.launch finish fun t => (s.shape t x).D * f j (s.T t x, x)

def feeNote (j : J) (y : Event) :=
  s.tally f j y.2 * prime g j y

/-- Compensation program. -/
def settle := beat (over o) s.feeNote
end algebra

variable {A B : ℝ} {F G : Broadcast J}
variable {o : J → AsymptoticVector3 → 𝓡} {f g : J → FieldOn 𝓡}

open scoped Topology

abbrev fast := s.workspace .high

variable {s}

lemma Airs.sub (h : s.Airs F f A) (k : s.Airs G g B) :
    s.Airs (F - G) (f - g) (max A B) where
  bill v := (h.bill v).sub (k.bill v)
  air v j x hx z ne := by
    by_cases n : F v j (z, x) = 0
    · exact k.air v j x hx z fun m => ne (sub_eq_zero.mpr (n.trans m.symm))
    · exact h.air v j x hx z n
  eq j y hy := by
    rw [Pi.sub_apply, Pi.sub_apply, h.eq j hy, k.eq j hy]
    exact (sub_add_sub_comm ..).symm

variable [Separated p]

lemma Airs.at_fast (h : s.Airs F f A) : Bill s.fast f A :=
  have r : resolution .high ≤ resolution .low := by tfast
  have sub : axes .high ⊆ axes .low :=
    prod_mono (fun _ ht => le_trans ht r) Subset.rfl
  have z := ((h.bill .low).restrict (.jet Subset.rfl sub)).add (h.bill .high)
  (z.mono (max_le le_rfl le_rfl)).congr (s.space .high).isOpen h.eq

/-! ### Overtones -/

lemma Airs.raise (ho : Bill s.patch o cap) (h : s.Airs F f A) :
    s.Airs (fun v => over o (F v)) (over o f) (cap * A) where
  eq j y hy := by
    rw [over, h.eq j hy]
    exact mul_add ..
  air v j x hx z ne := h.air v j x hx z (right_ne_zero_of_mul ne)
  bill v := by
    have hf := h.bill v
    have p := s.static v ho
    have r := s.space v
    have cost := mul_nonneg (show 0 ≤ cap by tfast) hf.nonneg
    have st : Store (axis s.c) (over o (F v)) :=
      ((Store.const RegularOn.id.fst).sub p.store).mul hf.store
    refine ⟨st, fun j => .jet_of_disc r (st.slice j).ni cost (fun y hy v hv => ?_) ?_⟩
    · exact (((Disc.const y.1).add (Disc.id.mul (Disc.const v.1))).sub
        ((p.tab j).jet_disc r hy hv)).mul ((hf.tab j).jet_disc r hy hv)
    · intro y hy
      unfold over
      by_cases n : F v j y = 0
      · simpa [n] using cost
      · rw [norm_mul]
        refine mul_le_mul ?_ ((hf.tab j).jet_norm hy) (norm_nonneg _) (by tfast)
        trop [h.bound j hy.2 v (z := y.1) n, (ho.tab j).jet_norm hy.2]

variable (s)

/-! ### Mass -/

lemma tally_bill (hf : Bill s.fast f A) :
    Bill s.patch (s.tally f) (raw * A) := by
  let M (j : J) (y : Event) :=
    (s.shape y.1 y.2).D * f j (s.T y.1 y.2, y.2)
  let b := board s.c s.I
  have d := (s.stage.lit_price s.stage.session_OK s.k).snd.fst.snd
  have st : Store b.dom M :=
    (Store.const d.reg).mul
      (hf.store.comp (.const ((s.stage.reg_clock s.k).prod RegularOn.id.snd))
        (fun _ _ h => ⟨trivial, h.2⟩))
  have a := s.stage.tape_mem s.stage.launch_tape
  have e := s.stage.tape_mem s.stage.finish_tape
  refine ⟨st.interval s.stage.board_OK a e, fun j =>
    (Tab.interval_of_slice (d := (session s.c).drum tight)
      s.stage.board_OK (st.slice j) a e (A := raw * A) ?_).mono
      (mul_le_of_le_one_left (mul_nonneg (by tfast) hf.nonneg)
        (by trop [s.stage.small s.stage.launch_tape, s.stage.small s.stage.finish_tape]))⟩
  rw [uIcc_of_le s.stage.order]
  intro t ht
  have sample := s.scan hf (.const (s.Ttab ht).reg) fun _ _ hx =>
    ((s.move_T ht hx).mono_set tight_coarse).mono (by tfast)
  exact ((d.slice (s.stage.tape_mem ht) ht).restrict (.jet Subset.rfl tight_strong)).mul
    (sample.tab j)

/-! ### Clock derivative -/

abbrev shift := gap 800

lemma prime_bill {v} (hf : Bill (s.workspace v) f A) :
    Bill (s.workspace v) (prime f) (‖shift⁻¹‖ * A) := by
  have ht := (s.space v).isOpen
  have e : Fee (s.workspace v) 0 (1, 0) ‖shift⁻¹‖ := by
    refine ⟨by tfast, le_rfl, fun _ _ _ => ⟨shift, by rw [norm_inv, inv_inv], Or.inl ?_⟩⟩
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact ⟨show ‖shift‖ ≤ _ by cases v <;> tfast, steps_zero⟩
  exact (hf.charge ht e).congr ht fun j _ hy =>
    (column_dot ((hf.tab j).reg.regAt (ht.mem_nhds hy))).deriv

variable {s}

lemma Airs.charge (h : s.Airs F f A) (k : s.Airs G g B) :
    s.Airs (fun v => s.feeNote f (G v)) (s.feeNote f g)
      (raw * A * (‖shift⁻¹‖ * B)) where
  bill v := (s.static v (s.tally_bill h.at_fast)).mul (s.prime_bill (k.bill v))
  eq j y hy := by
    have d (v) := Asymptotic.RegOn.diffAt (k.piece j hy.2 v) y.1
    unfold voice feeNote prime
    rw [k.voice_eq j hy.2, ← mul_add]
    exact congrArg _ (deriv_fun_add (d _) (d _))
  air v j x hx z ne := by
    have n : deriv (fun z => G v j (z, x)) z ≠ 0 := right_ne_zero_of_mul ne
    have prop {S : Set 𝓡} (closed : IsClosed S)
        (q : ∀ w, (s.pod x hx).Air v w → w ∈ S) : z ∈ S :=
      closure_minimal (fun w hw => q w (k.air v j x hx w hw)) closed
        (support_deriv_subset n)
    exact ⟨prop (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
        (fun _ a => a.length),
      prop isClosed_Ici (fun _ a => a.start),
      fun e => prop isClosed_Ici (fun _ a => a.high e)⟩

variable (s)

/-- Budget for input programs. -/
abbrev initial := cost 800.8

lemma paid (ho : Bill s.patch o cap)
    (hf : s.Airs F f initial) (hg : s.Airs G g initial) :
    ∃ H, s.Airs H (s.settle o f g) rate := by
  have p := hf.raise ho
  have q := hg.raise ho
  have a := hf.charge (q.raise ho)
  have b := p.charge q
  have c := (p.raise ho).charge hg
  exact ⟨_, ((a.sub b).sub (b.sub c)).mono (by tfast)⟩

/-! ### The transfer -/

/-- `ShearTransfer.Band` condition for the family. -/
def Band (b : Bool) (cut : J → 𝓡) (f : J → FieldOn 𝓡) :=
  ∀ j, ∀ x ∈ s.c.U, ∀ t ∈ s.c.tape, near (!b) (cut j) t →
    ∀ᶠ z in 𝓝 (s.T t x), f j (z, x) = 0

/-- Existence of suitable two-triple weights for the goal. -/
def Sends (b : Bool) (cut : J → 𝓡)
    (l : J → AsymptoticVector3 → Hearing) (goal : J → AsymptoticVector3 → Seqn) :=
  ∃ w, s.Safe w ∧ ∀ j, ∀ x (hx : x ∈ s.c.U),
    let P := s.pod x hx; letI := P.blade
    ShearTransfer.Channel (P.scene b s.k) b (cut j) (P.monitor s.k (l j x)) (goal j x) (w j x)

/-- Channel theorem for a family with all the resource conditions. -/
lemma sends {b cut} {l : J → AsymptoticVector3 → Hearing} {goal : J → AsymptoticVector3 → Seqn}
    (ho : Bill s.patch o cap)
    (hf : s.Airs F f initial) (hg : s.Airs G g initial)
    (ha : s.Band false cut f) (hb : s.Band true cut g)
    (hc : ∀ j, cut j ∈ s.c.tape)
    (hs : ∀ j, ∀ x (hx : x ∈ s.c.U),
      let P := s.pod x hx; letI := P.blade
      let f := fun z => f j (z, x)
      let g := fun z => g j (z, x)
      let e := P.monitor s.k (l j x)
      Meter e ∧
      ∀ z, decoder (P.scene b s.k) b e (o j x) (wing (!b) f g) z *
        wing b f g z = goal j x z) :
    s.Sends b cut l goal := by
  obtain ⟨_, paid⟩ := s.paid ho hf hg
  have price : initial ≤ rate := by tfast
  refine ⟨_, safe (hf.mono price) (hg.mono price) paid, ?_⟩
  intro j x hx P
  let := P.blade
  exact (P.fits s.k b).channel (o := o j x) (hs j x hx).1
    (hc j) (ha j x hx) (hb j x hx) (hf.score j hx b) (hg.score j hx b) (paid.score j hx b)
    (hs j x hx).2

end Station
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
