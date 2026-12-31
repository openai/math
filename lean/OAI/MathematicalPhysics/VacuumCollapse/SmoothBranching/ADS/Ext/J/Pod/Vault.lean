module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Grocery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Invariants of the raw solver

**Part 1. Raw solver invariant**

Clean induction assembling the station jets, Prism exits and
reader data of the nonlinear solve. The service contract here
abstracts exactly the inputs needed from any loading mechanism.
The unloaded solve is an immediate corollary.

**Part 2. Angular suppression for the raw solver**

Apply the wavefront suppression principle to the fields produced by
the cold recursion. In the steady case (DC beats) with no exterior
or needle data the station convolutions are finite per ink, so the
algebra laws apply directly; the hard solver is called after dressing,
and when clear our nominal frequency is zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Part 1. Raw solver invariant -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Classical

variable {σ : Type} [Finite σ] {s : Stage} {b : Book} {w : ℝ} {r : Row b}
variable {d : Degree σ} {m : Ink b.Wave} {i : Beat} {e : ℤˣ}

/-! ### Station shapes -/

def storeStencil (s : Stage) (r : Row b) (w : ℝ) (e : ℤˣ) : Stencil σ b :=
  ⟨Inventory s r w e, .empty, Inventory.add⟩

theorem Paint.color {f : Wick σ b} (h : Paint s r w e f) :
    (storeStencil s r w e).Colored s f :=
  fun d hd => (h d hd).thread

theorem Paint.of_color {f : Wick σ b}
    (k : (storeStencil s r w e).Colored s f) (t : ReadyToShip s f) :
    Paint s r w e f :=
  fun d hd => .of_thread (t d hd).lifts (k d hd)

namespace Drive.Manifest
variable {R : Drive s b} {g : Shelf σ b MF}

theorem color (H : R.Manifest w e g) :
    (R.slate g).Every ((storeStencil s R.row w e).Colored s) :=
  ⟨⟨fun j k => (H.paint.g j k).color,
    fun i j k => (H.paint.dg i j k).color,
    fun i l j k => (H.paint.ddg i l j k).color⟩,
    H.paint.di.color, H.paint.base.color, H.paint.lam.color⟩

variable [RecipeTheory] [BarkTheory] [GenericTheory] [IntegrationTheory]

theorem den_paint (H : R.Manifest w e g) (hr : R.Valid w) (j k) :
    Paint s R.row w e ((R.slate g).decodeDen s j k) :=
  .of_color (Stencil.den _ hr.bark hr.stage H.toStamped H.color j k)
    (H.toStamped.den hr.stage j k).ready

theorem den_plate (H : R.Manifest w e g) (hr : R.Valid w) (hd : d.size ≤ s.shelves) :
    Plate s R.row w e d (R.den g d) :=
  ⟨.matrix hr.bark (fun j k => H.den_paint hr j k d hd), H.sym_den d⟩

theorem theta_paint [CargoTheory] (H : R.Manifest w e g) (hr : R.Valid w)
    {l} (hl : Rot s b l) (j) :
    Paint s R.row w e ((R.slate g).decodeTheta s (R.turn l g) j) :=
  have cv {f : Wick σ b} (h : Paint s R.row w e f) :=
    (h.rolling hr.bark hl.lifts).color
  .of_color (Stencil.theta _ hr.bark hr.stage H.toStamped H.color (hr.turn H hl)
    ⟨fun i k => cv (H.paint.g i k),
     fun t i k => cv (H.paint.dg t i k),
     fun t u i k => cv (H.paint.ddg t u i k)⟩ j)
    (H.toStamped.theta hr.stage (hr.turn H hl) j).ready

end Drive.Manifest

def Vectored (s : Stage) (b : Book) :=
  ∀ {m u} {f : K4 → Fin 4 → KC}, (∀ j, b.Cane s m u (fun X => f X j)) → b.Cane s m u f

omit [Finite σ] in
theorem Canvas.of_entries (V : Vectored s b) {f : Ink b.Wave → Beat → K4 → Fin 4 → KC}
    (h : ∀ j, Canvas s r w e d (fun m i X => f m i X j)) :
    Canvas s r w e d f where
  lifts := .pi fun j => (h j).lifts
  stock m i := by
    contrapose!
    intro ne
    funext X j
    exact congrFun (not_ne_iff.mp (mt ((h j).stock m i) ne)) X
  cane m i := V fun j => (h j).cane m i
  uniform m i := .pi fun j => (h j).uniform m i

/-! ### Support -/

theorem gap_nesting {x y : ℝ} (h : x ≤ y) : Soft.gap s y ⊆ Soft.gap s x :=
  fun X hx => (show Price (s.fy y) (s.α * X 2) from hx).mono (mul_le_mul_of_nonneg_left h s.weight_pos.le)

theorem rim_bound (s : Stage) (d : Degree σ) : (lens s d).rim ≤ 5 * s.w :=
  (radius_bounds s _ _).2.trans (by eprice [])

theorem ShortAt.central (M : Prism.MapLaw s b) {f : MF} {L : Lens} {x : ℝ}
    (hx : x ≤ 10 * s.w) (h : Function.support f ⊆ Soft.core s) :
    ShortAt s b L x m f :=
  ⟨h.trans (M.core_gap hx), fun _ => h⟩

omit [Zoom] [Request] [Design] [Forecast] [Finite σ] in
theorem Slim.no_thru (h : Slim d) : d ≠ Degree.ofToken .thru :=
  fun ne => by simpa [ne] using h.1

omit [Zoom] [Request] [Design] [Forecast] [Finite σ] in
theorem Slim.no_needle (h : Slim d) : d ≠ Degree.ofToken .needle :=
  fun ne => by simpa [ne] using h.2

omit [Finite σ] in
theorem Drive.stub_slim (R : Drive s b) (h : Slim d) (e) :
    R.stub e d = R.through e d := by
  funext m i X
  simp [stub, exterior, h.no_thru]

omit [Finite σ] in
theorem Drive.Valid.stub_core [PrismTheory] {R : Drive s b} (hr : R.Valid w) (e) (d : Degree σ)
    (m i) :
    Function.support (R.stub e d m i - R.through e d m i) ⊆ Soft.core s :=
  fun _ hx => hr.laws.collar_support (fun he => hx (by simp [stub, he]))

theorem Drive.Valid.stub_short [PrismTheory] {R : Drive s b} (hr : R.Valid w)
    (e) (d : Degree σ) (m i) :
    ShortAt s b (lens s d) (lens s d).rim m (R.stub e d m i - R.through e d m i) :=
  .central hr.laws.toMapLaw ((rim_bound s d).trans (by eprice [])) (hr.stub_core ..)

namespace Engine
variable {R : Engine σ s b} {n : ℕ}

theorem stub_cut [PrismTheory] [BarkTheory] (hr : R.Valid w) : R.Cut w R.stub where
  fine := hr.stub_plate
  base := R.stub_zero
  short := hr.stub_short
  slim e _ _ h := congrFun (R.stub_slim h e) 0
namespace Cut
variable [PrismTheory] (hr : R.Valid w) (h : R.Cut w (R.prior d))
include hr h

theorem prior_gap (e) (k : Degree σ) (hk : k ≤ d ∨ ¬d.Dry) (m i) :
    Function.support (R.prior d e k m i - R.through e k m i) ⊆ Soft.gap s (lens s d).inner := by
  rcases lt_or_ge k.size d.size with low | high
  · refine (h.short e k m i).gap.trans (gap_nesting (radius_le _ ?_ low))
    exact fun dry => dry.smaller (hk.resolve_right (not_not_intro dry))
  · have eq : R.prior d e k = R.stub e k := by
      by_cases z : d.size = 0
      · rw [prior, z, Nat.zero_sub, run]
      · exact run_above R e ((Nat.pred_lt z).trans_le high)
    rw [eq]
    exact (hr.stub_core ..).trans (hr.laws.core_gap (lens_valid s d).inner)

variable [CargoTheory] [RecipeTheory] (fit : R.Fitted) (hd : d.size ≤ s.shelves)
include fit hd

theorem station_short (e m i) :
    ShortAt s b (lens s d) (lens s d).inner m
      (R.density (R.prior d e) d m i - R.density (R.through e) d m i) where
  gap := by
    rw [fit.density]
    have wide : WideZ (Soft.gap s (lens s d).inner) :=
      ⟨_, fun _ => hr.laws.gap_disc (lens_valid s d).inner⟩
    intro X hx
    by_contra far
    refine hx (sub_eq_zero.mpr ((h.manifest hr e).den_eqOn wide.compl hd hr.stage
      (hr.through_manifest e) ?_ i far))
    intro k hk a _ j _ hy
    exact sub_eq_zero.mp (not_ne_iff.mp fun n => hy (h.prior_gap hr e k (.inl hk) a j n))
  core hf := (h.short_core hr fit hd hf.1 e hf.2 i).1

end Cut

/-! ### Loader obligations -/

/-- Row in the solves before applying any jump correction. -/
structure Ferry (R : Engine σ s b) (w : ℝ) (e : ℤˣ) (d : Degree σ)
    (h : Ink b.Wave → Beat → MF) : Prop extends Plate s R.row w e d h where
  short (m : _) (i : _) : ShortAt s b (lens s d) (lens s d).rim m (h m i)
  normal (m : _) (i : _) : SoftInk b m → NormalF (h m i)

/-- Service while solving one level. -/
structure Pier (R : Engine σ s b) (w : ℝ) (d : Degree σ) : Prop where
  load (e : _) : Plate s R.row w e d (R.load (R.prior d) e d)
  short (e : _) (m : _) (i : _) : ShortAt s b (lens s d) (lens s d).inner m (R.load (R.prior d) e d m i)
  dry (e : _) : d.Dry → R.load (R.prior d) e d = 0
  mop : R.Ferry w 1 d (R.tide d) → R.Ferry w 1 d (R.tideCorrection d)
  mop_dry : d.Dry → R.tideCorrection d = 0

/-- Smoothness of the loader after completing all solves. -/
structure Dock (R : Engine σ s b) (w : ℝ) (n : ℕ) (d : Degree σ) : Prop where
  causal (e : _) : R.load (R.run n) e d = R.load (R.prior d) e d
  ward (l) (e : _) : Rot s b l → ∀ j, Canvas s R.row w e d (fun m i X => R.ward (R.run n) l e d m i X j)
  dry (l) (e : _) : d.Dry → Rot s b l → R.ward (R.run n) l e d = 0
  lifts (l : b.Wave → b.Wave → K) (e : _) : Lifts (Function.uncurry l) →
    (∀ i, Rot s b (l i)) →
    Lifts (fun z : b.Wave × Ink b.Wave × Beat × K4 =>
      R.ward (R.run n) (l z.1) e d z.2.1 z.2.2.1 z.2.2.2)

structure Service (R : Engine σ s b) (w : ℝ) (n : ℕ) : Prop
    extends valid : Drive.Valid R.toDrive w, Fitted R where
  cap : n ≤ s.shelves
  pier (d : Degree σ) : d.size ≤ n → R.Cut w (R.prior d) → R.Pier w d
  dock (d : Degree σ) : d.size ≤ n → R.Cut w (R.prior d) → R.Cut w (R.run n) → R.Dock w n d

theorem Ferry.zero (B : b.Bark s) : R.Ferry w e d 0 :=
  ⟨.zero B, fun _ _ => .zero, fun _ _ _ => .zero⟩

theorem Ferry.add (B : b.Bark s) {f g} (h : R.Ferry w e d f) (k : R.Ferry w e d g) :
    R.Ferry w e d (f + g) :=
  ⟨h.toPlate.add B k.toPlate, fun m i => (h.short m i).add (k.short m i),
   fun m i hm => (h.normal m i hm).add (k.normal m i hm)⟩

/-! ### Bound fields -/

structure Tailor (R : Engine σ s b) (w : ℝ) (e : ℤˣ) (d : Degree σ)
    (h : Ink b.Wave → Beat → MF) : Prop extends Plate s R.row w e d h where
  short (m : _) (i : _) : ShortAt s b (lens s d) (lens s d).rim m (h m i)
  fall (m : _) (i : _) : SoftInk b m → Soft.EvenFall s (h m i)

theorem fall_sum {f g} (h : Soft.EvenFall s f) (k : Soft.EvenFall s g) :
    Soft.EvenFall s (f + g) :=
  fun X p j => add_eq_zero_iff_eq_neg.mpr (by rw [h X p j, k X p j, neg_zero])

theorem Tailor.add (B : b.Bark s) {f g} (h : R.Tailor w e d f) (k : R.Tailor w e d g) :
    R.Tailor w e d (f + g) :=
  ⟨h.toPlate.add B k.toPlate, fun m i => (h.short m i).add (k.short m i),
   fun m i hm => fall_sum (h.fall m i hm) (k.fall m i hm)⟩

omit [Finite σ] in
theorem plate_rows {f} (rows : Soft.Rows (Function.uncurry f) Set.univ)
    (t : ∀ m i, Tine s b m i (f m i))
    (u : ∀ m i, f m i ≠ 0 → Inventory s r w e d m i) :
    Plate s r w e d f where
  lifts := rows.comp (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
    (fun _ _ => ⟨trivial, trivial⟩)
  stock := u
  cane m i := (t m i).toCane
  uniform m i := (t m i).uniform
  sym m i := (t m i).sym

theorem final_vs_prior (R : Engine σ s b) (hd : d.size ≤ n) (e) (k) (hk : k < d) :
    R.run n e k = R.prior d e k :=
  let h := MI.size_lt_size hk
  (R.run_stable e (h.le.trans hd)).trans (R.run_stable e (Nat.le_pred_of_lt h)).symm

variable [PrismTheory]

theorem Ferry.bind {f} (h : R.Ferry w e d f) (hr : R.Valid w) (hd : d.size ≤ s.shelves) :
    R.Tailor w e d (fun m i => R.bind (lens s d) m i (f m i)) := by
  have T := h.tine hr.row.width hd
  have B (m i) := hr.laws.bound (lens s d) (T m i)
  refine ⟨plate_rows (hr.laws.rows_bind _ (.fst .id) (.snd .id) h.rows (fun _ _ => T _ _))
    (fun m i => (B m i).tine)
    (fun m i hn => h.stock m i fun e => hn (by rw [e, hr.laws.bind_zero])), ?_, ?_⟩
  · intro m i
    rw [← sub_add_cancel (R.bind _ _ _ _) (f m i)]
    refine ShortAt.add (.central hr.laws.toMapLaw ((rim_bound s d).trans (by eprice []))
      ?_) (h.short m i)
    exact fun _ hx => hr.laws.core_lane (le_trans
      ((B m i).support _ (sub_ne_zero.mp hx).symm).le (by norm_num))
  · intro m i hm
    rw [← sub_add_cancel (R.bind _ _ _ _) (f m i)]
    exact fall_sum (B m i).fall (fun X _ => (h.normal m i hm).row X)

theorem stitch_tailor [BarkTheory] (hr : R.Valid w) (e d) :
    R.Tailor w e d (R.stitch e d) := by
  have t (i) := hr.laws.stitch (hr.row.thread i)
  constructor
  · by_cases hd : d = Degree.ofToken .needle
    · subst d
      refine Plate.noink hr.bark (f := fun i => R.needle e i (R.row.needle i))
        ?_ ?_ ?_ (fun i => (t i).tine e)
      · intro m
        funext i
        simp only [Drive.stitch, true_and]
        split <;> rfl
      · exact (hr.laws.rows_needle e (U := Set.univ) .id
          (hr.row.lifts_needle.mono (Set.subset_univ _))
          (fun _ _ => hr.row.thread _)).mono fun _ _ => ⟨trivial, trivial⟩
      · intro i hp
        exact hr.row.needle_stock i fun he => hp (by rw [he, hr.laws.needle_zero])
    · have eq : R.stitch e d = 0 := by funext m i; simp [Drive.stitch, hd]
      rw [eq]; exact .zero hr.bark
  · intro m i
    unfold Drive.stitch
    split
    · next hm =>
      exact ⟨((t i).support e).trans (gap_nesting (rim_bound s d)), fun hf => False.elim (hf.2 hm.2)⟩
    · exact .zero
  · intro m i _
    unfold Drive.stitch
    split
    · exact (t i).fall e
    · exact fun _ _ _ => rfl

/-! ### One cell solve -/

structure Ready (R : Engine σ s b) (w : ℝ) (d : Degree σ) : Prop where
  legal : R.Valid w
  cap : d.size ≤ s.shelves
  pier : R.Pier w d
  source (e : _) : Plate s R.row w e d (R.source e d)
  entry (e : _) (m : _) (i : _) :
    Entry s b (lens s d) m i (R.source e d m i) (R.goal e d m i)
  slim : d.Dry → Slim d → ∀ e, R.source e d 0 = 0

namespace Ready
variable (H : R.Ready w d)
include H

theorem castLaw : R.CastLaw (lens s d) :=
  H.legal.laws.casting (lens_valid s d)

theorem exit (e m i) :
    R.Exit (lens s d) e m i (R.source e d m i) (R.goal e d m i)
      (R.casted e d m i).1 (R.casted e d m i).2 :=
  H.castLaw.exit e (H.entry ..)

theorem stock (hne : R.casted e d m i ≠ 0) :
    Inventory s R.row w e d m i := by
  by_cases hn : R.source e d m i ≠ 0
  · exact (H.source e).stock m i hn
  · apply H.legal.goal_inventory
    intro h
    exact hne (by rw [casted_eq, not_ne_iff.mp hn, h, H.castLaw.cast_zero])

theorem ferry (e) : R.Ferry w e d (fun m i => (R.casted e d m i).1) where
  toPlate := by
    refine plate_rows ?_ (fun m i => (H.exit e m i).toTine)
      (fun _ _ hn => H.stock (fun h => hn (congrArg Prod.fst h)))
    change Soft.Rows (fun z : Ink b.Wave × Beat => (R.casted e d z.1 z.2).1) Set.univ
    simp only [casted_eq]
    exact (H.castLaw.rows_cast e (.fst .id) (.snd .id)
      (H.source e).rows (H.legal.lifts_goal e d) (fun _ _ => H.entry ..)).1
  short m i := (H.exit e m i).toShortAt
  normal m i hm := ((H.exit e m i).balsa hm).1

theorem correction : R.Ferry w 1 d (R.tideCorrection d) :=
  H.pier.mop (H.ferry 1)

omit [PrismTheory] in
theorem dry (e) (hd : d.Dry) :
    R.draft (R.prior d) e d = fun m i => (R.casted e d m i).1 := by
  unfold Engine.draft
  by_cases he : e = 1
  · subst e
    simp only [ite_eq_left]
    change R.tide d + R.tideCorrection d = R.tide d
    rw [H.pier.mop_dry hd, add_zero]
  · simp only [ite_eq_right he]; rfl

variable [BarkTheory]

theorem draft (e) : R.Ferry w e d (R.draft (R.prior d) e d) := by
  unfold Engine.draft
  by_cases he : e = 1
  · subst e
    simp only [ite_eq_left]
    exact (H.ferry 1).add H.legal.bark H.correction
  · simp only [ite_eq_right he]
    exact H.ferry e

theorem step : R.Step w d where
  source := H.source
  entry := H.entry
  exit := H.exit
  dry := H.dry
  draft e := (H.draft e).toPlate
  residual _ _ _ hn := H.stock fun h => hn (congrArg Prod.snd h)
  bound e m i := H.legal.laws.bound _ ((H.draft e).tine H.legal.row.width H.cap m i)

theorem diff (e) : R.Tailor w e d (R.fill (R.prior d) e d - R.stub e d) := by
  change R.Tailor _ _ _ (_ + _ - _)
  rw [add_sub_cancel_left]
  exact ((H.draft e).bind H.legal H.cap).add H.legal.bark (stitch_tailor H.legal e d)

theorem filled (e) : Plate s R.row w e d (R.fill (R.prior d) e d) := by
  rw [← sub_add_cancel (R.fill _ _ _) (R.stub e d)]
  exact (H.diff e).toPlate.add H.legal.bark (H.legal.stub_plate ..)

theorem short (e m i) :
    ShortAt s b (lens s d) (lens s d).rim m (R.fill (R.prior d) e d m i - R.through e d m i) := by
  rw [← sub_add_sub_cancel (R.fill _ _ _ _ _) (R.stub e d m i) _]
  exact ((H.diff e).short ..).add (H.legal.stub_short ..)

omit [BarkTheory] in
theorem fill_slim (hd : d.Dry) (sl : Slim d) (e) :
    R.fill (R.prior d) e d 0 = R.through e d 0 := by
  funext i
  have ez : R.goal e d 0 = 0 := by
    rcases R.goal_cases e d 0 with h | ⟨a, h, _⟩
    · exact h
    · simp at h
  unfold fill
  simp only [R.stub_slim sl e, H.dry e hd, casted_eq, ez, H.slim hd sl e]
  simp [H.castLaw.cast_zero, H.legal.laws.bind_zero, Drive.stitch, sl.no_needle]

theorem final_fill (hd : d.size ≤ n) (e) :
    R.run n e d = R.fill (R.prior d) e d := by
  rw [R.run_stable e hd]
  by_cases hz : d = 0
  · subst d
    rw [MI.size_zero, run, R.stub_slim slim_zero]
    funext m
    by_cases hm : m = 0
    · subst m; exact (H.fill_slim dry_zero slim_zero e).symm
    rw [R.through_nonempty e _ hm]
    funext i
    symm
    by_contra g
    exact hm (by simpa using ((H.filled e).stock m i g).count.card_le)
  · exact R.run_top e hz

end Ready

namespace Service
variable (S : R.Service w n)
include S
variable [CargoTheory] [RecipeTheory] [BarkTheory] [BookTheory]
variable [GenericTheory] [IntegrationTheory]

omit [PrismTheory] [BookTheory] in
theorem defect {g} (c : R.Cut w g)
    (hd : d.size ≤ n) (p : Plate s R.row w e d (R.load g e d)) :
    Plate s R.row w e d (R.defect g e d) := by
  unfold Engine.defect
  rw [S.density]
  exact ((c.manifest S.valid e).den_plate S.valid (hd.trans S.cap) |>.sub S.valid.bark
    ((S.valid.through_manifest e).den_plate S.valid (hd.trans S.cap))).add S.valid.bark p

theorem prepare (hd : d.size ≤ n) (c : R.Cut w (R.prior d)) : R.Ready w d := by
  have p := S.pier d hd c
  have src (e) := S.defect c hd (p.load e)
  have cap := hd.trans S.cap
  refine ⟨S.valid, cap, p, src,
    fun e m i => ⟨(src e).tine S.row.width cap m i,
      (c.station_short S.valid S.toFitted cap e m i).add (p.short e m i),
      S.valid.goal_entry⟩, ?_⟩
  intro dry slim e
  simp [Engine.source, Engine.defect, p.dry e dry,
    c.same_density S.valid S.toFitted cap dry slim]

/-! ### The induction -/

theorem cut (k) (hk : k ≤ n) : R.Cut w (R.run k) := by
  induction k with
  | zero => rw [run]; exact stub_cut S.valid
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    have ready (d : Degree σ) (h : d.size = k + 1) : R.Ready w d :=
      S.prepare (h.le.trans hk) (by rwa [prior, h, Nat.succ_sub_one])
    have new (e d) (h : (d : Degree σ).size = k + 1) :=
      (ready d h).final_fill h.le e
    have old (e d) (h : (d : Degree σ).size ≠ k + 1) :=
      (R.run_step k e d).trans (ite_eq_right h)
    constructor
    · intro e d
      by_cases h : d.size = k + 1
      · rw [new e d h]
        exact (ready d h).filled e
      · rw [old e d h]
        exact ih.fine e d
    · intro e
      exact (old e 0 (by simp)).trans (ih.base e)
    · intro e d m i
      by_cases h : d.size = k + 1
      · rw [new e d h]
        exact (ready d h).short e m i
      · rw [old e d h]
        exact ih.short e d m i
    · intro e d dry slim
      by_cases h : d.size = k + 1
      · rw [new e d h]
        exact (ready d h).fill_slim dry slim e
      · rw [old e d h]
        exact ih.slim e d dry slim

theorem finish : R.Cut w (R.run n) := S.cut n le_rfl

variable (hd : d.size ≤ n)
include hd

theorem prior_cut : R.Cut w (R.prior d) :=
  S.cut _ ((Nat.sub_le ..).trans hd)

theorem ready : R.Ready w d :=
  S.prepare hd (S.prior_cut hd)

theorem land : R.Dock w n d :=
  S.dock d hd (S.prior_cut hd) S.finish

theorem defect_final (e) :
    Plate s R.row w e d (R.defect (R.run n) e d) :=
  S.defect S.finish hd (((S.land hd).causal e).symm ▸ (S.ready hd).pier.load e)

theorem needle (h : d = Degree.ofToken .needle) (e) :
    R.source e d = 0 := by
  rw [Engine.source, Engine.defect,
    needle_density S.valid S.toFitted d h (hd.trans S.cap) (S.prior_cut hd),
    sub_self, zero_add]
  exact (S.ready hd).pier.dry e (h.symm ▸ dry_ofToken _)

theorem fall (e m i) (hm : SoftInk b m) :
    Soft.EvenFall s (R.run n e d m i - R.stub e d m i) := by
  rw [(S.ready hd).final_fill hd e]
  exact ((S.ready hd).diff e).fall m i hm

theorem slope [ArcTheory] [ElemTheory] [ProfileTheory] (e m i) :
    R.density (R.run n e) d m i - R.density (R.prior d e) d m i =
      R.Ld (lens s d) m i (R.run n e d m i - R.prior d e d m i) := by
  rw [S.density]
  have M := S.finish.manifest S.valid e
  have N := (S.prior_cut hd).manifest S.valid e
  by_cases hz : d ≠ 0
  · exact Drive.delta_den m i (R.final_vs_prior hd e) M N (hd.trans S.cap) S.toValid hz
  push Not at hz
  subst d
  have eq := (S.finish.base e).trans ((S.prior_cut hd).base e).symm
  rw [eq, sub_self, Prism.Ld, Prism.undress, Prism.dress, Frame.modulate_zero,
    S.laws.valid_pen.field.L_zero, Frame.modulate_zero, sub_eq_zero]
  funext X
  refine M.den_eqOn (U := Set.univ) ⟨0, fun _ _ => Set.subset_univ _⟩ (hd.trans S.cap)
    S.stage N ?_ i trivial
  intro k hk
  rw [nonpos_iff_eq_zero.mp hk, eq]
  exact fun _ _ _ _ _ => rfl

theorem equation [ArcTheory] [ElemTheory] [ProfileTheory] (e m i) :
    R.defect (R.run n) e d m i = R.source e d m i +
      R.Ld (lens s d) m i (R.run n e d m i - R.stub e d m i) := by
  rw [← prior_top, ← S.slope hd e m i]
  unfold Engine.source Engine.defect
  rw [(S.land hd).causal e]
  exact aux ..
where
  aux (a b c d : MF) : a - c + d = b - c + d + (a - b) := by abel

/-! ### Ward and measurements -/

variable {l : b.Wave → K} (hl : Rot s b l)
include hl

theorem theta_dry (dry : d.Dry) (e) :
    (R.solve n).theta l e d = R.bare (R.run n) l e d := by
  change _ + _ = _
  rw [(S.land hd).dry l e dry hl, add_zero]

theorem theta_quiet (dry : d.Dry) (hne : ∀ a ∈ m, l a.2 = 0) (e) :
    (R.solve n).theta l e d m = 0 := by
  rw [S.theta_dry hd hl dry, S.current]
  exact (S.finish.manifest S.valid e).quiet S.valid d (hd.trans S.cap) hl hne

theorem theta_core (dry : d.Dry) (hm : m ≠ 0) (e i) :
    Function.support ((R.solve n).theta l e d m i) ⊆ Soft.core s := by
  rw [S.theta_dry hd hl dry]
  exact (S.finish.short_core S.valid S.toFitted (hd.trans S.cap) dry e hm i).2 l hl

theorem silent (dry : d.Dry) (hne : ∀ a ∈ m, l a.2 = 0) (i) :
    (R.solve n).ww d m i l = 0 := by
  simp only [solve_meter, S.theta_quiet hd hl dry hne]
  exact (Drive.meterLin s b m i).map_zero

omit hl in
theorem lifts (l : b.Wave → b.Wave → K) (e) (ll : Lifts (Function.uncurry l))
    (hl : ∀ i, Rot s b (l i)) :
    Lifts (fun z : b.Wave × Ink b.Wave × Beat × K4 =>
      (R.solve n).theta (l z.1) e d z.2.1 z.2.2.1 z.2.2.2) := by
  change Lifts (fun _ => R.bare _ _ _ _ _ _ _ + R.ward _ _ _ _ _ _ _)
  rw [S.current]
  exact ((S.finish.manifest S.valid e).lifts_bare ll (hd.trans S.cap)).add
    ((S.land hd).lifts l e ll hl)

variable (V : Vectored s b)
include V

theorem theta (e) :
    Canvas s R.row w e d ((R.solve n).theta l e d) := by
  change Canvas _ _ _ _ _ (R.bare _ _ _ _ + R.ward _ _ _ _)
  rw [S.current]
  exact .of_entries V fun j =>
    ((S.finish.manifest S.valid e).theta_paint S.valid hl j d (hd.trans S.cap)).add
      S.valid.bark ((S.land hd).ward l e hl j)

omit hd in
theorem theta_zero (e) : (R.solve n).theta l e 0 = 0 := by
  have hd : (0 : Degree σ).size ≤ n := by simp
  funext m
  by_cases hm : m = 0
  · exact S.theta_quiet hd hl dry_zero (by simp [hm]) e
  funext i
  by_contra h
  exact hm (by simpa using ((S.theta hd hl V e).stock m i h).count.card_le)

omit hl

theorem ripe : R.Ripe w n d where
  valid := S.valid
  size := hd.trans S.cap
  cut := S.finish
  step _ hk := (S.ready ((MI.size_mono hk).trans hd)).step
  theta _ e hl := S.theta hd hl V e
  zero _ e h hl := h.symm ▸ S.theta_zero hl V e
  lifts := S.lifts hd

variable [ArcTheory] [ElemTheory] [ProfileTheory]

theorem barrel : R.Barrel w n d where
  toStep := (S.ready hd).step
  toHarvest := (S.ripe hd V).harvest
  defect := S.defect_final hd
  equation := S.equation hd
  fall := S.fall hd
  theta _ e hl := S.theta hd hl V e
  lifts_sec := (S.ready hd).step.lifts_sec S.valid n
  fill := (S.ready hd).final_fill hd

omit hd

theorem vault : R.Vault w n where
  cut := S.cut
  barrel _ hd := S.barrel hd V
  reset _ i _ := S.finish.jump_reset S.valid i
  needle i hi := by
    have hd : (Degree.ofToken .needle : Degree σ).size ≤ n := by simpa [Degree.ofToken]
    exact (S.ready hd).step.jump_needle S.valid hi i (fun e => by rw [S.needle hd rfl]; rfl)
  silent _ _ _ i hl hd dry z := S.silent hd hl dry z i

theorem built : R.Built w n where
  valid := S.valid
  toVault := S.vault V
  toFitted := S.toFitted
  cap := S.cap
  load_zero _ e hd := (S.ready hd).pier.dry e
  ward_zero _ l e hd := (S.land hd).dry l e

theorem cache : Palette.Cache R w n where
  toVault := S.vault V
  theta_zero _ e hl := S.theta_zero hl V e
  theta_core hl e _ _ hd dry hm := S.theta_core hd hl dry hm e
  source_slim _ hd := (S.ready hd).slim

end Service

end Engine

/-! ### Unloaded service -/

theorem Drive.Valid.kiln_service [BarkTheory] {R : Drive s b} (h : R.Valid w) :
    R.kiln.Service w s.shelves where
  valid := h
  toFitted := R.kiln_fitted
  cap := le_rfl
  pier _ _ _ :=
    ⟨fun _ => .zero h.bark, fun _ _ _ => .zero, fun _ _ => rfl,
      fun _ => .zero h.bark, fun _ => rfl⟩
  dock _ _ _ _ :=
    ⟨fun _ => rfl, fun _ _ _ _ => .zero h.bark, fun _ _ _ _ => rfl,
      fun _ _ _ _ => LiftsOn.const 0⟩

end

/-! ## Part 2. Angular suppression for the raw solver -/

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {b : Book}

/-- Grocery setting with valid station and DC data. -/
structure Basket (R : Drive s b) (w : ℝ) where
  valid : R.Valid w
  steady : R.row.DC
  span : ℝ
  pos : 0 < span
  hi : span ≤ s.bandN
  thin : Soft.Thin s R.G span
  ink : Ink b.Wave
  keeps : Ink b.Wave → (K4 → KC) → Prop
  life : WF.ShelfLife s b R.G span ink keeps
  reset : WF.comps (keeps 0) R.row.reset

namespace Basket

variable {R : Drive s b} {w : ℝ} (B : Basket R w)
variable {d : Degree Empty} {m : Ink b.Wave} {i : Beat} {e : ℤˣ}

abbrev keepsM (m) (f) := WF.comps (B.keeps m) f

/-! ### Closure -/

theorem neg {f} (h : B.keeps m f) : B.keeps m (-f) := by
  simpa using B.life.smul (-1) h

theorem zeroM : B.keepsM m 0 := fun _ _ => B.life.zero m

theorem addM {f g} (h : B.keepsM m f) (k : B.keepsM m g) : B.keepsM m (f + g) :=
  fun _ _ => B.life.add (h ..) (k ..)

theorem negM {f} (h : B.keepsM m f) : B.keepsM m (-f) :=
  fun _ _ => B.neg (h ..)

theorem subM {f g} (h : B.keepsM m f) (k : B.keepsM m g) : B.keepsM m (f - g) := by
  rw [sub_eq_add_neg]
  exact B.addM h (B.negM k)

/-- DC in offsets. -/
structure Leaf (m : Ink b.Wave) (f : Bin) : Prop where
  keeps : B.keeps m (f 0)
  steady (i : _) : i ≠ 0 → f i = 0

namespace Leaf
variable {B} {f g : Bin}

theorem zero : B.Leaf m 0 := ⟨B.life.zero m, fun _ _ => rfl⟩

theorem const (z : KC) : B.Leaf 0 (dc (fun _ => z)) :=
  ⟨by rw [dc_zero]; exact B.life.const z, fun _ hi => dc_ne _ hi⟩

theorem add (h : B.Leaf m f) (k : B.Leaf m g) : B.Leaf m (f + g) :=
  ⟨B.life.add h.keeps k.keeps, fun i hi => by rw [Pi.add_apply, h.steady i hi, k.steady i hi, add_zero]⟩

theorem smul (h : B.Leaf m f) (z : KC) : B.Leaf m (z • f) :=
  ⟨B.life.smul z h.keeps, fun i hi => by rw [Pi.smul_apply, h.steady i hi, smul_zero]⟩

theorem neg (h : B.Leaf m f) : B.Leaf m (-f) := by
  simpa using h.smul (-1)

variable [GenericTheory]

theorem fuse (h : B.Leaf m f) {n} (k : B.Leaf n g) : B.Leaf (m + n) (fuse s f g) := by
  have eq (i) : Pod.fuse s f g i = f 0 * g i := by
    funext X
    rw [Pod.fuse, s.counts_beats.single (B.valid.row.width.mem_beats .zero), sub_zero]
    · rfl
    · intro j _ hj
      rw [h.steady _ hj, Pi.zero_apply, zero_mul]
  exact ⟨by rw [eq]; exact B.life.mul h.keeps k.keeps,
    fun i hi => by rw [eq, k.steady _ hi, mul_zero]⟩

theorem propel (h : B.Leaf m f) (e) : B.Leaf m (R.propel e m f) := by
  have eq : R.propel e m f = R.velocity e m 0 • f := by
    funext i X
    rw [Drive.propel, s.counts_beats.single (B.valid.row.width.mem_beats .zero),
      pulse_zero, mul_one, sub_zero]
    · rfl
    · intro j _ hj
      have z : R.velocity e m j = 0 := not_ne_iff.mp fun ne =>
        hj ((B.valid.velocity_support ne).2.2.1 B.steady)
      rw [z, zero_mul, zero_mul]
  rw [eq]
  exact h.smul _

end Leaf

/-- No-through, no-needle. -/
abbrev Zone (s : Stage) : Set (Degree Empty) :=
  {d | d.size ≤ s.shelves ∧ Slim d}

theorem zone_down (s : Stage) : MI.Down (Zone s) where
  zero := ⟨by simp, slim_zero⟩
  mem hd he := ⟨(MI.size_mono he).trans hd.1, hd.2.smaller he⟩

def Gather (f : Wick Empty b) :=
  ∀ d ∈ Zone s, ∀ m ≤ B.ink, B.Leaf m (f d m)

namespace Gather
variable {B} {f g : Wick Empty b}

theorem zero : B.Gather 0 := fun _ _ _ _ => .zero

theorem add (h : B.Gather f) (k : B.Gather g) : B.Gather (f + g) :=
  fun d hd m hm => (h d hd m hm).add (k d hd m hm)

theorem smul (h : B.Gather f) (z : KC) : B.Gather (z • f) :=
  fun d hd m hm => (h d hd m hm).smul z

theorem sum {I : Type} {u : Finset I} {f : I → Wick Empty b}
    (h : ∀ i ∈ u, B.Gather (f i)) : B.Gather (∑ i ∈ u, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem tag (h : B.Gather f) (t) : B.Gather (tag t f) := by
  intro d hd m hm
  unfold Pod.tag
  split
  · exact h _ ((zone_down s).mem hd tsub_le_self) m hm
  · exact .zero

theorem unit {f} (h : B.keeps 0 f) : B.Gather (unit b f) := by
  intro d _ m _
  constructor
  · unfold Pod.unit
    split
    · next hm => exact hm.2.1.symm ▸ h
    · exact B.life.zero m
  · intro i hi
    exact ite_eq_right fun p => hi p.2.2

variable [GenericTheory]

theorem D (h : B.Gather f) (j) : B.Gather (R.D j f) := by
  unfold Drive.D Drive.fringe
  refine add ?_ (smul (add (tag ?_ _) (sum (fun _ _ => tag ?_ _))) _)
  · intro d hd m hm
    have c := h d hd m hm
    exact ⟨B.life.add (B.life.D j c.keeps) (B.life.smul _ (B.life.smul _ c.keeps)),
      fun i hi => by simp only [c.steady i hi, R.diagonal_zero]⟩
  · intro d hd m hm
    have c := h d hd m hm
    exact ⟨B.life.smul _ c.keeps, fun i hi => by simp only [c.steady i hi, smul_zero]⟩
  · exact fun d hd m hm => (h d hd m hm).propel _

theorem DD (h : B.Gather f) (i j) : B.Gather (R.DD i j f) :=
  (((h.D j).D i).add ((h.D i).D j)).smul _

end Gather

section
variable [GenericTheory]

def route : Route s Empty Empty b b where
  face := Face.refl _
  φ := id
  U := Zone s
  q _ _ m F _ := m ≤ B.ink → B.Leaf m F
  stage := B.valid.stage
  inj := Function.injective_id
  customs :=
    { down := zone_down s
      cap hd := hd.1
      zero _ _ := .zero
      one _ := .const 1
      half _ := .const _
      add _ f g hm := (f hm).add (g hm)
      neg _ f hm := (f hm).neg
      mono _ f _ := f
      merge _ := fun f g _ _ _ _ _ _ hm =>
        (f (le_self_add.trans hm)).fuse (g (le_add_self.trans hm)) }

variable [PrismTheory]

omit [GenericTheory] in
theorem keeps_di : B.keeps 0 (fun X => (R.pen.gc X).det⁻¹) := by
  have k := B.neg (B.life.mul B.life.mui B.life.mui)
  rw [add_zero] at k
  exact (funext (fun X => det_inv_jet R.pen X (B.valid.laws.valid_pen.neg X))).symm ▸ k

theorem page {g : Shelf Empty b MF}
    (p : ∀ d, Plate s R.row w e d (g d))
    (h : ∀ d ∈ Zone s, ∀ m ≤ B.ink, B.keepsM m (g d m 0)) :
    (R.slate g).Pairs (B.route.Trades 0) (R.slate g) := by
  have c (i j) : B.Gather (cord g i j) := by
    intro d hd m hm
    refine ⟨h d hd m hm i j, fun l hl => ?_⟩
    have z : g d m l = 0 := not_ne_iff.mp fun n =>
      hl (((p d).stock m l n).dc (fun a => a.elim) B.steady)
    funext X
    exact congrArg (fun F : MF => F X i j) z
  exact ⟨⟨c, fun k i j => (c i j).D k, fun k l i j => (c i j).DD k l⟩,
    Gather.unit B.keeps_di, Gather.unit B.life.mu, Gather.unit (B.life.const _)⟩

theorem kept_den [RecipeTheory] {g : Shelf Empty b MF}
    (p : ∀ d, Plate s R.row w e d (g d))
    (h : ∀ d ∈ Zone s, ∀ m ≤ B.ink, B.keepsM m (g d m 0))
    (M : R.Manifest w e g) (hd : d ∈ Zone s) (hm : m ≤ B.ink) :
    B.keepsM m (R.den g d m 0) :=
  fun i j =>
    (B.route.den M.toStamped M.toStamped B.route.zero (B.page p h) i j d hd m hm).keeps

end
/-! ### The soft call -/

include B in
theorem tone_dc (hz : m.word = 0) : tone b m 0 = 0 := by
  simp [tone, B.valid.book.cue_of_word_zero B.valid.stage hz]

theorem pad_mid [Soft.Edge] (hm : m ≤ B.ink) (hz : m.word = 0)
    {f} (hf : Tine s b m 0 f) (h : B.keepsM m f) :
    Soft.Pad B.span (Soft.mid s R.G 0 f) := by
  have eq : b.tine s m (s.sound 0) = Soft.lab s 0 := by
    unfold Book.tine Book.strand Book.charge Soft.lab
    rw [hz, Word.zero_dot, zero_add]
  refine (Soft.Edge.mid B.valid.stage B.valid.pilot).pad_thin B.thin B.hi
    (by rw [Soft.lab_zero]; exact .zero) (eq ▸ hf.flo) hf.reg ?_
  intro u g hg gm i j
  exact (B.life.mid (h i j) hm 0 u .zero) hg
    (fun _ hx => (Set.prod_mono (disc_anti B.hi) le_rfl) (gm hx))

theorem pad_mark [Soft.Edge] (hm : m ≤ B.ink) (hc : b.Clear m)
    {f} (hf : Tine s b m 0 f) (h : B.keepsM m f) :
    Soft.Pad B.span (R.mark m 0 f) := by
  have hz := B.life.clear hm hc
  simp only [Prism.mark, B.tone_dc hz]
  exact (B.pad_mid hm hz hf h).keep s 0

section
theorem warp [Soft.Pins] [ArcTheory] [PlaneTheory] [IntegrationTheory]
    (hz : m.word = 0) {v : Soft.Ribbon} (h : Soft.WarpIn s 0 v) (p : Soft.Pad B.span v) :
    B.keepsM m (Soft.warp s R.G 0 v) := by
  have law := Soft.Pins.warp_spec B.valid.stage
  obtain ⟨belt, _, _, lane, _⟩ := law.solves B.valid.pilot h
  have u := law.thin B.valid.pilot h B.span B.hi B.thin (by rw [Soft.lab_zero]; exact .zero) p
  have still := Flo.still ((Soft.lab_zero s) ▸ belt.flo)
  intro i j
  apply B.life.narrow hz (still.entry i j) (u.entry i j)
  intro X hx
  refine (Soft.price_lane B.valid.stage).mp ((Price.ofNat 5).of_abs_le ?_)
  rw [abs_of_pos (show (0 : K) < 5 by norm_num)]
  by_contra! far
  exact hx (congrArg (fun a => a i j) (lane X far.le))

omit [Request] [Design] [Forecast] in
theorem change_dc (L : Lens) : L.change 0 = 0 := by
  unfold Lens.change
  split <;> rfl

variable [PrismTheory]

variable (L : Lens) (hm : m ≤ B.ink) (hl : Live s b m 0) (hs : SoftInk b m)
include hm hl hs

theorem balanced : m.word = 0 :=
  B.life.clear hm (B.valid.laws.soft_clear hl hs)

theorem damp : R.damp L m 0 = 0 := by
  rw [Prism.damp, ite_eq_left hs, B.tone_dc (B.balanced hm hl hs), change_dc, sub_self]

theorem bind [Soft.Pins] [Soft.Edge] [ArcTheory] [PlaneTheory] [IntegrationTheory]
    {f} (hf : Tine s b m 0 f) (h : B.keepsM m f) :
    B.keepsM m (R.bind L m 0 f) := by
  have hz := B.balanced hm hl hs
  have wr := B.valid.laws.warp_in L hl hs hf
  rw [Prism.bind, ite_eq_left hs]
  simp only [B.tone_dc hz, change_dc] at wr ⊢
  rw [Prism.undress, B.damp L hm hl hs, neg_zero, Frame.zero_modulate]
  exact B.subM h (B.warp hz wr ((B.pad_mid hm hz hf h).pins s 0))

theorem balsa [Soft.Brief] (brief : L.Brief b m)
    (e) {f z} (hf : Entry s b L m 0 f z) (h : B.keepsM m f) :
    B.keepsM m (R.balsa L e m 0 f) := by
  have hz := B.balanced hm hl hs
  have t := B.valid.laws.plume_in hl hs hf brief
  have sign : Soft.Sign ((e : ℤ) : K) := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [Soft.Sign]
  unfold Prism.balsa
  simp only [B.tone_dc hz, change_dc, Prism.dress, Prism.undress, B.damp L hm hl hs, neg_zero,
    Frame.zero_modulate] at t ⊢
  rw [ite_eq_left brief]
  exact (Soft.Brief.plume_spec B.valid.stage sign).wheel B.valid.pilot t B.span B.hi B.thin _
    (B.life.drum sign hz) (B.negM h)

end
/-! ### Hard call: the dressed voice still belongs to the family -/

include B in
theorem geometry (a : Atom b) :
    let l := s.frame.lab (b.letterFreq a)
    |l.q| = (b.lab s a.2).q ∧ l.pitch = b.pitch s a.2 := by
  have pos := B.valid.book.q_pos a.2
  use ?_, ?_
  · rcases Int.units_eq_one_or a.1 with h|h
    · simpa [Book.letterFreq, h, Book.lab] using (abs_of_pos pos)
    · simp [Book.letterFreq, h, Frame.lab_neg]
      exact (abs_neg _).trans (abs_of_pos pos)
  · rcases Int.units_eq_one_or a.1 with h|h
    · simp [Book.letterFreq, h, Book.pitch, Book.lab]
    · simp [Book.letterFreq, h, Frame.lab_neg]
      exact neg_div_neg_eq _ _

include B in
theorem slide_price {a : Atom b} {j : Voice} {l : Label} {δ : K}
    (e : l.note j = s.frame.slide δ (b.letterNote s a))
    (hp : Price (s.fy 0.5) δ) (low : Low 0 l.q) :
    |l.q| = (b.lab s a.2).q ∧ Price 0 (l.pitch - b.pitch s a.2) ∧
    j.level = (b.voice a.2).level := by
  let k := s.frame.lab (b.letterFreq a)
  have q : l.q = k.q := congrArg (fun n => n.1.2) e
  have u : l.b = k.b + dt s 0 * δ := congrArg (fun n => n.1.1) e
  have v : j.level = (b.letterVoice a).level := congrArg (fun n => n.2.2.1) e
  have p : k.pitch = b.pitch s a.2 := (B.geometry a).2
  refine ⟨q.symm ▸ (B.geometry a).1, ?_, v.trans ?_⟩
  · rw [← p, Label.pitch, Label.pitch, ← q, ← sub_div, u, add_sub_cancel_left]
    exact (((price_dt B.valid.stage 0).mul hp).div low).mono (by eprice [s.weight_pos])
  · unfold Book.letterVoice
    split <;> rfl

include B in
theorem slot_sound {a i} (hit : slot s b m 0 = some (a, i)) :
    Price (s.fy 0.5) (s.sound i) := by
  have h : b.Hits s (freq s b m 0) a i := by
    unfold slot Book.slot at hit
    split at hit
    · next h => simpa only [Option.some.inj hit] using h.choose_spec
    · contradiction
  exact (B.valid.stage.price_sound_slow h.1 (Stage.price_mem_beats h.2.2.1)).mono
    (by eprice [s.weight_pos])

variable [PrismTheory]

theorem glass (hl : Live s b m 0) (hs : ¬SoftInk b m) {L}
    {f z} (hf : Entry s b L m 0 f z) (h : B.keepsM m f) :
    B.keepsM m (R.glass L m 0 f z).1 := by
  unfold Prism.glass
  dsimp only
  split
  · rw [Prism.undress]
    simp only [Prod.fst_zero, Frame.modulate_zero]
    exact B.zeroM
  have C := B.valid.laws
  have band := C.hard_band L hl hs
  have pd := C.price_damp L hl
  refine B.life.hard hl.sector (pd.mono (by eprice [s.weight_pos])) ?_
    ?_ (band.hard hf.toCane) (hf.sym.modulate _ _) ?_
  · simp [Prism.label, freq, Stage.sound_zero, Prod.mk_zero_zero]
  · cases hit : slot s b m 0 with
    | none =>
      left
      refine ⟨?_, not_ne_iff.mp fun ne => (hf.goal ne).2.2 hit, band.audible,
        fun i hi hu => (band.gap hit i hi hu).mono (by eprice [s.weight_pos])⟩
      simp [Prism.dress, Prism.pin, hit, Frame.modulate_zero]
    | some p =>
      right
      obtain ⟨a, i⟩ := p
      obtain ⟨hv, e, tune, eq⟩ := band.tuned hit
      exact ⟨_, hv, by rwa [e], by rwa [e], a.2, B.slide_price e
        ((B.slot_sound hit).add pd) band.audible.low⟩
  · rw [Prism.dress, Frame.modulate_modulate]
    simpa [Frame.zero_modulate]

/-! ### A solve -/

section
variable [Soft.Edge] [Soft.Brief] [Soft.Pins] [PlaneTheory]
variable [ArcTheory] [IntegrationTheory]

theorem field (hm : m ≤ B.ink) {L} (brief : L.Brief b m)
    {e f z} (hf : Entry s b L m 0 f z)
    (t : Tine s b m 0 (R.cast L e m 0 f z).1) (h : B.keepsM m f) :
    B.keepsM m (R.bind L m 0 (R.cast L e m 0 f z).1) := by
  by_cases hz : (R.cast L e m 0 f z).1 = 0
  · rw [hz, B.valid.laws.bind_zero]
    exact B.zeroM
  by_cases hs : SoftInk b m
  · apply B.bind L hm (t.live hz) hs t
    rw [Prism.cast, ite_eq_left hs]
    exact B.balsa L hm (t.live hz) hs brief e hf h
  · rw [Prism.bind, ite_eq_right hs, Prism.cast, ite_eq_right hs]
    exact B.glass (t.live hz) hs hf h

end

/-! ### Through the recurrence -/

def Holds (g : Spool Empty b) :=
  ∀ e d, d ∈ Zone s → ∀ m ≤ B.ink, B.keepsM m (g e d m 0)

omit [PrismTheory] in
theorem through : B.Holds R.through := by
  intro e d hd m _
  unfold Drive.through
  refine B.addM (B.addM ?_ ?_) ?_
  · rw [Drive.constant_def]
    split
    · next h => rw [h.2.1]; exact B.life.gc
    · exact B.zeroM
  · rw [Drive.active_def]
    split
    · next h => rw [h.2.2.1]; exact B.reset
    · exact B.zeroM
  · have ne : d ≠ Degree.ofToken .thru := fun eq => by simpa [eq] using hd.2.1
    rw [Drive.exterior, ite_eq_right (fun h => ne h.1)]
    exact B.zeroM

omit [PrismTheory] in
theorem stub : B.Holds R.stub := by
  intro e d hd m hm
  have ne : d ≠ Degree.ofToken .thru := fun eq => by simpa [eq] using hd.2.1
  have he : R.stub e d m 0 = R.through e d m 0 := by
    funext X
    simp [Drive.stub, Drive.exterior, ne]
  rw [he]
  exact B.through e d hd m hm

variable (V : R.kiln.Vault w s.shelves)
include V
variable [GenericTheory] [CargoTheory] [RecipeTheory]

theorem source (hd : d ∈ Zone s) (past : B.Holds (R.kiln.prior d))
    (hm : m ≤ B.ink) (e) : B.keepsM m (R.kiln.source e d m 0) := by
  have c : R.kiln.Cut w (R.kiln.prior d) := V.cut _ ((Nat.sub_le ..).trans hd.1)
  exact B.addM
    (B.subM
      (B.kept_den (c.fine e) (past e) (c.manifest B.valid e) hd hm)
      (B.kept_den (B.valid.through e) (B.through e) (B.valid.through_manifest e) hd hm))
    B.zeroM

variable [Soft.Edge] [Soft.Brief] [Soft.Pins] [PlaneTheory]
variable [ArcTheory] [IntegrationTheory]

theorem next (hd : d ∈ Zone s) (past : B.Holds (R.kiln.prior d))
    (hm : m ≤ B.ink) (e) : B.keepsM m (R.kiln.run s.shelves e d m 0) := by
  have dry : d.Dry := fun a => a.elim
  by_cases hz : m = 0
  · subst m
    rw [(V.cut _ le_rfl).slim _ _ dry hd.2]
    exact B.through e d hd _ hm
  have ne : d ≠ Degree.ofToken .needle := fun eq => by simpa [eq] using hd.2.2
  have barrel := V.barrel d hd.1
  rw [barrel.fill e, Engine.fill, barrel.dry e dry, Drive.stitch, ite_eq_right (fun h => ne h.1), add_zero]
  exact B.addM (B.stub e d hd _ hm)
    (B.field hm ⟨dry, hz⟩ (barrel.entry e m 0)
      (barrel.exit e m 0).toTine (B.source V hd past hm e))

theorem run (k : ℕ) : B.Holds (R.kiln.run k) := by
  induction k with
  | zero => rw [Engine.run]; exact B.stub
  | succ k ih =>
    intro e d hd m hm
    by_cases h : d.size = k + 1
    · have p : B.Holds (R.kiln.prior d) := by
        rwa [Engine.prior, h, Nat.succ_sub_one]
      rw [R.kiln.run_stable _ h.le, ← R.kiln.run_stable _ hd.1]
      exact B.next V hd p hm e
    · rw [R.kiln.run_step, ite_eq_right h]
      exact ih e d hd m hm

theorem jump [BarkTheory] (hd : d ∈ Zone s) (hm : m ≤ B.ink) (i) :
    Soft.Pad B.span ((R.kiln.solve s.shelves).jump d m i) := by
  by_cases z : (R.kiln.solve s.shelves).jump d m i = 0
  · rw [z]; exact .zero
  have p := (V.barrel d hd.1).jump_fruit z
  rw [p.dc (fun a => a.elim) B.steady, Engine.solve_jump, ite_eq_left p.clear]
  exact B.pad_mark hm p.clear ((V.cut _ le_rfl).diff_tine B.valid hd.1 ..)
    (B.subM (B.run V _ _ _ hd _ hm) (B.run V _ _ _ hd _ hm))

end Basket

theorem Drive.Valid.angle
    [WF.GroceryTheory] [PrismTheory] [CargoTheory] [RecipeTheory]
    [BarkTheory] [PlaneTheory] [Soft.Edge] [Soft.Brief] [Soft.Pins]
    [GenericTheory] [IntegrationTheory] [ArcTheory]
    {R : Drive s b} {w} (hr : R.Valid w) (V : R.kiln.Vault w s.shelves) :
    Cold.Angle R.toPrism R.row := by
  intro dc wf l lp hi thin awake d m i hd slim ex
  obtain ⟨P, life⟩ := WF.GroceryTheory.market hr.stage hr.book wf ex hr.pilot.timber
    lp hi thin.2 thin.1
  obtain ⟨z, f, hz, hf, eq⟩ := awake
  let B : Basket R w := {
    valid := hr
    steady := dc
    span := l
    pos := lp
    hi := hi.trans (by eprice [s.weight_pos])
    thin := thin
    ink := m
    keeps := P
    life := life
    reset := eq.symm ▸ life.awake hz hf }
  exact B.jump V ⟨hd, slim⟩ le_rfl i

/-! ### Cold construction -/

theorem Row.Valid.widen {r : Row b} {w w'} (h : r.Valid s w)
    (v : Width s w') (le : w ≤ w') : r.Valid s w' :=
  { h with
    width := v
    strike := fun a i n =>
      ⟨(h.strike a i n).1.mono le, (h.strike a i n).2⟩
    pace := fun k i n =>
      ⟨(h.pace k i n).1.mono le, (h.pace k i n).2⟩
    thru := fun e i n => (h.thru e i n).mono le
    needle := fun i n => (h.needle i n).mono le }

theorem cold_handbook [PrismTheory] [NatureTheory]
    (hs : s.Valid) (hb : b.Valid s) : Cold.Handbook s b where
  toActions := NatureTheory.actions hs hb
  awake hf norm le h := by
    obtain ⟨c, u⟩ := (PrismTheory.mapLaw hs hb).cane_pen
      (le.trans (by eprice [s.weight_pos])) h hf
    exact ⟨⟨by rw [Stage.sound_zero]; exact c, norm.sym.penF _, u,
      fun n => ⟨by simp, c.sector n, Stage.Allows.zero⟩⟩, norm.penF _⟩
  mono := Row.Valid.widen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
