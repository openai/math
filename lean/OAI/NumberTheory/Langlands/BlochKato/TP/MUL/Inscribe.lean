module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slatted.Slats
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Silence
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Entry.Prediction
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Inscription

The graph used for predicting an operator for a raw packet.
Existence is pointwise via the Match stitching lemma on signed slices
and the solve clause of Transfer.

The key mark-comparison here: if the pair of laced marks is filled,
an inscribed output and a cellwise representative differ by a spoiled error
(at wide twists).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Lens
open scoped ENNReal

section
variable {I : ℕ → Type} {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ)
variable {M : ∀ n, I n → Type} [∀ n i, AddCommGroup (M n i)]
  [∀ n i, Module (E n).R (M n i)]

theorem lane_solve (rel : ∀ n i, M n i → M n i → Prop)
    (stable : ∀ n i (r : (E n).R) X Y, rel n i X Y → rel n i (r • X) (r • Y))
    (X : T.lanes M) (h : ∀ᶠ ω in T.env, ∀ i, ∃ y, rel _ i (T.rep X ω i) y) :
    ∃ Y : T.lanes M, ∀ᶠ ω in T.env, ∀ i, rel _ i (T.rep X ω i) (T.rep Y ω i) := by
  refine T.solve (X := fun n => ∀ i, M n i) (Y := fun n => ∀ i, M n i)
    (fun n => {p | ∀ i, rel n i (p.1 i) (p.2 i)}) ?_ X
    (h.mono fun _ k => Classical.skolem.mp k)
  exact Eventually.of_forall fun n r _ t i => stable n i ((E n).of r) _ _ (t i)

end

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T} {R : Rates K}

namespace Entry

variable (p : Entry I K) (l : Line U I R) (t : HD I K)

/-- Stitched on representatives. Target twist `t`.
-/
def Inscribed (z : Zrows p.brush.teeth) (X Y : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i, Folio.Stitched (l.pen _) p.x p.y (p.brush.c _ i) (reps t _ i)
    (fun j => z _ ⟨i,j⟩ • T.rep X ω i) (T.rep Y ω i)

variable (P b) in
/-- Both axes wide enough for stitching. -/
def Ample : Prop :=
  ∀ᶠ n in uf.f, ∀ i,
    (p.brush.c n i).r < (P.bed b).w (reps t n i) p.x ∧
    (p.brush.c n i).r < (P.bed b).w (reps t n i) p.y

variable {p t} {X Y : U.ambient I}
local notation "bar₀" => P.hbar I b

theorem Valid.inscribe (v : p.Valid R) (z : Zrows p.brush.teeth)
    (ht : (bar₀).High t) (w : p.Ample P b t)
    (hx : X ∈ U.w (t-p.fee)) : ∃ Y, p.Inscribed l t z X Y := by
  refine lane_solve T (fun n i X Y =>
    Folio.Stitched (l.pen n) p.x p.y (p.brush.c n i) (reps t n i)
      (fun j => z n ⟨i,j⟩ • X) Y) ?_ X ?_
  · intro n i r x y h
    refine ⟨Submodule.smul_mem _ r h.1,fun j => ?_⟩
    dsimp only
    rw [smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ r (h.2 j)
  · rw [fee, U.w_eq ((draw t).sub (v.2.draw.mark _))] at hx
    have d := ((draw t).high P b).mp ht
    unfold Ample at w
    filter_upwards [T.eventually d, T.eventually w, T.eventually v.2.ok,
      (T.mem_lane _).mp hx] with ω d w ok hx i
    apply Folio.stitch (l.signed _) l.glue v.1 (d i).1 (ok i).1 (w i)
    intro j
    rw [Folio.fee, (ok i).2.2.2]
    exact zsmul_mem (hx i) _

variable {l} {z : Zrows p.brush.teeth}

theorem Inscribed.mem (h : p.Inscribed l t z X Y) : Y ∈ U.w t :=
  U.mem_w.mpr (h.mono fun _ k i => (k i).1)

theorem Inscribed.mono {t'} (h : p.Inscribed l t z X Y)
    (ht : (bar₀).High t) (ht' : (bar₀).High t') (le : t ≤ t') :
    p.Inscribed l t' z X Y := by
  open scoped Studio.Slices in
  have e : ∀ᶠ n in uf.f, ∀ i, reps t n i ≤ reps t' n i := by
    ultra [le] with n hn i
    exact hn i
  unfold Inscribed at *
  filter_upwards [h,T.eventually e,T.eventually (((draw t).high P b).mp ht),
    T.eventually (((draw t').high P b).mp ht')] with ω h e d d' i
  exact (h i).mono (l.signed _) (d i).1 (d' i).1 (e i)

theorem Inscribed.spoiled (h : p.Inscribed l t z X Y)
    (v : p.Valid R) (d : Duo I K) (e : p.Aligned d)
    (ht : p.Spacious P b d.a.pole d.b.pole t)
    {w : Zrows d.cells} (fill : p.Fills d z w)
    {Z} (hz : Z ∈ U.w t) (c : cellwise U d w t X Z) :
    p.Spoiled l d.a.pole d.b.pole t (Y-Z) := by
  unfold Inscribed at h
  unfold Spoiled
  unfold cellwise at c
  unfold Fills at fill
  filter_upwards [h,c,U.mem_w.mp hz,T.rep_sub Y Z,
    T.eventually fill,T.eventually v.2.ok,
    T.eventually (((draw t).high P b).mp ht.high), T.eventually ht.room,
    T.eventually d.a.draw_pole.eventually, T.eventually d.b.draw_pole.eventually]
    with ω h c hz r f ok hi room da db i
  specialize room i
  rw [da i,db i,← d.a.total_lace d.u,← d.b.total_lace d.u] at room ⊢
  rw [r,Pi.sub_apply]
  refine Folio.anchor (l.signed _) l.glue v.1 (hi i).1 (ok i).1
    ⟨(lt_add_of_pos_left _ one_pos).trans room.1,
     (lt_add_of_pos_left _ one_pos).trans room.2⟩ (h i) (hz i) ?_
  intro m j k s
  rw [← f i j k m s,Folio.joint,sup_assoc]
  apply Submodule.mem_sup_right
  rw [← e.1, ← e.2]
  exact c i j k

end Entry

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
/-- The cell-pair CRT, done at one twist and in transfer. -/
theorem exists_cellwise
    (sl : ∀ n x, Slatted (U.X n) (P.bar b).High (mark x))
    (d : Duo I K) (w : Zrows d.cells) {t}
    (ht : (P.hbar I b).High (t - d.A - d.B))
    {X} (hx : X ∈ U.w t) :
    ∃ Z ∈ U.w t, cellwise U d w t X Z := by
  let r n i X Z :=
    Z ∈ U.X n (reps t n i) ∧
    like (U.X n) d.x d.y (d.a.lace d.u n i) (d.b.lace d.u n i)
      (fun j k => w n ⟨i,j,k⟩) (reps t n i) X Z
  suffices ∃ Z : U.ambient I, ∀ᶠ ω in T.env, ∀ i, r _ i (T.rep X ω i) (T.rep Z ω i) by
    obtain ⟨Z,e⟩ := this
    exact ⟨Z,U.mem_w.mpr (e.mono fun _ h i => (h i).1),e.mono fun _ h i => (h i).2⟩
  apply lane_solve
  · intro n i v X Z h
    refine ⟨Submodule.smul_mem _ _ h.1,fun j k => ?_⟩
    rw [smul_comm (_ : ℤ), ← smul_sub]
    exact Submodule.smul_mem _ _ (h.2 j k)
  · have e := (((draw t).sub (d.a.draw_pole.mark d.x)).sub
        (d.b.draw_pole.mark d.y) |>.high P b).mp ht
    filter_upwards [T.eventually e, U.mem_w.mp hx] with ω h x i
    specialize h i
    rw [← d.a.total_lace d.u, ← d.b.total_lace d.u] at h
    exact (sl _ _).interpolate_pair (sl _ _)
      (d.a.lace d.u _ i).pole_nonneg (d.a.lace d.u _ i).pole_apart
      (d.b.lace d.u _ i).pole_nonneg (d.b.lace d.u _ i).pole_apart h
      (z := fun j k => w _ ⟨i,j,k⟩ • T.rep X ω i)
      (fun _ _ => zsmul_mem (x i) _)

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
