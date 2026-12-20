module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Deck
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.EA

/-!
# Bare points

Base-frame right points and bare pairing inherit the desk and compatibility
properties. Empty-layout padding is an isomorphism; padding into any layout
is reflected in point space as tensoring by a zero point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print.Printer
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.G Moment Layout Stamp
open scoped Classical

variable {I : Type 1} [Nonempty I] {τ K : Type} [Field K] [CharZero K]
  {S : Setup K I} {D : Decor τ} (F : Printer S D) [F.Ink] {A B : Rows I}

/-! ## Empty layout -/

def tiny (D : Decor τ) (I : Type 1) : (D.alphabet I empty).Gate (Rows.unit I) :=
  fun _ => ⟨fun _ => (), fun _ i => i.elim, fun _ => funext fun i => i.elim, fun _ => rfl⟩

def unpadGate (D : Decor τ) (A : Rows I) : (D.rows A empty).Gate A :=
  ((Rows.Gate.refl A).prod (tiny D I)).trans (.runit A)

theorem unpad_pad (x : F.X A) : F.perm (unpadGate D A) (F.pad empty x) = x := by
  change F.perm (((Rows.Gate.refl A).prod (tiny D I)).trans (.runit A)) _ = _
  rw [F.perm_trans, F.pad_def, ← F.prod_perm, F.perm_o, F.perm_refl, F.prod_runit]

theorem pad_empty_surjective : Function.Surjective (F.pad (A := A) empty) :=
  fun _ => ⟨_, F.table.perm_injective (unpadGate D A) (F.unpad_pad _)⟩


theorem pad_empty_le {x y : F.X A} : F.pad empty x ≤ F.pad empty y ↔ x ≤ y :=
  ⟨fun h => by simpa only [F.unpad_pad] using F.perm_mono (unpadGate D A) h, fun h => F.pad_mono _ h⟩

variable [F.Core]

instance bareLaws (A : Rows I) : (F.bare A).Laws where
  origin hJ := by simpa only [bare, F.pad_o] using Desk.Laws.origin (D := F.desk A empty) hJ
  lift_left hJ x y s := Desk.Laws.lift_left (D := F.desk A empty) hJ x (F.pad _ y) s
  lift_right hJ x y s := by
    simp only [bare, F.pad_lift, Desk.Laws.lift_right hJ]
  anti hJ hJJ' := Desk.Laws.anti (D := F.desk A empty) hJ hJJ'
  half hJ x y := by
    simpa only [bare, F.pad_o] using Desk.Laws.half (D := F.desk A empty) hJ x (F.pad _ y)
  mono hJ _ _ _ _ hx hy := Desk.Laws.mono (D := F.desk A empty) hJ hx (F.pad_mono _ hy)
  sub_left hJ x x' y := Desk.Laws.sub_left (D := F.desk A empty) hJ x x' (F.pad _ y)
  sub_right hJ x y y' := by
    simp only [bare, F.pad_sup]
    exact Desk.Laws.sub_right hJ x _ _
  dim_left hJ _ _ hx a y := Desk.Laws.dim_left (D := F.desk A empty) hJ hx a (F.pad _ y)
  dim_right hJ x _ _ hy _ := by
    simp only [bare, F.pad_sup]
    exact Desk.Laws.dim_right hJ x (F.pad_mono _ hy) _
  super hJ _ _ _ _ hx hy := Desk.Laws.super (D := F.desk A empty) hJ hx (F.pad_mono _ hy)


omit [F.Ink] in
theorem Q_pad (L : Layout τ) (x y : F.X A) :
    (F.desk A L).Q x (F.pad L y) = (F.bare A).Q x y :=
  funext (Core.Q_pad x y L)

theorem v_desk (L : Layout τ) (x : F.X A) :
    (F.desk A L).v x = (F.bare A).v x := by
  unfold Desk.v Desk.T Desk.R
  rw [← F.pad_o, F.Q_pad]

omit [F.Ink] in
theorem v_pad (L : Layout τ) (y : F.X A) :
    (F.desk A L).rev.v (F.pad L y) = (F.bare A).rev.v y := by
  unfold Desk.v Desk.T Desk.R
  rw [Desk.rev_Q, Desk.rev_Q, F.Q_pad]

theorem err_pad (L : Layout τ) (x y : F.X A) :
    (F.desk A L).rev.err (F.pad L y) x = (F.bare A).rev.err y x := by
  rw [Desk.rev_err, Desk.rev_err]
  funext J
  simp only [Desk.err, F.v_desk, F.v_pad, Desk.T, Desk.R, F.Q_pad]

theorem fair_desk (L : Layout τ) (x : F.X A) :
    (F.desk A L).Fair x ↔ (F.bare A).Fair x := by
  unfold Desk.Fair
  rw [← F.pad_o, F.Q_pad]


omit [F.Ink] in
theorem fair_pad (L : Layout τ) (y : F.X A) :
    (F.desk A L).rev.Fair (F.pad L y) ↔ (F.bare A).rev.Fair y := by
  simp only [Desk.Fair, Desk.rev_Q, F.Q_pad]

theorem align_pad (L : Layout τ) {x y : F.X A} :
    (F.desk A L).Align x (F.pad L y) ↔ (F.bare A).Align x y := by
  constructor
  · intro h
    exact ⟨(F.fair_desk ..).mp h.left, (F.fair_pad ..).mp h.right,
      fun _ hJ => by rw [← F.Q_pad L]; exact h.eq_one hJ⟩
  · intro h
    exact ⟨(F.fair_desk ..).mpr h.left, (F.fair_pad ..).mpr h.right,
      fun _ hJ => by rw [F.Q_pad]; exact h.eq_one hJ⟩

theorem hot_pad (L : Layout τ) {y : F.X A} (hy : F.Lit y) :
    F.Hot (F.pad L y) := by
  obtain ⟨z, x, hzy, h⟩ := hy.lower
  refine ⟨⟨(F.fair_pad ..).mpr hy.fair, F.pad L z, x, F.pad_mono _ hzy,
    ((F.align_pad L).mpr h.rev).rev⟩, ?_⟩
  simpa only [F.err_pad] using hy.bounded


theorem hot_pad_empty {y : F.X A} : F.Hot (F.pad empty y) ↔ F.Lit y := by
  refine ⟨fun hy => ?_, fun h => F.hot_pad _ h⟩
  obtain ⟨z, x, hzy, h⟩ := hy.lower
  obtain ⟨z, rfl⟩ := F.pad_empty_surjective z
  exact ⟨⟨(F.fair_pad ..).mp hy.fair, z, x, F.pad_empty_le.mp hzy,
    ((F.align_pad _).mp h.rev).rev⟩, by simpa only [F.err_pad] using hy.bounded⟩

theorem bare_match (A : Rows I) : (F.bare A).rev.Match F.point where
  mgf p ha _ hJ :=
    (Core.moments A empty).mgf ((F.align_pad _).mpr p.rev).rev (F.hot_pad _ ha) hJ
  lower p ha _ hb := by
    simpa only [F.err_pad] using
      (Core.moments A empty).lower ((F.align_pad _).mpr p.rev).rev (F.hot_pad _ ha) hb
  upper p ha _ hb := by
    simpa only [F.err_pad] using
      (Core.moments A empty).upper ((F.align_pad _).mpr p.rev).rev (F.hot_pad _ ha) hb
  exact p p' := by
    simpa only [F.err_pad] using!
      (Core.moments A empty).exact ((F.align_pad _).mpr p.rev).rev ((F.align_pad _).mpr p'.rev).rev

theorem point_o (A : Rows I) : F.point (F.X A).o = 0 := by
  rw [point, F.pad_o, Core.pt_o]

theorem len_point {y : F.X A} (hy : F.Lit y) :
    len (F.point y) = (F.bare A).rev.v y :=
  (Core.len_pt (F.hot_pad empty hy)).trans (F.v_pad ..)


theorem point_shift {y : F.X A} (hy : F.Lit y) (r : ℝ) :
    F.point ((F.X A).lift y r) = shift (F.point y) r := by
  rw [point, F.pad_lift]
  exact Core.pt_shift (F.hot_pad _ hy) r

theorem point_mono {y z : F.X A} (hy : F.Lit y) (hz : F.Lit z) (h : y ≤ z) :
    F.point y ≤ F.point z :=
  Core.pt_mono (F.hot_pad empty hy) (F.hot_pad _ hz) (F.pad_mono _ h)

theorem point_perm (g : A.Gate B) {y : F.X A} (hy : F.Lit y) :
    F.point (F.perm g y) = (Mark.base F.W).act g (F.point y) := by
  rw [point, F.pad_perm g (.refl empty)]
  exact Core.pt_perm _ _ (F.hot_pad _ hy)

theorem lit_perm (g : A.Gate B) {y : F.X A} (hy : F.Lit y) :
    F.Lit (F.perm g y) := by
  rw [← F.hot_pad_empty, F.pad_perm g (.refl empty)]
  exact Core.hot_perm _ _ (F.hot_pad _ hy)


theorem point_stk (P : Slots) (y : P → F.X A) (hy : ∀ j, F.Lit (y j)) :
    F.point (F.stk P y) = stack P (fun j => F.point (y j)) := by
  rw [point, F.pad_stk]
  exact Core.pt_stk P _ (fun j => F.hot_pad _ (hy j))

theorem lit_stk (P : Slots) (y : P → F.X A) (hy : ∀ j, F.Lit (y j)) :
    F.Lit (F.stk P y) := by
  rw [← F.hot_pad_empty, F.pad_stk]
  exact Core.hot_stk P _ (fun j => F.hot_pad _ (hy j))

theorem point_mix (P : Slots) (g : P.GLQ) {y : F.X (copies P A)} (hy : F.Lit y) :
    F.point (F.mix P g y) = OAI.NumberTheory.HeckeWeil.G.mix (W := Mark.base F.W) P (A := A) g (F.point (A := copies P A) y) := by
  rw [point, F.pad_mix]
  exact Core.pt_mix _ _ (F.hot_pad _ hy)

theorem lit_mix (P : Slots) (g : P.GLQ) {y : F.X (copies P A)} (hy : F.Lit y) :
    F.Lit (F.mix P g y) := by
  rw [← F.hot_pad_empty, F.pad_mix]
  exact Core.hot_mix _ _ (F.hot_pad _ hy)

omit [F.Core] in
theorem pad_prod' {L M N : Layout τ} (h : Hom (L ++ₗ M) N) (x : F.X A) (y : F.X B) :
    F.pad N (F.prod x y) =
      F.permY (.refl _) h (F.prodY (F.pad L x) (F.pad M y)) := by
  rw [← F.pad_prod, ← F.pad_perm, F.perm_refl]


theorem lit_prod {x : F.X A} {y : F.X B} (hx : F.Lit x) (hy : F.Lit y) :
    F.Lit (F.prod x y) := by
  rw [← F.hot_pad_empty, F.pad_prod' (.left _)]
  exact Core.hot_perm _ _ (Core.hot_prod (F.hot_pad _ hx) (F.hot_pad _ hy))

theorem point_prod {x : F.X A} {y : F.X B} (hx : F.Lit x) (hy : F.Lit y) :
    F.point (F.prod x y) = F.point x ⊗ᵍ F.point y := by
  have h1 := F.hot_pad empty hx
  have h2 := F.hot_pad empty hy
  rw [point, F.pad_prod' (.left _), Core.pt_perm _ _ (Core.hot_prod h1 h2),
    Core.pt_prod h1 h2]
  rfl

theorem bare_align_perm (g : A.Gate B) {x y} (h : (F.bare A).Align x y) :
    (F.bare B).Align (F.perm g x) (F.perm g y) := by
  rw [← F.align_pad empty, F.pad_perm g (.refl _)]
  exact Core.align_perm _ _ ((F.align_pad _).mpr h)

theorem bare_align_prod {x y x' y'} (h : (F.bare A).Align x y) (h' : (F.bare B).Align x' y') :
    (F.bare _).Align (F.prod x x') (F.prod y y') := by
  rw [← F.align_pad (empty ++ₗ empty), F.pad_prod]
  exact Core.align_prod ((F.align_pad _).mpr h) ((F.align_pad _).mpr h')


theorem bare_align_stk (P : Slots) (x y : P → F.X A)
    (h : ∀ j, (F.bare A).Align (x j) (y j)) :
    (F.bare _).Align (F.stk P x) (F.stk P y) := by
  rw [← F.align_pad empty, F.pad_stk]
  exact Core.align_stk _ _ _ (fun j => (F.align_pad _).mpr (h j))

open Filter Topology

private theorem gen_o {X Y : Plate} (d : Desk X Y) [d.Laws] : d.Gen X.o := by
  have ht {J} (h : 0 < J) : d.T X.o Y.o J = 0 := by simp [Desk.T, Desk.R, Desk.Laws.origin h]
  have hv : d.v X.o = 0 := Tendsto.limUnder_eq
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (ht h).symm))
  refine ⟨d.good_o, 0, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with J h
  simp [Desk.err, ht h, hv, show d.rev.v Y.o = 0 from hv]


theorem lit_o (A : Rows I) : F.Lit (F.X A).o := gen_o _

omit [F.Ink] in
theorem hot_o (A : Rows I) (L : Layout τ) : F.Hot (F.Y A L).o := gen_o _

/-- RHS definitionally `Mark.pad L (F.point x)` from Enlarge.Input. -/
theorem pt_pad (L : Layout τ) {x : F.X A} (hx : F.Lit x) :
    F.pt A L (F.pad L x) =
      F.W.act (A := shelf (A.prod (.unit I)) L) (B := shelf A L) (Rows.Gate.runit A, .refl L)
        (F.W.act (A := shelf (A.prod (.unit I)) (empty ++ₗ L))
          (B := shelf (A.prod (.unit I)) L) (Rows.Gate.refl _, .left L)
          ((show F.W (shelf A empty) from F.point x) ⊗ᵍ
            (0 : F.W (shelf (Rows.unit I) L)))) := by
  have h1 := F.hot_pad empty hx
  have h2 := F.hot_o (.unit _) L
  have h3 := Core.hot_prod h1 h2
  calc
    _ = F.pt A L (F.pad L (F.perm (.runit A) (F.prod x (F.X _).o))) := by
      rw [F.prod_runit]
    _ = _ := by
      rw [F.pad_perm _ (.refl L), F.pad_prod' (.left _), F.pad_o,
        Core.pt_perm _ _ (Core.hot_perm (.refl _) (.left L) h3), Core.pt_perm _ _ h3,
        Core.pt_prod h1 h2, Core.pt_o]
      rfl

end OAI.NumberTheory.BSD.RADCOM.Print.Printer
