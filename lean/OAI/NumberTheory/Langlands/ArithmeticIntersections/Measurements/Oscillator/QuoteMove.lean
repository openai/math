module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.KernelIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackVertical

/-!
Convex movement and vertical translation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Stamp

/-- Move the small legs using a tag pose. -/
abbrev pose (T : Stamp s p N L) (z : TagPose T.tag) : Stamp s p N L :=
  ⟨z.toTag, T.val, T.rack⟩

@[simp] lemma legal_pose (T : Stamp s p N L) (z : TagPose T.tag) (M : Osc p L) :
    (T.pose z).Legal M ↔ T.Legal M := Iff.rfl

lemma pose_pair (T U : Stamp s p N L) (x : TagPose T.tag) (y : TagPose U.tag) :
    (T.pair U).pose (x.pair y) = (T.pose x).pair (U.pose y) := rfl

variable {N' : Type} (g : Book N → Book N')

lemma congr {I : Type} [Finite I] {F G : Tensor.Format (Book N) I}
    {a b : I → ℝ} {ha : F.LocalSum a} {hb : G.LocalSum b}
    {v w : L → I → s.ι → Poly p Var} {R : Rack s p L}
    (fmt : ∀ x i j, F.eqAt x i j ↔ G.eqAt x i j)
    (score : a = b) (val : v = w) :
    Stamp.mk ⟨_, _, _, ha⟩ v R = Stamp.mk ⟨_, _, _, hb⟩ w R := by
  have : F = G := by ext; apply fmt
  subst_vars
  rfl

lemma move_pair (T U : Stamp s p N L) :
    (T.pair U).move g = (T.move g).pair (U.move g) := by
  refine congr ?_ rfl rfl
  intro x i j
  simp only [Tensor.Format.map_eqAt, Tensor.Format.prod_eqAt]
  exact ⟨fun h ↦ ⟨fun _ hx ↦ (h _ hx).1, fun _ hx ↦ (h _ hx).2⟩,
    fun h _ hx ↦ ⟨h.1 _ hx, h.2 _ hx⟩⟩

lemma move_one : (Stamp.one : Stamp s p N L).move g = .one := by
  refine congr ?_ rfl rfl
  intro x i j
  simp

lemma move_single {I : Type} [Finite I] (x : Book N) (a : I → ℝ)
    (v : L → I → s.ι → Poly p Var) :
    (Stamp.single x a v).move g = .single (g x) a v := by
  refine congr ?_ rfl rfl
  intro y i j
  simp only [Tensor.Format.map_eqAt, Tensor.Format.single_eqAt]
  exact ⟨fun h hy ↦ h x hy.symm rfl, by rintro h _ he rfl; exact h he.symm⟩

lemma move_id (T : Stamp s p N L) : T.move id = T := by
  refine congr ?_ rfl rfl
  intro x i j
  simp

lemma move_comp {N'' : Type} (h : Book N' → Book N'') (T : Stamp s p N L) :
    T.move (h ∘ g) = (T.move g).move h := by
  refine congr ?_ rfl rfl
  intro x i j
  simp only [Tensor.Format.map_eqAt]
  exact ⟨by rintro h₀ y hy z rfl; exact h₀ z hy,
    fun h₀ z hz ↦ h₀ _ hz _ rfl⟩

/-- Adjust times on the rack (only). -/
abbrev retime (T : Stamp s p N L) (f : ℝ → ℝ) : Stamp s p N L :=
  ⟨T.tag, T.val, T.rack.retime f⟩

lemma retime_pair (T U : Stamp s p N L) (f : ℝ → ℝ) :
    (T.pair U).retime f = (T.retime f).pair (U.retime f) :=
  congrArg _ (Rack.map_join _ _ _)

lemma retime_nil {T : Stamp s p N L} (hn : T.rack = .nil) (f : ℝ → ℝ) :
    T.retime f = T := by
  suffices T.rack.retime f = T.rack from congrArg _ this
  rw [hn]
  exact Rack.map_nil _

abbrev vertical (T : Stamp s p N L) (t : ℝ) : Stamp s p N L :=
  (T.move (higher t)).retime (· + t)

lemma Legal.vertical {M : Osc p L} {T : Stamp s p N L}
    (h : T.Legal M) (t : ℝ) : (T.vertical t).Legal (M.shift t) :=
  ⟨h.1.vertical t, fun l u ↦ (h.2 l u).shift t⟩

lemma vertical_pair (T U : Stamp s p N L) (t : ℝ) :
    (T.pair U).vertical t = (T.vertical t).pair (U.vertical t) := by
  rw [vertical, move_pair, retime_pair]

lemma vertical_zero (T : Stamp s p N L) : T.vertical 0 = T := by
  have e : higher 0 = (id : Book N → _) := by funext x; simp [higher]
  rw [vertical, e, move_id]
  exact congrArg (Stamp.mk T.tag T.val) T.rack.vertical_zero

lemma vertical_add (T : Stamp s p N L) (t u : ℝ) :
    T.vertical (t+u) = (T.vertical t).vertical u := by
  have e : higher (t+u) = (higher u ∘ higher t : Book N → _) := by
    funext; simp [higher, add_assoc]
  rw [vertical, e, move_comp]
  exact congrArg (Stamp.mk ((T.tag.map (higher t)).map (higher u)) T.val) (T.rack.vertical_add t u)

end Stamp

namespace Frame

section Convex
variable {f : Frame s} {r : Reader s (QpBar p) N D} [Finite L]
variable {M : Osc p L} {T : Stamp s p N L}
variable {J : Type} [Finite J] (w : J → ℝ)

/-- Constant pose. -/
lemma centered_current (A : Bundle s) (h : (∑ᶠ j, w j) = 1) :
    Pose.Centered w (fun _ ↦ Pose.current A) := by
  let := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype] at h
  exact ⟨fun i ↦ by simp [finsum_eq_sum_of_fintype, ← Finset.sum_mul, h],
    fun i ↦ .of_forall fun _ _ ↦ by
      simp [finsum_eq_sum_of_fintype, ← Finset.sum_mul, h]⟩

end Convex

section
variable {f : Frame s} {r : Reader s (QpBar p) N D} [Finite L]
variable {M : Osc p L} {T : Stamp s p N L}

variable [Process]
variable (law : r.Law (localBudget f p))
include law

variable (d : Penalty) (c : Caps)
variable (hm : M.Valid) (ht : T.Legal M)
variable {J : Type} [Finite J] (w : J → ℝ) (z : J → TagPose T.tag)
variable (hw : ∀ j, 0 ≤ w j) (h : (∑ᶠ j, w j) = 1)
variable (hz : TagPose.Centered w z) (bg : D.Fam L)
include hm ht hw h hz

lemma cap_convex :
    (f.cap r M d c T).eval bg ≤
      ∑ᶠ j, ↑(w j) * (f.cap r M d c (T.pose (z j))).eval bg :=
  law.convex w _ _ z hw h (centered_current w _ h) (centered_current w _ h) hz
    (Process.valid f d c hm ht)
    (fun j ↦ Process.valid (T := T.pose (z j)) f d c hm ht) bg

lemma damp_convex :
    (f.damp r M d T).eval bg ≤
      ∑ᶠ j, ↑(w j) * (f.damp r M d (T.pose (z j))).eval bg := by
  simp only [damp, Probe.eval_iSup]
  refine iSup_le fun c ↦ le_trans (cap_convex law d c hm ht w z hw h hz bg) ?_
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (le_iSup (fun c ↦ (f.cap r M d c (T.pose (z j))).eval bg) c)
    (EReal.coe_nonneg.mpr (hw j))

end

set_option backward.isDefEq.respectTransparency.types false in
def verticalIso (f : Frame s) (M : Osc p L) (d : Penalty) (n : Var → ℕ)
    (low : Bool) (t : ℝ) :
    Iso ((f.ports M d n low).vertical t) (f.ports (M.shift t) d n low) :=
  mkIso _ _ (.refl _) (fun _ ↦ rfl)
    (fun o ↦ by
      change (M.port o).time low + t = ((M.shift t).port o).time low
      rw [Osc.shift_port (M := M) t o.property]
      cases low <;> simp [Port.time])
    (fun _ _ ↦ .refl _)
    (fun i o a ↦ by
      change ((M.shift t).port o).score (d o) low (f.pos i a) =
        (M.port o).score (d o) low (f.pos i a)
      rw [Osc.shift_port (M := M) t o.property]
      cases low <;> simp only [Port.score, Port.inScore, Port.outScore, Port.shift_rowFirst] <;>
        rfl)

private lemma tile_vertical (T : Stamp s p N L) (t : ℝ) (l u i y x) :
    (T.vertical t).tile l u i y x = T.tile l u i y x := by
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma entries_vertical (f : Frame s) (M : Osc p L) (T : Stamp s p N L)
    (t : ℝ) (c : Caps) (l u i y x) :
    f.entries M c T l u i y x = f.entries (M.shift t) c (T.vertical t) l u i y x := by
  rw [entries, entries, kernel_shift, tile_vertical]

private lemma verticalPair (f : Frame s) (M : Osc p L) (d : Penalty) (n : Var → ℕ)
    (low : Bool) (t : ℝ) (A : Bundle s) :
    ∃ a : Iso (((f.ports M d n low) ⊗ᵦ A).vertical t)
      (f.ports (M.shift t) d n low ⊗ᵦ A.vertical t), ∀ i x, a.row i x = x :=
  ⟨(retimePair _ _ (· + t)).trans ((f.verticalIso M d n low t).pair (.refl _)),
    fun _ _ => rfl⟩

variable [Process] [Helpers] [Finite L]
variable (C : LocalScene p N) {M : Osc p L} {T : Stamp C.s p N L}
variable (d : Penalty) (c : Caps) (t : ℝ) (hm : M.Valid) (ht : T.Legal M)
include hm ht

lemma cap_vertical :
    C.frame.cap C.reader (M.shift t) d c (T.vertical t) =
      C.D.vert t (C.frame.cap C.reader M d c T) := by
  have h₁ := Process.valid C.frame d c hm ht
  have hl : (T.vertical t).Legal (M.shift t) := ht.vertical t
  have h₂ := Process.valid C.frame d c (hm.shift t) hl
  obtain ⟨a, ha⟩ := C.frame.verticalPair M d c.1 true t T.rack.src
  obtain ⟨b, hb⟩ := C.frame.verticalPair M d c.2 false t T.rack.dst
  have cmp := Helpers.iso (U := T.tag.map (higher t))
    (A' := (C.frame.src M d c T).vertical t)
    (B' := (C.frame.dst M d c T).vertical t)
    C.readerLaw h₂ a b
    (.refl _) (fun _ _ _ ↦ .rfl) (fun _ ↦ rfl)
    (g := C.frame.entries M c T)
    (fun l u ↦ .of_forall fun i y x ↦ by
      rw [ha, hb]
      exact entries_vertical _ _ _ t ..)
  exact cmp.2.symm.trans (C.read_vertical t h₁ cmp.1)

lemma damp_vertical :
    C.frame.damp C.reader (M.shift t) d (T.vertical t) =
      C.D.vert t (C.frame.damp C.reader M d T) := by
  unfold damp
  rw [Scene.vert_iSup]
  exact iSup_congr fun c ↦ cap_vertical C d c t hm ht

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
