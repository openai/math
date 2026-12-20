module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Emit
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.LongHold
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Record
import OAI.NumberTheory.HeckeWeil.AR.Flow

/-!
# Anchor laws including control and EA in marked web

* First, anchors in the empty-layout base satisfy all desired structural
  equations for rays, products, gates and controlled permutations.
  For control at times `u ≤ t`, it suffices to check the endpoints
  (`u = 0`: use stamp; `u = t`: product/gate), by geodesic interpolation.
* To get EA in the presence of arbitrary layouts, the repeated anchor is
  identified with one literal full-record point (using a copy from dense
  to sparse legs), allowing us to call printer EA.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays

open OAI.NumberTheory.RankCircuits C02
open OAI.NumberTheory.HeckeWeil AR G Ent
open scoped OAI.NumberTheory.BSD.RADCOM.Mark

variable {s : Scale} {F : Frame} {W : Web F}

/-! ### Base/marked compatibility -/

private lemma joint_iff (r : Recode (Ent.frame s) F) {A B : Reg s}
    (g : Gate (A ×ₑ B) (A ×ₑ B)) (z : W (r A ▣ r B)) :
    joint r g ▷ᵍ z = z ↔ r.map g.up ▷ᵍ r.zip A B ▷ᵍ z = r.zip A B ▷ᵍ z := by
  rw [joint, Web.act_seq, Web.act_seq]
  exact ⟨fun h => by conv_rhs => rw [← h, Web.act_inv], fun h => by rw [h, Web.inv_act]⟩

variable {τ : Type}

section Lift
variable (W : Web (Mark.frame F τ)) (r : Recode (Ent.frame s) F)

private lemma lift_pair {A B : Reg s} (x : Mark.base W (r A)) (y : Mark.base W (r B)) :
    W.act ((Mark.lift r).zip A B) (W.ten (A := Mark.lift r A) (B := Mark.lift r B) x y) =
      r.zip A B ▷ᵍ (x ⊗ᵍ y) := by
  let inc := Mark.includeBase F τ
  have e : ((Mark.lift r).zip A B) = (inc.zip _ _ ≫ᵍ inc.map (r.zip A B)) := by
    apply Mark.ext_empty_layout
    change r.zip A B = (F.id _ ≫ᵍ r.zip A B)
    simp
  rw [e, Web.act_seq]
  rfl

private lemma lift_joint {A B : Reg s} (g : Gate (A ×ₑ B) (A ×ₑ B))
    (x : Mark.base W (r A)) (y : Mark.base W (r B))
    (h : joint r g ▷ᵍ (x ⊗ᵍ y) = x ⊗ᵍ y) :
    let z := W.ten (A := Mark.lift r A) (B := Mark.lift r B) x y
    joint (Mark.lift r) g ▷ᵍ z = z := by
  dsimp only
  rw [joint_iff, lift_pair]
  exact (joint_iff ..).mp h

end Lift

private lemma between [CompleteCat W] {A B : F} (g : A ▣ B ⟶ᵍ A ▣ B) (x : W A)
    (y : ℝ → W B) (hy : IsRay y) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t)
    (h0 : g ▷ᵍ (x ⊗ᵍ y 0) = x ⊗ᵍ y 0)
    (ht : g ▷ᵍ (x ⊗ᵍ y t) = x ⊗ᵍ y t) :
    g ▷ᵍ (x ⊗ᵍ y s) = x ⊗ᵍ y s := by
  have e : chord x x (fraction s t) = x := by simp
  rw [← hy.chord_fraction hs h, ← e, ten_chord, Web.act_chord, h0, ht]

namespace Bell
open CT Fan
variable {D : TPM.Deck E} {M : Tape.WeightPlan} {p : Nat.Primes} {i : ℕ}
  {Δ : Stamp.Decor τ} (b : Bell D M p i Δ)
  {A B C : Reg M.scale}

abbrev finalMeter := b.meter.scaled (CT.rate i)⁻¹
private abbrev lift (M : Tape.WeightPlan) (τ : Type) :=
  Mark.lift (τ := τ) (tapeRecode M)

/-! ### Anchor laws except EA -/

section
variable [Records]

lemma zero (A : Reg M.scale) : b.anchor A 0 = 0 :=
  (b.send_like ((Records.good D M p A).echo le_rfl)
    Vox.like_record_zero Vox.close_origin).trans (b.send_origin A)

lemma speed (A : Reg M.scale) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (b.anchor A t) (b.anchor A u) ^ 2 = A.rate * (t-u)^2 :=
  let h := Records.good D M p A
  b.send_dist (h.echo ht) (h.echo hu) (h.cross ht hu)

lemma ray (A : Reg M.scale) : IsRay (b.anchor A) := by
  intro s t hs ht
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg),
    mul_pow, sq_abs, b.speed A hs ht, b.speed A le_rfl zero_le_one]
  ring

lemma act (g : Gate A B) {t : ℝ} (ht : 0 ≤ t) :
    (tapeRecode M).map g.up ▷ᵍ b.anchor A t = b.anchor B t := by
  have h := (Records.good D M p A).echo ht
  rw [anchor, b.send_act h]
  exact b.send_like (h.act _) (Vox.like_record_act ..) (Vox.close_record t)

lemma ten (A B : Reg M.scale) {t : ℝ} (ht : 0 ≤ t) :
    (tapeRecode M).zip A B ▷ᵍ (b.anchor A t ⊗ᵍ b.anchor B t) = b.anchor (A ×ₑ B) t := by
  have hx := (Records.good D M p A).echo ht
  have hy := (Records.good D M p B).echo ht
  rw [anchor, anchor, b.send_zip hx hy]
  exact b.send_like ((hx.tensor hy).act _)
    (((Vox.like_record_tensor t).act _).trans (Vox.like_record_act ..)) (Vox.close_record t)

lemma ctrl (f : ∀ n, A n → (B n ≃ B n)) {t u : ℝ} (hu : 0 ≤ u) (h : u ≤ t) :
    joint (tapeRecode M) (Gate.ctrl (A := A) (B := B) (C := B) f) ▷ᵍ
      (b.anchor A t ⊗ᵍ b.anchor B u) = b.anchor A t ⊗ᵍ b.anchor B u := by
  have ht := hu.trans h
  refine between _ _ _ (b.ray B) hu h ?_ ?_
  · rw [b.zero, ← b.send_origin]
    exact b.send_joint ((Records.good D M p A).echo ht) Vox.echo_origin _
      ((Vox.stamped_record t).like_control _ (fun _ _ => rfl))
  · rw [joint_iff, b.ten A B ht, b.act _ ht]

end

/-! ### Dense to sparse -/
open Print OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

private lemma denseCopy {K : Type} [Field K] (X : Type) [Finite X]
    (v : Plane) (s : ℝ) (k : ℕ) :
    Print.Copy ((((Flight.wire K X (0:Plane)).prod (Flight.wire K X v)).bonus s).gene k)
      (Print.record K X v s) := by
  refine ⟨X, fun i => (i,i), id, ?_, ?_, ?_, ?_, fun _ i _ => ⟨i, rfl⟩⟩
  · intro p i j
    rw [record_rel]
    exact or_imp.symm
  · intro i
    change 0 + 0 + s = 0 + s
    rw [zero_add]
  · intro r i
    rw [record_T]
    change (1 : Matrix X X K) r i * (1 : Matrix X X K) r i = _
    by_cases h : r = i <;> simp [Matrix.one_apply, h]
  · rintro r ⟨i,j⟩ h
    change (1 : Matrix X X K) r i * (1 : Matrix X X K) r j ≠ 0 at h
    simp [Matrix.one_apply] at h
    exact ⟨r, Prod.ext h.2 h.1⟩

private def site (M : Tape.WeightPlan) (i : ℕ) (t : ℝ) (j : Coord) : Plane :=
  (Tape.n j.n * t / roomUnit M i j.n) • rad

private def score (M : Tape.WeightPlan) (i : ℕ) (X : Rows ℕ) (t : ℝ) (j : Coord) : ℝ :=
  (roomUnit M i j.n)⁻¹ * recordShift (X j.n) (Tape.n j.n * t)

open Filter Topology

private lemma site_small (t : ℝ) : Tendsto (site M i t) ui (𝓝 0) := by
  have hn : Tendsto (fun j : Coord => j.n) ui Tape.limFilter :=
    tendsto_def.mpr fun _ h =>
      eventually_ui.mpr ((eventually_mem_set.mpr h).mono fun _ hn =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ => hn)
  have hs := (((tends_height M).mul_const (t * CT.rate i)).smul_const rad).comp hn
  rw [zero_mul, zero_smul] at hs
  refine hs.congr (fun j => ?_)
  rw [Function.comp_apply, site, roomUnit, CT.unit, div_div_eq_mul_div]
  congr 1
  ring

private lemma sparse (X : Rows ℕ) (t : ℝ) :
    b.key (Vox.record p X t) = b.F.tape (row X) (site M i t) (score M i X t) := by
  apply b.F.deck_copy ((Vox.close_record t).near M i) (Near.record (site_small t) _)
  refine Eventually.of_forall fun j => ?_
  simp only [Vox.slip, Vox.ship, Vox.record, Line.record, Line.bonus, Line.prod, Line.wire,
    Flight.push_bonus, Flight.push_prod, Flight.push_wire, zero_div, zero_smul]
  exact denseCopy ..

private abbrev bundle (A : Reg M.scale) := row (CT.copies N (labels A))

private lemma literal [Records] (A : Reg M.scale) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s, let d := b.F.tape (bundle A) (site M i t) s
      b.F.Lit d ∧ (b.anchor A t).val = b.F.point d := by
  refine ⟨score M i (CT.copies N (labels A)) t, ?_⟩
  dsimp only
  rw [← b.sparse]
  have h := ((Records.good D M p A).echo ht).full
  exact ⟨b.lit (h.like (Vox.like_record_rep ..) (Vox.close_record t)),
    b.pt_like h (Vox.like_record_rep ..) (Vox.close_record t)⟩

/-! ### The spectator inequality -/

private abbrev front (Z : Mark.frame CT.frame τ) (A : Reg M.scale) :=
  (input Z.1).prod (bundle A)

private abbrev groupCtrl (f : ∀ n, A n → B n ≃ B n) (j : Coord) (x : bundle A j) :
    bundle B j ≃ bundle B j :=
  Equiv.piCongrRight (fun l => f j.n (x l))

private abbrev fanCtrl {Z : Mark.frame CT.frame τ} (f : ∀ n, A n → B n ≃ B n)
    (j : Coord) (x : front Z A j) : bundle B j ≃ bundle B j :=
  groupCtrl (A := A) (B := B) f j x.2

private lemma extra_eq (Z : Mark.frame CT.frame τ) (f : ∀ n, A n → B n ≃ B n) :
    inclGate (extra (D := Z) (lift M τ) (Gate.ctrl (A := A) (B := B) (C := B) f)) =
      (Print.ctrl (A := front Z A) (B := bundle B) (fanCtrl (A := A) (B := B) f), .refl _) := by
  refine Prod.ext ?_ (Layout.Hom.ext _ _ ?_)
  · rfl
  · rintro ((z|e)|e)
    · rfl
    · exact e.elim
    · exact e.elim

private abbrev frontPt {Z : Mark.frame CT.frame τ}
    (x : b.finalMeter (Z ▣ lift M τ A)) :
    b.F.W (shelf (front Z A) (Z ▣ lift M τ A).2) := x.val

private lemma fee {Z : Mark.frame CT.frame τ} (x : b.finalMeter (Z ▣ lift M τ A))
    (f : ∀ n, A n → B n ≃ B n)
    (y : b.finalMeter (lift M τ B))
    {d : b.F.X (bundle B)} (hy : y.val = b.F.point d) :
    defect (lift M τ) (Gate.ctrl (A := A) (B := B) (C := B) f) x y =
      Rescale.factor (CT.rate i)⁻¹ *
        b.F.delta (b.frontPt x) d (fanCtrl (A := A) (B := B) f) := by
  rw [defect, Scaled.dist_eq, Scaled.val_act, Scaled.val_ten, hy]
  congr 1
  let z := (b.frontPt x) ⊗ᵍ
    (show b.F.W (shelf (bundle B) Layout.empty) from b.F.point d)
  let R := incl ((Z ▣ lift M τ A) ▣ lift M τ B)
  change dist z (b.F.W.act (A := R) (B := R) (inclGate
    (extra (lift M τ) (D := Z) (Gate.ctrl (A := A) (B := B) (C := B) f))) z) = _
  rw [extra_eq]
  rfl

variable [Records]

private lemma ea {Z : Mark.frame CT.frame τ}
    (x : b.finalMeter (Z ▣ lift M τ A))
    (f : Value A B) (g : ∀ n, B n → C n ≃ C n) {t : ℝ} (ht : 0 ≤ t) :
    defect (lift M τ) (Gate.ctrl (A := A) (B := C) (C := C) (fun i a => g i (f i a))) x
        (b.anchor C t) ≤
      16 * defect (lift M τ) (Gate.shear f) x (b.anchor B t) := by
  obtain ⟨s,bs,ey⟩ := b.literal B ht
  obtain ⟨u,cu,ez⟩ := b.literal C ht
  rw [Gate.shear, b.fee x _ _ ez, b.fee x _ _ ey, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Rescale.factor_pos _).le
  let h (j : Coord) (a : front Z A j) : bundle B j := fun l => f j.n (a.2 l)
  exact Printer.EA.control (b.frontPt x) h (groupCtrl (A := B) (B := C) g) (site_small t) bs cu

theorem hold :
    AnchorLaws (W := b.finalMeter) (Mark.lift (tapeRecode M)) b.anchor (0 ≤ ·) where
  zero := b.zero
  speed := b.speed
  center A _ ht :=
    (center_pull b.finalMeter (Mark.includeBase _ _) (A := tapeRecode M A) _).mp
      (b.send_center ((Records.good D M p A).echo ht))
  act := b.act
  ten A B _ ht :=
    (lift_pair b.finalMeter _ (b.anchor A _) (b.anchor B _)).trans (b.ten A B ht)
  control f _ _ _ hu h := lift_joint b.finalMeter _ _ _ _ (b.ctrl f hu h)
  ea := b.ea

end Bell
end OAI.NumberTheory.BSD.RADCOM.Rays
