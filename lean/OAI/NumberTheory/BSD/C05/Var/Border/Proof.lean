module
public import OAI.NumberTheory.BSD.C05.Var.Border.Theory
import OAI.NumberTheory.BSD.C05.Var.Border.Variation
import OAI.NumberTheory.BSD.C05.Var.Apply
import OAI.NumberTheory.BSD.C05.Var.Basic
import OAI.NumberTheory.BSD.C05.Var.Scope
import OAI.NumberTheory.BSD.C04.Face.Basis
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C05.Grid.Pair.Cap
import OAI.NumberTheory.BSD.C05.Grid.Raise.DirectionCap

/-!
# Proof of BorderTheory for two-color systems

We first construct presses, using the wall-monomial injection.
Then we verify axial variation and the appending formulas via
the variation theorem for PP terms.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C05

open Term Plot

theorem row_pi_inj {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
    {ι : Type} [Finite ι] {X : ι → Bundle W}
    {σ : Site} {x y : Vtx σ.ax} {w w'} {t : ℝ} {n : ℕ}
    (h : ∀ i, Function.Injective ((X i).monoRow σ x y w w' t n)) :
    Function.Injective ((Bundle.pi X).monoRow σ x y w w' t n) := by
  intro p q eq
  funext r i
  apply_fun (Obj.eval _ i) at eq
  rw [Bundle.monoRow_apply, Bundle.monoRow_apply, map_sum, map_sum] at eq
  have hh : (fun j => p j i) = (fun j => q j i) := by
    apply h i
    rw [Bundle.monoRow_apply, Bundle.monoRow_apply]
    exact eq
  exact congrFun hh r

variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.KLin Kalg} {W : DSys M C k.toScalars}
    {κ : Bool → Type} [∀ b, Fintype (κ b)]
    {S : Setting W.d κ} {s : S.Lot} {b : Bool} {n : ℕ}

namespace Setting

def grain (n : ℕ) := (copies n)⁻¹ / (n : ℝ)

theorem grain_pos (hn : 0 < n) : 0 < grain n :=
  div_pos (inv_pos.mpr (lt_trans zero_lt_one (copies_gt hn))) (Nat.cast_pos.mpr hn)

theorem mul_grain (hn : 0 < n) : (n : ℝ) * grain n = (copies n)⁻¹ :=
  mul_div_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hn).ne'

variable {A B : DWidth (DPlus s.ax b)}

local notation "port" => s.hatch b
local notation "site" => Hatch.site port
local notation "evalW" => Hatch.w port
local notation "wall" => DPlus.wall s.ax b
local notation "tick" => DWidth.tick s.ax b (copies n)⁻¹

variable (s b n) in
def row (X : Bundle W.d) (D E : DWidth (DPlus s.ax b)) :
    C.pi (fun _ : Fin (n+1) => X.obj (evalW D)) ⟶ₒ X.obj (evalW E) :=
  X.monoRow site (vx ⊥ D) (vx ⊥ E) (wall 0) (wall 1) (grain n) n

variable (hn : 0 < n)
include hn

theorem offset (ab : B = A + tick) :
    A + ((n : ℝ) * grain n) • (wall 0).cost = B := by
  rw [mul_grain hn, DPlus.wall_tick, ab]

local notation "rowAt" => row s b n

theorem respect (ab : B = A + tick)
    {X : Bundle W.d} {T : X.Cut} (ht : PP s.scope T) :
    Stamp.push (rowAt X A B) (T (evalW A)) ≤ T (evalW B) :=
  ht.monoRow (DPlus.wall_alt ..) (grain_pos hn).le
    ((port).valid A) ((port).valid B) (le_refl _) (offset hn ab)

variable {i : S.Lane} {U : S.Cut}

section
variable [C.TensorFlat] [C.TensorVol] [C.Strict]

theorem injective_bead (ab : B = A + tick) (h : S.Room s b n A B i) :
    Function.Injective (rowAt (S.bead i) A B) := by
  apply (S.lane i).monoRow_injective
    (Site.OK.mono ((port).valid A) s.base_le) (DPlus.wall_alt ..) (grain_pos hn)
    (offset hn ab)
  rw [← Nat.cast_succ]
  exact h

theorem lane_le (ab : B = A + tick)
    (hu : U.Here s) (k' : U ≤ S.piece {i}) (h : S.Room s b n A B i) :
    copies n * (port).length U.val A ≤ (port).length U.val B := by
  let T := (Bundle.eval S.bead i).map U.val
  have ht : PP s.scope T := hu.map ((Arrow.eval S.bead_good i).mono s.base_le)
  have he (D) : (port).length U.val D = len (T (evalW D)) :=
    (S.len_eval_map (Cut.le_def.mp k') _).symm
  have le := len_mono (respect hn ab ht)
  rw [Stamp.len_push _ (injective_bead hn ab h), card_copies, ← he, ← he] at le
  exact le

end

omit hn in
theorem block_split (T : DWidth s.ax) (R : DWidth (DOne b)) (h : A = T.block R) :
    Split s.scope (.own _) site (.refl _) (vx ⊥ T) (vx ⊥ R) (vx ⊥ A) := by
  have v := Site.via_own s.scope
  have align : Align s.scope (.own _) site .inl :=
    .mk_via v (port).via
  have x := split_block align v.on.ok ⊥ T R
  rw [DFace.block_bot, DFace.pad_bot, ← h] at x
  exact x

def label (M : MarkAlg) (b : Bool) (r : Fin (n+1)) : FLbl M (DOne b) :=
  .ofWalls (monpos (DOne.wall b 0) (DOne.wall b 1) (grain n) r)

omit hn in
theorem row_single (X : Bundle W.d) (r : Fin (n+1)) :
    rowAt X A B ∘ₒ Obj.single _ r =
      X.act site (vx ⊥ A) (vx ⊥ B) ((label M b r).lift DInc.inr.toEmb) := by
  rw [label, FLbl.lift_ofWalls, ← DWallPos.carry_eq_lift, carry_monpos]
  exact Obj.Hom.ext (fun p => X.monoRow_single ..)

theorem split_pull [C.TensorFlat] (ab : B = A + tick)
    (inj : Function.Injective (rowAt S.carrier A B))
    (flat : ∃ T R, A = DWidth.block T R) (hu : U.Here s) :
    Stamp.pull (rowAt S.carrier A B) (U.val (evalW B)) = U.val (evalW A) := by
  obtain ⟨T, R, ha⟩ := flat
  let R' := R + ((n : ℝ) * grain n) • (DOne.wall b 0).cost
  have hb : B = T.block R' := by
    rw [← offset hn ab, ha, DWidth.block_eq_carry, DWidth.block_eq_carry]
    rw [DPlus.wall, DWall.cost_pad, ← DWidth.pad_smul, ← DWidth.carry_eq_pad, add_assoc,
      ← DWidth.carry_add]
  have xa := block_split T R ha
  have xb := block_split T R' hb
  refine Stamp.pull_split _ _ _ inj (hu.good.split xa).bijective.2
    (hu.good.split xb).bijective.1 _ (hu.split xa) (hu.split xb) ?_
  intro r
  have hr : Edge (vx ⊥ R) (label M b r) (vx ⊥ R') :=
    edge_monpos (x := vx ⊥ R) (y := vx ⊥ R') (DOne.wall_alt b) (grain_pos hn).le (le_refl _) rfl r
  rw [row_single]
  exact ⟨_, hu.good.split_right xa xb hr⟩

/-! Construct two global cuts over any given annex. -/

variable (e : s.Annex b)

local notation "inc" => e.equiv.symm.toInc

omit hn in
theorem locWall (z) : (e.wall z).pad inc = wall z := by
  have hx : e.equiv.toInc.trans inc = .refl _ := by
    ext j a
    exact (e.equiv j).symm_apply_apply a
  rw [Lot.Annex.wall, DWall.pad_pad, hx, DWall.pad_refl]

variable (n) in
def delta : DWidth e.t.ax := ((n : ℝ) * grain n) • (e.wall 0).cost

theorem locDelta : (delta n e).pad inc = tick := by
  rw [delta, DWidth.pad_smul, ← DWall.cost_pad, locWall, mul_grain hn, DPlus.wall_tick]

theorem push (hu : U.Here s) :
    ∃ V : S.Cut, V.Here e.t ∧
      ∀ {D E}, E = D + tick →
        V.val (evalW E) = Stamp.push (rowAt S.carrier D E) (U.val (evalW D)) := by
  have ht := hu.ge e.le
  have f := Arrow.monoSlide (n := n) ht.good (offset_shiftWidth (-delta n e)) offset_id
    e.wall_alt (grain_pos hn).le (neg_add_cancel _)
  have h := Stamp.pp_push f (ht.pullWidth (-delta n e))
  refine ⟨⟨_,_,h⟩, h, ?_⟩
  intro D E he
  have hx : E + (show DWidth (DPlus s.ax b) from (site).width (-delta n e)) = D := by
    rw [he, e.via.width, DWidth.carry_eq_pad, DWidth.pad_neg, locDelta hn, add_neg_cancel_right]
  rw [← hx]
  dsimp only [Hatch.w]
  rw [S.carrier.monoSlide_via e.via, locWall, locWall]
  rfl

theorem pull (hu : U.Here s) :
    ∃ V : S.Cut, V.Here e.t ∧
      ∀ {D E}, E = D + tick →
        V.val (evalW D) = Stamp.pull (rowAt S.carrier D E) (U.val (evalW E)) := by
  have ht := hu.ge e.le
  have f := Arrow.monoSlide (n := n) ht.good offset_id (offset_shiftWidth (delta n e))
    e.wall_alt (grain_pos hn).le (zero_add _)
  have h := Stamp.pp_pull f ht.good (ht.pullWidth (delta n e))
  refine ⟨⟨_,_,h⟩, h, ?_⟩
  intro D E he
  have hx : D + (show DWidth (DPlus s.ax b) from (site).width (delta n e)) = E := by
    rw [he, e.via.width, DWidth.carry_eq_pad, locDelta hn]
  rw [← hx]
  dsimp only [Hatch.w]
  rw [S.carrier.monoSlide_via e.via, locWall, locWall]
  rfl

omit hn

theorem presses [C.TensorFlat] [C.TensorVol] [C.Strict] (S : Setting W.d κ) :
    S.Presses := fun s b n hn => ⟨{
  row := row s b n S.carrier
  injective ab h := row_pi_inj fun i => injective_bead hn ab (h i)
  respect ab _ hu := respect hn ab hu
  lane ab _ hu _ := lane_le hn ab hu
  split ab inj flat _ := split_pull hn ab inj flat
  push e _ := push hn e
  pull e _ := pull hn e
}⟩

end Setting
end OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.C05.Plot

open Term
open scoped Matrix

theorem sole_dir (b : Bool) : (⊥ : DFace (DOne b)).Direction b (fun _ => 1) := by
  refine DFace.direction_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · have := DOne.isEmpty (show true ≠ false by decide)
    have := DOne.isEmpty (show false ≠ true by decide)
    cases b <;> simp [DFace.Curve, DFace.dim]
  · simp
  · simp [dotProduct]
  · simp

theorem sole_b (b : Bool) : (⊥ : DFace (DOne b)).b = 1 := by simp [DFace.b, Face.b_bot]

theorem pieces {ι : Bool → Type} {b : Bool} (A : DWidth (DPlus ι b)) :
    ∃ (P : DCols ι (DOne b)) (B : DWidth (DOne b)),
      (A.res .inl).fromBlocks P B = A ∧
      P b *ᵥ (fun _ => 1) = A.last ∧ (B b).quad (fun _ => 1) = A.pivot := by
  let P : DCols ι (DOne b) := fun j => Matrix.of (fun i k => A j (.inl i) (.inr k))
  refine ⟨P, A.res .inr, ?_, ?_, ?_⟩
  · funext j
    ext (i|i) (k|k)
    · rfl
    · rfl
    · exact (star_trivial _).trans ((A j).symm _ _)
    · rfl
  · funext i
    simp [P, Matrix.mulVec, dotProduct, DWidth.last, DPlus.tip]
    rfl
  · rw [Herm.quad_eq, star_trivial]
    simp [Matrix.mulVec, dotProduct, DWidth.pivot, DPlus.tip]
    rfl

variable {M : MarkAlg} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {k : C.KLin Kalg} (W : DSys M C k.toScalars)

theorem okOwn (s : Scope) : (Site.own s).OK s ⊥ := (Site.via_own s).on.ok

theorem axial : Axial W.d where
  turns := by
    intro s X U hu b G A
    have ha : Align s (.own _) G.site .inl := .mk_via (Site.via_own s) G.via
    obtain ⟨P,B,h,p,q⟩ := pieces A
    have z := hu.len_direction ha (okOwn s) (sole_dir b).unit (sole_dir b).cap
      (A.res .inl) P B q
    rw [h, DFace.block_bot, DFace.pad_bot, sole_b, p] at z
    exact z
  reindex := by
    intro s X U hu σ e via A
    symm
    apply hu.len_equiv e.symm (.mk_via (Site.via_own s) via) (okOwn s)
    have h : A.carry e.symm.toInc = A.res e.toInc := by
      rw [DWidth.carry_eq_pad]
      exact funext (fun b => (A b).pad_equiv (e b).symm)
    rw [FVtx.carry_vx, DFace.carry_bot, h]

variable {κ : Bool → Type} [∀ b, Fintype (κ b)]

omit [C.TensorVol] in
theorem massLaws (P : Plot κ) : MassLaws W.d P where
  mono_mass {s _ _} hu := fun _ _ le =>
    mul_le_mul_of_nonneg_left (hu.monotone_len (okOwn _) le) s.μ_pos.le
  cont_mass hu := (hu.continuous_len (okOwn _)).const_mul _
  diff_mass hu A := (hu.diff_len (okOwn _) A).const_mul _

variable (P : Plot κ)

namespace Lot
variable {P} (s : P.Lot) {ι : Bool → Type} [∀ b, Finite (ι b)]

theorem align_ap : Align s.scope (.own _) (s.site ι) .inl :=
  .mk_via (Site.via_own _) (s.site_via ι)

theorem ap_blocks (Z : DCols κ ι) (x : Vtx ι) :
    s.ap Z x = ⟨s.site ι, vx ((⊥ : DFace s.ax).block x.face.val)
      (s.B.A.fromBlocks (fun j => s.B.C j * Z j) (x.width + Z.gram s.B.D))⟩ := by
  rw [ap, apV, DFace.bot_block, DFace.carry_eq_pad]
  rfl

end Lot

theorem profiles : Profiles W.d P where
  toStability := (axial W).stability (massLaws W P)
  ap_point := by
    intro s X U hu ι _ Z x hx
    erw [s.ap_blocks, hu.len_point s.align_ap (okOwn _) hx.cap, mul_left_comm]
    rfl
  ap_curve_dir := by
    intro s X U hu ι _ b _ u Z x hx
    have ht : ((x.width + Z.gram s.B.D) b).quad u =
        s.tail b (Z b *ᵥ u) ((x.width b).quad u) := by
      rw [Pi.add_apply, DCols.gram_apply, Herm.quad_add, Herm.quad_push,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rfl
    erw [s.ap_blocks, hu.len_direction s.align_ap (okOwn _) hx.unit hx.cap _ _ _ ht,
      mul_left_comm, Lot.profile, curve]
    split
    · rw [mul_left_comm s.μ, Lot.cross, Matrix.mulVec_mulVec]; rfl
    · rw [mul_zero]

theorem art [C.Strict] (S : Setting W.d κ) : Nonempty S.Art :=
  Setting.art_of_presses
    (fun {_} _ x => W.vol _ x.face x.width) (axial W) (massLaws W _) S.presses

public theorem borderProof : BorderTheory :=
  ⟨fun {_ _} W {_} _ P => profiles W P, fun {_ _} W {_} _ S => art W S⟩

end OAI.NumberTheory.BSD.C05.Plot
