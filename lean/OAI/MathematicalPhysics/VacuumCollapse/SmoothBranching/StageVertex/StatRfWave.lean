module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex.StatRfPorts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Division
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox

/-!
# Comparisons and division (wave output)

For each triple of modes with wave output, the masked frozen
quantization is divided by the angular theorem, through the binding
intertwiners. This works with transfer on input legs.

There are two model comparisons, one for each ordering (original
and flipped). To divide separately, we ask for null cancellation in
the raw orientation and hence get it also in the flipped. Transfer
need not be scalar or multiplicative. When there is no asymmetry of
transfer (e.g. no transfer), we can combine after modeling but before
division; it then suffices to assume null cancellation in the sum.

We keep the comparison in bilinear interactions until we have both
combined and divided; we then read off the result for the actual
boxed tensor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Stat hiding Band sandwich
open Stat.Rf Micro Ultra
open Stat.Power (Radial Leak)
open scoped FastInstances
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-!
# Financing interactions through bus channels

The order-improvement errors in matching actual and model interactions
don't need division. Their fee is estimated atomically (by multilinearity,
one operator at a time). We derive the requisite fee estimate for
annulus-localized interactions from the standard torus version, again
using a shared bus.
-/

section

open Stat.Rf.Division

variable [Freq] {p : Hy ℝ} {I J K R : Type}

-- Constants kept as expressions to facilitate the box calculations.

local notation "W" => (256 : ℝ)
local notation "W'" => 2 * (4 * W)
local notation "W''" => 4 * (2 * (4 * W))

private theorem sleeve (hp : Focus p) (w : ℝ) (hw : 1 ≤ w) :
    Band (I := I) (4*w) p (buf w p) :=
  .buf (.of_forall hw) (.const _) hp.one_le

variable [QTAPI] {a : Paint} [a.Law]
    [Fintype I] [Fintype J] [Fintype K] [Fintype R] {b : Bus a I} {m n r : ℝ}

private theorem encode [Later] {x : Hy (FOp 3 I J)} (hp : Focus p)
    (h : b.Read m x) (i : Ev (InSupp (ann W p) x)) :
    ∃ (g : Hy (FOp 3 I b.Y)) (u : Hy (FOp 3 b.Y J)),
      Ev (Boxed g) ∧ OBd sharp 1 1 g 1 ∧ PeakBd subpow g 1 ∧
      StdOp sharp m u ∧ Ev (InSupp (ann (W'') p) u) ∧ Ev (u ∘ₗ g = x) := by
  obtain ⟨z, hz, e⟩ := h
  have t := sleeve (I := I) hp W (by norm_num)
  have s := sleeve (I := b.Y) hp (W') (by norm_num)
  refine ⟨b.E ∘ₗ buf W p, z ∘ₗ buf (W') p,
    t.box.mono (fun ht => (b.enc.band.post_box (.ann ..) ht).boxed (finite_ann ..) (finite_ann ..)),
    ?_, b.enc.peak t sharp_le, (hz.comp s.pass.zeroth).cong_order (add_zero _),
    s.box.mono (fun h => h.1.comp _), ?_⟩
  · simpa only [one_mul] using b.enc.obd.comp (t.pass.obd sharp 1)
  · filter_upwards [i, t.box, hp.one_le] with _ hi ht hp
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      buf_eq (by norm_num) hp ((b.enc.band.post_box (.ann ..) ht).2.write v)]
    have f := hi.read (buf_eqOn (by norm_num) hp v)
    exact (LinearMap.congr_fun e _).symm.trans f

private theorem decode {x : Hy (FOp 3 J I)} (hp : Focus p)
    (h : b.Write m x) (i : Ev (OutSupp (ann W p) x)) :
    ∃ (g : Hy (FOp 3 b.Y I)) (u : Hy (FOp 3 J b.Y)),
      Ev (Boxed g) ∧ OBd sharp 1 1 g 1 ∧
      StdOp sharp m u ∧ Ev (OutSupp (ann (W'') p) u) ∧ Ev (g ∘ₗ u = x) := by
  obtain ⟨z, hz, e⟩ := h
  have t := sleeve (I := I) hp W (by norm_num)
  have s := sleeve (I := b.Y) hp (W') (by norm_num)
  refine ⟨buf W p ∘ₗ b.D, buf (W') p ∘ₗ z,
    t.box.mono (fun ht => (b.dec.band.pre_box (.ann ..) ht).boxed (finite_ann ..) (finite_ann ..)),
    ?_, (s.pass.zeroth.comp hz).cong_order (zero_add _),
    s.box.mono (fun h => h.2.comp _), ?_⟩
  · simpa only [one_mul] using (t.pass.obd sharp 1).comp b.dec.obd
  · filter_upwards [i, t.box, hp.one_le] with _ hi ht hp
    apply LinearMap.ext
    intro v
    exact ((b.dec.band.pre_box (.ann ..) ht).1.read (buf_eqOn (by norm_num) hp (z v))).trans
      ((congrArg (buf W p) (LinearMap.congr_fun e v).symm).trans
        (buf_eq (by norm_num) hp (hi.write _)))

variable [Later] [VertexAPI] [Leak a]

theorem finance {A B C : Hy (Division.Bind I)}
    (ha : Division.Sound A) (hb : Division.Sound B) (hc : Division.Sound C)
    {f : Hy (ℝ → V 3 → Matrix R (J × K) ℂ)} (hf : Macro f) (t : Hy ℝ)
    {x : Hy (FOp 3 I J)} {y : Hy (FOp 3 I K)} {z : Hy (FOp 3 R I)}
    (hx : InkOp a sharp m (x ∘ₗ A.op))
    (hy : InkOp a sharp n (y ∘ₗ B.op))
    (hz : InkOp a sharp r (C.op ∘ₗ z))
    (hs : A.scale ^ m * B.scale ^ n * C.scale ^ r ≲[sharp] divCost A.scale B.scale C.scale) :
    Funded A.scale B.scale C.scale (through A B C (atom₂ x y (f t) z)) := by
  obtain ⟨_, i, j, k⟩ := ((Bus.read hx).and ((Bus.read hy).and (Bus.write hz))).exists_bus
  obtain ⟨g, x', bx, ox, px, ux, kx, ex⟩ := encode ha.focus i (ha.box.mono fun b => b.1.comp _)
  obtain ⟨h, y', by', oy, py, uy, ky, ey⟩ := encode hb.focus j (hb.box.mono fun b => b.1.comp _)
  obtain ⟨d, z', bz, oz, uz, kz, ez⟩ := decode hc.focus k (hc.box.mono fun b => b.2.comp _)
  obtain ⟨T, e, fee⟩ := Funded.atom ha.focus hb.focus hc.focus
    (by norm_num) hf t ux uy uz kx ky kz hs
  simp only [through_atom]
  refine ⟨d ∘ₗ T ∘ₗ crossOp g h, ?_, ?_⟩
  · filter_upwards [e, ex, ey, ez] with _ e i j k
    ext u v
    rw [fire_post, fire_pre_cross, e, ← i, ← j, ← k, atom₂_apply, atom₂_apply]
    rfl
  · simpa using (fee.pre_cross sharp_le bx ox px by' oy py).post sharp_le bz oz

end

/-!
# Comparing shifted input with model

In a raw ordered interaction we shift an input leg: its slot is, at
leading order, a local operator applied **after transfer**. We therefore
also shift the corresponding binding operator for the model. Transfer
preserves the projected mode to leading order. We trim the transfer
operator in advance, so that even the shifted binding is boxed on the
required frequency region. Compare actual and masked-slot interactions
by telescoping one slot at a time, paying for the errors via the
extended fee lemma.
-/

section

open Stat.Rf.Division

variable {I J K R : Type} {a : Paint}

def shift (T : FOp 3 I I) (A : Division.Bind I) : Division.Bind I :=
  ⟨A.scale, T ∘ₗ A.op, A.proj⟩

variable [Fintype I] [Fintype J]

/-- Slot leading through T; symbol here is homogeneous. -/
structure Via (a : Paint) (T : Hy (FOp 3 I I)) (m : ℝ)
    (x : Hy (FOp 3 I J)) (σ : Hy (MSym 3 I J)) : Prop where
  sym : Symb sharp 1 0 m (homCut σ)
  cost : InkOp a sharp (m-1) (x - qt 0 (homCut σ) ∘ₗ T)

variable [Freq]

structure Shiftable (a : Paint) (T : Hy (FOp 3 I I)) (A : Hy (Division.Bind I)) : Prop
    extends Division.Sound A where
  transfer : Cable a T
  out : Ev (OutSupp (ann 16 A.scale) A.op)
  comm : InkOp a sharp (-1)
    ((T ∘ₗ qt 0 (homCut A.proj)) - qt 0 (homCut A.proj) ∘ₗ T)

variable {T : Hy (FOp 3 I I)} {m n r : ℝ}
    {A B C : Hy (Division.Bind I)}

theorem Shiftable.out_shift (h : Shiftable a T A) :
    Ev (OutSupp (ann 32 A.scale) (T ∘ₗ A.op)) :=
  h.out.mono fun o => .of_write fun x =>
    h.transfer.band.support (by rw [show (32:ℝ) = 2*16 by norm_num]; exact Pads.ann 16 A.scale) (o.write x)

local notation "π" => qt 0 (homCut A.proj)

variable [Later] [QTAPI]

private theorem on_mode (h : Division.Sound A) :
    StdOp sharp (-1) (A.op - π ∘ₗ A.op) := by
  obtain ⟨w, hw⟩ := h.lead
  have j := ((Leading.qt_left h.sym).comp hw).cong_order (zero_add 0)
  have k := (hw.sub j).cancel_zero fun z _ => by
    filter_upwards [h.focus.clear, h.idem] with _ hc hi
    rw [Pi.sub_apply, stripe]
    by_cases hz : bufSym 16 A.scale z.2 = 0
    · rw [hz, zero_smul, Matrix.mul_zero, sub_self]
    have g := hc _ hz
    rw [Matrix.mul_smul, Matrix.mul_smul, homCut, g.cut, sub_zero, one_smul,
      hi _ g.ne, sub_self]
  simpa only [zero_sub] using k

variable [a.Law]

private theorem on_shift (h : Shiftable a T A) :
    InkOp a sharp (-1) ((T ∘ₗ A.op) - π ∘ₗ T ∘ₗ A.op) := by
  have u := (h.transfer.ink.comp (.of_std (on_mode h.toSound))).cong_order (zero_add _)
  have v := (h.comm.comp (.of_std h.toSound.std)).cong_order (add_zero _)
  simpa only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    sub_add_sub_cancel] using u.add v

variable {σ : Hy (MSym 3 I J)}

local notation "P" => qt 0 (homCut σ)
local notation "Q" => qt 0 (A.inSym σ)

omit [Later] in
private theorem mask_comp (h : Division.Sound A) (g : Symb sharp 1 0 m (homCut σ)) :
    Leading sharp m (P ∘ₗ π ∘ₗ buf 64 A.scale) (A.inSym σ) := by
  classical
  have hw : (1:ℝ) ≤ 64 := by norm_num
  have b := leadingBuf (I := I) (.of_forall hw) h.focus.one_le
  have u := ((Leading.qt_left g).comp ((Leading.qt_left h.sym).comp b)).cong_order
    (show m + (0+0) = m by simp)
  refine u.congr_sym ?_
  filter_upwards [h.focus.cut hw] with _ hc
  funext z
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Bind.inSym]
  by_cases hz : bufSym 64 A.scale z.2 = 0
  · rw [hz, zero_smul, zero_smul]
  rw [homCut, homCut, hc _ hz, sub_zero, one_smul, one_smul]

variable {x : Hy (FOp 3 I J)}

/-- Input slot gain. -/
private theorem error_shift (h : Shiftable a T A) (g : Via a T m x σ) :
    Symb sharp 1 0 m (A.inSym σ) ∧
    InkOp a sharp m ((Q ∘ₗ T) ∘ₗ A.op) ∧
    InkOp a sharp (m-1) ((x - Q ∘ₗ T) ∘ₗ A.op) := by
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc]
  have i := (h.transfer.ink.comp (.of_std h.toSound.std)).cong_order (zero_add _)
  have mask := Lead.of_leading («P» := a) (mask_comp h.toSound g.sym)
  refine ⟨mask.sym, ((InkOp.of_std (mask.sym.std 0)).comp i).cong_order (add_zero _), ?_⟩
  have u := (g.cost.comp (.of_std h.toSound.std)).cong_order (add_zero _)
  have v := ((InkOp.of_std (g.sym.std 0)).comp (on_shift h)).cong_order (sub_eq_add_neg m 1).symm
  have w := (mask.sub_qt.comp i).cong_order (add_zero _)
  apply ((u.add v).add w).congr
  filter_upwards [h.out_shift, h.focus.one_le] with _ ho hp
  have e : buf 64 A.scale ∘ₗ T ∘ₗ A.op = T ∘ₗ A.op :=
    LinearMap.ext fun y => buf_eq (by norm_num) hp
      ((ho.write y).mono (ann_mono (by norm_num) (by norm_num) (one_pos.trans_le hp).le))
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc, e,
    sub_add_sub_cancel]

variable [Fintype K] [Fintype R]
    {τ : Hy (MSym 3 I K)} {ρ : Hy (MSym 3 R I)}
    {y : Hy (FOp 3 I K)} {z : Hy (FOp 3 R I)}

local notation "Qy" => qt 0 (B.inSym τ)
local notation "Qz" => qt 1 (C.outSym ρ)

/-- Output slot gain. -/
private theorem error_z (h : Division.Sound C) (g : Lead a sharp r z (homCut ρ)) :
    InkOp a sharp (r-1) (C.op ∘ₗ (z - Qz)) := by
  obtain ⟨_, i⟩ := h.lead
  have j := Lead.of_leading («P» := a) i
  have k := j.comp (.of_leading ((h.sym_out g.sym).leading 1))
  simp only [LinearMap.comp_sub]
  refine ((j.comp g).cong_order (zero_add _)).cancel
    ((k.cong_order (zero_add _)).congr_sym ?_)
  filter_upwards [h.focus.clear, h.idem] with _ hc hi
  funext z
  rw [stripe]
  by_cases hz : bufSym 16 C.scale z.2 = 0
  · rw [hz, zero_smul, Matrix.zero_mul, Matrix.zero_mul]
  have b := hc _ hz
  simp only [Matrix.smul_mul, Bind.outSym, b.taper, homCut, b.cut, sub_zero, one_smul,
    ← Matrix.mul_assoc, hi z b.ne]

variable {U : Hy (FOp 3 I I)}

/-- Match one atom, shifting input legs in the model. -/
theorem match_atom [VertexAPI] [Leak a] (ha : Shiftable a T A)
    (hb : Shiftable a U B) (hc : Division.Sound C)
    (e : C.scale ≲[sharp] max A.scale B.scale)
    {f : Hy (ℝ → V 3 → Matrix R (J × K) ℂ)} (hf : Macro f) (t : Hy ℝ)
    (hx : Via a T m x σ) (hy : Via a U n y τ) (hz : Lead a sharp r z (homCut ρ))
    (hs : Shape m n r) :
    Model (shift T A) (shift U B) C (through A B C (atom₂ x y (f t) z))
      (atomSig σ τ (f t) ρ) := by
  obtain ⟨sx, x₂, ex⟩ := error_shift ha hx
  obtain ⟨sy, y₂, ey⟩ := error_shift hb hy
  refine ⟨atom₂ Q Qy (f t) Qz, ?_, ?_⟩
  · simp only [masked_atomSig]
    exact quant_atom sx sy (((hf.nice t).smooth 0).mono fun hi => hi.continuous)
      (hc.sym_out hz.sym)
  have y₁ : InkOp a sharp n (y ∘ₗ B.op) := by
    simpa only [LinearMap.sub_comp, sub_add_cancel] using
      (ey.mono_order (sub_le_self _ zero_le_one)).add y₂
  have z₁ := ((InkOp.of_std hc.std).comp hz.ink).cong_order (zero_add _)
  obtain ⟨u, v, w⟩ := bill ha.focus hb.focus hc.focus e hs
  have α := finance ha.toSound hb.toSound hc hf t ex y₁ z₁ u
  have β := finance ha.toSound hb.toSound hc hf t x₂ ey z₁ v
  have γ := finance ha.toSound hb.toSound hc hf t x₂ y₂ (error_z hc hz) w
  refine ((α.add β).add γ).congr (.of_forall ?_)
  intro
  simp only [through_atom, LinearMap.sub_comp, LinearMap.comp_sub, telescope]
  rfl

end

/-!
# Linear intertwiners for division

As in Rf, the splitters intertwine the system and model generators
up to errors portable at the fee scale. Here the system's leading
description comes with an order-zero *paint* error; consequently we
also estimate the intertwining defect via paint.

The shifted binding on an input (needed for ordered interactions)
remains an intertwiner. The transfer commutes to leading order with
the *unbuffered* scalar generator by overlap coherence; and even
after this transfer the angular buffering has no effect on the
relevant band at leading order.
-/

section

open Stat.Rf.Division Stat.Freq
open scoped Classical

variable {I : Type} {X Z : Indices}

/-- Matrix symbol for the eigenvalue. -/
def scalar (s : Sys I X) (i : X.Cluster) (t : ℝ) : MSym 3 I I :=
  fun z => s.eig i t z • 1

/-- Unbuffered scalar generator (only inside the calculation). -/
def free [Fintype I] (s : Sys I X) (i : X.Cluster) (t : ℝ) : FOp 3 I I :=
  qt 0 (homCut (scalar s i t))

variable [Fintype I] {a : Paint}

/-- Leading linear information. Actual system `d`, base system `s`. -/
structure Frame (a : Paint) (s : Hy (Sys I X)) (d : Hy (Sys I Z)) : Prop
    extends Modes s where
  generator (t : Hy ℝ) : Lead a sharp 1 (d.H t) (homCut (s.G t 0))

/-- Transfer usable on inputs after mode projection. -/
structure Lane (a : Paint) (s : Hy (Sys I X)) (T : Hy (FOp 3 I I)) : Prop
    extends Cable a T where
  proj (i : X.Cluster) (t : Hy ℝ) : InkOp a sharp (-1)
    (T ∘ₗ qt 0 (homCut (s.proj i t)) - qt 0 (homCut (s.proj i t)) ∘ₗ T)
  comm (i : X.Cluster) (t : Hy ℝ) : InkOp a sharp 0
    (T ∘ₗ free s i t - free s i t ∘ₗ T)

variable {s : Hy (Sys I X)} {d : Hy (Sys I Z)}

theorem sym_scalar (h : Modes s) (i : X.Cluster) (t : Hy ℝ) :
    Symb sharp 1 0 1 (homCut (scalar s i t)) := by
  have hi := (Leading.id (n := 3) (I := I) (b := sharp)).sym
  refine ((((h.eig i).cut_sym t).smul hi).cong_order (add_zero _)).congr (.of_forall ?_)
  intro; funext z
  simp only [Pi.one_apply, homCut, scalar, smul_assoc]

/-! ## Plain projection and defect -/

/-- Leading symbol prescription on the inner ring only. -/
def Stamp (a : Paint) (p : Hy ℝ) (f : Hy (FOp 3 I I)) (u : Hy (MSym 3 I I)) : Prop :=
  ∃ v : Hy (MSym 3 I I), Lead a sharp 1 f v ∧
    Ev (∀ z, bufSym 16 p z.2 ≠ 0 → v z = u z)

variable [a.Law]
    {p : Hy ℝ} {i : X.Cluster} {T : Hy (FOp 3 I I)}
    {A f g : Hy (ℝ → FOp 3 I I)}

variable [QTAPI]

private theorem ink_defect (h : Projecting s p i A)
    (t : Hy ℝ) {u v : Hy (MSym 3 I I)}
    (hm : Stamp a p (f t) u) (hn : Stamp a p (g t) v)
    (e : Ev (∀ z, bufSym 16 p z.2 ≠ 0 →
      s.proj i t z * u z = v z * s.proj i t z)) :
    InkOp a sharp 0 (defect f g A t) := by
  obtain ⟨b, hb, eb⟩ := hm
  obtain ⟨c, hc, ec⟩ := hn
  obtain ⟨r, hr⟩ := h.symbol t
  have ha := Lead.of_leading (P := a) hr
  have h₁ := (ha.comp hb).cong_order (zero_add _)
  have h₂ := (hc.comp ha).cong_order (add_zero _)
  refine ((InkOp.of_std (h.diff t)).add
    ((h₁.cancel (h₂.congr_sym ?_)).cong_order (sub_self _))).congr ?_
  · filter_upwards [eb, ec, e] with _ eb ec e
    funext z
    rw [stripe]
    by_cases hz : bufSym 16 p z.2 = 0
    · rw [hz, zero_smul, zero_mul, mul_zero]
    rw [eb z hz, ec z hz, smul_mul_assoc, smul_mul_assoc, e z hz, mul_smul_comm, mul_smul_comm]
  · exact .of_forall (by intro; rw [defect, ← add_sub_right_comm, add_sub_assoc])

variable [Freq] [Later]

private theorem stamp_local (h : Frame a s d) (hp : Focus p) (t : Hy ℝ) :
    Stamp a p (d.localGen N p t) (s.G t 0) := by
  have b := Lead.of_leading (P := a)
    (leadingBuf (I := I) (M := 512) (.of_forall (by norm_num)) hp.one_le)
  have l := Lead.of_leading (P := a)
    (Leading.lpLow (n := 3) (I := I) sharp_cap_lb)
  have r := b.comp ((l.comp ((h.generator t).comp l)).comp b)
  unfold Sys.localGen Sys.lin
  refine ⟨_, r.cong_order (by norm_num), ?_⟩
  filter_upwards [hp.clear] with _ hc z hz
  have j := hc _ hz
  simp only [j.buf, j.low, one_smul, mul_one, one_mul, homCut, j.cut, sub_zero]

/-- Models the scalar side. -/
def ModelEigen (a : Paint) (s : Hy (Sys I X)) (p : Hy ℝ) (i : X.Cluster)
    (f : Hy (ℝ → FOp 3 I I)) : Prop :=
  ∀ t : Hy ℝ, Stamp a p (f t) (scalar s i t)

theorem gen_model (hs : Modes s) (hp : Focus p) (i : X.Cluster)
    {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) :
    ModelEigen a s p i (Angular.genOp I capFreq θ (gen s p i)) := by
  classical
  intro t
  refine ⟨_, .of_leading (gen_leading hs hp i hθ t), ?_⟩
  filter_upwards [hp.clear] with _ hc z hz
  rw [gen, (hc _ hz).buf, one_smul, scalar]

private theorem defect_in (h : Frame a s d) (hp : Focus p)
    (ha : Projecting s p i A) (hf : ModelEigen a s p i f) (t : Hy ℝ) :
    InkOp a sharp 0 (defect (d.localGen N p) f A t) := by
  apply ink_defect ha t (stamp_local h hp t) (hf t)
  filter_upwards [h.diagonal, hp.clear] with _ hd hc z hz
  rw [scalar, (hd t z (hc _ hz).ne).proj_G, smul_mul_assoc, one_mul]

/-! ### Fees -/

omit [QTAPI] [Freq] [Later] in
theorem ann_fin {m p : ℝ} {T : FOp 3 I I} (h : OpAnn m p T) : Boxed T :=
  h.boxed (finite_ann ..) (finite_ann ..)

omit [Freq] [Later] in
private theorem out_fee (h : InkOp a sharp 0 T) (box : Ev (Boxed T)) :
    OutputFee T :=
  ⟨box, by simpa only [zero_add, vsob_zero] using h.ord.bd 0⟩

private theorem in_fee (hp : Focus p) (h : InkOp a sharp 0 T)
    (box : Ev (Boxed T)) {w : ℝ} (hw : 1 ≤ w)
    (inp : Ev (InSupp (ann w p) T)) : InputFee T := by
  refine ⟨out_fee h box, ?_⟩
  have j := ink_peak h (.buf (.of_forall hw) (.const _) hp.one_le)
    (box.mono (fun hi x => hi.finSupp _)) sharp_le
  simp only [Real.rpow_zero] at j
  apply j.congr
  filter_upwards [inp, hp.one_le] with _ i p
  exact LinearMap.ext fun x => i.read (buf_eqOn hw p x)

/-- Output uses plain projection; applies to wave and damped generators alike. -/
theorem Frame.output (h : Frame a s d) (hp : Focus p)
    (ha : Projecting s p i A) (hf : ModelEigen a s p i f)
    (box : ∀ t : Hy ℝ, Ev (Boxed (A t ∘ₗ f t))) : Output d p f A where
  path := ha.path
  fee t := out_fee (a := a) (.of_std (ha.smooth.std t)) (ha.box.mono fun b => ann_fin (b t))
  fee_defect t := by
    refine out_fee (ink_defect ha t (hf t) (stamp_local h hp t) ?_) ?_
    · filter_upwards [h.diagonal, hp.clear] with _ hd hc z hz
      rw [scalar, (hd t z (hc _ hz).ne).G_proj, mul_smul_comm, mul_one]
    · filter_upwards [hp.one_le, ha.path, box t] with _ hp u b
      exact ((ann_fin (u.diff.box t)).sub
        ((ann_fin (d.box_localGen N hp t)).comp (ann_fin (u.box t)))).add b

private theorem mk_input (hp : Focus p) (path : Ev (AnnPath 1 256 p A))
    (ink : ∀ t : Hy ℝ, InkOp a sharp 0 (A t))
    (err : ∀ t : Hy ℝ, InkOp a sharp 0 (defect (d.localGen N p) f A t))
    (box : ∀ t : Hy ℝ, Ev (Boxed (f t))) : Input d p f A where
  path := path
  fee t := in_fee hp (ink t) (path.mono fun u => ann_fin (u.box t))
    (show (1:ℝ) ≤ 256 by norm_num) (path.mono fun u => u.inp t)
  fee_defect t := by
    refine in_fee hp (err t) ?_ (show (1:ℝ) ≤ 2048 by norm_num) ?_
    · filter_upwards [hp.one_le, path, box t] with _ hp u b
      have v := ann_fin (u.box t)
      exact ((ann_fin (u.diff.box t)).sub (b.comp v)).add
        (v.comp (ann_fin (d.box_localGen N hp t)))
    · filter_upwards [hp.one_le, path] with _ hp u
      have l := ann_mono (I := I) (by norm_num) (by norm_num : (256 : ℝ) ≤ 2048)
        (zero_le_one.trans hp)
      exact (((u.diff.inp t).mono l).sub (((u.inp t).mono l).comp _)).add
        ((d.box_localGen N hp t).inp.comp _)

/-! ## Shifted input -/

local notation "unbuf" => free s i
local notation "angular" => Angular.genOp I capFreq 0 (gen s p i)

omit [QTAPI] [Later] in
private theorem free_model (h : Modes s) (hp : Focus p) :
    ModelEigen a s p i (unbuf) := by
  intro t
  refine ⟨_, .of_leading (.qt_left (sym_scalar h i t)), ?_⟩
  filter_upwards [hp.cut (show 1 ≤ (16:ℝ) by norm_num)] with _ hc z hz
  rw [homCut, hc _ hz, sub_zero, one_smul]

private theorem compare (h : Modes s) (hp : Focus p) (t : Hy ℝ) :
    StdOp sharp 0 ((unbuf t - angular t) ∘ₗ buf 128 p) := by
  have hw : (1:ℝ) ≤ 128 := by norm_num
  have b := leadingBuf (I := I) (.of_forall hw) hp.one_le
  have j := (Leading.qt_left (sym_scalar h i t)).sub
    (gen_leading h hp i (.inl rfl) t)
  refine (((j.comp b).cong_order (add_zero _)).cancel_zero ?_).cong_order (sub_self _)
  intro z _
  filter_upwards [hp.cut hw, hp.one_le] with _ hc hp
  by_cases hz : bufSym 128 p z.2 = 0
  · rw [hz, zero_smul, mul_zero]
  have w := bufSym_support hw hp hz
  rw [show (4:ℝ)*128 = 512 by norm_num] at w
  rw [Pi.sub_apply, homCut, hc _ hz, sub_zero, one_smul, scalar, gen,
    bufSym_one (by norm_num) hp w, one_smul, sub_self, zero_mul]

omit [QTAPI] [Freq] [Later] [Fintype I] in
theorem dop_const {J : Type} (x : Op I J) (t : ℝ) :
    dop (fun _ => x) t = 0 := by
  ext y j
  exact tdiff_eq_of_hasDerivAt (hasDerivAt_const t (x y j))

omit [QTAPI] [Freq] [Later] [Fintype I] in
theorem ck_const {J : Type} (x : Op I J) : Ck 1 (fun _ => x) :=
  fun _ _ => contDiff_const

/-- Shifted input projection intertwines the buffered angular generator. -/
theorem Frame.shifted (h : Frame a s d) (hp : Focus p)
    (ha : Projecting s p i A) (out : Ev (∀ t, OutSupp (ann 16 p) (A t)))
    (v : Lane a s T) :
    Input d p (angular) (fun t => T ∘ₗ A t) := by
  have ink (t : Hy ℝ) := InkOp.of_std (a := a) (ha.smooth.std t)
  have cost (t : Hy ℝ) := (v.ink.comp (ink t)).cong_order (zero_add _)
  have narrow : Ev (∀ t, OutSupp (ann 128 p) (T ∘ₗ A t)) := by
    filter_upwards [out, hp.pos] with _ o pos t
    refine .of_write fun x =>
      (v.band.support (Pads.ann ..) ((o t).write x)).mono
        (ann_mono (by norm_num) (by norm_num) pos.le)
  refine mk_input hp ?_ cost ?_ (fun _ => .of_forall (boxed_gen ..))
  · filter_upwards [ha.path, narrow, hp.pos] with _ u o pos
    exact ⟨(ck_const T).comp u.ck (finite_ann ..) (.inr u.out),
      fun t => ⟨(u.inp t).comp _, (o t).mono (ann_mono (by norm_num) (by norm_num) pos.le)⟩⟩
  · intro t
    have base := defect_in h hp ha (free_model h.toModes hp) t
    have c := (v.comm i t).comp (ink t)
    have adj := (InkOp.of_std (compare (i := i) h.toModes hp t)).comp (cost t)
    apply (((c.add adj).add (v.ink.comp base)).cong_order (zero_add _)).congr
    filter_upwards [ha.path, narrow, hp.one_le] with _ u o hp
    have e : buf 128 p ∘ₗ T ∘ₗ A t = T ∘ₗ A t :=
      LinearMap.ext fun x => buf_eq (by norm_num) hp ((o t).write x)
    rw [(ck_const T).defect_comp _ (unbuf) _ u.ck (finite_ann ..) (.inr u.out)
        (finite_ann ..) u.inp,
      LinearMap.comp_assoc, e, add_left_inj, defect, dop_const, zero_sub, neg_add_eq_sub]
    simp only [LinearMap.sub_comp, LinearMap.comp_assoc, sub_add_sub_cancel]

end

/-!
# Wave pieces
-/

section
open scoped FilterAll

open Stat.Rf.Division Stat.Freq

variable {I : Type} {X Z : Indices} {s : Hy (Sys I X)} {d : Hy (Sys I Z)}

/-! ## Accounting -/

section

variable [Freq] {p q o : Hy ℝ} {v : Hy (ℝ → FVertex I I I)}

/-- Interaction covered by a wave piece plus errors at division price. -/
private def Account (d : Hy (Sys I Z)) (p q o : Hy ℝ) (f : Hy (ℝ → Interaction I)) : Prop :=
  ∃ v : Hy (ℝ → FVertex I I I), WavePiece d p q o v ∧
    ∀ t : Hy ℝ, Ev (Boxed (v t)) ∧ Funded p q o (f t - fire (v t))

namespace Account

variable {f g : Hy (ℝ → Interaction I)}

private theorem realize (h : Account d p q o f)
    (box : ∀ t : Hy ℝ, Ev (Boxed (v t)))
    (e : ∀ t : Hy ℝ, Ev (fire (v t) = f t)) : WavePiece d p q o v := by
  obtain ⟨w, hw, r⟩ := h
  refine hw.approx fun t => ?_
  obtain ⟨bw, T, he, hf⟩ := r t
  apply hf.congr
  filter_upwards [hf.mask.boxed, bw, box t, e t, he] with _ bt bw bv e he
  exact vertex_ext bt (bv.sub bw) fun x y => by rw [he, map_sub, e]

private theorem add (h : Account d p q o f) (k : Account d p q o g) :
    Account d p q o (fun t => f t + g t) := by
  obtain ⟨u, hu, r⟩ := h
  obtain ⟨w, hw, l⟩ := k
  refine ⟨_, hu.add hw, fun t => ⟨?_, ?_⟩⟩
  · exact ((r t).1.and (l t).1).mono fun ⟨a,b⟩ => a.add b
  · refine ((r t).2.add (l t).2).congr (.of_forall ?_)
    intro
    rw [map_add]
    exact sub_add_sub_comm (f t) (fire (u t)) (g t) (fire (w t))

variable [Later]

private theorem piece_smul (h : WavePiece d p q o v) (c : ℂ) :
    WavePiece d p q o (fun t => c • v t) := by
  obtain ⟨u, path, fee, err⟩ := h
  have bd : ‖c‖ ≲[sharp] 1 := .const _
  refine ⟨c • u, ?_, fun t => ?_, fun t => ?_⟩
  · filter_upwards [path] with _ path
    refine ⟨fun j i => ?_, fun t => (path.box t).smul c⟩
    simp only [Pi.smul_apply, mat_smul]
    exact contDiff_const.mul (path.ck j i)
  · simpa only [one_mul, Pi.smul_apply] using (fee t).smul sharp_le bd
  · simpa only [one_mul, Division.comm, defect, map_smul, Pi.smul_apply, smul_sub, smul_add,
      LinearMap.smul_comp, LinearMap.comp_smul] using (err t).smul sharp_le bd

private theorem smul (h : Account d p q o f) (c : ℂ) :
    Account d p q o (fun t => c • f t) :=
  let ⟨u, hu, r⟩ := h
  ⟨_, piece_smul hu c, fun t =>
    ⟨(r t).1.mono (fun b => b.smul c),
     ((r t).2.smul c).congr (.of_forall (by intro; rw [map_smul]; exact smul_sub c (f t) (fire (u t))))⟩⟩

omit [Later] in
private theorem cover [Fintype I] {A B C : Hy (Division.Bind I)} {x : Hy (Interaction I)}
    {σ : Hy (Sig I)} {y : Hy (FVertex I I I)}
    (m : Model A B C x σ)
    (ha : Ev (Boxed A.op)) (hb : Ev (Boxed B.op))
    (hy : Ev (Quantizes (fire y) (masked A B C σ))) :
    Funded A.scale B.scale C.scale (x - fire (sandwich A.op B.op C.op y)) := by
  obtain ⟨u, q, r⟩ := m
  apply r.congr
  filter_upwards [q, ha, hb, hy] with _ q a b h
  apply congrArg (x - ·)
  exact LinearMap.ext fun v => LinearMap.ext fun w => by
    rw [through_apply, fire_sandwich, q.eq h (a.finSupp v) (b.finSupp w)]

open Stat.Angular

private theorem of_model [VertexAPI] [ModalAPI] [Fintype I]
    {i j : X.Cluster} {k : Bool} {side : QuadSide} {A B C : Hy (ℝ → FOp 3 I I)}
    (hs : StageSet s) (hn : Ev (NullQuadratic s side)) (h : DivCore p q o)
    (ha : Input d p (genOp I capFreq 0 (gen s p i)) A)
    (hb : Input d q (genOp I capFreq 0 (gen s q j)) B)
    (hc : Output d o (genOp I capFreq 1 (gen s o (.inl k))) C)
    (m : ∀ t : Hy ℝ, Model ⟨p, A t, s.proj i t⟩ ⟨q, B t, s.proj j t⟩
      ⟨o, C t, s.proj (.inl k) t⟩ (f t) (s.frozen side t)) :
    Account d p q o f := by
  have w := WavePiece.of_triad (good_triad hs hn h i j k) ha hb hc
  refine ⟨_, w, fun t => ?_⟩
  have a := (ha.fee t).box
  have b := (hb.fee t).box
  refine ⟨filter_all _ => boxed_sandwich ¡a ¡b ¡((hc.fee t).box) _, ?_⟩
  have u := cover (y := (triad s side p q o i j (.inl k)).vertex t) (m t) a b
    (.of_forall (quantizes_triad s side p q o t i j (.inl k) (A t) (B t) (C t)))
  exact u

end Account
end

/-! ## Hypotheses and ordered models -/

variable [Fintype I] {a : Paint} {T U : Hy (FOp 3 I I)}

/-- Data for wave interactions with transfer. Null assumption:
order by order, or (when the same transfers apply) on summing. -/
structure Script (a : Paint) (s : Hy (Sys I X)) (d : Hy (Sys I Z))
    (T U : Hy (FOp 3 I I)) : Prop extends StageSet s, Frame a s d where
  null : Ev (NullQuadratic s .raw) ∨ (@T = @U ∧ Ev (NullQuadratic s .sym))
  left : Lane a s T
  right : Lane a s U
  atoms (t : Hy ℝ) :
    ∃ (x : Hy (FOp 3 I X.L)) (y : Hy (FOp 3 I X.U₀)),
      Via a T (-1) x (s.L.top t) ∧ Via a T 0 y (s.U₀.top t) ∧
        Ev (d.rawQ t =
          atom₂ x (s.U₀.op t) (s.q₀ t) (s.V₁.op t) +
          atom₂ x (s.U₁.op t) (s.q₁ t) (s.V₀.op t) +
          atom₂ y (s.U₀.op t) (s.q₂ t) (s.V₀.op t))
  via₀ (t : Hy ℝ) : Via a U 0 (s.U₀.op t) (s.U₀.top t)
  via₁ (t : Hy ℝ) : Via a U 1 (s.U₁.op t) (s.U₁.top t)
  lead₀ (t : Hy ℝ) : Lead a sharp 0 (s.V₀.op t) (homCut (s.V₀.top t))
  lead₁ (t : Hy ℝ) : Lead a sharp 1 (s.V₁.op t) (homCut (s.V₁.top t))

private theorem null_flip (s : Sys I X) (h : NullQuadratic s .raw) :
    NullQuadratic s .flip := by
  intro i j k t x u v
  have e : (fun ξ η => s.modal .flip (.inl i) (.inl j) (.inl k) t x ξ η (ξ + η) u v) =
      (fun ξ η => s.modal .raw (.inl j) (.inl i) (.inl k) t x η ξ (η + ξ) v u) := by
    funext ξ η
    rw [add_comm]
    simp only [Sys.modal, Sys.frozen]
  rw [e]
  intro _ ξ η n₁ n₂ n₃ e₁ e₂
  rw [add_comm ξ η] at n₃ e₁ e₂
  have g := h j i k t x v u η ξ n₂ n₁ n₃ e₂ e₁
  exact ⟨g.1, fun ξ' η' => g.2 η' ξ'⟩

variable [Freq] [Later] [a.Law] [QTAPI]

private theorem raw_model [VertexAPI] [Leak a] (h : Script a s d T U)
    {A B C : Hy (Division.Bind I)} (ha : Shiftable a T A)
    (hb : Shiftable a U B) (hc : Division.Sound C)
    (e : C.scale ≲[sharp] max A.scale B.scale) (t : Hy ℝ) :
    Model (shift T A) (shift U B) C (through A B C (d.rawQ t)) (s.frozen .raw t) := by
  obtain ⟨x, y, hx, hy, eqn⟩ := h.atoms t
  have m₀ := match_atom ha hb hc e h.q₀ t hx (h.via₀ t) (h.lead₁ t) .q₀
  have m₁ := match_atom ha hb hc e h.q₁ t hx (h.via₁ t) (h.lead₀ t) .q₁
  have m₂ := match_atom ha hb hc e h.q₂ t hy (h.via₀ t) (h.lead₀ t) .q₂
  apply ((m₀.add m₁).add m₂).congr
  · filter_upwards [eqn] with _ eqn
    simp only [eqn, map_add]
  · apply Ev.of_forall
    intro; funext z ξ η ζ u v
    simp only [atomSig, Pi.add_apply, Sys.frozen, Sys.frozenRaw, Sys.frozen₁,
      Sys.frozen₀, Matrix.mulVec_add, add_assoc]

/-! ## Binding ports -/

open Stat.Angular

variable {p q o : Hy ℝ} {A B C : Hy (FOp 3 I I)}
    {i j : X.Cluster} {k : Bool}

local notation "left" => inBind s N p A i
local notation "right" => inBind s N q B j
local notation "final" => outBind s N o C (Sum.inl k)

private theorem setup_in (h : Frame a s d) (v : Lane a s T)
    (hp : Focus p) (ha : Band 16 p A) :
    Input d p (genOp I capFreq 0 (gen s p i)) (fun t => (shift T (left t)).op) ∧
    ∀ t : Hy ℝ, Shiftable a T (left t) := by
  have π := Projecting.in_project h.toModes ha i
  have out : Ev (∀ t, OutSupp (ann 16 p) (left t).op) := by
    simp only [inBind, ← LinearMap.comp_assoc]
    exact (ha.post Wire.capPass).box.mono fun g _ => g.out.comp _
  exact ⟨h.shifted hp π out v,
    fun t => ⟨π.sound h.toModes hp t, v.toCable, out.mono (· t), v.proj i t⟩⟩

private theorem setup_out (h : Frame a s d) (hp : Focus o) (hc : Band 16 o C) :
    Output d o (genOp I capFreq 1 (gen s o (.inl k))) (fun t => (final t).op) ∧
    ∀ t : Hy ℝ, Division.Sound (final t) := by
  have π := Projecting.out_project h.toModes hc (.inl k)
  refine ⟨h.output hp π (gen_model h.toModes hp _ (.inr rfl)) ?_, π.sound h.toModes hp⟩
  exact fun t => π.box.mono fun g => (ann_fin (g t)).comp (boxed_gen ..)

/-! ## Combining the accounts -/

variable [VertexAPI] [Leak a] [ModalAPI]

local notation "binds" => (fun t => through (left t) (right t) (final t))

/-- Wave piece after splitting all three ports and choosing wave output. -/
theorem Script.piece (h : Script a s d @T @U) (g : DivCore p q o)
    (ha : Band 16 p A) (hb : Band 16 q B) (hc : Band 16 o C) :
    WavePiece d p q o (fun t =>
      sandwich (splitter s p i t) (splitter s q j t) (splitter s o (.inl k) t)
        (d.vertex N t A B C)) := by
  have w := good_working g
  obtain ⟨x, sx⟩ := setup_in (i := i) h.toFrame h.left w.fp ha
  obtain ⟨y, sy⟩ := setup_in (i := j) h.toFrame h.right w.fq hb
  obtain ⟨x', sx'⟩ := setup_in (i := i) h.toFrame h.right w.fp ha
  obtain ⟨y', sy'⟩ := setup_in (i := j) h.toFrame h.left w.fq hb
  obtain ⟨z, sz⟩ := setup_out (k := k) h.toFrame w.fo hc
  have a (t : Hy ℝ) := raw_model h (sx t) (sy t) (sz t) w.cap t
  have b (t : Hy ℝ) :
      Model (shift U (left t)) (shift T (right t)) (final t)
        (binds t (d.rawQ t).flip) (s.frozen .flip t) :=
    (raw_model h (sy' t) (sx' t) (sz t) w.swap.cap t).flip.congr
      (.of_forall (through_flip ..).symm)
      (.of_forall (by intro; funext; simp only [flipSig, Sys.frozen]))
  have bill : Account d p q o (fun t => (2:ℂ)⁻¹ • (binds t (d.rawQ t) + binds t (d.rawQ t).flip)) := by
    rcases h.null with n | ⟨rfl,n⟩
    · have u : Account d p q o (fun t => binds t (d.rawQ t)) :=
        Account.of_model h.toStageSet n g x y z a
      have v : Account d p q o (fun t => binds t (d.rawQ t).flip) :=
        Account.of_model h.toStageSet (n.mono (null_flip _)) g x' y' z b
      exact (u.add v).smul _
    · apply Account.of_model h.toStageSet n g x y z
      intro t
      exact (((a t).add (b t)).smul (2:ℂ)⁻¹).congr (.of_forall rfl)
        (.of_forall (by intro; funext x ξ η ζ u v; simp only [Pi.smul_apply, Pi.add_apply, Sys.frozen]))
  refine bill.realize ?_ ?_
  · exact fun t => filter_all _ => boxed_sandwich (splitter_boxed _ ¡(g.one_le_p) _ _)
      (splitter_boxed _ ¡(g.one_le_q) _ _) (splitter_boxed _ ¡(g.one_le_o) _ _) _
  · intro t
    filter_upwards [Freq.huge.one_lt] with _ hn
    change _ = (2:ℂ)⁻¹ • (binds t (d.rawQ t) + binds t (d.rawQ t).flip)
    rw [← map_add, ← map_smul, ← sym₂, ← Sys.Q]
    exact LinearMap.ext fun x => LinearMap.ext fun y => by
      rw [through_apply, fire_sandwich, Sys.fire_vertex _ hn.le, Sys.q_apply]
      rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex
