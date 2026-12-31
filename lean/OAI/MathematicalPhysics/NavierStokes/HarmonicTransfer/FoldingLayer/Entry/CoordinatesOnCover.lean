module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Layer
public import OAI.Analysis.AsymptoticField.OpenImage
public import OAI.Analysis.AsymptoticField.Patches
public import OAI.Analysis.AsymptoticField.JetScale


open OAI.Analysis.AsymptoticField SmoothRepresentative
open scoped StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

section
open Long

variable [Scale]

def uv : Plane →L[𝓡] Plane := u.prod v

def xy : Plane →L[𝓡] Plane :=
  (ContinuousLinearMap.fst ..).smulRight eu + (ContinuousLinearMap.snd ..).smulRight ev

theorem uv_apply (x) : uv x = (u x, v x) := rfl
theorem xy_apply (x) : xy x = x.1 • eu + x.2 • ev := rfl

@[simp] theorem xy_uv (x) : xy (uv x) = x := uv_split x

@[simp] theorem uv_xy (x) : uv (xy x) = x := by simp [uv_apply, xy_apply]

@[simp] theorem norm_uv (x) : ‖uv x‖ = ‖x‖ := by
  rw [← norm_rad (uv x), ← norm_rad x]
  rw [show rad (uv x) = rad x from congrArg csqrt (uv_sq x)]

@[simp] theorem norm_xy (x) : ‖xy x‖ = ‖x‖ := by rw [← norm_uv, uv_xy]

theorem jac_xy (x) : jac xy x = 1 := by simp [jac, xy_apply]

def Lattice (x : Plane) : Prop := Deck (xy x)

theorem lattice_zero : Lattice 0 := by simpa [Lattice] using deck_zero

theorem Lattice.add {x y} (hx : Lattice x) (hy : Lattice y) : Lattice (x + y) := by
  rw [Lattice, map_add]
  exact Deck.add hx hy

theorem Lattice.neg {x} (hx : Lattice x) : Lattice (-x) := by
  rw [Lattice, map_neg]
  exact Deck.neg hx

theorem lattice_uv {x} (hx : Deck x) : Lattice (uv x) := by rwa [Lattice, xy_uv]

theorem lattice_approx (x : Plane) : ∃ k, Lattice k ∧ ‖x - k‖ ≤ 1 := by
  obtain ⟨k, hk, h⟩ := deck_reduce (xy x)
  refine ⟨_, lattice_uv hk, ?_⟩
  rw [← norm_xy, map_sub, xy_uv]
  simpa only [norm_cmag, norm_div, norm_one, norm_ofNat_col, div_one] using
    norm_mono (cmag_nonneg _) h

@[ext]
structure Shift where
  s : 𝓡
  sign : s = 1 ∨ s = -1
  k : Plane
  lattice : Lattice k

namespace Shift
variable (d e : Shift)

@[simp] theorem mul_s : d.s * d.s = 1 := by rcases d.sign with h | h <;> simp [h]

@[simp] theorem norm_s : ‖d.s‖ = 1 := by rcases d.sign with h | h <;> simp [h]

theorem ne : d.s ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem smul_lattice {x} (hx : Lattice x) : Lattice (d.s • x) := by
  rcases d.sign with h | h
  · simpa [h]
  · simpa [h] using hx.neg

def shift {k} (hk : Lattice k) : Shift := ⟨1, Or.inl rfl, k, hk⟩
def refl : Shift := ⟨-1, Or.inr rfl, 0, lattice_zero⟩

instance : One Shift := ⟨shift lattice_zero⟩
instance : Mul Shift where
  mul d e := ⟨d.s * e.s, by
    rcases d.sign with h | h <;> rcases e.sign with g | g <;> simp [h, g],
    _, (d.smul_lattice e.lattice).add d.lattice⟩
instance : Inv Shift := ⟨fun d => ⟨_, d.sign, _, (d.smul_lattice d.lattice).neg⟩⟩

@[simp] theorem s_one : s 1 = 1 := rfl
@[simp] theorem k_one : k 1 = 0 := rfl
@[simp] theorem s_mul : (d * e).s = d.s * e.s := rfl
theorem k_mul : (d * e).k = d.s • e.k + d.k := rfl
@[simp] theorem s_inv : d⁻¹.s = d.s := rfl
theorem k_inv : d⁻¹.k = -(d.s • d.k) := rfl

instance : Group Shift where
  one_mul _ := Shift.ext (by simp) (by simp [k_mul])
  mul_one _ := Shift.ext (by simp) (by simp [k_mul])
  mul_assoc _ _ _ := Shift.ext (by simp [mul_assoc])
    (by simp [k_mul, smul_add, smul_smul, add_assoc])
  inv_mul_cancel _ := Shift.ext (by simp) (by simp [k_mul, k_inv])

def act (x : Plane) := d.s • x + d.k

variable (x y : Plane)

@[simp] theorem one_act : (1 : Shift).act x = x := by simp [act]

theorem mul_act : (d * e).act x = d.act (e.act x) := by
  simp [act, k_mul, smul_add, smul_smul, add_assoc]

@[simp] theorem inv_act : d⁻¹.act (d.act x) = x := by rw [← mul_act, inv_mul_cancel, one_act]

@[simp] theorem act_inv : d.act (d⁻¹.act x) = x := by rw [← mul_act, mul_inv_cancel, one_act]

@[simp] theorem s_shift {k} (hk : Lattice k) : (shift hk).s = 1 := rfl
@[simp] theorem s_refl : refl.s = -1 := rfl
@[simp] theorem shift_act {k} (hk : Lattice k) : (shift hk).act x = x + k := by simp [act, shift]
@[simp] theorem refl_act : refl.act x = -x := by simp [act, refl]

theorem act_add : d.act (x + y) = d.act x + d.s • y := by simp [act, add_right_comm]

theorem act_sub : d.act x - d.act y = d.s • (x - y) := by simp [act, smul_sub]

@[simp] theorem norm_act_sub : ‖d.act x - d.act y‖ = ‖x - y‖ := by simp [act_sub, norm_smul]

theorem reg : Regular d.act := by unfold act; fun_prop

theorem deriv (v) : fderiv 𝓡 d.act x v = d.s • v := by
  have h := (((hasFDerivAt_id (𝕜 := 𝓡) x).const_smul d.s).add_const d.k).fderiv
  exact DFunLike.congr_fun h v

end Shift

def Fixed {Y : Type} (f : Plane → Y) : Prop := ∀ (d : Shift) x, f (d.act x) = f x

def Signed {Y : Type} [SMul 𝓡 Y] (f : Plane → Y) : Prop :=
  ∀ (d : Shift) x, f (d.act x) = d.s • f x

def Repeats {Y : Type} (f : Plane → Y) : Prop :=
  ∀ x, ∀ k, Lattice k → f (x + k) = f x

def saturate (s : Set Plane) : Set Plane := {y | ∃ d : Shift, ∃ x ∈ s, d.act x = y}

theorem mem_saturate {s : Set Plane} {x} (hx : x ∈ s) : x ∈ saturate s :=
  ⟨1, x, hx, Shift.one_act _⟩

theorem Shift.act_mem {s : Set Plane} {x} (d : Shift) (hx : x ∈ saturate s) :
    d.act x ∈ saturate s := by
  rcases hx with ⟨e, x, hx, rfl⟩
  exact ⟨d * e, x, hx, d.mul_act ..⟩

/-! ### Saturation preserves regularity

We need to extend from a patch to its saturation, given deck
symmetry of the function being descended. To just glue the
patches could lose near internality (an unbounded family of patches).
Instead realize this union as a slice of a regular open image, by adding
variables for a code of the desired lattice shift and translating both
the point (by that shift) and the code (back to a reference value).
Use regular descent along this padded map.
-/

private theorem integers : CSet (cInt : Set 𝓡) := by
  refine ⟨fun _ => range Int.cast, ?_⟩
  ext x
  constructor
  · rintro ⟨I, h⟩
    exact ⟨_, Eventually.of_forall fun _ => mem_range_self _, h⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨fun i => ⌊u i⌋, h.congr ?_⟩
    filter_upwards [hu] with i hi
    rcases hi with ⟨k, hk⟩
    rw [← hk, Int.floor_intCast]

theorem deck_cset : CSet {x | Deck x} := integers.prod integers

namespace Pad

private abbrev off := (cInt : Set 𝓡)ᶜ
private abbrev pair := off ×ˢ off

private theorem off_open : OpenRep off := integers.openRep_compl

private theorem floor_reg : RegularOn cfloor off :=
  RegularOn.id.floor_comp RegularOn.id.snd off_open.isOpen isOpen_univ (subset_univ _)
    (fun _ hx h => (hx h).elim)

private theorem floor_eq {x} (hx : x ∈ off) : ∀ᶠ y in 𝓝 x, cfloor y = cfloor x :=
  eventually_floor_comp (g := Prod.snd) continuousAt_id fun h => (hx h).elim

private theorem ticket {x : 𝓡} (hx : x ∈ cInt) :
    x + 1 / 2 ∈ off ∧ cfloor (x + 1 / 2) = x := by
  have h₁ : x < x + 1 / 2 := lt_add_of_pos_right _ (by norm_num)
  have h := cfloor_eq_of_Ico hx ⟨h₁.le, by gcongr; norm_num⟩
  exact ⟨fun hn => h₁.ne (h.symm.trans (cfloor_eq_self hn)), h⟩

private abbrev dom (s : Set Plane) := (s ∪ (fun x => -x) ⁻¹' s) ×ˢ pair

private def code (p : Plane) : Plane := (cfloor p.1, cfloor p.2)

private def pad (q : Plane × Plane) :=
  q + (uv (code q.2), -code q.2)

private theorem shift_code (p) : Lattice (uv (code p)) :=
  lattice_uv ⟨cfloor_mem _, cfloor_mem _⟩

variable {s : Set Plane}

private theorem open_neg (hs : OpenRep s) : OpenRep ((fun x => -x) ⁻¹' s) :=
  hs.preimage NearlyInternalOn.id.neg

private theorem dom_open (hs : OpenRep s) : OpenRep (dom s) :=
  (hs.union (open_neg hs)).prod (off_open.prod off_open)

private theorem reg : RegularOn pad (dom s) := by
  have h : RegularOn (fun q => code q.2) (dom s) :=
    (floor_reg.comp RegularOn.id.snd.fst (fun _ h => h.2.1)).prod
    (floor_reg.comp RegularOn.id.snd.snd (fun _ h => h.2.2))
  exact RegularOn.id.add ((h.clm uv).prod h.neg)

private theorem bij : ∀ q ∈ dom s, Function.Bijective (fderiv 𝓡 pad q) := by
  intro q hq
  have h : pad =ᶠ[𝓝 q] (fun w => w + (uv (code q.2), -code q.2)) := by
    filter_upwards [continuousAt_id.snd.fst.eventually (floor_eq hq.2.1),
      continuousAt_id.snd.snd.eventually (floor_eq hq.2.2)] with w h₁ h₂
    unfold pad code
    simp only [id] at h₁ h₂
    rw [h₁, h₂]
  rw [h.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  exact Function.bijective_id

private abbrev read (x : Plane) := (x, ((1 / 2, 1 / 2) : Plane))

private theorem sat_eq :
    saturate s = read ⁻¹' (pad '' dom s) := by
  ext x
  constructor
  · rintro ⟨d, y, hy, rfl⟩
    let k := xy d.k
    have hk : Deck k := d.lattice
    obtain ⟨h₁, h₂⟩ := ticket hk.1
    obtain ⟨h₃, h₄⟩ := ticket hk.2
    refine ⟨(d.s • y, k + (1 / 2, 1 / 2)), ⟨?_, h₁, h₃⟩, ?_⟩
    · rcases d.sign with h | h
      · exact Or.inl (by simpa [h])
      · exact Or.inr (by simpa [h])
    · have hc : code (k + (1 / 2, 1 / 2)) = k := Prod.ext h₂ h₄
      simp only [pad, hc]
      refine Prod.ext ?_ ?_
      · simp [k, Shift.act]
      · exact add_neg_cancel_comm ..
  · rintro ⟨⟨y, p⟩, ⟨hy, -⟩, h⟩
    have he : y + uv (code p) = x := congrArg Prod.fst h
    rw [← he, ← Shift.shift_act y (shift_code p)]
    apply Shift.act_mem
    rcases hy with h | h
    · exact mem_saturate h
    · exact ⟨.refl, -y, h, by simp⟩

end Pad
open Pad

theorem open_saturate {s : Set Plane} (hs : OpenRep s) : OpenRep (saturate s) := by
  rw [sat_eq]
  exact (OpenRep.image_of_reg (dom_open hs) reg bij).preimage
    (NearlyInternalOn.id.prod (NearlyInternalOn.const _))

variable {Y : Type}

theorem Fixed.repeats {f : Plane → Y} (hf : Fixed f) : Repeats f :=
  fun x _ hk => by simpa using hf (.shift hk) x

theorem Signed.repeats [AddCommMonoid Y] [Module 𝓡 Y] {f : Plane → Y} (hf : Signed f) :
    Repeats f :=
  fun x _ hk => by simpa using hf (.shift hk) x

variable {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {f : Plane → Y} {s : Set Plane}

theorem Repeats.extend (hf : Repeats f)
    (hs : OpenRep s) (hr : RegularOn f s) (hn : RegularOn (fun x => f (-x)) s) :
    RegularOn f (saturate s) := by
  have hneg : RegularOn f ((fun x => -x) ⁻¹' s) := by
    refine (hn.comp RegularOn.id.neg (fun _ hx => hx)).congr ?_
    intro x _
    exact (congrArg f (neg_neg x)).symm
  have hp : RegularOn (fun q => f q.1) (pad '' dom s) := by
    refine reg.descend ?_ (dom_open hs) bij
    refine ((hr.union hneg hs (open_neg hs)).comp RegularOn.id.fst
      (fun _ h => h.1)).congr ?_
    exact fun q _ => hf _ _ (shift_code q.2)
  rw [sat_eq]
  exact hp.comp (f := read) (RegularOn.id.prod (RegularOn.const _)) (fun _ h => h)

theorem Fixed.extend (hf : Fixed f)
    (hs : OpenRep s) (hr : RegularOn f s) : RegularOn f (saturate s) :=
  hf.repeats.extend hs hr (hr.congr fun x _ => by simpa using hf .refl x)

theorem Signed.extend (hf : Signed f)
    (hs : OpenRep s) (hr : RegularOn f s) : RegularOn f (saturate s) :=
  hf.repeats.extend hs hr (hr.neg.congr fun x _ => by simpa using hf .refl x)

end

/-! ## Calculus toolkit -/

/-- Convenient cap normalization. -/
abbrev costs {X : Type} [Norm X] (A : ℝ) := {x : X | ‖x‖ ≤ A}

variable [Scale]

/-! ### Costs in jet maps -/

section
variable {X : Type} [NormedAddCommGroup X]

section

omit [Scale]

theorem unit_zero : (0 : X) ∈ costs 1 := by simp [costs]

theorem cost_add [IsUltrametricDist X] {a} :
    ∀ x ∈ (costs a : Set X), ∀ y ∈ (costs a : Set X), x + y ∈ costs a :=
  fun _ hx _ hy => um_add hx hy

theorem cost_sub [IsUltrametricDist X] {a} :
    ∀ x ∈ (costs a : Set X), ∀ y ∈ (costs a : Set X), x - y ∈ costs a :=
  fun _ hx _ hy => um_sub hx hy

end

theorem cost_plane (a : ℝ) : (costs a : Set Plane) = costs a ×ˢ costs a := by
  ext
  simp [costs, Prod.norm_def]

variable {X₀ : ℕ → Type} [Model X X₀] [NormedSpace 𝓡 X]
variable {x : X}

theorem unit_id : PositiveOrderJetBound (costs 1) (fun x => x) x (costs 1) :=
  .id_box _ zero_le_one

end

theorem unit_pair (p : Plane) : PositiveOrderJetBound (costs 1)
    (fun p => p) p (costs 1 ×ˢ costs 1) := by
  rw [← cost_plane]; exact unit_id

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem regular_deriv {f : 𝓡 → Y} (hf : Regular f) : Regular (deriv f) := by
  rw [deriv_as_dirDerivWithin]
  exact hf.cd uniqueDiffOn_univ 1

theorem cost_deriv {f : 𝓡 → Y} {x A} (hf : PositiveOrderJetBound (costs 1) f x (costs A)) :
    JetBound (costs 1) (deriv f) x A := by
  rw [deriv_as_dirDerivWithin]
  exact hf.cjet_dirDerivWithin (by simp [costs])

end

/-! ### Linear algebra -/

abbrev dx : Plane := (1, 0)
abbrev dy : Plane := (0, 1)

@[simp] theorem norm_dx : ‖dx‖ = 1 := by simp [dx, Prod.norm_def]
@[simp] theorem norm_dy : ‖dy‖ = 1 := by simp [dy, Prod.norm_def]

theorem iso_of_jac {f : Plane → Plane} {x} (hf : JetBound (costs 1) f x 1)
    (hj : ‖jac f x‖ = 1) (v : Plane) : ‖dirDerivWithin univ v f x‖ = ‖v‖ := by
  have hb w : ‖fderiv 𝓡 f x w‖ ≤ ‖w‖ := by
    simpa [dirDerivWithin_univ] using (hf.map.dirDerivWithin_ball zero_lt_one w).norm
  rw [dirDerivWithin_univ]
  apply (hb v).antisymm
  have hw (w) (h : ‖w‖ ≤ 1) : ‖wedge v w‖ ≤ ‖fderiv 𝓡 f x v‖ := by
    have e := norm_wedge_le (fderiv 𝓡 f x v) (fderiv 𝓡 f x w)
    rw [wedge_fderiv, norm_mul, hj, one_mul] at e
    exact e.trans (mul_le_of_le_one_right (norm_nonneg _) ((hb w).trans h))
  rw [Prod.norm_def]
  exact max_le (by simpa [wedge, dy] using hw dy norm_dy.le)
    (by simpa [wedge, dx] using hw dx norm_dx.le)

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem split (v : Plane) : v.1 • dx + v.2 • dy = v := by simp [dx, dy]

theorem dirDerivWithin_split (f : Plane → Y) (v p) :
    dirDerivWithin univ v f p = v.1 • dirDerivWithin univ dx f p +
      v.2 • dirDerivWithin univ dy f p := by
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir, split]

end

/-! ## Horizontal action -/
namespace Shift
variable (d : Shift)

def fst (u : 𝓡) := d.s * u + d.k.1

theorem fst_act (p) : (d.act p).1 = d.fst p.1 := rfl

@[simp] theorem fst_inv (u) : d.fst (d⁻¹.fst u) = u :=
  congrArg Prod.fst (d.act_inv (u, 0))

@[simp] theorem inv_fst (u) : d⁻¹.fst (d.fst u) = u :=
  congrArg Prod.fst (d.inv_act (u, 0))

theorem fst_regular : Regular d.fst := by unfold fst; fun_prop

theorem fst_jet (u) : PositiveOrderJetBound (costs 1) d.fst u (costs 1) :=
  (unit_id.const_smul d.s (fun _ h => by simpa [costs])).add_const _

theorem deriv_fst (u) : HasDerivAt d.fst d.s u := by
  unfold fst
  simpa only [mul_one] using ((hasDerivAt_id' u).const_mul d.s).add_const d.k.1

theorem jet (p) : PositiveOrderJetBound (costs 1) d.act p (costs 1) :=
  (unit_id.const_smul d.s (fun _ h => by simpa [costs, norm_smul])).add_const _

end Shift

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
