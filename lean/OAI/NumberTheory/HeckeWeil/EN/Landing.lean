module
public import OAI.NumberTheory.HeckeWeil.EN.Launch
public import OAI.NumberTheory.HeckeWeil.EN.CorePith
public import OAI.NumberTheory.HeckeWeil.AR.Height
public import OAI.NumberTheory.HeckeWeil.G.Beam

/-!
# Height and specialization on a Gaussian core

Start with anchored stage and its Gaussian upgrade. On the upgrade restrict
to fitting cores: generic and local state geometries `X` and `Y v`. We show that
solar maps and height restrict; `LandSys` will finish the system laws.
We also check external optimizer closure.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open AR G

variable {s : Scale} {P : Type} {ν : P → ℝ} {T : Stage ν} {U : Upgrade T}
variable {A B : Reg s}

lemma respects_shift {H H' : Geo s} {f : H A → H' A} (l : ∀ t, f (anchor t) = anchor t)
    (d : ∀ x y, dist (f x) (f y) ≤ dist x y) (x : H A) (t : ℝ) :
    f (shift x t) = shift (f x) t := by
  have e (x : H A) : len (f x) = len x := by
    symm
    apply sub_eq_zero.mp
    apply slope_zero (b := (dist x 0 ^ 2 - dist (f x) 0 ^ 2) / 2)
    intro u
    have h := pow_le_pow_left₀ dist_nonneg (d x (anchor u)) 2
    rw [l, anchor, anchor, dist_sq_shift_right, dist_sq_shift_right,
      H.rate_eq, H'.rate_eq, len_zero, len_zero] at h
    linarith
  have h := pow_le_pow_left₀ dist_nonneg (d (shift x t) x) 2
  rw [dist_sq_shift, H.rate_eq, dist_self] at h
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_shift_right, e, e, len_shift, H.rate_eq, H'.rate_eq]
  linarith

lemma fits_R {r : Recode (frame s) T.F} {D : Anchors T.X r 1}
    {v : P} {E : Anchors (T.Y v) r 1} (e : ∀ t, T.R v (D.line A t) = E.line A t)
    {x} (hx : D.Fits (A := A) x) : E.Fits (T.R v x) :=
  ⟨(T.center_R ..).mpr hx.center, (lineOf D A).fits_of_le (lineOf E A)
    (fun t => by simpa only [lineOf, e] using (T.solar v).dist_le x (D.line A t)) hx.defect⟩

lemma fits_dil {r : Recode (frame s) T.F} {D : Anchors T.X r 1}
    {x : T.X (r A)} (hx : D.Fits x) (t : ℝ) : D.Fits (dil t x) := by
  rcases le_total t 0 with h | h
  · rw [dil_nonpos h]; exact D.fits_zero
  exact ⟨hx.center.dil t, fun _ => by
    rw [pair_dil_left h, pair_dil_left h, ← mul_add, hx.defect, mul_zero]⟩

/-- Input of the landing construction: anchors for the stage being upgraded. -/
structure Landing (s : Scale) (U : Upgrade T) where
  /-- Recoding into the initial stage. -/
  r : Recode (frame s) T.F
  /-- Generic anchors. -/
  gen : Anchors T.X r 1
  /-- Local anchors. -/
  loc (v : P) : Anchors (T.Y v) r 1
  agree (v) (A : Reg s) (t) : T.R v (gen.line A t) = (loc v).line A t
  free (A : Reg s) (t) : T.h (gen.line A t) = 0

namespace Landing

variable (L : Landing s U)

/-- Recoding into the upgraded stage. -/
abbrev j := L.r.trans U.step.r

/-- Upgraded generic anchors. -/
abbrev dx := push L.gen U.step.gen

/-- Upgraded local anchors. -/
abbrev dy (v) := push (L.loc v) (U.step.loc v)

/-- Generic fitting core. -/
def xx : Pith L.dx := corePith L.gen U.X

/-- Local fitting core. -/
def yy (v) : Pith (L.dy v) := corePith (L.loc v) (U.Y v)

/-- Generic geometry of fitting core. -/
abbrev X := L.xx.geo

/-- Local geometry of fitting core. -/
abbrev Y (v) := (L.yy v).geo

/-- Generic tail actions. -/
abbrev tail : Tail L.X := coreTail L.gen U.X

/-- Local tail actions. -/
abbrev tailY (v) : Tail (L.Y v) := coreTail (L.loc v) (U.Y v)

/-- Flips on recoded registers. -/
abbrev flips : Flips L.j := flipOf L.r U.flips

lemma line_agree (v A t) : U.T.R v (L.dx.line A t) = (L.dy v).line A t :=
  (U.step.solar v (L.gen.center ..)).symm.trans (congrArg _ (L.agree v A t))

lemma line_free (A t) : U.T.h (L.dx.line A t) = 0 :=
  le_antisymm ((U.step.height (L.gen.center ..)).trans (L.free ..).le) (U.T.arith.nonneg _)

instance : Conical L.xx.geo where
  scale t x := L.xx.pack _ ⟨U.cone (L.xx.mem x).1 t, fits_dil (T := U.T) (L.xx.fits (L.xx.mem x)) t⟩
  nonpos ht _ := L.xx.ext (dil_nonpos ht _)
  one _ := L.xx.ext (dil_one _)
  mul ht hr _ := L.xx.ext (dil_mul ht hr _)
  dist_scale ht x y := dist_dil ht (L.xx.val x) (L.xx.val y)
  radial ht hr x := dist_dil_self ht hr (L.xx.val x)

@[simp] lemma val_dil (t : ℝ) (x : L.X A) : L.xx.val (dil t x) = dil t (L.xx.val x) := rfl

/-- Solar map restricted to fitting core. -/
def R (v) (x : L.X A) : L.Y v A :=
  (L.yy v).pack (U.T.R v (L.xx.val x)) ⟨U.solar v (L.xx.mem x).1,
    fits_R (L.line_agree v A) (L.xx.fits (L.xx.mem x))⟩

@[simp] lemma val_R (v) (x : L.X A) :
    (L.yy v).val (L.R v x) = U.T.R v (L.xx.val x) := rfl

lemma R_anchor (v t) : L.R v (anchor t : L.X A) = anchor t :=
  (L.yy v).ext (by rw [val_R, Pith.val_anchor, L.line_agree, Pith.val_anchor])

lemma solar (A v) : AxialSolar (L.R (A := A) v) where
  dist_le x y := (U.T.solar v).dist_le (L.xx.val x) (L.xx.val y)
  size x := U.T.size_R v (L.xx.val x)
  shift := respects_shift (L.R_anchor v)
    (fun x y => (U.T.solar v).dist_le (L.xx.val x) (L.xx.val y))

/-- Restricted solar map as a morphism. -/
def mor (v) : Mor L.X (L.Y v) where
  apply := L.R v
  dist_le _ := (L.solar _ v).dist_le
  size _ := (L.solar _ v).size
  shift _ := (L.solar _ v).shift
  act _ _ g _ := (L.yy v).ext (U.T.R_act v (L.j.map g.up) _)
  tensor _ _ x y := (L.yy v).ext (by
    rw [val_R, Pith.val_ten, Pith.val_ten, val_R, val_R, U.T.R_act, U.T.R_ten])

/-- Height restricted to fitting core. -/
abbrev h (x : L.X A) := U.T.h (L.xx.val x)

lemma h_anchor (t) : L.h (anchor t : L.X A) = 0 := by rw [h, Pith.val_anchor, L.line_free]

lemma h_act (g : Gate A B) (x : L.X A) : L.h (g.act x) = L.h x :=
  U.T.isHeight.h_act (L.j.map g.up) _

lemma h_ten (x : L.X A) (y : L.X B) : L.h (x ⊗ₑ y) = L.h x + L.h y :=
  (U.T.isHeight.h_act ..).trans (U.T.isHeight.h_ten ..)

lemma reward_val (w : P → ℝ) (V : Finset P) (z : ∀ v, L.Y v A) (f x : L.X A) :
    reward w U.T.R V (fun v => (L.yy v).val (z v)) (L.xx.val f) (L.xx.val x) =
      reward w L.R V z f x := rfl

lemma good (A) : GoodHeight ν L.R (L.h (A := A)) where
  weights v := (U.T.pos v).le
  solar := L.solar A
  nonneg x := U.T.arith.nonneg (L.xx.val x)
  anchor := L.h_anchor
  homog _ ht x := U.T.arith.homog ht (L.xx.val x)
  lsc := U.T.arith.lsc.comp L.xx.iso.continuous
  aug_convex V z x y t := by
    have h := U.T.arith.aug_convex V (fun v => (L.yy v).val (z v)) (L.xx.val x) (L.xx.val y) t
    rw [← L.xx.iso.map_chord] at h
    exact h

lemma val_part (n) (x : L.X (A ×ₑ B)) :
    L.xx.val (L.tail.part n x) = L.flips.part n A B ▷ᵍ L.xx.val x := rfl

lemma val_partY (v n) (x : L.Y v (A ×ₑ B)) :
    (L.yy v).val ((L.tailY v).part n x) = L.flips.part n A B ▷ᵍ (L.yy v).val x := rfl

/-- Optimization in the **ambient** geometry stays in the fitted region. -/
lemma optim (w : P → ℝ) (hw : 0 ≤ w) (hw' : w ≤ ν)
    (V : Finset P) (z : ∀ v, L.Y v A) (p : L.X A) :
    ∃ x : L.X A, IsHN (aug w U.T.R U.T.h V
      (fun v => (L.yy v).val (z v)) (L.xx.val p)) (L.xx.val x) := by
  let q := hn (aug w U.T.R U.T.h V (fun v => (L.yy v).val (z v)) (L.xx.val p))
  have g := (L.good A).restrict hw hw'
  have h := (U.T.arith (A := L.j A)).toGoodHeight.restrict hw hw'
  have m := U.optim _ w hw hw' V _ (fun v => ((L.yy v).mem (z v)).1) _ (L.xx.mem p).1
  refine ⟨L.xx.pack q ⟨m, U.X.center m, fun t => ?_⟩, (h.aug_cost ..).isHN⟩
  -- Fits since support at anchors gives a linear lower bound for the pairing.
  have b (t) : t * (len p + ∑ v ∈ V, w v * len (z v)) ≤ pair q (L.dx.line A t) := by
    rw [pair_comm]
    have i := h.aug_support V (fun v => (L.yy v).val (z v)) (L.xx.val p) (L.xx.val (anchor t))
    rwa [reward_val, Pith.val_anchor, L.line_free, ← WithTop.coe_zero, WithTop.coe_le_coe,
      sub_nonpos, anchor, g.reward_shift_left, reward_zero w g.isSolar, zero_add] at i
  exact le_antisymm ((lineOf L.dx A).pair_nonpos q t) (by linarith [b t, b (-t)])

end Landing

end OAI.NumberTheory.HeckeWeil.Ent.Extract
