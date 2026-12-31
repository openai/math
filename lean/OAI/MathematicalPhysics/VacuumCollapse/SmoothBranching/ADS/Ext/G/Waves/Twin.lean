module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Splitting into real and imaginary parts

The Deck operators on fields with real backgrounds are complexifications
of the corresponding operators over K.
See `linEinstein_twin`, `Aug_twin`, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves

set_option autoImplicit false

@[expose] public section

noncomputable section

open EE.Spot Cal ZoomCalc Filter
open Tint (pack re im wash)
open scoped Matrix

variable [Zoom]

/-- Real matrices -/
abbrev RM := Matrix (Fin 4) (Fin 4) K

def rsym (a : RM) : RM :=
  (EE.half : K) • (a + aᵀ)

def rslice (T : X) (a : RM) : X :=
  T ᵥ* a

section

variable (g : X → RM) (T : X → X)

def rjump (v : X → X) (x : X) : RM :=
  EE.sym (g x *ᵥ T x) (v x)

def rAug (w : X → RM × X) (x : X) : RM × X :=
  let h := fun y => rsym (w y).1
  (linEinstein (-3) g h x + ((w x).1 - h x) + rjump g T (fun y => (w y).2) x,
    rslice (T x) (h x))

def rRack (v : X → X) : X → X :=
  divCov g (rjump g T v)

def rAxle (v : X → X) (x : X) : X :=
  rslice (T x) (deform g v x)

end

/-! ## Symmetric data -/

lemma rsym_isSymm (a : RM) : (rsym a).IsSymm := by
  rw [Matrix.IsSymm, rsym, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]

lemma rsym_eq {a : RM} (ha : a.IsSymm) : rsym a = a := by
  rw [rsym, ha.eq, ← two_smul K, smul_smul, EE.half_mul_two, one_smul]

lemma rjump_isSymm (g : X → RM) (T v : X → X) (x : X) :
    (rjump g T v x).IsSymm := by
  ext i j
  simp only [rjump, EE.sym, Matrix.transpose_apply, Matrix.of_apply]
  ring

section

variable [Cal.ZoomTheory]
variable {x : X} {g : X → RM} {w : X → RM × X}

lemma rsym_nice (hg : niceM g x) : niceM (fun y => rsym (g y)) x :=
  (hg.add hg.transpose).smul (nice_const _)

lemma rAug_isSymm (hg : IsSymmAt g x) (T : X → X) (hw : niceM (fun y => (w y).1) x) :
    (rAug g T w x).1.IsSymm ↔ (w x).1.IsSymm := by
  let h := fun y => rsym (w y).1
  have hs : IsSymmAt h x :=
    ⟨rsym_nice hw, Eventually.of_forall fun _ => rsym_isSymm _⟩
  have ha : ((rAug g T w x).1 - (w x).1).IsSymm := by
    simp only [rAug]
    rw [add_sub_right_comm, add_sub_assoc, sub_right_comm _ _ (w x).1,
      sub_self, zero_sub]
    exact ((hg.linEinstein_isSymm _ hs).add (rsym_isSymm _).neg).add (rjump_isSymm ..)
  exact ⟨fun e => by simpa using e.sub ha, fun e => by simpa using ha.add e⟩

lemma rAug_of_sym (hw : IsSymmAt (fun y => (w y).1) x) (g : X → RM) (T : X → X) :
    rAug g T w x =
      (linEinstein (-3) g (fun y => (w y).1) x + rjump g T (fun y => (w y).2) x,
        rslice (T x) (w x).1) := by
  have e : (fun y => (w y).1) =ᶠ[hood x] fun y => rsym (w y).1 :=
    hw.eventually_isSymm.mono fun _ hy => (rsym_eq hy).symm
  simp only [rAug, rsym_eq hw.isSymm, sub_self, add_zero]
  rw [(linEinstein_linear _ _).congr hw.nice e]

end

/-! ## Real fields in KC -/

lemma washK (a : K) : wash a = (a : KC) := by
  change KC.mk a 0 = a
  ext <;> simp

lemma washV (a : X) : wash a = (fun i => (a i : KC)) :=
  funext fun _ => washK _

lemma washM (a : RM) : wash a = a.map (algebraMap K KC) :=
  Matrix.ext fun _ _ => washK _

lemma wash_inv (a : RM) : wash a⁻¹ = (wash a)⁻¹ := by
  let f := algebraMap K KC
  rw [washM, washM]
  change a⁻¹.map f = (f.mapMatrix a)⁻¹
  rw [Matrix.inv_def, Matrix.inv_def,
      Matrix.map_smulₛₗ _ f _ (map_mul f _),
      Ring.inverse_eq_inv, Ring.inverse_eq_inv, map_inv₀, RingHom.map_det,
      ← RingHom.map_adjugate]
  rfl

section
variable [Cal.ZoomTheory] {x : X} {g : X → RM} (hg : niceM g x)
include hg

lemma nice_washM : niceM (wash g) x := by
  change niceM (fun y => wash (g y)) x
  simp only [washM]
  exact fun i j => nice_map (hg i j)

lemma dm_wash : dm (wash g) x = wash (dm g x) := by
  change dm (fun y => wash (g y)) x = fun i => wash (dm g x i)
  simp only [washM]
  exact funext fun i => Matrix.ext fun j k => D_map (hg j k) i

lemma ddm_wash : ddm (wash g) x = wash (ddm g x) := by
  funext i j
  unfold ddm
  rw [dm_congr (nice_dm (nice_washM hg) j)
    (g := wash (fun y => dm g y j)) (hg.eventually.mono fun _ hy => congrFun (dm_wash hy) j),
    dm_wash (nice_dm hg j)]
  rfl

lemma christ_wash (i j k : Fin 4) : christ (wash g) x i j k = christ g x i j k := by
  rw [christ, christ, dm_wash hg, show (wash g) x = wash (g x) from rfl, ← wash_inv]
  symm
  apply (EE.Rel.graph (algebraMap K KC)).christ (p := 0) (q := 0)
  · exact fun _ _ => (washK _).symm
  · exact fun _ _ _ => (washK _).symm

lemma linEinstein_wash {h : X → RM} (hh : niceM h x) :
    linEinstein (-3) (wash g) (wash h) x = wash (linEinstein (-3) g h x) := by
  rw [washM (linEinstein (-3) g h x)]
  rw [linEinstein, linEinstein, dm_wash hg, ddm_wash hg, dm_wash hh, ddm_wash hh,
      show (wash g) x = wash (g x) from rfl, ← wash_inv]
  symm
  refine Matrix.ext ?_
  apply (EE.Rel.graph (algebraMap K KC)).linEinstein (p := 0)
  · show (algebraMap K KC) (-3) = -3
    rw [map_neg, map_ofNat]
  all_goals (repeat' intro); exact (washK _).symm

lemma divCov_wash {h : X → RM} (hh : niceM h x) :
    divCov (wash g) (wash h) x = wash (divCov g h x) := by
  rw [washV, divCov, divCov, dm_wash hh, show (wash g) x = wash (g x) from rfl, ← wash_inv]
  symm
  refine funext ?_
  apply (EE.Rel.graph (algebraMap K KC)).divCov (p := 0) (q := 0) (r := 0)
  · exact fun _ _ => (washK _).symm
  · exact fun _ _ _ => (christ_wash hg ..).symm
  · exact fun _ _ => (washK _).symm
  · exact fun _ _ _ => (washK _).symm

end

/-! ## Splitting -/

lemma twin_pack
    {Z A : Type} [Hue A Z] [Tint Z A] [AddCommGroup A] [Module K A]
    [Add Z] [SMul KC Z] [Tint.Plus Z A] [Tint.Turns Z A] (a b : A) :
    (pack a b : Z) = wash a + KC.I • wash b := by
  apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul]

variable {x : X}

section

variable [Cal.ZoomTheory] {h : X → M} {g : X → RM}

private lemma splitM
    {Z A : Type} [Hue A Z] [Tint Z A] [AddCommGroup A] [Module K A]
    [AddCommGroup Z] [Module KC Z] [Tint.Plus Z A] [Tint.Turns Z A]
    (hh : niceM h x) {L : (X → M) → X → Z} (hL : LocalLinear L) {R : (X → RM) → A}
    (e : ∀ {a}, niceM a x → L (wash a) x = wash (R a)) :
    L h x = pack (R (re h)) (R (im h)) := by
  have a : niceM (re h) x := fun i j => (nice_zoom.mp (hh i j)).linear KC.reₗ
  have b : niceM (im h) x := fun i j => (nice_zoom.mp (hh i j)).linear KC.imₗ
  have t : h = (fun y => wash (re h) y + KC.I • wash (im h) y) :=
    (Tint.pack_both h).symm.trans (twin_pack _ _)
  conv_lhs => rw [t]
  rw [hL.add (nice_washM a) ((nice_washM b).smul (nice_const _)),
    hL.smul _ (nice_washM b), e a, e b, twin_pack]

lemma linEinstein_twin (hg : niceM g x) (hh : niceM h x) :
    linEinstein (-3) (wash g) h x =
      pack (linEinstein (-3) g (re h) x) (linEinstein (-3) g (im h) x) :=
  splitM hh (linEinstein_linear _ _) (linEinstein_wash hg)

lemma divCov_twin (hg : niceM g x) (hh : niceM h x) :
    divCov (wash g) h x =
      pack (divCov g (re h) x) (divCov g (im h) x) :=
  splitM hh (divCov_linear _) (divCov_wash hg)

end

section

variable {g : X → RM} {v : X → V}

private lemma twinV {a : V} {r s : X}
    (hr : ∀ i, (a i).re = r i) (hs : ∀ i, (a i).im = s i) :
    a = pack r s :=
  Tint.ext ((funext hr).trans (Tint.re_pack ..).symm)
    ((funext hs).trans (Tint.im_pack ..).symm)

private lemma twinM {a : M} {r s : RM}
    (hr : ∀ i j, (a i j).re = r i j) (hs : ∀ i j, (a i j).im = s i j) :
    a = pack r s :=
  Tint.ext ((Matrix.ext hr).trans (Tint.re_pack ..).symm)
    ((Matrix.ext hs).trans (Tint.im_pack ..).symm)

lemma slice_twin (T : X) (a : M) :
    slice (wash T) a = pack (rslice T (re a)) (rslice T (im a)) := by
  apply twinV <;> intro i <;>
    simp [slice, washV, Matrix.vecMul, dotProduct, rslice] <;> rfl

lemma sym_twin (a : M) :
    sym a = pack (rsym (re a)) (rsym (im a)) := by
  have e : (EE.half : KC) = (EE.half : K) := by simp [EE.half]
  apply twinM <;> intro i j <;> simp only [sym, rsym, e, Matrix.smul_apply,
    smul_eq_mul, KC.mul_re, KC.mul_im, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero,
    add_zero, Matrix.add_apply, Matrix.transpose_apply, KC.add_re, KC.add_im] <;> rfl

lemma jump_twin (g : X → RM) (T : X → X) (v : X → V) :
    jump (wash g) (wash T) v = pack (rjump g T (re v)) (rjump g T (im v)) := by
  funext y
  change EE.sym (wash (g y) *ᵥ wash (T y)) _ =
    pack (rjump g T (re v) y) (rjump g T (im v) y)
  apply twinM <;> intro i j <;>
    simp [washM, washV, EE.sym, Matrix.mulVec, dotProduct, rjump] <;> rfl

section

variable [Cal.ZoomTheory] [ArcTheory]

lemma deform_twin (hg : niceM g x) (hv : niceV v x) :
    deform (wash g) v x = pack (deform g (re v) x) (deform g (im v) x) := by
  have r (i j) : (dv v x i j).re = dv (re v) x i j :=
    ((nice_zoom.mp (hv j)).difZ_linear KC.reₗ _).symm
  have s (i j) : (dv v x i j).im = dv (im v) x i j :=
    ((nice_zoom.mp (hv j)).difZ_linear KC.imₗ _).symm
  apply twinM <;> intro i j <;>
    simp [deform, nablaCov, EE.nablaCov, christ_wash hg, r, s] <;> rfl

lemma Axle_twin (hg : niceM g x) (T : X → X) (hv : niceV v x) :
    Axle (wash g) (wash T) v x =
      pack (rAxle g T (re v) x) (rAxle g T (im v) x) := by
  rw [Axle, show wash T x = wash (T x) from rfl,
    slice_twin, deform_twin hg hv, Tint.re_pack, Tint.im_pack]
  rfl

end

variable [Cal.ZoomTheory]

lemma nice_washV {T : X → X} (hT : niceV T x) : niceV (wash T) x := by
  change niceV (fun y => wash (T y)) x
  simp only [washV]
  exact fun i => nice_map (hT i)

lemma Rack_twin (hg : niceM g x) {T : X → X} (hT : niceV T x) (hv : niceV v x) :
    Rack (wash g) (wash T) v x =
      pack (rRack g T (re v) x) (rRack g T (im v) x) := by
  have l := (nice_washM hg).mulVec (nice_washV hT)
  have j : niceM (jump (wash g) (wash T) v) x :=
    fun i k => ((l i).mul (hv k)).add ((hv i).mul (l k))
  rw [Rack, divCov_twin hg j, jump_twin, Tint.re_pack, Tint.im_pack]
  rfl

lemma Aug_twin (hg : niceM g x) (T : X → X)
    {w : X → M × V} (hw : niceM (fun y => (w y).1) x) :
    Aug (wash g) (wash T) w x =
      pack (rAug g T (re w) x) (rAug g T (im w) x) := by
  have h : niceM (fun y => sym (w y).1) x :=
    (hw.add hw.transpose).smul (nice_const _)
  have he : (fun y => sym (w y).1) =
      pack (fun y => rsym (re w y).1) (fun y => rsym (im w y).1) :=
    funext fun _ => sym_twin _
  simp only [Aug, linEinstein_twin hg h]
  rw [show wash T x = wash (T x) from rfl, slice_twin, jump_twin, he, sym_twin]
  simp only [Tint.re_pack, Tint.im_pack]
  apply Prod.ext
  · have ap (a b : X → RM) : (pack a b : X → M) x = pack (a x) (b x) := rfl
    have pp (a b : RM × X) : (pack a b : M × V).1 = pack a.1 b.1 := rfl
    apply Tint.ext <;>
      simp only [ap, pp, Tint.re_add, Tint.im_add, Tint.re_sub, Tint.im_sub,
        Tint.re_pack, Tint.im_pack] <;> rfl
  · rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves
