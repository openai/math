module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil.AlgebraPencilBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen.AlgebraReadout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Kernel of the principal pencil; the beat tie

First part of proving the properties in `Pencil.KernelAPI`:
* we freely solve the ungauged kernel equation, and prove the tie
  cancellation for its forced response;
* gauge elimination, by testing against the preceding free solutions;
* conclude the exact tie cancellation for the penalized symbol;
* off-characteristic invertibility; characteristic kernel dimension.
The characteristic kernel description here will be used further to
derive transversality, normalization, and collinear cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily VRing
open CEFE Matrix Reflection RM
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-!
## The real principal equation

Rotate the connection phase by i, turning the first-order term
into the real wedge operator. Here we do the real algebra, before
putting back the complex structure or fixing the gauges.
We find that the kinetic equation is the one for `CEFE.Wave`,
and that there is a free high two-form subject to a closedness
constraint, and a free longitudinal part of the connection.

We also allow a source proportional to the solder reading along
a line, for later use in the tie calculation.
-/

section

open CEFE.FormCalc Internal RM.Icon

structure Regular (e : Mat 4 4) : Prop where
  det : e.det ≠ 0
  onto : Function.Surjective (kinMix e)

lemma regular_nhds : ∀ᶠ e in 𝓝 1, Regular e :=
  ((continuous_id.matrix_det.continuousAt.eventually_ne
    (by simp : (1 : Mat 4 4).det ≠ 0)).and kinMix_onto).mono (fun _ h => ⟨h.1, h.2⟩)

/-! ### Exterior algebra -/

lemma right_lin {X Y Z : Type} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    {g : X → Y → Z} (h : IsBilinearMap ℝ g) (x) : IsLinearMap ℝ (g x) :=
  ⟨h.add_right _, fun _ _ => h.smul_right ..⟩

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
variable {f : X → Y}

lemma w₁_map (hf : IsLinearMap ℝ f) (k a) :
    w₁ k (f ∘ a) = map₂ f (w₁ k a) := by
  refine Two.ext fun i j => ?_
  rw [get_map hf, w₁, w₁, get_w11, get_w11, hf.map_sub, hf.map_smul, hf.map_smul]
  rfl

lemma w₂_map (hf : IsLinearMap ℝ f) (k a) :
    w₂ k (map₂ f a) = f ∘ w₂ k a := by
  unfold w₂ w12 cyc Function.comp
  rw [tri_map]
  simp only [get_map hf, hf.map_add, hf.map_smul]

lemma i₁_map (hf : IsLinearMap ℝ f) (n a) :
    i₁ n (f ∘ a) = f (i₁ n a) := by
  let g := hf.mk' ..
  change i₁ _ (g ∘ _) = g _
  simp only [i₁, Function.comp_apply, map_sum, map_smul]

lemma i₂_map (hf : IsLinearMap ℝ f) (n a) :
    i₂ n (map₂ f a) = f ∘ i₂ n a := by
  funext j
  simpa only [i₂, i₁, Function.comp_apply, get_map hf] using i₁_map hf n (fun i => a.get i j)

variable [IconAPI]

lemma w₀_lin (k) : IsLinearMap ℝ (w₀ (E := X) k) := right_lin (Icon.real _).w₀_bil k
lemma w₁_lin (k) : IsLinearMap ℝ (w₁ (E := X) k) := right_lin (Icon.real _).w₁_bil k
lemma w₂_lin (k) : IsLinearMap ℝ (w₂ (E := X) k) := right_lin (Icon.real _).w₂_bil k
lemma i₁_lin (n) : IsLinearMap ℝ (i₁ (E := X) n) := right_lin (Icon.real _).i₁_bil n
lemma i₂_lin (n) : IsLinearMap ℝ (i₂ (E := X) n) := right_lin (Icon.real _).i₂_bil n
lemma i₃_lin (n) : IsLinearMap ℝ (i₃ (E := X) n) := right_lin (Icon.real _).i₃_bil n

lemma primitive₁ {k n} (hu : k ⬝ᵥ n = 1) {a : Frm X} (ha : i₁ n a = 0) :
    i₂ n (w₁ k a) = a := by
  simpa only [ha, (w₀_lin k).map_zero, add_zero, hu, one_smul] using
    (Icon.real _).cartan₁ k n a

lemma primitive₂ {k n} (hu : k ⬝ᵥ n = 1) {b : Two X} (hb : w₂ k b = 0) :
    w₁ k (i₂ n b) = b := by
  simpa only [hb, (i₃_lin n).map_zero, zero_add, hu, one_smul] using
    (Icon.real _).cartan₂ k n b

lemma primitive₂_horizontal {k n} (hu : k ⬝ᵥ n = 1) {b : Two X} (hb : w₂ k b = 0) :
    i₁ n (i₂ n b) = 0 := by
  have h := (Icon.real _).cartan₁ k n (i₂ n b)
  rw [primitive₂ hu hb, hu, one_smul, add_eq_left] at h
  have g := (Icon.real _).cartan₀ k n (i₁ n (i₂ n b))
  rw [h, (i₁_lin n).map_zero, hu, one_smul] at g
  exact g.symm

end

section
variable {p : ESU}

lemma w₁_fix (k) {x} (hx : FixOne p x) : FixTwo p (w₁ k x) := by
  rw [fixTwo_iff, projectTwo, ← w₁_map (projectAlg_lin p)]
  exact congrArg _ hx.eq

lemma w₂_fix (k) {x} (hx : FixTwo p x) : FixOne p (w₂ k x) := by
  rw [fixOne_iff, projectOne, ← w₂_map (projectAlg_lin p)]
  exact congrArg _ hx.eq

lemma i₂_fix (k) {x} (hx : FixTwo p x) : FixOne p (i₂ k x) := by
  rw [fixOne_iff, projectOne, ← i₂_map (projectAlg_lin p)]
  exact congrArg _ hx.eq
end

lemma get_neg {X : Type} [AddCommGroup X] [Module ℝ X] (x : Two X) (i j) :
    (-x).get i j = -(x.get i j) :=
  get_map (b := fun x : X => -x) ⟨neg_add, fun _ _ => (smul_neg ..).symm⟩ _ _ _

attribute [local instance] makePairingAPI
open PairingAPI (algPair_bil pair13_bil pair22_bil)

lemma move_k (k a b) :
    pair22 b (w₁ k a) = -w13 algPair a (w₂ k b) := by
  let f (x : TAlg) (t : ℝ) := t • x
  have h : w₁ k a = -w11 f a k := by
    refine Two.ext fun i j => ?_
    rw [w₁, get_w11, get_neg, get_w11, neg_sub]
  rw [pair22_comm, h, (pair22_l b).map_neg]
  congr 1
  have rel (x t y) : algPair (f x t) y = algPair x (t • y) := by
    rw [algPair_bil.smul_right, ← algPair_bil.smul_left]
  exact w22_assoc algPair_bil algPair_bil (by poly_fam) rel a k b

/-! ### Weak and strong equations -/

def reading (e : Mat 4 4) (n m : V 4) (u : Phase) :=
  mdot (e *ᵥ n) (legPart u.a *ᵥ m)

def paired (p e k) (u v : Phase) :=
  quadratic p e u v + pair22 v.b (w₁ k u.a) + pair22 u.b (w₁ k v.a)

structure Response (p e k) (a : ℝ) (n : V 4) (u : Phase) : Prop where
  adm : Admissible p u
  weak (v) (hv : Admissible p v) : paired p e k u v = -(a * reading e n n v)

structure Free (p e k) (u : Phase) : Prop where
  adm : Admissible p u
  weak (v) (hv : Admissible p v) : paired p e k u v = 0

def packet (p : ESU) (e : Mat 4 4) (a : ℝ) (n : V 4) : Tri CEFE.Slot :=
  w₀ n (a • feed (ESU.I₀ p) (e *ᵥ n))

lemma mdot_comm (x y) : mdot x y = mdot y x := by vring

lemma i₁_col (n) (e : Mat 4 4) : i₁ n e.col = e *ᵥ n := by
  funext j
  simp only [i₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {p : ESU} {e : Mat 4 4} {k n : V 4} {a : ℝ} {u v : Phase}

lemma pair_packet (hv : Admissible p v) :
    w13 algPair v.a (bCouple (ESU.I₀ p) ∘ packet p e a n) = a * reading e n n v := by
  let g := (right_lin mdot_bil (e *ᵥ n)).mk' ..
  change _ = a * g (legPart v.a *ᵥ n)
  rw [← i₁_col, i₁, _root_.map_sum, Finset.mul_sum, w13, sum4_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, packet, w₀, (bCouple_lin _).map_smul, (bCouple_lin _).map_smul,
    algPair_bil.smul_right, algPair_bil.smul_right, pair_feed p (hv.a i), mdot_comm, _root_.map_smul,
    smul_comm (n i) a, smul_eq_mul a]
  rfl

lemma free_iff : Free p e k u ↔ Response p e k 0 n u :=
  ⟨fun hu => ⟨hu.adm, fun _ hv => by rw [zero_mul, neg_zero, hu.weak _ hv]⟩,
   fun hu => ⟨hu.adm, fun _ hv => by rw [hu.weak _ hv, zero_mul, neg_zero]⟩⟩

lemma paired_canonical (hb : u.b = canonical p e u) :
    paired p e k u v =
      pair22 v.b (w₁ k u.a + coupling p e u) - w13 algPair v.a (w₂ k u.b) := by
  rw [paired, quadratic_of_canonical p hb, pair22_bil.add_right, add_comm (pair22 _ (w₁ ..)),
    move_k _ v.a, sub_eq_add_neg]

lemma canonical_der (k) (hb : u.b = canonical p e u) :
    w₂ k u.b = bCouple (ESU.I₀ p) ∘ w₂ k (u.plane e) := by
  rw [hb, canonical, Generator.bCoord, w₂_map (bCouple_lin ..)]

lemma coupling_der :
    w₂ k (coupling p e u) = couple (ESU.I₀ p) ∘ w₂ k (u.plane e) := by
  rw [coupling, Generator.pCoord, w₂_map (couple_lin ..)]

structure FieldEq (p e k) (u : Phase) : Prop where
  fixA : FixOne p u.a
  canon : u.b = canonical p e u
  curvature : w₁ k u.a + coupling p e u = 0

lemma pair13_zero_left (y) : w13 algPair 0 y = 0 :=
  (plin% (fun x => w13 algPair x y)).map_zero

lemma Response.canon (hu : Response p e k a n u) (he : Regular e) :
    u.b = canonical p e u := by
  refine (canonical_iff p he.onto (fixTwo hu.adm)).mpr (fun v va vb => ?_)
  have hv : Admissible p v := ⟨(va.symm ▸ FixOne.zero p : FixOne p v.a),
    (vb.symm ▸ FixTwo.zero p : FixTwo p v.b)⟩
  have g := hu.weak v hv
  rw [← pair_packet hv, paired, move_k _ v.a, va, vb, pair22_zero_left] at g
  simpa only [pair13_zero_left, neg_zero, add_zero] using g

lemma Response.field (hu : Response p e k a n u) (he : Regular e) : FieldEq p e k u := by
  have ha := fixOne hu.adm
  have hb := hu.canon he
  refine ⟨ha, hb, ((w₁_fix k ha).add (coupling_fix p e u)).detect (fun b fb => ?_)⟩
  let v : Phase := (0, b, u.c, u.F)
  have hv : Admissible p v := ⟨FixOne.zero p, fb⟩
  have g := hu.weak v hv
  rw [paired_canonical hb, ← pair_packet hv, show v.a = 0 from rfl, pair13_zero_left,
    pair13_zero_left, sub_zero, neg_zero] at g
  exact g

lemma Response.flux (hu : Response p e k a n u) (he : Regular e) :
    w₂ k u.b = bCouple (ESU.I₀ p) ∘ packet p e a n := by
  refine sub_eq_zero.mp (((w₂_fix k (fixTwo hu.adm)).sub (fun _ => bCouple_act ..)).detect
    (fun x fx => ?_))
  let v : Phase := (x, u.2)
  have hv : Admissible p v := ⟨fx, hu.adm.b⟩
  have g := hu.weak v hv
  rw [paired_canonical (hu.canon he), (hu.field he).curvature, pair22_zero_right, zero_sub,
    ← pair_packet hv, neg_inj] at g
  rw [(right_lin pair13_bil _).map_sub]
  exact sub_eq_zero.mpr g

lemma Response.wave [IconAPI] (hu : Response p e k a n u) (he : Regular e) :
    w₂ k (u.plane e) = packet p e a n := by
  funext i
  apply joint p
  · have hb := congrArg (w₂ k) (hu.field he).curvature
    rw [(w₂_lin _).map_add, (Icon.real _).ww₁, zero_add, coupling_der, (w₂_lin _).map_zero] at hb
    rw [packet, w₀, (couple_lin _).map_smul, (couple_lin _).map_smul, couple_feed, smul_zero,
      smul_zero]
    exact congrFun hb i
  · exact congrFun ((canonical_der k (hu.canon he)).symm.trans (hu.flux he)) i

lemma Free.field (hu : Free p e k u) (he : Regular e) : FieldEq p e k u :=
  ((free_iff (n := 0)).mp hu).field he

lemma Free.wave [IconAPI] (hu : Free p e k u) (he : Regular e) : w₂ k (u.plane e) = 0 := by
  rw [((free_iff (n := 0)).mp hu).wave he, packet, zero_smul, (w₀_lin _).map_zero]

lemma FieldEq.free (f : FieldEq p e k u) (g : w₂ k (u.plane e) = 0) : Free p e k u := by
  have fb : FixTwo p u.b := f.canon.symm ▸ canonical_fix p e u
  have hb : w₂ k u.b = 0 := by
    rw [canonical_der _ f.canon, g]
    exact funext fun _ => (bCouple_lin _).map_zero
  refine ⟨⟨f.fixA, fb⟩, fun v _ => ?_⟩
  rw [paired_canonical f.canon, f.curvature, pair22_zero_right, hb,
    (right_lin pair13_bil _).map_zero, sub_self]

lemma wave_F : w₂ k u.F = Prod.fst ∘ w₂ k (u.plane e) :=
  w₂_map (f := fun x : CEFE.Slot => x.1) (by poly_fam) k (u.plane e)

lemma wave_kin : Wave.kin e k u.c = Prod.snd ∘ w₂ k (u.plane e) := by
  rw [Wave.kin_eq]
  exact w₂_map (f := fun x : CEFE.Slot => x.2) (by poly_fam) k (u.plane e)

lemma wave_zero : w₂ k (u.plane e) = 0 ↔ w₂ k u.F = 0 ∧ Wave.kin e k u.c = 0 := by
  rw [wave_F (e := e), wave_kin]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · exact fun ⟨h, g⟩ => funext fun i => Prod.ext (congrFun h i) (congrFun g i)

lemma Free.F_closed [IconAPI] (hu : Free p e k u) (he : Regular e) : w₂ k u.F = 0 :=
  (wave_zero.mp (hu.wave he)).1

lemma Free.kin [IconAPI] (hu : Free p e k u) (he : Regular e) : Wave.kin e k u.c = 0 :=
  (wave_zero.mp (hu.wave he)).2

/-! ### The real freedom -/

lemma free_extend [IconAPI] {y} (h : k ⬝ᵥ y = 1)
    (c F) (hc : Wave.kin e k c = 0) (hf : w₂ k F = 0) :
    ∃ u, Free p e k u ∧ u.c = c ∧ u.F = F ∧ i₁ y u.a = 0 := by
  let v : Phase := (0, 0, c, F)
  have hv : w₂ k (v.plane e) = 0 := wave_zero.mpr ⟨hf, hc⟩
  have closed : w₂ k (coupling p e v) = 0 := by
    rw [coupling_der, hv]
    exact funext fun _ => (couple_lin _).map_zero
  refine ⟨(-i₂ y (coupling p e v), canonical p e v, c, F),
    FieldEq.free ⟨(i₂_fix y (coupling_fix p e v)).neg, rfl, ?_⟩ hv, rfl, rfl, ?_⟩
  · change w₁ k (-i₂ y _) + coupling p e v = 0
    rw [← neg_one_smul ℝ, (w₁_lin _).map_smul, neg_one_smul, primitive₂ h closed, neg_add_cancel]
  · change i₁ y (-i₂ y _) = 0
    rw [← neg_one_smul ℝ, (i₁_lin _).map_smul, neg_one_smul, primitive₂_horizontal h closed, neg_zero]

lemma coupling_zero (hc : u.c = 0) (hf : u.F = 0) : coupling p e u = 0 := by
  rw [coupling, Phase.plane, hc, hf, (kinetic_r _).map_zero, Generator.pCoord]
  exact Prod.ext (funext fun _ => (couple_lin _).map_zero)
    (funext fun _ => (couple_lin _).map_zero)

lemma canonical_zero (hc : u.c = 0) (hf : u.F = 0) : canonical p e u = 0 := by
  rw [canonical, Phase.plane, hc, hf, (kinetic_r _).map_zero, Generator.bCoord]
  exact Prod.ext (funext fun _ => (bCouple_lin _).map_zero)
    (funext fun _ => (bCouple_lin _).map_zero)

lemma Free.endgame (hu : Free p e k u) (he : Regular e) (hc : u.c = 0) (hf : u.F = 0) :
    u.b = 0 ∧ w₁ k u.a = 0 :=
  ⟨(hu.field he).canon.trans (canonical_zero hc hf),
   by simpa only [coupling_zero hc hf, add_zero] using (hu.field he).curvature⟩

lemma free_long [IconAPI] (p : ESU) (e k x) (hx : projectAlg p x = x) :
    Free p e k (onlyA (w₀ k x)) := by
  let v := onlyA (w₀ k x)
  have fx : FixOne p v.a := by
    refine fixOne_iff.mpr (funext fun i => ?_)
    change projectAlg p (k i • x) = k i • x
    rw [(projectAlg_lin _).map_smul, hx]
  have canon : v.b = canonical p e v := (canonical_zero rfl rfl).symm
  refine ⟨⟨fx, FixTwo.zero p⟩, fun u _ => ?_⟩
  change paired _ _ _ v _ = 0
  rw [paired_canonical canon, coupling_zero (u := v) rfl rfl, show v.b = 0 from rfl,
    show v.a = w₀ k x from rfl, (Icon.real _).ww₀, add_zero, pair22_zero_right,
    (w₂_lin _).map_zero, (right_lin pair13_bil _).map_zero, sub_self]

end

/-!
## The beat tie in real variables

Solve the raw equation with source proportional to the solder
reading on n. When n is null, orthogonal to the (non-characteristic)
covector k, any response has zero such reading. The homogeneous
case will also enable removal of gauge penalties with this forcing.
-/

section

open RM.Icon Internal CEFE.FormCalc

/-! ### Frame identities -/

lemma pull_cov (e : Mat 4 4) (k : V 4) : pull₁ e k = eᵀ *ᵥ k := by vring

lemma push_vec (e : Mat 4 4) (k : V 4) : push e k = e *ᵥ k := by vring

lemma raiseSlot_eta (x) : Wave.raiseSlot x = ESU.eta *ᵥ x := by
  vring

lemma mdot_eta (x y) : mdot x y = x ⬝ᵥ ESU.eta *ᵥ y := by vring

lemma metric_pair (e : Mat 4 4) (v w) :
    v ⬝ᵥ solderMetric e *ᵥ w = mdot (e *ᵥ v) (e *ᵥ w) := by
  rw [mdot_eta, solderMetric, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

lemma quad_eq (e k) : Wave.quad e k = k ⬝ᵥ raised e k := by
  rw [Screen.Proof.raised_eq, dotProduct_mulVec, ← mulVec_transpose, Wave.quad, pull_cov,
    mdot_eta]

lemma dualVec_eq (e k) : Wave.dualVec e k = raised e k := by
  rw [Screen.Proof.raised_eq, Wave.dualVec, push_vec, pull_cov, raiseSlot_eta]

section
open Screen.Proof (raised_eq eta_mul)
variable {e : Mat 4 4} (he : Regular e)
include he

lemma inv_e (v) : e *ᵥ e⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he.det), one_mulVec]

lemma mdot_raised (k v) : mdot (e *ᵥ v) (e *ᵥ raised e k) = k ⬝ᵥ v := by
  rw [raised_eq, inv_e he, mdot_eta, mulVec_mulVec, eta_mul, one_mulVec,
    dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he.det), one_mulVec, dotProduct_comm]

lemma mdot_ext {x y} (h : ∀ i, mdot (e.col i) x = mdot (e.col i) y) : x = y := by
  have recover (x) : ESU.eta *ᵥ (e⁻¹)ᵀ *ᵥ eᵀ *ᵥ ESU.eta *ᵥ x = x := by
    rw [mulVec_mulVec (ESU.eta *ᵥ x), ← transpose_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he.det), transpose_one, one_mulVec,
      mulVec_mulVec, eta_mul, one_mulVec]
  simp only [mdot_eta] at h
  have hm : eᵀ *ᵥ ESU.eta *ᵥ x = eᵀ *ᵥ ESU.eta *ᵥ y := funext h
  calc
    x = ESU.eta *ᵥ (e⁻¹)ᵀ *ᵥ eᵀ *ᵥ ESU.eta *ᵥ x := (recover x).symm
    _ = y := by rw [hm, recover]

lemma mdot_col (k i) : mdot (e.col i) (e *ᵥ raised e k) = k i := by
  simpa only [mulVec_single_one, dotProduct_single, mul_one] using
    mdot_raised he k (Pi.single i 1)

end

/-! ### Contractions -/

section
variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

lemma i₂_w11 {f : X → Y → Z} (hf : IsBilinearMap ℝ f) (n x y i) :
    i₂ n (w11 f x y) i = f (i₁ n x) (y i) - f (x i) (i₁ n y) := by
  have hx : IsLinearMap ℝ (fun z => f z (y i)) :=
    ⟨fun _ _ => hf.add_left .., fun _ _ => hf.smul_left ..⟩
  simp only [i₂, get_w11, smul_sub, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (i₁_map hx n x) (i₁_map (right_lin hf (x i)) n y)

lemma w₀_map {f : X → Y} (h : IsLinearMap ℝ f) (k x) :
    f ∘ w₀ k x = w₀ k (f x) :=
  funext fun _ => h.map_smul _ _

lemma longitudinal [IconAPI] {k n} (hu : k ⬝ᵥ n = 1) {x : Frm X} (hx : w₁ k x = 0) :
    x = w₀ k (i₁ n x) := by
  simpa only [hx, (i₂_lin n).map_zero, zero_add, hu, one_smul] using
    ((Icon.real _).cartan₁ k n x).symm

lemma i₃_long [IconAPI] (n) (x : X) : i₃ n (w₀ n x) = 0 := by
  simp only [i₃, (Icon.real _).ww₀, Prod.snd_zero, Prod.fst_zero, neg_zero]
  rfl
end

lemma i₁_leg (n a) :
    legPart a *ᵥ n = (i₁ n a).e :=
  (i₁_col _ _).symm.trans (i₁_map (f := TAlg.e) (by poly_fam) n a)

lemma i₂_kinetic (e : Mat 4 4) (n c i) :
    i₂ n (kinetic e.col c) i =
      packAct (i₁ n c) (e.col i) - packAct (c i) (e *ᵥ n) := by
  rw [kinetic, i₂_w11 packAct_bil, i₁_col]

lemma i₂_plane (e : Mat 4 4) (n) (u : Phase) (i) :
    (i₂ n (u.plane e) i).2 =
      packAct (i₁ n u.c) (e.col i) - packAct (u.c i) (e *ᵥ n) :=
  (congrFun (i₂_map (f := fun x : CEFE.Slot => x.2) (by poly_fam) n (u.plane e)) i).symm.trans
    (i₂_kinetic e n u.c i)

/-! ### Duality in Lorentz signature -/

lemma act_skew (b : LorAlg) (x y) :
    mdot x (b.act y) = -mdot y (b.act x) := by vring

lemma act_self (b : LorAlg) (x) : mdot x (b.act x) = 0 := by vring

lemma dual_pair {x} (hx : mdot x x = 0) (b : LorAlg) :
    mdot (b.act x) (b.dual.act x) = 0 ∧
    mdot (b.act x) (b.act x) = mdot (b.dual.act x) (b.dual.act x) := by
  constructor <;> vring_mod [hx]

lemma dual_line {x y} (hx : mdot x x = 0) (hy : mdot y y ≠ 0)
    (b : LorAlg) {s t : ℝ}
    (hs : b.act x = s • y) (ht : b.dual.act x = t • y) : s = 0 := by
  obtain ⟨h, g⟩ := dual_pair hx b
  simp only [hs, ht, mdot_bil.smul_left, mdot_bil.smul_right, smul_eq_mul] at h g
  by_contra hne
  have h0 : t = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)).resolve_right hy
  rw [h0, zero_mul] at g
  exact mul_ne_zero hne (mul_ne_zero hne hy) g

lemma act_aligned {e : Mat 4 4} (he : Regular e)
    (b : LorAlg) (c : Frm LorAlg) (ν k x : V 4)
    (hx : ∀ i, b.act (e.col i) - (c i).act ν = k i • x) :
    b.act ν = -mdot ν x • (e *ᵥ raised e k) := by
  refine mdot_ext he fun i => ?_
  have g := congrArg (mdot ν) (hx i)
  rw [(right_lin mdot_bil _).map_sub, act_self, sub_zero, mdot_bil.smul_right, smul_eq_mul] at g
  rw [act_skew, g, mdot_bil.smul_right, mdot_col he, smul_eq_mul, neg_mul, mul_comm]

/-! ### Tie -/

structure Beat (e : Mat 4 4) (k n : V 4) : Prop where
  nonnull : k ⬝ᵥ raised e k ≠ 0
  null : n ⬝ᵥ (solderMetric e *ᵥ n) = 0
  annihilates : k ⬝ᵥ n = 0

variable {p : ESU} {e : Mat 4 4} {k y n : V 4} {a : ℝ} {u : Phase}

lemma Beat.cell (h : Beat e k n) (he : Regular e)
    {m : CEFE.Slot} (hm : i₂ n (u.plane e) = w₀ k m) :
    mdot (e *ᵥ n) m.2.1 = 0 := by
  have hp (i) :
      packAct (i₁ n u.c) (e.col i) - packAct (u.c i) (e *ᵥ n) = k i • m.2 := by
    rw [← i₂_plane, hm]
    rfl
  have hs := act_aligned he (i₁ n u.c) u.c (e *ᵥ n) k m.2.1
    (fun i => congrArg Prod.fst (hp i))
  have ht := act_aligned he (i₁ n u.c).dual (fun i => (u.c i).dual) (e *ᵥ n) k m.2.2
    (fun i => congrArg Prod.snd (hp i))
  exact neg_eq_zero.mp (dual_line (by rw [← metric_pair]; exact h.null)
    (by rw [mdot_raised he]; exact h.nonnull) _ hs ht)

lemma couple_leg (I m) : (couple I m).e = I.Ω • m.2.1 := sub_zero _

variable [IconAPI]

lemma FieldEq.contracted (h : FieldEq p e k u) (hkn : k ⬝ᵥ n = 0)
    (hu : k ⬝ᵥ y = 1) {m} (hm : i₂ n (u.plane e) = w₀ k m) :
    i₁ n u.a = couple (ESU.I₀ p) m := by
  have g := congrArg (i₂ n) h.curvature
  rw [(i₂_lin _).map_add, coupling, Generator.pCoord, i₂_map (couple_lin ..), hm,
    w₀_map (couple_lin ..), (i₂_lin _).map_zero] at g
  have b := (Icon.real _).cartan₁ k n u.a
  rw [hkn, zero_smul] at b
  have eq := congrArg (i₁ y) (add_left_cancel (b.trans g.symm))
  rwa [(Icon.real _).cartan₀, (Icon.real _).cartan₀, hu, one_smul, one_smul] at eq

lemma Response.tie (hu : Response p e k a n u) (he : Regular e)
    (hy : k ⬝ᵥ y = 1) (h : Beat e k n) : reading e n n u = 0 := by
  have g := (Icon.real _).cartan₂ k n (u.plane e)
  rw [hu.wave he, packet, i₃_long, zero_add, h.annihilates, zero_smul] at g
  have hm := longitudinal hy g
  rw [reading, i₁_leg, (hu.field he).contracted h.annihilates hy hm, couple_leg,
    mdot_bil.smul_right, h.cell he hm, smul_zero]

lemma Free.tie (hu : Free p e k u) (he : Regular e)
    (hy : k ⬝ᵥ y = 1) (h : Beat e k n) : reading e n n u = 0 :=
  (free_iff.mp hu).tie he hy h

end

/-!
## Passing between real phases and complex amplitudes

`mark` encodes a real phase, then multiplies its connection by −i,
compensating the i in the derivative symbol. The resulting real
form of the raw equation is `paired`.
-/

section

open Pack

attribute [local instance] makeStabilizerAPI makeErrorAPI makeTensorAPI

/-! ### Real structure -/

def rotate (z : ℂ) : Matrix Ix.Phase Ix.Phase ℂ :=
  trimA + z • (1 - trimA)

lemma rotate_mul (z w : ℂ) : rotate z * rotate w = rotate (z*w) := by
  have h : rotate z * trimA = trimA := by
    rw [rotate, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, trimA_idem,
      sub_self, smul_zero, add_zero]
  rw [show rotate w = trimA + w • (1 - trimA) from rfl,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h, rotate,
    add_sub_cancel_left, rotate, mul_smul, smul_comm w z]

lemma rotate_one : rotate 1 = 1 := by rw [rotate, one_smul, add_sub_cancel]

lemma rotate_trim (z) : trimA * rotate z = trimA := by
  rw [rotate, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, trimA_idem,
    sub_self, smul_zero, add_zero]

lemma rotate_proj (z q) : proj q * rotate z = rotate z * proj q := by
  simp only [rotate, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, proj_trim]

def mark (u : Phase) := rotate (-Complex.I) *ᵥ enc phase u

def phaseRe : (Ix.Phase → ℂ) →ₗ[ℝ] Phase :=
  re phase ∘ₗ ((rotate Complex.I).toLin'.restrictScalars ℝ)

def phaseIm : (Ix.Phase → ℂ) →ₗ[ℝ] Phase :=
  im phase ∘ₗ ((rotate Complex.I).toLin'.restrictScalars ℝ)

def mix (u v : Phase) := mark u + Complex.I • mark v

lemma decompose (x) : mix (phaseRe x) (phaseIm x) = x := by
  rw [mix, mark, mark, ← mulVec_smul, ← mulVec_add]
  change _ *ᵥ (enc _ (re _ (rotate Complex.I *ᵥ x)) +
    Complex.I • enc _ (im _ (rotate Complex.I *ᵥ x))) = x
  rw [re_add_im, mulVec_mulVec, rotate_mul, neg_mul, Complex.I_mul_I, neg_neg, rotate_one,
    one_mulVec]

lemma rotate_mix (u v) :
    rotate Complex.I *ᵥ mix u v = enc phase u + Complex.I • enc phase v := by
  rw [mix, mark, mark, mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec, rotate_mul,
    mul_neg, Complex.I_mul_I, neg_neg, rotate_one, one_mulVec, one_mulVec]

lemma phaseRe_mix (u v) : phaseRe (mix u v) = u := by
  change re _ (rotate Complex.I *ᵥ _) = _
  rw [rotate_mix, _root_.map_add, re_enc, re_I, im_enc, neg_zero, add_zero]

lemma phaseIm_mix (u v) : phaseIm (mix u v) = v := by
  change im _ (rotate Complex.I *ᵥ _) = _
  rw [rotate_mix, _root_.map_add, im_enc, im_I, re_enc, zero_add]

lemma mark_zero : mark 0 = 0 := by rw [mark, _root_.map_zero, mulVec_zero]

lemma proj_mark (q u) : proj q *ᵥ mark u = mark (project (0, q) u) := by
  rw [mark, mulVec_mulVec, rotate_proj, ← mulVec_mulVec, proj_enc, mark]

lemma proj_mark_of {q u} (hu : Admissible (0, q) u) : proj q *ᵥ mark u = mark u := by
  rw [proj_mark, StabilizerAPI.project_eq hu]

lemma proj_mix_iff (q u v) : proj q *ᵥ mix u v = mix u v ↔
    Admissible (0, q) u ∧ Admissible (0, q) v := by
  rw [mix, mulVec_add, mulVec_smul, proj_mark, proj_mark, ← mix, ← mix]
  constructor
  · intro h
    have eu := congrArg phaseRe h
    have ev := congrArg phaseIm h
    rw [phaseRe_mix, phaseRe_mix] at eu
    rw [phaseIm_mix, phaseIm_mix] at ev
    rw [← eu, ← ev]
    exact ⟨StabilizerAPI.project_admissible .., StabilizerAPI.project_admissible ..⟩
  · rintro ⟨hu, hv⟩
    rw [StabilizerAPI.project_eq hu, StabilizerAPI.project_eq hv]

lemma silent_of_mark {q w}
    (h : ∀ u, Admissible (0, q) u → star (mark u) ⬝ᵥ w = 0) : Silent q w := by
  refine silent_of_test fun x hx => ?_
  rw [← decompose x] at hx ⊢
  obtain ⟨ha, hb⟩ := (proj_mix_iff ..).mp hx
  rw [mix, star_add, star_smul, add_dotProduct, smul_dotProduct, h _ ha, h _ hb, smul_zero, add_zero]

lemma trim_mark (u) : trimA *ᵥ mark u = trimA *ᵥ enc phase u := by
  rw [mark, mulVec_mulVec, rotate_trim]

lemma through_mark {I : Type} {A : Matrix I Ix.Phase ℂ} (h : A * trimA = A) (u) :
    A *ᵥ mark u = A *ᵥ enc phase u := by
  rw [← h, ← mulVec_mulVec, ← mulVec_mulVec, trim_mark]

lemma rowB_mark (u) : rowB *ᵥ mark u = enc packB u.b := by
  rw [through_mark rowB_trim, rowB_enc]

lemma rowC_mark (u) : rowC *ᵥ mark u = enc packC u.c := by
  rw [through_mark rowC_trim, rowC_enc]

lemma rowF_mark (u) : rowF *ᵥ mark u = enc packF u.F := by
  rw [through_mark rowF_trim, rowF_enc]

lemma rowA_mark (u) : rowA *ᵥ mark u = -Complex.I • enc packA u.a := by
  rw [mark, mulVec_mulVec, rotate, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, rowA_trim,
    Matrix.mul_one, sub_zero, zero_add, smul_mulVec, rowA_enc]

lemma probe_mark (e n m u) :
    probe e n m ⬝ᵥ rowA *ᵥ mark u = -Complex.I * reading e n m u := by
  rw [rowA_mark, dotProduct_comm, smul_dotProduct, probe_eval, reading, smul_eq_mul]

/-! ### Exterior slots -/

open RM.Icon
variable [IconAPI]
section
variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  (d : X ≃ₗ[ℝ] (I → ℝ))

lemma wedge₀_enc (k x) :
    wedge₀ (column k) *ᵥ enc d x = enc (Pack.one d) (w₀ k x) := by
  rw [show column k = cx k from rfl, ← (Icon.pack d).w₀_mat]
  exact matrix_mulVec_enc _ _ (w₀_lin k) _

lemma wedge₁_enc (k x) :
    wedge₁ (column k) *ᵥ enc (Pack.one d) x = enc (Pack.two d) (w₁ k x) := by
  rw [show column k = cx k from rfl, ← (Icon.pack d).w₁_mat]
  exact matrix_mulVec_enc _ _ (w₁_lin k) _

lemma wedge₂_enc (k x) :
    wedge₂ (column k) *ᵥ enc (Pack.two d) x = enc (Pack.one d) (w₂ k x) := by
  rw [show column k = cx k from rfl, ← (Icon.pack d).w₂_mat]
  exact matrix_mulVec_enc _ _ (w₂_lin k) _

lemma icon₁_enc (k x) :
    icon₁ (column k) *ᵥ enc (Pack.one d) x = enc d (i₁ k x) := by
  rw [show column k = cx k from rfl, ← (Icon.pack d).i₁_mat]
  exact matrix_mulVec_enc _ _ (i₁_lin k) _

end

/-! ### The raw form -/

lemma kinetic_mark (k u v) :
    star (mark v) ⬝ᵥ kineticBlock k *ᵥ mark u =
      (bias * pair22 v.b (w₁ k u.a) : ℝ) := by
  rw [kineticBlock, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    star_adjoint_dot, rowB_mark, star_enc, rowA_mark, smul_mulVec,
    mulVec_smul (wedge₁ _), smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    packA, wedge₁_enc, drive, packB, matrix_mulVec_enc _ _ ErrorAPI.pushB_lin, dot_enc, dot_pushB]

omit [IconAPI] in
lemma mass_mark (q e u v) :
    star (mark v) ⬝ᵥ mass q e *ᵥ mark u = (bias * quadratic (0, q) e u v : ℝ) := by
  rw [through_mark (mass_trim ..), star_move_dot, mass_adj, through_mark (mass_trim ..),
    ← star_adjoint_dot, mass_adj, star_enc, mass_eval, TensorAPI.quadratic_comm]

lemma raw_mark (q e k u v) :
    star (mark v) ⬝ᵥ raw q e k *ᵥ mark u = (bias * paired (0, q) e k u v : ℝ) := by
  rw [raw_def, ← add_assoc, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    mass_mark, kinetic_mark, star_adjoint_dot, star_dotProduct, kinetic_mark, Complex.star_def,
    Complex.conj_ofReal, paired, mul_add, mul_add, Complex.ofReal_add, Complex.ofReal_add]

variable {q : S3} {e : Mat 4 4} {k : V 4} {u v : Phase}

lemma Free.silent (hu : Free (0, q) e k u) :
    Silent q (raw q e k *ᵥ mark u) := by
  refine silent_of_mark fun z hz => ?_
  rw [raw_mark, hu.weak _ hz, mul_zero, Complex.ofReal_zero]

lemma Free.orth (hu : Free (0, q) e k u) {x} (hx : proj q *ᵥ x = x) :
    star (mark u) ⬝ᵥ raw q e k *ᵥ x = 0 := by
  rw [star_move_dot, raw_adj, star_dotProduct, hu.silent.test hx, star_zero]

omit [IconAPI] in
lemma reading_source (e n u) :
    star (mark u) ⬝ᵥ rowAᴴ *ᵥ probe e n n = Complex.I * reading e n n u := by
  rw [star_adjoint_dot, rowA_mark, star_smul, star_enc, smul_dotProduct, probe_eval,
    reading, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_eq_mul]

lemma response_mix {n} (had : proj q *ᵥ mix u v = mix u v) (a : ℂ)
    (h : Silent q (raw q e k *ᵥ mix u v -
      ((Complex.I * a) * (bias : ℂ)) • (rowAᴴ *ᵥ probe e n n))) :
    Response (0, q) e k a.re n u ∧ Response (0, q) e k a.im n v := by
  obtain ⟨hu, hv⟩ := (proj_mix_iff ..).mp had
  have aux (z : Phase) (hz : Admissible (0, q) z) :
      paired (0, q) e k u z + Complex.I * paired (0, q) e k v z =
        -(a * reading e n n z) := by
    have hb := h.test (proj_mark_of hz)
    rw [dotProduct_sub, dotProduct_smul, reading_source, mix, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul, raw_mark, raw_mark,
      Complex.ofReal_mul, Complex.ofReal_mul] at hb
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr bias_ne)
    linear_combination hb + a * bias * (reading e n n z) * Complex.I_mul_I
  refine ⟨⟨hu, fun z hz => ?_⟩, ⟨hv, fun z hz => ?_⟩⟩
  · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.neg_re]
      using congrArg Complex.re (aux z hz)
  · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, one_mul, mul_zero, zero_add, Complex.neg_im]
      using congrArg Complex.im (aux z hz)

lemma free_mix (had : proj q *ᵥ mix u v = mix u v)
    (h : Silent q (raw q e k *ᵥ mix u v)) :
    Free (0, q) e k u ∧ Free (0, q) e k v := by
  rw [free_iff (n := 0), free_iff (n := 0)]
  exact response_mix had 0 (by simpa only [mul_zero, zero_mul, zero_smul, sub_zero])

end

/-!
## Removal of the gauge penalties

Test against the real raw solutions generated by exact c or F or
longitudinal connection. They realize arbitrary allowed measurements,
so the latter are all zero. We do the connection measurement first,
so the adjustment to the connection during the other tests is free.

With penalties removed, we can also conclude the beat tie.
-/

section

open Pack

open Internal RM.Icon

/-! ### Measurement projections -/

def exact₁ {I : Type} [Fintype I] (k h) :=
  wedge₀ (I := I) (column k) * icon₁ h

def exact₂ {I : Type} [Fintype I] (k h) :=
  wedge₁ (I := I) (column k) * icon₂ h

lemma gaugeR_apply (k h x) :
    gaugeR k h *ᵥ x = exact₁ k h *ᵥ rowC *ᵥ x := (mulVec_mulVec ..).symm

lemma gaugeD_apply (k h x) :
    gaugeD k h *ᵥ x = -(exact₂ k h *ᵥ rowF *ᵥ x) := by
  rw [gaugeD, neg_mulVec, mulVec_mulVec, exact₂]

lemma gaugeA_apply (k h x) :
    gaugeA k h *ᵥ x =
      (k ⬝ᵥ k) • (-Complex.I) • icon₁ h *ᵥ rowA *ᵥ x := by
  rw [gaugeA, ← mulVec_mulVec, smul_mulVec, smul_mulVec]

variable {q : S3} {e : Mat 4 4} {k : V 4} {h : Fin 4 → ℂ}

def vecRe (h : Fin 4 → ℂ) : V 4 := fun i => (h i).re
def vecIm (h : Fin 4 → ℂ) : V 4 := fun i => (h i).im

lemma vec_decomp (h) : column (vecRe h) + Complex.I • column (vecIm h) = h :=
  funext fun i => by
    rw [Pi.add_apply, Pi.smul_apply, column, column, vecRe, vecIm,
      smul_eq_mul, mul_comm, Complex.re_add_im]

lemma vec_of_real (hr : star h = h) : column (vecRe h) = h :=
  funext fun i => Complex.conj_eq_iff_re.mp (congrFun hr i)

lemma real_unit (hu : column k ⬝ᵥ h = 1) : k ⬝ᵥ vecRe h = 1 := by
  simpa only [dotProduct, column, vecRe, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] using congrArg Complex.re hu

lemma nonzero_unit (hu : column k ⬝ᵥ h = 1) : k ⬝ᵥ k ≠ 0 := by
  intro g
  apply zero_ne_one (α := ℝ)
  rw [← real_unit hu, dotProduct_self_eq_zero.mp g, zero_dotProduct]

lemma gaugeA_zero (hu : column k ⬝ᵥ h = 1) (x) :
    gaugeA k h *ᵥ x = 0 ↔ icon₁ h *ᵥ rowA *ᵥ x = 0 := by
  rw [gaugeA_apply, smul_eq_zero_iff_right (nonzero_unit hu),
    smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)]

structure Quiet (k h x) : Prop where
  A : gaugeA k h *ᵥ x = 0
  R : gaugeR k h *ᵥ x = 0
  D : gaugeD k h *ᵥ x = 0

lemma Quiet.zero {x} (hq : Quiet k h x) : penalty k h *ᵥ x = 0 := by
  simp only [penalty, gram, add_mulVec, ← mulVec_mulVec, hq.A, hq.R, hq.D, mulVec_zero, add_zero]

variable [IconAPI]

section
variable {I : Type} [Fintype I] (hu : column k ⬝ᵥ h = 1)
include hu

lemma icon_wedge (x : I → ℂ) : icon₁ h *ᵥ wedge₀ (column k) *ᵥ x = x := by
  classical
  rw [mulVec_mulVec, (Icon.mat _).cartan₀, hu, one_smul, one_mulVec]

lemma exact₁_wedge (x : I → ℂ) :
    exact₁ k h *ᵥ wedge₀ (column k) *ᵥ x = wedge₀ (column k) *ᵥ x := by
  rw [exact₁, ← mulVec_mulVec, icon_wedge hu]

lemma exact₁_closed {x} (hx : wedge₁ (I := I) (column k) *ᵥ x = 0) :
    exact₁ k h *ᵥ x = x := by
  classical
  have g := congrArg (· *ᵥ x) ((Icon.mat I).cartan₁ (column k) h)
  rwa [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, hu, one_smul, one_mulVec] at g

lemma exact₂_closed {x} (hx : wedge₂ (I := I) (column k) *ᵥ x = 0) :
    exact₂ k h *ᵥ x = x := by
  classical
  have g := congrArg (· *ᵥ x) ((Icon.mat I).cartan₂ (column k) h)
  rwa [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, hu, one_smul, one_mulVec] at g

lemma exact₂_wedge (x : Ix.one I → ℂ) :
    exact₂ k h *ᵥ wedge₁ (column k) *ᵥ x = wedge₁ (column k) *ᵥ x := by
  refine exact₂_closed hu ?_
  rw [mulVec_mulVec, (Icon.mat _).wedge₁_sq, zero_mulVec]
end

lemma gaugeR_zero (hu : column k ⬝ᵥ h = 1) (x) :
    gaugeR k h *ᵥ x = 0 ↔ icon₁ h *ᵥ rowC *ᵥ x = 0 := by
  rw [gaugeR_apply, exact₁, ← mulVec_mulVec]
  constructor
  · intro g; rw [← icon_wedge hu (icon₁ h *ᵥ rowC *ᵥ x), g, mulVec_zero]
  · intro g; rw [g, mulVec_zero]

/-! ### Testing on real freedoms -/

structure TestsFree (q e k h x) : Prop where
  adm : proj q *ᵥ x = x
  tests (u) (hu : Free (0, q) e k u) :
    star (gaugeA k h *ᵥ mark u) ⬝ᵥ gaugeA k h *ᵥ x +
    star (gaugeR k h *ᵥ mark u) ⬝ᵥ gaugeR k h *ᵥ x +
    star (gaugeD k h *ᵥ mark u) ⬝ᵥ gaugeD k h *ᵥ x = 0

omit [IconAPI] in
lemma gaugeA_mark (k h u) :
    gaugeA k h *ᵥ mark u =
    - (k ⬝ᵥ k) • (icon₁ h *ᵥ enc packA u.a) := by
  rw [gaugeA_apply, rowA_mark, mulVec_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_smul,
    neg_smul, one_smul, smul_neg]

variable {x : Ix.Phase → ℂ}

lemma TestsFree.A_test (hx : TestsFree q e k h x) (hu : column k ⬝ᵥ h = 1)
    (v) (hv : projectAlg (0, q) v = v) :
    star (enc alg v) ⬝ᵥ gaugeA k h *ᵥ x = 0 := by
  let u := onlyA (w₀ k v)
  have g := hx.tests u (free_long _ _ _ _ hv)
  rw [gaugeD_apply k h (mark u), rowF_mark, show u.F = 0 from rfl,
    _root_.map_zero, mulVec_zero, neg_zero, star_zero, zero_dotProduct, add_zero,
    gaugeR_apply k h (mark u), rowC_mark, show u.c = 0 from rfl, _root_.map_zero,
    mulVec_zero, star_zero, zero_dotProduct, add_zero, gaugeA_mark,
    show u.a = w₀ k v from rfl, packA, ← wedge₀_enc, icon_wedge hu, star_smul, star_trivial,
    smul_dotProduct, smul_eq_zero_iff_right (neg_ne_zero.mpr (nonzero_unit hu))] at g
  exact g

lemma TestsFree.A_test' (hx : TestsFree q e k h x) (hu : column k ⬝ᵥ h = 1)
    (u) (ha : Admissible (0, q) u) :
    star (gaugeA k h *ᵥ mark u) ⬝ᵥ gaugeA k h *ᵥ x = 0 := by
  have fix (n) : projectAlg (0, q) (i₁ n u.a) = i₁ n u.a := by
    rw [← i₁_map (projectAlg_lin _)]
    exact congrArg _ (fixOne ha).eq
  rw [gaugeA_mark]
  conv_lhs => lhs; rw [← vec_decomp h]
  rw [(Icon.mat _).icon₁_lin.map_add, (Icon.mat _).icon₁_lin.map_smul, add_mulVec, smul_mulVec,
    packA, icon₁_enc, icon₁_enc, star_smul, star_add, star_smul, smul_dotProduct,
    add_dotProduct, smul_dotProduct, hx.A_test hu _ (fix _), hx.A_test hu _ (fix _),
    smul_zero, add_zero, smul_zero]

open scoped ComplexOrder in
lemma TestsFree.A (hx : TestsFree q e k h x) (hu : column k ⬝ᵥ h = 1) :
    gaugeA k h *ᵥ x = 0 := by
  have ha := hx.adm
  rw [← decompose x, proj_mix_iff] at ha
  apply dotProduct_star_self_eq_zero.mp
  conv_lhs => lhs; rw [← decompose x]
  rw [mix, mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, smul_dotProduct,
    hx.A_test' hu _ ha.1, hx.A_test' hu _ ha.2, smul_zero, add_zero]

lemma TestsFree.CF_test (hx : TestsFree q e k h x) (hu : column k ⬝ᵥ h = 1)
    (a b) :
    star (wedge₀ (column k) *ᵥ enc lor a) ⬝ᵥ gaugeR k h *ᵥ x +
    star (-(wedge₁ (column k) *ᵥ enc packC b)) ⬝ᵥ gaugeD k h *ᵥ x = 0 := by
  obtain ⟨u, hf, hc, hd, -⟩ := free_extend (p := (0, q)) (e := e)
    (real_unit hu) (w₀ k a) (w₁ k b) (Wave.kin_long ..) ((Icon.real _).ww₁ ..)
  have g := hx.tests u hf
  rw [hx.A hu, dotProduct_zero, zero_add, gaugeR_apply k h (mark u), gaugeD_apply k h (mark u),
    rowC_mark, rowF_mark, hc, hd, packC, packF, ← wedge₀_enc, ← wedge₁_enc, exact₁_wedge hu,
    exact₂_wedge hu] at g
  exact g

omit [IconAPI] in
lemma test_enc {E I J : Type} [AddCommGroup E] [Module ℝ E] [Fintype I] [Fintype J]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (A : Matrix J I ℂ) {w}
    (h : ∀ u, star (A *ᵥ enc d u) ⬝ᵥ w = 0) (v) :
    star (A *ᵥ v) ⬝ᵥ w = 0 := by
  rw [← re_add_im d v, mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct,
    smul_dotProduct, h, h, smul_zero, add_zero]

open scoped ComplexOrder in
lemma TestsFree.quiet (hx : TestsFree q e k h x) (hu : column k ⬝ᵥ h = 1) :
    Quiet k h x := by
  refine ⟨hx.A hu, dotProduct_star_self_eq_zero.mp ?_, dotProduct_star_self_eq_zero.mp ?_⟩
  · conv_lhs => lhs; rw [gaugeR_apply, exact₁, ← mulVec_mulVec]
    refine test_enc lor _ (fun u => ?_) _
    have g := hx.CF_test hu u 0
    rwa [_root_.map_zero, mulVec_zero, neg_zero, star_zero, zero_dotProduct, add_zero] at g
  · conv_lhs => lhs; rw [gaugeD_apply, exact₂, ← mulVec_mulVec, ← neg_mulVec]
    refine test_enc packC _ (fun u => ?_) _
    have g := hx.CF_test hu 0 u
    rwa [_root_.map_zero, mulVec_zero, star_zero, zero_dotProduct, zero_add, ← neg_mulVec] at g

/-! ### Consequences -/

lemma remove_penalty {j}
    (hu : column k ⬝ᵥ h = 1) (had : proj q *ᵥ x = x)
    (hj : ∀ u, Free (0, q) e k u → star (mark u) ⬝ᵥ j = 0)
    (hx : Silent q ((raw q e k + penalty k h) *ᵥ x - j)) :
    Quiet k h x ∧ Silent q (raw q e k *ᵥ x - j) := by
  have ht : TestsFree q e k h x := by
    refine ⟨had, fun u hf => ?_⟩
    have g := hx.test (proj_mark_of hf.adm)
    rw [dotProduct_sub, hj u hf, sub_zero, add_mulVec, dotProduct_add, hf.orth had, zero_add] at g
    simpa only [penalty, gram, add_mulVec, dotProduct_add, ← mulVec_mulVec, star_adjoint_dot]
      using g
  have hq := ht.quiet hu
  rw [add_mulVec, hq.zero, add_zero] at hx
  exact ⟨hq, hx⟩

lemma kernel_reduce (hu : column k ⬝ᵥ h = 1) (v) :
    K q e k h *ᵥ v = 0 ↔
    inject k *ᵥ extract q h *ᵥ v = v ∧
    Quiet k h (extract q h *ᵥ v) ∧ Silent q (raw q e k *ᵥ extract q h *ᵥ v) := by
  rw [normal₀ hu]
  refine and_congr_right fun _ => ⟨fun hx => ?_, fun ⟨hq, hr⟩ => ?_⟩
  · have had : proj q *ᵥ extract q h *ᵥ v = extract q h *ᵥ v := by
      rw [mulVec_mulVec, proj_extract]
    simpa only [sub_zero] using remove_penalty (e := e) (j := 0) hu had
      (fun _ _ => dotProduct_zero _) (by simpa only [sub_zero])
  · rwa [add_mulVec, hq.zero, add_zero]

lemma tie (he : Regular e) {n v} {a : ℂ}
    (hb : Beat e k n) (hu : column k ⬝ᵥ h = 1)
    (hv : K q e k h *ᵥ v = a • ((conn q h)ᴴ *ᵥ probe e n n)) :
    probe e n n ⬝ᵥ (conn q h *ᵥ v) = 0 := by
  have hn : (bias : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr bias_ne
  let t := (a / (bias : ℂ)) / Complex.I
  have ha : a = Complex.I * t * (bias : ℂ) := by
    rw [show Complex.I * t = _ from mul_div_cancel₀ _ Complex.I_ne_zero, div_mul_cancel₀ _ hn]
  let j := a • (rowAᴴ *ᵥ probe e n n)
  rw [← rowA_extract, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_smul, normal hu] at hv
  have hy := real_unit hu
  have hj (u) (hf : Free (0, q) e k u) : star (mark u) ⬝ᵥ j = 0 := by
    unfold j
    rw [dotProduct_smul, reading_source, hf.tie he hy hb,
      Complex.ofReal_zero, mul_zero, smul_zero]
  have had : proj q *ᵥ extract q h *ᵥ v = extract q h *ᵥ v := by
    rw [mulVec_mulVec, proj_extract]
  have hs := (remove_penalty hu had hj hv.2).2
  unfold j at hs
  rw [ha] at hs
  rw [← rowA_extract, ← mulVec_mulVec]
  rw [← decompose (extract q h *ᵥ v)] at hs had ⊢
  obtain ⟨hl, hr⟩ := response_mix had t hs
  rw [mix, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, probe_mark, probe_mark,
    hl.tie he hy hb, hr.tie he hy hb, Complex.ofReal_zero, mul_zero, smul_zero, add_zero]

end

/-!
## Exact nullity

Off the cone we allow a complex contraction vector. The free
kinetic equation then eliminates all but longitudinal c; in this
subspace, gauge fixing detects even with the complex vector.

On the cone we need the count (and explicit polarizations) only
for a real contraction vector. The equations on the kernel then
separate over the real form. This identifies its underlying real
space with two copies of the real, gauge-fixed kinetic kernel.
-/

section

open Pack

open RM.Icon

/-! ### Kernel reduction -/

def getRe (q h v) := phaseRe (extract q h *ᵥ v)
def getIm (q h v) := phaseIm (extract q h *ᵥ v)

lemma extract_mix (q h v) :
    mix (getRe q h v) (getIm q h v) = extract q h *ᵥ v := decompose _

structure FreePair (q : S3) (e k h) (u v) : Prop where
  re : Free (0, q) e k u
  im : Free (0, q) e k v
  quiet : Quiet k h (mix u v)

variable [IconAPI]
variable {q : S3} {e : Mat 4 4} {k y : V 4} {h : Fin 4 → ℂ}
variable {u v : Phase} {x : Ix.State → ℂ}

lemma get_free (hu : column k ⬝ᵥ h = 1) (hx : K q e k h *ᵥ x = 0) :
    FreePair q e k h (getRe q h x) (getIm q h x) := by
  obtain ⟨_, hq, hs⟩ := (kernel_reduce hu x).mp hx
  rw [← extract_mix] at hq hs
  obtain ⟨ha, hb⟩ := free_mix (by rw [extract_mix, mulVec_mulVec, proj_extract]) hs
  exact ⟨ha, hb, hq⟩

lemma FreePair.realized (g : FreePair q e k h u v) (hu : column k ⬝ᵥ h = 1) :
    ∃ x, K q e k h *ᵥ x = 0 ∧ getRe q h x = u ∧ getIm q h x = v := by
  have he : extract q h *ᵥ inject k *ᵥ mix u v = mix u v := by
    rw [mulVec_mulVec, extract_inject q hu, proj_mix_iff]
    exact ⟨g.re.adm, g.im.adm⟩
  refine ⟨inject k *ᵥ mix u v, ?_⟩
  rw [kernel_reduce hu, getRe, getIm]
  rw [he, phaseRe_mix, phaseIm_mix]
  refine ⟨⟨rfl, g.quiet, ?_⟩, rfl, rfl⟩
  rw [Silent, mix, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul,
    g.re.silent, g.im.silent, smul_zero, add_zero]

omit [IconAPI] in
lemma split_enc {X I : Type} [AddCommGroup X] [Module ℝ X] (d : X ≃ₗ[ℝ] (I → ℝ))
    (a b : X) :
    enc d a + Complex.I • enc d b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro g
    have ha := congrArg (re d) g
    have hb := congrArg (im d) g
    rw [_root_.map_add, re_enc, re_I, im_enc, neg_zero, add_zero, _root_.map_zero] at ha
    rw [_root_.map_add, im_enc, im_I, re_enc, zero_add, _root_.map_zero] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    rw [_root_.map_zero, smul_zero, add_zero]

lemma FreePair.F_zero (g : FreePair q e k h u v) (he : Regular e)
    (hu : column k ⬝ᵥ h = 1) : u.F = 0 ∧ v.F = 0 := by
  have hz (z) (hz : Free (0, q) e k z) :
      exact₂ k h *ᵥ enc packF z.F = enc packF z.F :=
    exact₂_closed hu (by rw [packF, wedge₂_enc, hz.F_closed he, _root_.map_zero])
  have hd := g.quiet.D
  rwa [gaugeD_apply, neg_eq_zero, mix, mulVec_add rowF, mulVec_smul rowF, rowF_mark, rowF_mark,
    mulVec_add, mulVec_smul, hz u g.re, hz v g.im, split_enc] at hd

omit [IconAPI] in
lemma mix_A :
    rowA *ᵥ mix u v =
    -Complex.I • (enc packA u.a + Complex.I • enc packA v.a) := by
  rw [mix, mulVec_add, mulVec_smul, rowA_mark, rowA_mark, smul_add,
    smul_comm Complex.I (-Complex.I)]

lemma FreePair.zero (g : FreePair q e k h u v) (he : Regular e)
    (hu : column k ⬝ᵥ h = 1) (hc : u.c = 0) (hc' : v.c = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨f, f'⟩ := g.F_zero he hu
  obtain ⟨b, wa⟩ := g.re.endgame he hc f
  obtain ⟨b', wa'⟩ := g.im.endgame he hc' f'
  have hax : rowA *ᵥ mix u v = 0 := by
    rw [← exact₁_closed (x := rowA *ᵥ mix u v) hu, exact₁, ← mulVec_mulVec, (gaugeA_zero hu _).mp g.quiet.A, mulVec_zero]
    rw [mix_A, mulVec_smul, mulVec_add, mulVec_smul, packA, wedge₁_enc, wedge₁_enc, wa, wa',
      _root_.map_zero, smul_zero, add_zero, smul_zero]
  rw [mix_A, smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero), split_enc] at hax
  exact ⟨Prod.ext hax.1 (Prod.ext b (Prod.ext hc f)),
    Prod.ext hax.2 (Prod.ext b' (Prod.ext hc' f'))⟩

lemma kernel_ext (he : Regular e) (hu : column k ⬝ᵥ h = 1) (hx : K q e k h *ᵥ x = 0)
    (hc : (getRe q h x).c = 0 ∧ (getIm q h x).c = 0) : x = 0 := by
  obtain ⟨hl, hr⟩ := (get_free hu hx).zero he hu hc.1 hc.2
  rw [← ((kernel_reduce hu x).mp hx).1, ← extract_mix, hl, hr, mix, mark_zero,
    smul_zero, add_zero, mulVec_zero]

/-! ### Off-characteristic -/

section
variable [Wave.KineticAPI]

lemma off_closed (he : Regular e) (hne : k ⬝ᵥ raised e k ≠ 0)
    {c} (hc : Wave.kin e k c = 0) : w₁ k c = 0 := by
  have hz := Wave.KineticAPI.pole_kin he.det k c
  rw [hc, (Wave.KineticAPI.linear_pole ..).map_zero, quad_eq, eq_comm, sub_eq_zero] at hz
  exact (smul_eq_zero_iff_right hne).mp (by
    rw [← (w₁_lin k).map_smul, hz]
    exact (Icon.real _).ww₀ ..)

lemma FreePair.off (g : FreePair q e k h u v) (he : Regular e)
    (hu : column k ⬝ᵥ h = 1) (hne : k ⬝ᵥ raised e k ≠ 0) : u.c = 0 ∧ v.c = 0 := by
  have hz (z) (hz : Free (0, q) e k z) :
      exact₁ k h *ᵥ enc packC z.c = enc packC z.c :=
    exact₁_closed hu (by rw [packC, wedge₁_enc, off_closed he hne (hz.kin he), _root_.map_zero])
  have hr := g.quiet.R
  rwa [gaugeR_apply, mix, mulVec_add rowC, mulVec_smul rowC, rowC_mark, rowC_mark,
    mulVec_add, mulVec_smul, hz u g.re, hz v g.im, split_enc] at hr

theorem off_null (he : Regular e) (hne : k ⬝ᵥ raised e k ≠ 0)
    (hu : column k ⬝ᵥ h = 1) : IsUnit (K q e k h) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨x, hx, hg⟩
  exact hx (kernel_ext he hu hg ((get_free hu hg).off he hu hne))
end

/-! ### Gauge-fixed real polarizations -/

structure Mode (p e k y) (u : Phase) : Prop where
  free : Free p e k u
  F : u.F = 0
  C : i₁ y u.c = 0
  A : i₁ y u.a = 0

lemma modes_iff (he : Regular e) (hu : column k ⬝ᵥ column y = 1) :
    FreePair q e k (column y) u v ↔ Mode (0, q) e k y u ∧ Mode (0, q) e k y v := by
  have ha : gaugeA k (column y) *ᵥ mix u v = 0 ↔ i₁ y u.a = 0 ∧ i₁ y v.a = 0 := by
    rw [gaugeA_zero hu, mix_A, mulVec_smul,
      smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero),
      mulVec_add, mulVec_smul, packA, icon₁_enc, icon₁_enc, split_enc]
  have hc : gaugeR k (column y) *ᵥ mix u v = 0 ↔ i₁ y u.c = 0 ∧ i₁ y v.c = 0 := by
    rw [gaugeR_zero hu, mix, mulVec_add rowC, mulVec_smul rowC, rowC_mark, rowC_mark,
      mulVec_add, mulVec_smul, packC, icon₁_enc, icon₁_enc, split_enc]
  constructor
  · intro g
    obtain ⟨F, F'⟩ := g.F_zero he hu
    obtain ⟨a, a'⟩ := ha.mp g.quiet.A
    obtain ⟨c, c'⟩ := hc.mp g.quiet.R
    exact ⟨⟨g.re, F, c, a⟩, ⟨g.im, F', c', a'⟩⟩
  · rintro ⟨g, g'⟩
    refine ⟨g.free, g'.free, ha.mpr ⟨g.A, g'.A⟩, hc.mpr ⟨g.C, g'.C⟩, ?_⟩
    rw [gaugeD_apply, mix, mulVec_add rowF, mulVec_smul rowF, rowF_mark, rowF_mark, g.F, g'.F,
      _root_.map_zero, smul_zero, add_zero, mulVec_zero, neg_zero]

lemma get_modes (he : Regular e) (hu : column k ⬝ᵥ h = 1) (hr : star h = h)
    (hx : K q e k h *ᵥ x = 0) :
    Mode (0, q) e k (vecRe h) (getRe q h x) ∧ Mode (0, q) e k (vecRe h) (getIm q h x) := by
  apply (modes_iff he (by rw [vec_of_real hr, hu])).mp
  rw [vec_of_real hr]
  exact get_free hu hx

lemma modes_lift (he : Regular e) (hu : column k ⬝ᵥ h = 1) (hr : star h = h)
    (g : Mode (0, q) e k (vecRe h) u) (g' : Mode (0, q) e k (vecRe h) v) :
    ∃ x, K q e k h *ᵥ x = 0 ∧ getRe q h x = u ∧ getIm q h x = v := by
  refine FreePair.realized ?_ hu
  rw [← vec_of_real hr]
  exact (modes_iff he (by rw [vec_of_real hr, hu])).mpr ⟨g, g'⟩

/-! ### On-characteristic count -/

section
open Module

omit [IconAPI] in
lemma dim_bridge {E F : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (S : Submodule ℂ E) (T : Submodule ℝ F)
    (l r : E →ₗ[ℝ] F)
    (h : ∀ x, x ∈ S → l x ∈ T ∧ r x ∈ T)
    (hi : ∀ x, x ∈ S → l x = 0 ∧ r x = 0 → x = 0)
    (hs : ∀ y z, y ∈ T → z ∈ T → ∃ x, x ∈ S ∧ l x = y ∧ r x = z) :
    finrank ℂ S = finrank ℝ T := by
  let a : S →ₗ[ℝ] T × T :=
    { toFun := fun x => (⟨l x, (h x x.2).1⟩, ⟨r x, (h x x.2).2⟩)
      map_add' := fun x y => Prod.ext (Subtype.ext (l.map_add x y)) (Subtype.ext (r.map_add x y))
      map_smul' := fun c x =>
        Prod.ext (Subtype.ext (l.map_smul c x)) (Subtype.ext (r.map_smul c x)) }
  have hb : Function.Bijective a := by
    constructor
    · refine (injective_iff_map_eq_zero a).mpr (fun x hx => Subtype.ext (hi x x.2 ?_))
      exact ⟨congrArg Subtype.val (congrArg Prod.fst hx), congrArg Subtype.val (congrArg Prod.snd hx)⟩
    · rintro ⟨y, z⟩
      obtain ⟨x, hx, h₁, h₂⟩ := hs y z y.2 z.2
      exact ⟨⟨x, hx⟩, Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩
  have hd := (LinearEquiv.ofBijective a hb).finrank_eq
  have two : finrank ℝ ℂ = 2 := by
    rw [finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  rw [← finrank_mul_finrank ℝ ℂ, two, finrank_prod, ← two_mul] at hd
  exact mul_left_cancel₀ (by decide) hd

variable [Wave.LiftAPI] [Wave.KineticAPI]

def cSlice (e : Mat 4 4) (k y : V 4) : Submodule ℝ (Frm LorAlg) :=
  LinearMap.ker ((Wave.LiftAPI.linear_kin e k).mk' _) ⊓
    LinearMap.ker ((i₁_lin y).mk' _)

omit [Wave.KineticAPI] in
lemma cSlice_mem {c} : c ∈ cSlice e k y ↔ Wave.kin e k c = 0 ∧ i₁ y c = 0 := Iff.rfl

omit [IconAPI] [Wave.LiftAPI] [Wave.KineticAPI] in
lemma i₁_contract {E : Type} [AddCommGroup E] [Module ℝ E] (n) (x : Frm E) :
    i₁ n x = contract4 n x := (sum4_eq ..).symm

lemma cSlice_size (he : Regular e) (hu : k ⬝ᵥ y = 1)
    (hn : k ⬝ᵥ raised e k = 0) :
    finrank ℝ (cSlice e k y) = 2 := by
  rw [Wave.KineticAPI.finrank_kernel he.det (k := k) (h := y), quad_eq, ite_eq_left hn]
  · rw [← i₁_contract]; exact hu
  · intro; rw [cSlice_mem, i₁_contract]

omit [Wave.KineticAPI] in
lemma Mode.c_mem {p} (g : Mode p e k y u) (he : Regular e) :
    u.c ∈ cSlice e k y := cSlice_mem.mpr ⟨g.free.kin he, g.C⟩

omit [Wave.KineticAPI] in
lemma realizes_c (p) (hu : k ⬝ᵥ y = 1) (c) (hc : c ∈ cSlice e k y) :
    ∃ u, Mode p e k y u ∧ u.c = c := by
  obtain ⟨hkin, hg⟩ := cSlice_mem.mp hc
  obtain ⟨u, hf, hc, hz, ha⟩ := free_extend (p := p) hu c 0 hkin (w₂_lin _).map_zero
  exact ⟨u, ⟨hf, hz, hc.symm ▸ hg, ha⟩, hc⟩

theorem on_null (he : Regular e) (hu : column k ⬝ᵥ h = 1)
    (hr : star h = h) (hn : k ⬝ᵥ raised e k = 0) :
    finrank ℂ (LinearMap.ker (K q e k h).toLin') = 2 := by
  have hc : IsLinearMap ℝ Phase.c := by poly_fam
  let c := hc.mk' _
  let E := (extract q h).toLin'.restrictScalars ℝ
  rw [← cSlice_size he (real_unit hu) hn]
  refine dim_bridge _ _ (c ∘ₗ phaseRe ∘ₗ E) (c ∘ₗ phaseIm ∘ₗ E)
    ?_ (fun x hx => kernel_ext he hu hx) ?_
  · intro x hx
    obtain ⟨g, g'⟩ := get_modes he hu hr hx
    exact ⟨g.c_mem he, g'.c_mem he⟩
  · intro y z hy hz
    obtain ⟨u, g, rfl⟩ := realizes_c (0, q) (real_unit hu) _ hy
    obtain ⟨v, g', rfl⟩ := realizes_c (0, q) (real_unit hu) _ hz
    obtain ⟨x, hx, hy, hz⟩ := modes_lift he hu hr g g'
    exact ⟨x, hx, congrArg Phase.c hy, congrArg Phase.c hz⟩

end

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil
