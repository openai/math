module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabAPI
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Residual recovery: retarded recurrence and applications

Proof of `RecoveryAPI`. The first part is a recurrence argument
and exact recovery; the second treats perturbed coefficients and
high derivatives.

Missing rows are recovered using the compatibility identities
(Bianchi and the forbidden low slot):
`divRes r = model u r`, `law u r = 0` for `r = T u`.

Suppose `r` solves these and `project m r = 0`, for coframe m of u.
We exhibit a homogeneous retarded recurrence for r:

* Change representation by invertible `encode`.
  Then, importantly, we still control the exterior derivative
  of the result in terms of r itself: see `strain`.
* Thus up to a low-slot correction we recover encoded r as a
  retarded primitive, `beat`. Here we use the projected equations.
* Compute that correction using the **lower rows**, where we
  already obtained r as a primitive. Here we use the algebraic law.
* Decode. The resulting recurrence operator `echo` on quiet inputs
  has a smoothing kernel on each path (primitive). Thus contracts
  in sufficiently steep exponential weights.

In fact we can do this on a backward cone, giving exact recovery.
Elsewhere we use the formulas more generally for two kinds of approximate
recovery: during stability, and in the parametrix proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll PolyFamily RealArith
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

namespace Rescue
open Size.Extensions

open Panel Rules Set

variable {P E F G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Linear valves: pointwise multipliers -/

structure Valve (P E F : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  val : P → E → F
  lin p : IsLinearMap ℝ (val p)
  cd e : ContDiff ℝ ∞ (fun p => val p e)

namespace Valve
variable (v : Valve P E F) {p : Fld P} {f : Fld E}

def run (p : Fld P) (f : Fld E) : Fld F :=
  fun x => v.val (p x) (f x)

lemma run_lin (p : Fld P) : IsLinearMap ℝ (v.run p) where
  map_add _ _ := funext fun _ => (v.lin _).map_add ..
  map_smul _ _ := funext fun _ => (v.lin _).map_smul ..

lemma run_eqOn {g : Fld E} {s : Set (V 4)} (h : s.EqOn f g) :
    s.EqOn (v.run p f) (v.run p g) :=
  fun _ hx => congrArg _ (h hx)

variable [FiniteDimensional ℝ E]

def matrix (p : P) : E →L[ℝ] F := (v.lin p).tubeCL

def mat (p : Fld P) := v.matrix ∘ p

lemma smooth : ContDiff ℝ ∞ v.matrix :=
  contDiffOn_univ.mp <| contDiffOn_clm_apply.mpr fun e => (v.cd e).contDiffOn

lemma fine_mat (hp : Fine p) : Fine (v.mat p) := hp.post fun _ => v.smooth.contDiffAt

lemma fine (hp : Fine p) (hf : Fine f) : Fine (v.run p f) :=
  (v.fine_mat hp).bilin (.id ..) hf

lemma quiet [Setup] [UIdx] (hp : Fine p) (hf : Quiet f) : Quiet (v.run p f) :=
  Quiet.bilin (.id ..) (v.fine_mat hp) hf

lemma bounded {s : Set P} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ s, ‖v.matrix p‖ ≤ C := by
  obtain ⟨C,h⟩ := hs.exists_bound_of_continuousOn v.smooth.continuous.continuousOn
  exact ⟨_,le_max_left 0 C,fun p hp => (h p hp).trans (le_max_right ..)⟩

end Valve

/-! ## Compatibility -/

def co (u : Fld Split) := Split.cof ∘ u

lemma fine_co {u : Fld Split} (hu : Fine u) : Fine (co u) :=
  without_expected_type hu.map linear.Split.cof

def model : Valve Split Res DivRes where
  val u r := u.divDiv 0 r 0
  lin _ := by poly_fam
  cd _ := by poly_fam

def law : Valve Split Res LorAlg where
  val u r := lowSlot u.e (r.H + pack12 u.a (de r.F))
  lin _ := by poly_fam
  cd _ := by poly_fam

lemma fine_T {u : Fld Split} (hu : Fine u) : Fine (T u) :=
  (hu.pair hu.parts).post (φ := fun p : Split × Frm Split => p.1.resDiv (ofPartials p.2) 0)
    (by intro; poly_fam)

section
variable [DivAPI]

lemma bianchi {u : Fld Split} (hu : Fine u) : divRes (T u) = model.run u (T u) := by
  funext x
  have e : srcErrAt (u x).I (u x).A 0 x 0 = 0 := by
    rw [srcErrAt, Pi.zero_apply, show parts (0 : Fld Current) x = 0 from funext fun _ => pd_zero,
      linear.d₃.map_zero]
    exact (plin% (fun y => srcErr _ _ y 0 0)).map_zero
  have h := DivAPI.div_split_div (u := u) (Y := 0) (z := x) hu.low (differentiableAt_const 0) 0
  rw [e] at h
  exact h

lemma allowed (u : Fld Split) : law.run u (T u) = 0 := by
  funext x
  simp only [T, resDivAt, Valve.run, Pi.zero_apply]
  rw [← DivAPI.toDiv_res]
  let r := (u x).res (splitD u x) 0
  change lowSlot _ ((r.H - pack12 (u x).a (de r.F)) + pack12 (u x).a (de r.F)) = 0
  rw [sub_add_cancel]
  change lowSlot _ (resH _ _ _ _) = _
  rw [lowSlot_resH, (plin% (asymSource _)).map_zero, linear.LorAlg.dual.map_zero, smul_zero]

end

section
variable {f g : Fld Res}

lemma fine_div (hf : Fine f) : Fine (divRes f) :=
  without_expected_type hf.parts.map linear.divOf

lemma div_sub (hf : Fine f) (hg : Fine g) : divRes (f-g) = divRes f - divRes g := by
  funext x
  have : parts (f-g) x = _ := funext fun _ => pd_sub (hf.diff x) (hg.diff x)
  rw [divRes, this]
  exact linear.divOf.map_sub ..

lemma div_smul (f : Fld Res) (c : ℝ) : divRes (c • f) = c • divRes f := by
  funext x
  have : parts (c • f) x = _ := funext fun _ => pd_const_smul c
  rw [divRes, this]
  exact linear.divOf.map_smul ..

lemma div_pds (hf : Fine f) (l : Word) : divRes (pds l f) = pds l (divRes f) := by
  unfold divRes
  rw [hf.parts.pdsMap linear.divOf, hf.pdsParts]

variable [Setup] [UIdx]

lemma quiet_div (hf : Quiet f) : Quiet (divRes f) :=
  without_expected_type hf.parts.map linear.divOf

variable {s : Set (V 4)}

lemma eq_div (hs : Start s) (hf : Fine f) (hg : Fine g) (h : s.EqOn f g) :
    s.EqOn (divRes f) (divRes g) :=
  fun _ hx => congrArg divOf (hs.eq_parts hf hg h hx)

lemma eq_T {u v : Fld Split} (hs : Start s) (hu : Fine u) (hv : Fine v) (h : s.EqOn u v) :
    s.EqOn (T u) (T v) := by
  intro x hx
  rw [T, T, resDivAt, resDivAt, splitD, splitD, h hx, hs.eq_parts hu hv h hx]

end

/-! ## A single primitive -/

section
variable [Setup]

def zip [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (W : Wavelet E F) (V : Wavelet P G) : Wavelet (E × P) (F × G) where
  density v := (W.density v).prodMap (V.density v)
  off v h := by rw [W.off v h, V.off v h]; rfl
  cd := contDiffOn_univ.mp <| contDiffOn_clm_apply.mpr fun _ =>
    ((W.cd.clm_apply contDiff_const).prodMk (V.cd.clm_apply contDiff_const)).contDiffOn

def primitive : Wavelet DivRes Res :=
  zip H₂ (zip H₃ (zip H₄ grout))

variable [UIdx]

lemma row_E {d : Fld DivRes} (hd : Fine d) (x : V 4) :
    (primitive.send d x).E = H₂.send (DivRes.dE ∘ d) x :=
  congrFun (primitive.act_map (.range reach) _ linear.DivRes.dE.tubeCL linear.Res.E.tubeCL
    (fun _ _ => rfl) hd).symm x

lemma row_F {d : Fld DivRes} (hd : Fine d) (x : V 4) :
    (primitive.send d x).F = H₃.send (DivRes.dF ∘ d) x :=
  congrFun (primitive.act_map (.range reach) _ linear.DivRes.dF.tubeCL linear.Res.F.tubeCL
    (fun _ _ => rfl) hd).symm x

lemma row_G {d : Fld DivRes} (hd : Fine d) (x : V 4) :
    (primitive.send d x).G = H₄.send (DivRes.dG ∘ d) x :=
  congrFun (primitive.act_map (.range reach) _ linear.DivRes.dG.tubeCL linear.Res.G.tubeCL
    (fun _ _ => rfl) hd).symm x

lemma row_H {d : Fld DivRes} (hd : Fine d) (x : V 4) :
    (primitive.send d x).H = grout.send (DivRes.dH ∘ d) x :=
  congrFun (primitive.act_map (.range reach) _ linear.DivRes.dH.tubeCL linear.Res.H.tubeCL
    (fun _ _ => rfl) hd).symm x

def wash (f : Fld Res) : Fld Res := f - primitive.send (divRes f)

variable {f g : Fld Res}

lemma quiet_wash (hf : Quiet f) : Quiet (wash f) :=
  hf.sub (primitive.quiet_send (quiet_div hf))

lemma wash_sub (hf : Fine f) (hg : Fine g) : wash (f-g) = wash f - wash g := by
  rw [wash, div_sub hf hg, primitive.send_sub (fine_div hf) (fine_div hg), wash, wash]
  abel

lemma wash_pds (hf : Quiet f) (l : Word) : wash (pds l f) = pds l (wash f) := by
  rw [wash, div_pds hf.toFine, primitive.send_pds (quiet_div hf), wash,
    hf.toFine.pdsSub (primitive.fine_send (fine_div hf.toFine))]

lemma eq_wash {s : Set (V 4)} (hs : Start s) (hf : Fine f) (hg : Fine g) (h : s.EqOn f g) :
    s.EqOn (wash f) (wash g) :=
  fun _ hx => congrArg₂ (· - ·) (h hx) (primitive.send_congr hs (eq_div hs hf hg h) hx)

end

section
variable {f : Fld Res}

lemma parts_map [FiniteDimensional ℝ E] {p : Fld E} (hp : Fine p)
    {L : E → F} (h : IsLinearMap ℝ L) (x : V 4) :
    parts (L ∘ p) x = L ∘ parts p x :=
  funext fun i => congrFun (hp.pdMap h i) x

lemma div_E (hf : Fine f) : DivRes.dE ∘ divRes f = edge₁ (Res.E ∘ f) := by
  funext x
  rw [edge₁, parts_map hf linear.Res.E]; rfl

lemma div_F (hf : Fine f) : DivRes.dF ∘ divRes f = edge₂ (Res.F ∘ f) := by
  funext x
  rw [edge₂, parts_map hf linear.Res.F]; rfl

lemma div_G (hf : Fine f) : DivRes.dG ∘ divRes f = edge₃ (Res.G ∘ f) := by
  funext x
  rw [edge₃, parts_map hf linear.Res.G]; rfl

lemma div_H (hf : Fine f) : DivRes.dH ∘ divRes f = edge₃ (Res.H ∘ f) := by
  funext x
  rw [edge₃, parts_map hf linear.Res.H]; rfl

lemma wash_eq [Setup] [UIdx] (h : Span) (hf : Quiet f) {x : V 4} (hx : x ∈ slab) :
    wash f x =
    (edge₀ (H₁.send (Res.E ∘ f)) x,
     edge₁ (H₂.send (Res.F ∘ f)) x,
     edge₂ (H₃.send (Res.G ∘ f)) x,
     purify (Res.H ∘ f) x) := by
  erw [wash, Pi.sub_apply, sub_eq_iff_eq_add]
  have hd := fine_div hf.toFine
  refine Eq.symm (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change _ + Res.E _ = _
    rw [row_E hd, div_E hf.toFine]
    exact cartan₁ h (hf.map linear.Res.E) hx
  · change _ + Res.F _ = _
    rw [row_F hd, div_F hf.toFine]
    exact cartan₂ h (hf.map linear.Res.F) hx
  · change _ + Res.G _ = _
    rw [row_G hd, div_G hf.toFine]
    exact cartan₃ h (hf.map linear.Res.G) hx
  · change purify (Res.H ∘ f) x + Res.H _ = _
    rw [row_H hd, div_H hf.toFine, purify, Pi.sub_apply, sub_add_cancel]
    rfl

end

/-! ## Representation -/

def encode : Valve Mtx Res Res where
  val m y := (y.E, y.F, y.G, fileAt m y.H)
  lin _ := by poly_fam
  cd _ := by poly_fam

def decode [Setup] : Valve Mtx Res Res where
  val m y := (y.E, y.F, y.G, each (unsealMat m) y.H)
  lin _ := by poly_fam [unsealMat]
  cd _ := by poly_fam [unsealMat]; exact blanket_cd.contDiffAt

lemma decode_encode [Setup] {m : Mtx} (hm : m ∈ port.range) (y : Res) :
    decode.val m (encode.val m y) = y :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (unseal_file hm _)))

def weave : Valve Mtx Res Res where
  val m y := (y.E, y.F, y.G, trail m y.H)
  lin _ := by poly_fam
  cd _ := by poly_fam

def nick : Valve Mtx Res LorAlg where
  val m y := lowSlot (colegs m) y.H
  lin _ := by poly_fam
  cd _ := by poly_fam

def slip : Valve Mtx LorAlg Res where
  val m t := (0,0,0, stain m t)
  lin _ := by poly_fam
  cd _ := by poly_fam

lemma weave_eq (m : Fld Mtx) (y : Fld Res) :
    weave.run m y = encode.run m y - slip.run m (nick.run m y) :=
  funext fun _ => Prod.ext (sub_zero _).symm
    (Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm rfl))

section
variable [Setup] [UIdx] {m : Fld Mtx} {y : Fld Res}

lemma project_eq (h : Span) (hm : Fine m) (hy : Quiet y) :
    slab.EqOn (project m y) (wash (weave.run m y)) :=
  fun _ hx => (wash_eq h (weave.quiet hm hy) hx).symm

lemma f_row (h : Span) (m : Fld Mtx) (hy : Quiet y) {x : V 4} (hx : x ∈ slab) :
    (project m y x).F + (primitive.send (divRes y) x).F = (y x).F := by
  rw [row_F (fine_div hy.toFine), div_F hy.toFine]
  exact cartan₂ h (hy.map linear.Res.F) hx

end

/-- Data for strain: coframe and partials. -/
def rollers (m : Fld Mtx) := fun x => (m x, parts m x)

lemma fine_rollers {m : Fld Mtx} (hm : Fine m) : Fine (rollers m) := hm.pair hm.parts

def liftBox : Valve (Mtx × Frm Mtx) (Res × DivRes) DivRes where
  val p y := (y.2.dE, y.2.dF, y.2.dG,
    rub p.1 p.2 y.1.H + both (sealMat p.1) y.2.dH)
  lin _ := by poly_fam
  cd y := by
    poly_fam [rub]
    exact without_expected_type
      (rub_cd.comp (f := fun p : Mtx × Frm Mtx => (p.1,p.2,y.1.H)) (by poly_fam)).contDiffAt

def strain (m : Fld Mtx) (y : Fld Res) (z : Fld DivRes) :=
  liftBox.run (rollers m) (fun x => (y x, z x))

section
variable {m : Fld Mtx} {y : Fld Res}

lemma div_encode (hm : Fine m) (hy : Fine y) :
    divRes (encode.run m y) = strain m y (divRes y) := by
  have hf := encode.fine hm hy
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (congrFun (div_E hf) x).trans (congrFun (div_E hy) x).symm
  · exact (congrFun (div_F hf) x).trans (congrFun (div_F hy) x).symm
  · exact (congrFun (div_G hf) x).trans (congrFun (div_G hy) x).symm
  · refine (congrFun (div_H hf) x).trans ?_
    exact (d_fileAt (h := Res.H ∘ y) (hm.diff x) ((hy.map linear.Res.H).diff x)).trans
      (congrArg (fun v => rub (m x) (parts m x) (y x).H + both (sealMat (m x)) v)
        (congrFun (div_H hy) x).symm)

variable [Setup] [UIdx]

lemma quiet_strain {z : Fld DivRes} (hm : Fine m) (hy : Quiet y) (hz : Quiet z) :
    Quiet (strain m y z) :=
  liftBox.quiet (fine_rollers hm) (hy.pair hz)

/-- Primitive reconstruction. -/
lemma recover (h : Span) (hm : Fine m) (hy : Quiet y) :
    slab.EqOn (encode.run m y)
      (project m y + primitive.send (strain m y (divRes y)) +
        wash (slip.run m (nick.run m y))) := by
  intro x hx
  rw [Pi.add_apply, Pi.add_apply, project_eq h hm hy hx, weave_eq,
    wash_sub (encode.fine hm hy.toFine) (slip.fine hm (nick.fine hm hy.toFine)),
    wash, div_encode hm hy.toFine, Pi.sub_apply, Pi.sub_apply]
  abel

end

/-! ## The recurrence -/

def tooth (u : Split) (f : Two TAlg) : LorAlg :=
  lowSlot u.e (pack12 u.a (de f))

lemma law_eq (u : Split) (y : Res) :
    law.val u y = nick.val u.cof y + tooth u y.F :=
  bi.lowSlot.add_right ..

def tap : Valve Split Res Res where
  val u y := (0,0,0, stain u.cof (-tooth u y.F))
  lin _ := by poly_fam
  cd _ := by poly_fam

section
variable [Setup] [UIdx]

def beat (u : Fld Split) (y : Fld Res) :=
  primitive.send (strain (co u) y (model.run u y))

def echo (u : Fld Split) (y : Fld Res) :=
  decode.run (co u) (beat u y + wash (tap.run u (beat u y)))

variable {s : Set (V 4)} {u : Fld Split} {y z : Fld Res}

lemma quiet_beat (hu : Fine u) (hy : Quiet y) : Quiet (beat u y) :=
  primitive.quiet_send (quiet_strain (fine_co hu) hy (model.quiet hu hy))

lemma quiet_echo (hu : Fine u) (hy : Quiet y) : Quiet (echo u y) :=
  decode.quiet (fine_co hu)
    ((quiet_beat hu hy).add (quiet_wash (tap.quiet hu (quiet_beat hu hy))))

/-- A projected solution satisfying the compatibility equations in
a start region continues to be reproduced there after applying echo. -/
lemma recurrent (h : Span) (hs : Start s)
    (hu : Fine u) (hy : Quiet y) (range : ∀ x ∈ s, co u x ∈ port.range)
    (hp : s.EqOn (project (co u) y) 0)
    (hd : s.EqOn (divRes y) (model.run u y))
    (hl : s.EqOn (law.run u y) 0)
    (hz : Quiet z) (e : s.EqOn y z) :
    s.EqOn y (echo u z) := by
  have hm := fine_co hu
  have base : s.EqOn (primitive.send (strain (co u) y (divRes y))) (beat u z) :=
    primitive.send_congr hs (liftBox.run_eqOn (fun _ hx =>
      Prod.ext (e hx) ((hd hx).trans (model.run_eqOn e hx))))
  have row {x} (hx : x ∈ s) : (y x).F = (beat u z x).F := by
    rw [← f_row h (co u) hy (hs.sub hx), hp hx, Pi.zero_apply, linear.Res.F.map_zero,
      zero_add, ← base hx, row_F (fine_div hy.toFine),
      row_F (quiet_strain hm hy (quiet_div hy)).toFine]
    rfl
  have wax : s.EqOn (slip.run (co u) (nick.run (co u) y)) (tap.run u (beat u z)) := by
    intro x hx
    have b := eq_neg_of_add_eq_zero_left ((law_eq (u x) (y x)).symm.trans (hl hx))
    rw [row hx] at b
    exact congrArg (slip.val (co u x)) b
  have same := eq_wash hs (slip.fine hm (nick.fine hm hy.toFine))
    (tap.fine hu (quiet_beat hu hz).toFine) wax
  intro x hx
  have r := recover h hm hy (hs.sub hx)
  rw [Pi.add_apply, Pi.add_apply, hp hx, Pi.zero_apply, zero_add, base hx, same hx] at r
  exact (decode_encode (range x hx) _).symm.trans (congrArg (decode.val (co u x)) r)

end

/-! ## Exponential estimate -/

section
variable [Setup] [SlabAPI]

lemma wash_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ [UIdx], Span → ∀ {Λ}, 0 ≤ Λ →
    ∀ {y}, Quiet y → mass Λ (wash y) ≤ C * mass Λ y := by
  obtain ⟨c,hc,h⟩ := SlabAPI.smoothing primitive
  let D := linear.divOf.tubeCL
  let L (i : Fin 4) := D.comp (ContinuousLinearMap.single ℝ _ i)
  refine ⟨1 + ∑ i, c * ‖L i‖, by positivity, ?_⟩
  intro _ hb Λ hΛ y hy
  rw [add_mul, one_mul, Finset.sum_mul]
  refine (localMass.sub hy.cont (primitive.quiet_send (quiet_div hy)).cont).trans
    (add_le_add le_rfl ?_)
  let a (i : Fin 4) (x : V 4) := L i (y x)
  have ha i : Quiet (a i) := hy.lin _
  have hi i := ((ha i).pd i).toFine
  have e : divRes y = ∑ i, pd i (a i) := by
    funext x
    rw [Finset.sum_apply]
    change D (parts y x) = _
    rw [← Finset.univ_sum_single (parts y x), map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrFun (hy.toFine.pdMap (L i).isLinear i) x).symm
  rw [e, primitive.send_sum _ (fun i _ => hi i), Finset.sum_fn]
  refine (localMass.sum _ (fun i _ => (primitive.fine_send (hi i)).cont)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact (h hb hΛ reach_pos.le (ha i) i).trans (mul_le_mul_of_nonneg_left
    (localMass.lin (L i) hy.cont) hc.le)

omit [SlabAPI] in
lemma Valve.mass_bound [FiniteDimensional ℝ E] (v : Valve P E F) {s : Set P} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [UIdx] (Λ : ℝ) {p}, Fine p → (∀ x ∈ slab, p x ∈ s) →
      ∀ {f}, Fine f → mass Λ (v.run p f) ≤ C * mass Λ f := by
  obtain ⟨C,hC,h⟩ := v.bounded hs
  exact ⟨_,hC,fun _ _ hp hs _ hf => localMass.le_mul (v.fine hp hf).cont hf.cont hC
    (fun x hx => (v.matrix _).le_of_opNorm_le (h _ (hs x hx)) _)⟩

lemma contractEcho {s : Set Split} {t : Set (Mtx × Frm Mtx)}
    (hs : IsCompact s) (ht : IsCompact t) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ [UIdx], Span → ∀ {u}, Fine u →
      (∀ x ∈ slab, u x ∈ s) → (∀ x ∈ slab, rollers (co u) x ∈ t) →
      ∀ {y}, Quiet y → mass Λ (echo u y) ≤ (1/2) * mass Λ y := by
  obtain ⟨a,ha,A⟩ := model.mass_bound hs
  obtain ⟨b,hb,B⟩ := liftBox.mass_bound ht
  obtain ⟨c,hc,C⟩ := tap.mass_bound hs
  obtain ⟨d,hd,D⟩ := wash_bound
  obtain ⟨e,he,E⟩ := decode.mass_bound (ht.image continuous_fst)
  let f := (reach+2) * primitive.fee
  have hf : 0 ≤ f := mul_nonneg (by rarith [reach_pos]) primitive.fee_nonneg
  let R := f * (b*(1+a))
  let S := e * (1+d*c)
  let Λ := 2 * (S*R)
  have hΛ : 0 ≤ Λ := by unfold Λ S R; positivity
  refine ⟨_,hΛ,?_⟩
  intro _ h u hu hs ht y hy
  have hm := fine_co hu
  have hz := model.quiet hu hy
  have hr := quiet_beat hu hy
  have hi : (1+Λ) * mass Λ (beat u y) ≤ R * mass Λ y := by
    unfold R
    conv_rhs => simp only [mul_assoc, add_mul, one_mul]
    refine (primitive.mass_send hΛ (quiet_strain hm hy hz)).trans
      (mul_le_mul_of_nonneg_left ?_ hf)
    refine (B _ (fine_rollers hm) ht (hy.pair hz).toFine).trans (mul_le_mul_of_nonneg_left ?_ hb)
    exact (localMass.pair hy.cont hz.cont).trans (add_le_add le_rfl (A _ hu hs hy.toFine))
  have hj : mass Λ (echo u y) ≤ S * mass Λ (beat u y) := by
    have hq := tap.quiet hu hr
    have hw := quiet_wash hq
    unfold S
    rw [mul_assoc, add_mul, one_mul, mul_assoc]
    refine (E _ hm (fun x hx => ⟨_,ht x hx,rfl⟩) (hr.add hw).toFine).trans
      (mul_le_mul_of_nonneg_left ?_ he)
    refine (localMass.add hr.cont hw.cont).trans (add_le_add le_rfl ?_)
    exact (D h hΛ hq).trans (mul_le_mul_of_nonneg_left (C _ hu hs hr.toFine) hd)
  refine hj.trans (le_of_mul_le_mul_left ?_ (show 0 < 1+Λ by positivity))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hi (by unfold S; positivity)).trans ?_
  rw [← mul_assoc, ← mul_assoc (1+Λ)]
  exact mul_le_mul_of_nonneg_right (by unfold Λ; rarith) mass_nonneg

end

/-! ## Iteration on cones -/

section
open Tube.Extensions SmoothBranching.Extensions
open scoped DecArith
open MeasureTheory _root_.Filter Topology
variable [Setup] [UIdx]

lemma local_zero (h : Span) {f : Fld E} (hf : Fine f) {s : Set (V 4)}
    (hs : IsOpen s) {Λ : ℝ} (h0 : localMass s Λ f = 0) :
    EqOn f 0 (s ∩ cell) := by
  have hi := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.cont.localSq).mp
    (localMass.sq'.symm.trans (show localMass s Λ f ^ 2 = 0 from by rw [h0]; norm_num))
  have ha : f =ᵐ[svol.restrict s] 0 :=
    hi.mono fun _ hx => norm_eq_zero.mp
      ((mul_eq_zero.mp (sq_eq_zero_iff.mp hx)).resolve_left (wt_pos ..).ne')
  rw [svol, Measure.restrict_restrict hs.measurableSet] at ha
  apply Measure.eqOn_of_ae_eq ha hf.cont.continuousOn continuousOn_const
  rw [interior_inter, hs.interior_eq]
  exact fun _ hx => hs.inter_closure ⟨hx.1,cell_regular h hx.2⟩

lemma iterate (h : Span) {s : Set (V 4)} (hs : s ⊆ slab) {y : Fld E} (hy : Quiet y)
    (Λ : ℝ)
    (step : ∀ z : Fld E, Quiet z → s.EqOn y z →
      ∃ w, Quiet w ∧ s.EqOn y w ∧ mass Λ w ≤ (1/2)*mass Λ z) :
    EqOn y 0 (closure (interior s)) := by
  apply EqOn.closure _ hy.cont continuous_const
  intro x hx
  obtain ⟨k,hk⟩ := exists_cell (hs (interior_subset hx))
  let t := {p | p - lat k ∈ interior s}
  have bound (n : ℕ) (z : Fld E) (hz : Quiet z) (e : s.EqOn y z) :
      localMass t Λ y ≤ (1/2)^n * mass Λ z := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero, one_mul]
      refine le_trans (localMass.congr hy.cont hz.cont ?_).le (localMass.le_mass hz.cont)
      intro p hp
      have he := e (interior_subset hp)
      rw [← hy.periodic _ k, ← hz.periodic _ k, sub_add_cancel] at he
      exact he
    | succ n ih =>
      obtain ⟨w,hw,e',hw'⟩ := step z hz e
      rw [pow_succ, mul_assoc]
      exact (ih _ hw e').trans (mul_le_mul_of_nonneg_left hw' (by positivity))
  have ht : localMass t Λ y = 0 := by
    have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)).mul_const (mass Λ y)
    rw [zero_mul] at e
    exact le_antisymm (ge_of_tendsto' e (fun n => bound n y hy (fun _ _ => rfl))) localMass.nonneg
  rw [← hy.periodic x k]
  exact local_zero h hy.toFine (isOpen_interior.preimage (continuous_id.sub continuous_const))
    ht ⟨by simpa [t],hk⟩

lemma compact_range {f : Fld E} (hf : Fine f) :
    ∃ s : Set E, IsCompact s ∧ ∀ x ∈ slab, f x ∈ s := by
  refine ⟨_,compact_cell.image hf.cont,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := exists_cell hx
  exact ⟨_,hk,hf.periodic x k⟩

lemma shadow_tip {y : V 4} (hy : y ∈ slab) (h : firstTime < y 0) :
    y ∈ closure (interior (shadow y)) := by
  have o : IsOpen ({x : V 4 | x 0 ∈ Ioo firstTime topTime} ∩
      {x : V 4 | ‖sp y - sp x‖ < sail * (y 0 - x 0)}) :=
    (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_lt (continuous_const.sub
      continuous_sp).norm (continuous_const.mul (continuous_const.sub (continuous_apply _))))
  have m : MapsTo (fun t => tx t (sp y)) (Ioo firstTime (y 0)) (interior (shadow y)) := by
    intro t ht
    refine interior_maximal ?_ o ⟨⟨ht.1,ht.2.trans_le hy.2⟩,?_⟩
    · exact fun _ hx => ⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2.le⟩
    · simpa using mul_pos sail_pos (sub_pos.mpr ht.2)
  have ht : y 0 ∈ closure (Ioo firstTime (y 0)) := by rw [closure_Ioo h.ne]; exact ⟨h.le,le_rfl⟩
  have hm := m.closure (continuous_id.tx continuous_const) ht
  simpa using hm

variable [Load]

lemma rest_known (h : Span) : slabTo rest ⊆ known := by
  have e : rest ≤ crossing - 1.75*τ := by unfold rest; darith [τpos]
  exact fun _ hx => ⟨h.start_rest.sub hx,Or.inr (hx.2.trans e)⟩

lemma mismatch {u : Fld Split} (h : Sound) (hu : Fine u)
    (hk : known.EqOn u history) :
    known.EqOn (T u - target) 0 :=
  fun _ hx => sub_eq_zero.mpr
    ((eq_T h.startKnown hu h.historyFine hk hx).trans (h.knownT hx))

lemma quiet_error {u : Fld Split} (h : Sound) (hu : Fine u)
    (hk : known.EqOn u history) :
    Quiet (T u - target) :=
  ⟨(fine_T hu).sub h.targetFine,fun _ hx => mismatch h hu hk (rest_known h.toSpan hx)⟩

lemma exact_recovery [DivAPI] [SlabAPI] (h : Sound)
    {u : Fld Split} (hu : Fine u) (hrange : ∀ x ∈ slab, (u x).cof ∈ port.range)
    (hk : known.EqOn u history)
    (hp : slab.EqOn (project (co u) (T u - target)) 0) :
    ExactThrough u := by
  let y := T u - target
  have hy : Quiet y := quiet_error h hu hk
  refine ⟨hk,fun x hx e => ?_⟩
  have t : (shadow x).EqOn y (T u) :=
    fun _ hz => sub_eq_self.mpr (e _ (hz.2.cone hz.1))
  rw [← t (mem_shadow hx)]
  rcases hx.1.eq_or_lt with eq|lt
  · exact hy.still _ ⟨hx.1,eq.ge.trans first_rest.le⟩
  have hs := start_shadow hx lt
  have hd : (shadow x).EqOn (divRes y) (model.run u y) := by
    refine (eq_div hs hy.toFine (fine_T hu) t).trans ?_
    rw [bianchi hu]
    exact model.run_eqOn t.symm
  have hl : (shadow x).EqOn (law.run u y) 0 :=
    (law.run_eqOn (p := u) t).trans (fun _ _ => congrFun (allowed u) _)
  obtain ⟨_,ha,ha'⟩ := compact_range hu
  obtain ⟨_,hb,hb'⟩ := compact_range (fine_rollers (fine_co hu))
  obtain ⟨Λ,_,step⟩ := contractEcho ha hb
  refine iterate h.toSpan hs.sub hy Λ (fun z hz ez => ?_) (shadow_tip hx lt)
  exact ⟨_,quiet_echo hu hz,recurrent h.toSpan hs hu hy (fun _ h => hrange _ (hs.sub h))
    (hp.mono hs.sub) hd hl hz ez,step h.toSpan hu ha' hb' hz⟩

end

/-! ## Approximate recovery: reference argument

With small errors we will reduce to bounded **reference** coefficients,
where we can use a standard exponential weight and no asymptotic loss.

The basic argument assumes the projection and an algebraic condition;
and the divergence equation with a gain away from the tubes. These
conditions are on the whole slab. It uses tube localization of the primitives.
-/

variable [Setup] {v d : ℝ}

lemma sea_wash [Ready] [SlabAPI] {y : HF Res} (hy : Ev (Quiet y)) (h : Sea v y) :
    Sea v (wash y) := by
  obtain ⟨_,_,hc⟩ := wash_bound
  apply Fathom.surf
  exact ⟨filter_all _ => (quiet_wash ¡hy).toFine,
    (loss.of_bound (le_bound (.of_forall mass_nonneg) (filter_all _ => hc ¡span le_rfl ¡hy))).trans
      h.bound⟩

lemma Valve.surf {s : Zone} [FiniteDimensional ℝ E] (w : Valve P E F)
    {p : HF P} (hp : Peak s 0 (w.mat p)) {y : HF E} (hy : Surf s v y) :
    Surf s v (w.run p y) :=
  (Surf.bilin (.id ..) hp hy).mono (zero_add _).ge

/-- A convenient amount of regularity at reference inputs. -/
structure Temper (f : HF E) : Prop where
  fine : Ev (Fine f)
  season (x : Hy (V 4)) : Ev (x ∈ slab) → SeasonAt q₀ 19 f x

lemma Temper.peak {f : HF E} (h : Temper f) : Peak slab 0 f :=
  ⟨h.fine,fun hx => Size.unit.mpr (loss.of_bound (h.season _ hx).val)⟩

lemma Temper.range [FiniteDimensional ℝ E] {f : HF E} (h : Temper f) :
    ∃ s : Set E, IsCompact s ∧ Ev (∀ x ∈ slab, f x ∈ s) := by
  obtain ⟨_,hc,_,hd⟩ := Fathom.val_bound (f := @f) fun x hx =>
    Budget.bound_base.mpr (h.season x hx).val
  obtain ⟨a,ha⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
  exact ⟨_, isCompact_closedBall (0:E) a, filter_all _ => fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((¡hd) x hx).trans ((le_abs_self _).trans ¡ha)⟩

lemma Valve.paid [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (w : Valve P E F) {p : HF P} (hp : Temper p) : Peak slab 0 (w.mat p) :=
  Temper.peak ⟨filter_all _ => w.fine_mat ¡hp.fine,
    fun x hx => (hp.season x hx).smooth w.smooth⟩

section
variable [Ready] [Pick]

lemma season_frame {x : Hy (V 4)} (hx : Ev (x ∈ slab)) : SeasonAt q₀ 20 frame x :=
  (given.refTame.season hx (filter_all _ => (¡sound).refFine.cd.contDiffAt)).lin
    linear.Split.cof.tubeCL

lemma temper_ref : Temper refSol :=
  ⟨filter_all _ => (¡sound).refFine, fun _ hx =>
    (given.refTame.season hx (filter_all _ => (¡sound).refFine.cd.contDiffAt)).mono (by decide)⟩

lemma temper_frame : Temper frame :=
  ⟨filter_all _ => fine_co (¡sound).refFine, fun _ hx => (season_frame hx).mono (by decide)⟩

lemma temper_rollers : Temper (rollers frame) :=
  ⟨filter_all _ => fine_rollers ¡temper_frame.fine,
    fun x hx => (temper_frame.season x hx).pair (season_frame hx).parts⟩

variable [SlabAPI]

lemma reference_echo {y : HF Res} (hy : Ev (Quiet y))
    (h : Sea v (y - echo refSol y)) : Sea v y := by
  obtain ⟨_,ha,ha'⟩ := temper_ref.range
  obtain ⟨_,hb,hb'⟩ := temper_rollers.range
  obtain ⟨Λ,hΛ,step⟩ := contractEcho ha hb
  have hm : mass 0 y ≲ mass 0 (y - echo refSol y) := by
    refine le_bound (c := Real.exp Λ * 2) (.of_forall mass_nonneg) ?_
    exact filter_all _ => by
      rw [mul_assoc]
      refine (localMass.exp ¡span (¡hy).cont hΛ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have he := step ¡span (¡sound).refFine ¡ha' ¡hb' ¡hy
      have ht := localMass.add (Λ := Λ) (s := slab) (¡h.fine).cont
        (quiet_echo (¡sound).refFine ¡hy).cont
      rw [sub_add_cancel] at ht
      have hm : mass Λ y ≤ _ := ht.trans (add_le_add (localMass.anti (¡h.fine).cont hΛ) he)
      rarith [hm]
  exact Fathom.surf ⟨filter_all _ => (¡hy).toFine, (loss.of_bound hm).trans h.bound⟩

end

lemma wash_zero [UIdx] : wash 0 = 0 := by
  simpa only [sub_self] using wash_sub Fine.zero Fine.zero

lemma defect [UIdx] [Load] (h : Sound) {y : Fld Res} (hy : Quiet y) :
    slab.EqOn (y - echo refSol y)
      (decode.run frame (wash (weave.run frame y)
        + primitive.send (strain frame 0 (divRes y - model.run refSol y))
        + wash (slip.run frame (nick.run frame y)))) := by
  have hm : Fine frame := fine_co h.refFine
  have hz : slab.EqOn (tap.run refSol (beat refSol y)) 0 := by
    intro x hx
    change slip.val _ (-tooth (refSol x) _) = 0
    rw [tooth, h.low x hx, (plin% (fun x => pack12 x _)).map_zero,
      (plin% (lowSlot _)).map_zero, neg_zero]
    exact (slip.lin _).map_zero
  have hw := eq_wash h.toSpan.start (tap.fine h.refFine (quiet_beat h.refFine hy).toFine)
    Fine.zero hz
  rw [wash_zero] at hw
  have hi := (primitive.send_sub (quiet_strain hm hy (quiet_div hy)).toFine
    (quiet_strain hm hy (model.quiet h.refFine hy)).toFine)
  have hs : strain frame 0 (divRes y - model.run refSol y) =
      strain frame y (divRes y) - strain frame y (model.run refSol y) := by
    unfold strain
    rw [← (liftBox.run_lin _).map_sub]
    exact congrArg _ (funext fun x => Prod.ext (sub_self _).symm rfl)
  rw [hs, hi, ← add_sub_assoc, sub_add_eq_add_sub, (decode.run_lin _).map_sub]
  intro x hx
  rw [Pi.sub_apply, Pi.sub_apply]
  refine congrArg₂ (· - ·) ?_ (congrArg (decode.val (frame x)) (by
    rw [Pi.add_apply, hw hx, Pi.zero_apply, add_zero]
    rfl))
  refine (decode_encode (h.mem hx) _).symm.trans (congrArg _ ?_)
  rw [show encode.val (frame x) (y x) = encode.run frame y x from rfl,
    recover h.toSpan hm hy hx]
  simp only [Pi.add_apply, project_eq h.toSpan hm hy hx]

lemma reference [Ready] [Pick] [SlabAPI] [LocAPI] (hd : 0 < d) {y : HF Res}
    (hy : Ev (Quiet y))
    (herr : Sea v (divRes y - model.run refSol y))
    (haway : Surf (awayZone d) (d+v) (divRes y - model.run refSol y))
    (hn : Sea (d+v) (nick.run frame y))
    (hp : Sea (d+v) (wash (weave.run frame y))) :
    Sea (d+v) y := by
  have hw := sea_wash (filter_all _ => slip.quiet ¡temper_frame.fine
      (nick.quiet ¡temper_frame.fine ¡hy))
    (slip.surf (slip.paid temper_frame) hn)
  have hx : Sea (d+v) (primitive.send (strain frame 0 (divRes y - model.run refSol y))) := by
    have hb := liftBox.paid temper_rollers
    apply Surf.send_local primitive hd
    · exact filter_all _ => quiet_strain ¡temper_frame.fine .zero
        ((quiet_div ¡hy).sub (model.quiet ¡temper_ref.fine ¡hy))
    · exact liftBox.surf hb (Surf.zero.pair herr)
    · exact liftBox.surf (hb.shrink (t := awayZone d) (.of_forall (fun h => h.1)))
        (Surf.zero.pair haway)
  apply reference_echo hy
  exact (decode.surf (decode.paid temper_frame) ((hp.add hx).add hw)).eqOn
    (filter_all _ => ((¡hy).sub (quiet_echo ¡temper_ref.fine ¡hy)).toFine)
    (filter_all _ => (defect ¡sound ¡hy).symm)

end Rescue

/-!
# Recovery with perturbed coefficients

This proves `RecoveryAPI`, and develops the order-zero recovery argument
also for use in the parametrix. See the later sections for a description.

* Polynomial coefficient calculus.
* Order-zero recovery via reference coefficients and localization; gain
  and negligible-error versions.
* Differentiated compatibility and projection estimates.
* High-order recovery and the final application to exactness through
  a perturbation.

The goal in the high-order case is smallness **through** order k of a
residual, where we only have limited control even through k of the
underlying field.
-/

namespace Rescue
open Panel Rules

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## A certificate of polynomiality -/

inductive Stamp : {A : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] →
    [FiniteDimensional ℝ A] → (P → A) → Prop
  | input : Stamp (fun p => p)
  | const (c : ℝ) : Stamp (fun _ => c)
  | map {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {x : P → A} (L : A →ₗ[ℝ] B) (h : Stamp x) : Stamp (fun p => L (x p))
  | add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      {x y : P → A} (h : Stamp x) (k : Stamp y) : Stamp (x+y)
  | mul {x y : P → ℝ} (h : Stamp x) (k : Stamp y) : Stamp (x*y)

namespace Stamp
open PolyFamily

lemma sum {I : Type} [Fintype I] {f : I → P → E} (h : ∀ i, Stamp (f i)) :
    Stamp (fun p => ∑ i, f i p) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact input.map (0 : P →ₗ[ℝ] E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def test : PolyFamily.Test P where
  coeff := {
    carrier := {x | Stamp x}
    zero_mem' := const _
    add_mem' := add
    smul_mem' := fun c => mul (const c)
  }
  high := ⊤
  allows y := ∃ c, y = fun _ => c
  const := const
  mul := mul
  act := fun _ _ => Submodule.mem_top
  allows_const c := ⟨c,rfl⟩
  inv := by rintro _ _ ⟨c,rfl⟩; exact const _

lemma certify {x : P → E} (h : Good test .k x) : Stamp x := by
  let b := Module.finBasis ℝ E
  let L i : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E (b i)
  rw [show x = (fun p => ∑ i, L i (b.coord i (x p))) from funext fun _ => (b.sum_repr _).symm]
  exact sum fun i => map _ (h (b.coord i))

lemma paint {x : P → E}
    (h : ∀ i : P → P, Good test .k i → Good test .k (fun p => x (i p))) :
    Stamp x :=
  certify (h (fun p => p) (fun L => input.map L))

lemma valve (w : Valve P E F)
    (h : ∀ e, Stamp (fun p => w.val p e)) : Stamp w.matrix := by
  let b := Module.finBasis ℝ E
  let L i := ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have e : w.matrix = fun p => ∑ i, L i (w.matrix p (b i)) := by
    funext p
    apply ContinuousLinearMap.ext
    intro u
    rw [sum_apply]
    change _ = ∑ i, b.coord i u • w.matrix p (b i)
    simp only [← map_smul, ← map_sum]
    exact congrArg _ (b.sum_repr _).symm
  rw [e]
  exact sum fun i => (h (b i)).map (L i).toLinearMap

end Stamp

lemma stamp_model : Stamp model.matrix :=
  Stamp.valve _ fun _ => Stamp.paint (by intro i hi; poly_fam; exact hi)

lemma stamp_law : Stamp law.matrix :=
  Stamp.valve _ fun _ => Stamp.paint (by intro i hi; poly_fam; exact hi)

lemma stamp_nick : Stamp nick.matrix :=
  Stamp.valve _ fun _ => Stamp.paint (by intro i hi; poly_fam; exact hi)

lemma stamp_weave : Stamp weave.matrix :=
  Stamp.valve _ fun _ => Stamp.paint (by intro i hi; poly_fam; exact hi)

variable [Setup] {d v : ℝ}

namespace Stamp
variable {f : P → E} {s : Zone} {p q : HF P}

lemma peak (h : Stamp f) (hp : Peak s 0 p) : Peak s 0 (f ∘ p) := by
  induction h with
  | input => exact hp
  | const c => exact (Spot.const (p := 0) (Size.const c)).peak
  | map L _ ih => exact without_expected_type ih.map L.isLinear
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact (a.bi biMul b).mono (zero_add _).ge

lemma diff (h : Stamp f) (hp : Peak s 0 p) (hq : Peak s 0 q)
    (e : Peak s d (p-q)) : Peak s d (f ∘ p - f ∘ q) := by
  induction h with
  | input => exact e
  | const c =>
    simp only [Function.comp_def, sub_self]
    exact Peak.zero
  | map L _ ih =>
    simp only [Function.comp_def, Pi.sub_def, ← map_sub]
    exact without_expected_type ih.map L.isLinear
  | add _ _ a b =>
    simp only [Function.comp_def, Pi.add_apply, ← Pi.add_def, add_sub_add_comm]
    exact a.add b
  | @mul x y hx hy a b =>
    have h₁ := a.bi biMul (hy.peak hp)
    have h₂ := (hx.peak hq).bi biMul b
    have h := (h₁.mono (add_zero _).ge).add (h₂.mono (zero_add _).ge)
    simpa only [Function.comp_def, Pi.sub_apply, Pi.add_def, Pi.mul_apply,
      sub_mul, mul_sub, sub_add_sub_cancel, Pi.sub_def] using h

end Stamp

lemma run_diff {w : Valve P E F} (hw : Stamp w.matrix)
    {s : Zone} {p q : HF P} (hp : Peak s 0 p) (hq : Peak s 0 q)
    (e : Peak s d (p-q)) {y : HF E} (hy : Surf s v y) :
    Surf s (d+v) (w.run p y - w.run q y) :=
  without_expected_type Surf.bilin (.id ..) (hw.diff hp hq e) hy

/-! ## Recovery at order zero

The field u is close to the reference solution, except near the
tubes, and even its global values are subpower (the coframe is
closer). No derivatives enter these hypotheses.

`Surface` y: a residual with small compatibility defects, i.e.
divergence defect and algebraic defect, and coarse size. The
projection will sometimes also be prescribed small.

* By the hypotheses on u, the divergence defect for the reference
  coefficients is small outside the tubes.
* We get smallness of `nick`, the forbidden slot at reference
  coframe, from the F-row of the projection, `f_stage`. Indeed F
  is this row plus a smoothed term, hence small on the tubes. Thus
  the algebraic equation gives the claim there also.
* If the full projection is small, so is y: we can now apply the
  reference argument in `Echo`.
-/

def d₀ : ℝ := 0.001
omit [Setup] in
lemma d₀_pos : 0 < d₀ := by unfold d₀; norm_num

def dErr (u : Fld Split) (y : Fld Res) :=
  divRes y - model.run u y

def flag [UIdx] (m : Fld Mtx) (y : Fld Res) :=
  wash (weave.run m y)

variable [Pick]

structure Rough (u : HF Split) : Prop where
  peak : Peak slab 0 u
  cof : Peak slab d₀ (co u - frame)
  away : Peak (awayZone d₀) d₀ (u-refSol)

structure Surface (d v : ℝ) (u : HF Split) (y : HF Res) : Prop where
  d_pos : 0 < d
  d_le : d ≤ d₀
  rough : Rough u
  quiet : Ev (Quiet y)
  sea : Sea v y
  err : Sea (d+v) (dErr u y)
  lawEst : Sea (d+v) (law.run u y)

variable {u : HF Split} {y : HF Res}

lemma Rough.peak_co (hu : Rough u) : Peak slab 0 (co u) :=
  without_expected_type hu.peak.map linear.Split.cof

lemma away_sub : Ev (awayZone d ⊆ slab) := .of_forall fun h => h.1

lemma Rough.outside (hu : Rough u) (hd : d ≤ d₀) : Peak (awayZone d) d (u-refSol) :=
  (hu.away.mono hd).shrink <| .of_forall fun h =>
    ⟨h.1, fun s ⟨z,hz,e⟩ => h.2 s ⟨z,lt_of_lt_of_le hz (wple hd),e⟩⟩

namespace Surface

lemma sea_div (h : Surface d v u y) : Sea v (divRes y) := by
  have a := h.err.mono (le_add_of_nonneg_left h.d_pos.le)
  unfold dErr at a
  simpa only [sub_add_cancel] using
    a.add (model.surf (stamp_model.peak h.rough.peak) h.sea)

variable [Ready]

lemma away_err (h : Surface d v u y) : Surf (awayZone d) (d+v) (dErr refSol y) := by
  have a := run_diff stamp_model (h.rough.peak.shrink away_sub) (temper_ref.peak.shrink away_sub)
    (h.rough.outside h.d_le) h.sea.anywhere
  simpa only [dErr,sub_add_sub_cancel] using h.err.anywhere.add a

variable [LocAPI]

lemma f_stage (h : Surface d v u y)
    (hp : Sea (d+v) (Res.F ∘ flag frame y)) :
    Sea (d+v) (nick.run frame y) := by
  -- Small F in the tube.
  have near (s : Bool) : Surf (tube s (w^d) ∩ slab) (d+v) (Res.F ∘ y) := by
    have b := hp.anywhere.add ((h.sea_div.send_tube primitive h.d_pos
      (filter_all _ => quiet_div ¡h.quiet) s).map linear.Res.F)
    refine (b.shrink (.of_forall (fun h => Set.inter_subset_left h))).eqOn
      (h.sea.map linear.Res.F).fine ?_
    exact filter_all _ => fun _ hx => by
      simp only [Pi.add_apply, Function.comp_apply, flag,
        ← project_eq ¡span ¡temper_frame.fine ¡h.quiet hx.2]
      exact f_row ¡span _ ¡h.quiet hx.2
  -- Or small potential away.
  have pot : Peak (awayZone d) d (Split.a ∘ u) :=
    ((h.rough.outside h.d_le).map linear.Split.a).eqOn (h.rough.peak.map linear.Split.a).fine
      (filter_all _ => fun _ hx => by
        simp only [Function.comp_apply, Pi.sub_apply, linear.Split.a.map_sub,
          (¡sound).low _ hx.1, sub_zero])
  let g : HF (Tri HP) := fun x => pack12 (u x).a (de (y x).F)
  have a : Surf (awayZone d) (d+v) g :=
    Surf.bi bi.pack12 pot ((h.sea.map linear.Res.F).map linear.de).anywhere
  have b (s : Bool) : Surf (tube s (w^d) ∩ slab) (d+v) g :=
    (Surf.bi bi.pack12 ((h.rough.peak.map linear.Split.a).shrink
      (.of_forall (fun h => Set.inter_subset_right h)))
      ((near s).map linear.de)).mono (zero_add _).ge

  have c : Sea (d+v) g := by
    refine (a.union ((b false).union (b true))).shrink (.of_forall ?_)
    intro _ x hx
    by_cases j : Away d x
    · exact .inl ⟨hx,j⟩
    · right
      unfold Away at j
      push Not at j
      rcases j with ⟨(_|_), hj⟩
      · exact .inl ⟨hj,hx⟩
      · exact .inr ⟨hj,hx⟩
  have t := (Surf.bi bi.lowSlot (h.rough.peak.map linear.Split.e) c).mono (zero_add _).ge
  have diff := run_diff stamp_nick h.rough.peak_co temper_frame.peak (h.rough.cof.mono h.d_le) h.sea
  refine ((h.lawEst.sub t).sub diff).congr (.of_forall (funext fun x => ?_))
  simp only [Valve.run, Pi.sub_apply, law_eq, tooth, g, co,
    Function.comp_apply, add_sub_cancel_right, sub_sub_cancel]

variable [SlabAPI]

lemma improve_ref (h : Surface d v u y) (hp : Sea (d+v) (flag frame y)) :
    Sea (d+v) y :=
  reference h.d_pos h.quiet
    (h.sea_div.sub (model.surf (model.paid temper_ref) h.sea)) h.away_err
    (h.f_stage (hp.map linear.Res.F)) hp

lemma improve (h : Surface d v u y) (hp : Sea (d+v) (flag (co u) y)) :
    Sea (d+v) y := by
  have qa := h.rough.peak_co
  have qb := temper_frame.peak
  have q : Ev (Quiet (weave.run (co u) y - weave.run frame y)) :=
    filter_all _ => (weave.quiet ¡qa.fine ¡h.quiet).sub (weave.quiet ¡qb.fine ¡h.quiet)
  have ha := sea_wash q (run_diff stamp_weave qa qb (h.rough.cof.mono h.d_le) h.sea)
  exact h.improve_ref ((hp.sub ha).congr (filter_all _ => by
    rw [wash_sub (weave.fine ¡qa.fine ¡h.sea.fine) (weave.fine ¡qb.fine ¡h.sea.fine),
      flag, sub_sub_cancel]; rfl))

end Surface

/-! ## If the errors are negligible -/

section
omit [Pick]

lemma sea_smul {a : Hy ℝ} {z : HF E} (ha : Size d a) (hz : Sea (v-d) z) :
    Sea v (a • z) :=
  (Surf.bi biSMul (Spot.const (p := 0) ha).peak hz).mono (by rarith)

omit [FiniteDimensional ℝ E] in
lemma quiet_smul [UIdx] {f : Fld E} (hf : Quiet f) (c : ℝ) :
    Quiet (c • f) :=
  without_expected_type hf.lin (c • ContinuousLinearMap.id ℝ E)

omit [Setup] in
lemma err_smul (u : Fld Split) (y : Fld Res) (a : ℝ) :
    dErr u (a • y) = a • dErr u y := by
  rw [dErr, div_smul, (model.run_lin _).map_smul, ← smul_sub]
  rfl

lemma flag_smul [UIdx] {m : Fld Mtx} {z : Fld Res} (hm : Fine m) (hz : Fine z) (a : ℝ) :
    flag m (a • z) = a • flag m z := by
  rw [flag, (weave.run_lin _).map_smul, wash, div_smul,
    primitive.send_smul (fine_div (weave.fine hm hz)), ← smul_sub]
  rfl

end

lemma undetected [Ready] [LocAPI] [SlabAPI] (r : Rough u)
    (hq : Ev (Quiet y))
    (hd : Ghost Sea (dErr u y))
    (hl : Ghost Sea (law.run u y))
    (hp : Ghost Sea (flag (co u) y)) : Ghost Sea y := by
  have hf : Ev (Fine y) := filter_all _ => (¡hq).toFine
  intro v
  refine Surf.ofLe hf ?_
  by_contra h
  have hn : Ev (w^v < localMass slab 0 y) := (ev_not.mpr h).mono fun h => lt_of_not_ge h
  let a : Hy ℝ := (localMass slab 0 y)⁻¹
  have ht : Ev (0 < localMass slab 0 y) := hn.mono fun h => (wppos _).trans h
  have ha : Size (-v) a := Size.of_le (filter_all _ => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (¡ht).le), ← inv_wp]
    exact inv_anti₀ (wppos _) (¡hn).le)
  have em : Ev (localMass slab 0 (a • y) = 1) := filter_all _ => by
    rw [localMass.smul, abs_of_pos (inv_pos.mpr ¡ht), inv_mul_cancel₀ (¡ht).ne']
  have s : Surface d₀ 0 u (a • y) := {
    d_pos := d₀_pos
    d_le := le_rfl
    rough := r
    quiet := filter_all _ => quiet_smul ¡hq _
    sea := Surf.ofLe (filter_all _ => (¡hf).smul _)
      (filter_all _ => by rw [¡em, Real.rpow_zero])
    err := (sea_smul ha (hd _)).congr (.of_forall (err_smul ..).symm)
    lawEst := (sea_smul ha (hl _)).congr (.of_forall ((law.run_lin _).map_smul ..).symm)
  }
  have b := s.improve ((sea_smul ha (hp _)).congr (filter_all _ =>
    (flag_smul ¡r.peak_co.fine ¡hf _).symm))
  obtain ⟨c,hc,h'⟩ := exists_between (show 0 < d₀+0 by rarith [d₀_pos])
  exact ev_not.mp (filter_all _ => fun eq => (¡(wp_lt hc one_pos)).not_ge
    (eq.ge.trans ¡(b.test h'))) em

end Rescue

namespace Rescue
open Panel Rules

/-! ## L² derivatives -/

variable [Setup] {k : ℕ} {v v' : ℝ} {P E F G : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : HF P} {f g : HF E}

def Depth (k : ℕ) (v : ℝ) (f : HF E) : Prop :=
  ∀ l : Word, l.length ≤ k → Sea v (pds l f)

lemma bi_peak [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {B : E → F → G} (h : IsBilinearMap ℝ B) {s : Zone} {f' : HF F}
    (hf : Surf s v f) (hf' : Peak s v' f') :
    Surf s (v+v') (fun x => B (f x) (f' x)) := by
  rw [add_comm v]
  exact Surf.bi (L := fun x y => B y x)
    ⟨fun _ _ _ => h.add_right .., fun _ _ _ => h.smul_right ..,
     fun _ _ _ => h.add_left .., fun _ _ _ => h.smul_left ..⟩ hf' hf

namespace Depth

lemma coarse (h : Depth k v f) : Sea v f := h [] (Nat.zero_le _)
lemma fine (h : Depth k v f) : Ev (Fine f) := h.coarse.fine
lemma size (h : Depth k v f) : Size v (burden k f) := (size_burden_sea h.fine).mpr h

lemma mono (h : Depth k v f) (e : v' ≤ v) : Depth k v' f :=
  fun l hl => (h l hl).mono e

lemma add (hf : Depth k v f) (hg : Depth k v g) : Depth k v (f+g) :=
  fun l hl => ((hf l hl).add (hg l hl)).congr
    (filter_all _ => ((¡hf.fine).pdsAdd ¡hg.fine l).symm)

lemma map [FiniteDimensional ℝ E] {L : E → F} (hf : Depth k v f)
    (h : IsLinearMap ℝ L) : Depth k v (L ∘ f) :=
  fun l hl => ((hf l hl).map h).congr (filter_all _ => ((¡hf.fine).pdsMap h l).symm)

variable [Ready]

lemma spot {a : ℝ} (ha : 0 ≤ a) (hf : Spot slab a v f) :
    Depth k (v-a*k) f :=
  (size_burden_sea hf.fine).mp (hf.size_burden ha k)

lemma peak (hf : Depth k v f) {l : Word} (hl : 3+l.length ≤ k) :
    Peak slab v (pds l f) :=
  peak_pds_of_burden hf.fine hf.size hl

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hk : 6 ≤ k)
    {B : E → F → G} (h : IsBilinearMap ℝ B) {f' : HF F}
    (hf : Depth k v f) (hf' : Depth k v' f') :
    Depth k (v+v') (fun x => B (f x) (f' x)) := by
  intro l hl
  refine pdsBi_mem h hf.fine hf'.fine Surf.gather l (fun i j hlen => ?_)
  by_cases hi : 3 + i.length ≤ k
  · exact Surf.bi h (hf.peak hi) (hf' _ (by omega))
  · exact bi_peak h (hf _ (by omega)) (hf'.peak (by omega))

end Depth

abbrev Shallow (k : ℕ) (f : HF E) := Mild (Depth k) f
abbrev Drowned (k : ℕ) (f : HF E) := Ghost (Depth k) f

namespace Shallow

lemma fine (h : Shallow k f) : Ev (Fine f) :=
  let ⟨_,hh⟩ := h
  hh.fine

lemma add (hf : Shallow k f) (hg : Shallow k g) : Shallow k (f+g) :=
  let ⟨_,hf⟩ := hf
  let ⟨_,hg⟩ := hg
  ⟨_,(hf.mono (min_le_left ..)).add (hg.mono (min_le_right ..))⟩

lemma map [FiniteDimensional ℝ E] {L : E → F} (hf : Shallow k f)
    (h : IsLinearMap ℝ L) : Shallow k (L ∘ f) :=
  let ⟨_,hf⟩ := hf
  ⟨_,hf.map h⟩

lemma spot [Ready] {a : ℝ} (ha : 0 ≤ a) (hf : Spot slab a v f) :
    Shallow k f := ⟨_,Depth.spot ha hf⟩

end Shallow

variable [Ready]

lemma Stamp.shallow [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {u : P → E} (h : Stamp u) (hk : 6 ≤ k) (hp : Shallow k p) :
    Shallow k (u ∘ p) := by
  induction h with
  | input => exact hp
  | const c => exact Shallow.spot le_rfl (Spot.const (Size.const c))
  | map L _ ih => exact ih.map L.isLinear
  | add _ _ a b => exact a.add b
  | mul _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,Depth.bi hk biMul a b⟩

/-- Commuting a word across coefficients. Only lower derivatives of
the right input occur in the commutator. -/
lemma Valve.commute [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (w : Valve P E F) (hk : 6 ≤ k) (hw : Shallow k (w.mat p))
    (hf : Ev (Fine f)) {l : Word} (hl : l.length ≤ k)
    (low : ∀ j : Word, j.length < l.length → Ghost Sea (pds j f)) :
    Ghost Sea (pds l (w.run p f) - w.run p (pds l f)) := by
  obtain ⟨a,h⟩ := hw
  intro v
  refine without_expected_type pdsBi_comm_mem bi_eval h.fine hf
    (Surf.gather (s := slab) (v := v)) l (fun i j hlen hi => ?_)
  by_cases e : 3 + i.length ≤ k
  · exact (Surf.bi bi_eval (h.peak e) (low j (by omega) (v-a))).mono (by rarith)
  · have b : Depth (l.length-1) (v-a) f := fun _ ht => low _ (by omega) _
    exact (bi_peak bi_eval (h i (by omega)) (b.peak (l := j) (by omega))).mono (by rarith)

lemma high [Pick] [LocAPI] [SlabAPI] {u : HF Split} {y : HF Res}
    (hk : 6 ≤ k) (r : Rough u) (hs : Shallow k u) (hq : Ev (Quiet y))
    (hd : Drowned k (dErr u y)) (hl : Drowned k (law.run u y))
    (hp : Drowned k (flag (co u) y)) : Drowned k y := by
  suffices ∀ l : Word, l.length ≤ k → Ghost Sea (pds l y) from
    fun v l hk => this l hk v
  intro l
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    intro e
    have low (j : Word) (hj : j.length < l.length) := ih j hj (le_trans hj.le e)
    have hf : Ev (Fine y) := filter_all _ => (¡hq).toFine
    apply undetected r (filter_all _ => (¡hq).pds l)
    · intro v
      have a := model.commute hk (stamp_model.shallow hk hs) hf e low
      refine ((hd v l e).add (a v)).congr (filter_all _ => by
        simp only [dErr]
        rw [(fine_div ¡hf).pdsSub (model.fine ¡hs.fine ¡hf),
          sub_add_sub_cancel, div_pds ¡hf])
    · intro v
      have a := law.commute hk (stamp_law.shallow hk hs) hf e low
      exact ((hl v l e).sub (a v)).congr (.of_forall (sub_sub_cancel ..))
    · intro v
      have m : Shallow k (co u) := hs.map linear.Split.cof
      have a := weave.commute hk (stamp_weave.shallow hk m) hf e low
      have q₁ : Ev (Quiet (weave.run (co u) y)) :=
        filter_all _ => weave.quiet ¡m.fine ¡hq
      have q₂ : Ev (Quiet (weave.run (co u) (pds l y))) :=
        filter_all _ => weave.quiet ¡m.fine ((¡hq).pds l)
      have c := sea_wash (filter_all _ => ((¡q₁).pds l).sub ¡q₂) (a v)
      exact ((hp v l e).sub c).congr (filter_all _ => by
        simp only [flag]
        rw [wash_sub ((¡q₁).pds l).toFine (¡q₂).toFine, wash_pds ¡q₁, sub_sub_cancel])

/-! ## Compatibility defects

Here y agrees on the active region, to negligible smooth errors,
with a scalar multiple of T(u), and vanishes on the known region.
This simple lemma avoids any need to control non-vacuum exterior
values, even when normalizing very small errors.
-/

omit [Ready] in
lemma Valve.run_negligible [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (w : Valve P E F) (hw : Shallow k (w.mat p)) {s : Zone}
    (hf : Ghost (Spot s 2) f)
    {l : Word} (hl : l.length ≤ k) :
    Ghost (Surf s) (pds l (w.run p f)) := by
  obtain ⟨a,h⟩ := hw
  intro v
  refine without_expected_type pdsBi_mem bi_eval h.fine (hf 0).fine (Surf.gather (s := s) (v := v))
    l (fun i j hlen => ?_)
  exact (bi_peak bi_eval (h i (by omega)).anywhere
    ((hf (v-a+2*j.length)).pds j).peak).mono (by rarith)

omit [Ready] in
lemma zero_zone {s : Zone} (hs : Ev (Start s)) (hf : Ev (Fine f))
    (e : Ev (s.EqOn f 0)) (l : Word) (v : ℝ) : Surf s v (pds l f) :=
  Surf.zero.eqOn (filter_all _ => (¡hf).pds l)
    (filter_all _ => fun _ hx =>
      ((¡hs).eq_pds ¡hf .zero ¡e l hx).trans pds_zero |>.symm)

variable [Pick] {u : HF Split} {y : HF Res}

lemma fill (hf : Ev (Fine f)) (ek : Ev (known.EqOn f 0))
    (ha : ∀ l : Word, l.length ≤ k → Ghost (Surf active) (pds l f)) :
    Drowned k f := by
  intro v l hl
  have h := zero_zone (filter_all _ => (¡sound).startKnown) hf ek l v
  refine (h.union (ha l hl v)).shrink (.of_forall ?_)
  intro _ x hx
  rcases le_total (side x) 0 with hs|hs
  · exact Or.inl ⟨hx,Or.inl (hs.trans zero_le_one)⟩
  · exact Or.inr ⟨hx,hs⟩

lemma compatible [DivAPI] (hk : 6 ≤ k) (hu : Shallow k u) (hy : Ev (Fine y))
    (hknown : Ev (known.EqOn y 0)) {c : Hy ℝ}
    (h : Ghost (Spot active 2) (y - c • T u)) :
    Drowned k (dErr u y) ∧ Drowned k (law.run u y) := by
  constructor
  · refine fill (filter_all _ => (fine_div ¡hy).sub (model.fine ¡hu.fine ¡hy)) ?_ ?_
    · exact filter_all _ => fun _ hx => by
        simp only [dErr, Pi.sub_apply, Valve.run, (¡hknown) hx, Pi.zero_apply,
          (model.lin _).map_zero, sub_zero]
        have e : divRes 0 = 0 := by simpa using div_smul 0 0
        rw [eq_div (¡sound).startKnown ¡hy .zero ¡hknown hx, e]; rfl
    · intro l hl v
      have hd : Surf active v (pds l (divRes (y - c • T u))) :=
        ((((h (v+2*l.length+2)).parts.map linear.divOf).pds l).peak.surf).mono (by rarith)
      refine (hd.sub (model.run_negligible (stamp_model.shallow hk hu) h hl v)).congr ?_
      exact filter_all _ => by
        simp only [dErr]
        rw [← (fine_div ¡(h 0).fine).pdsSub (model.fine ¡hu.fine ¡(h 0).fine),
          div_sub ¡hy ((fine_T ¡hu.fine).smul c), div_smul, bianchi ¡hu.fine,
          (model.run_lin _).map_sub, (model.run_lin _).map_smul,
          sub_sub_sub_cancel_right]
  · refine fill (filter_all _ => law.fine ¡hu.fine ¡hy) ?_ ?_
    · exact filter_all _ => fun _ hx => by
        simp only [Valve.run, (¡hknown) hx, Pi.zero_apply, (law.lin _).map_zero]
    · intro l hl v
      exact (law.run_negligible (stamp_law.shallow hk hu) h hl v).congr
        (.of_forall (by intro _; rw [(law.run_lin _).map_sub, (law.run_lin _).map_smul,
          allowed, smul_zero, sub_zero]))

/-! ## Applying to recovery through high derivatives -/

lemma pad_spot (h : ThroughBounds (u-refSol)) : Spot slab 2 0 u :=
  (h.all.spot.add (spotRef.rate (by unfold q₀; norm_num))).congr
    (.of_forall (sub_add_cancel ..))

lemma pad_rough (h : ThroughBounds (u-refSol)) : Rough u := by
  have a := (pad_spot h).peak
  refine ⟨a, ⟨?_,?_⟩, ⟨h.all.fine,?_⟩⟩
  · exact filter_all _ => (fine_co ¡a.fine).sub ¡temper_frame.fine
  · intro x hx
    exact ((((h.low x hx).2.1.map linear.legs).map linear.legsMat).mono
      (by unfold d₀; norm_num)).congr
      (.of_forall (linear.Split.cof.map_sub (u x) (refSol x)))
  · intro x hx
    exact (h.away [] x hx).mono (by simp only [List.length_nil]; unfold d₀; norm_num)

omit [Ready] in
lemma Rough.add (hu : Rough u) {g : HF Split} (hg : Peak slab d₀ g) : Rough (u+g) := by
  constructor
  · exact hu.peak.add (hg.mono d₀_pos.le)
  · have a := hu.cof.add (hg.map linear.Split.cof)
    have e : Ev (co u - frame + (fun x => Split.cof (g x)) =
        co (u+g) - frame) := .of_forall (funext fun x => by
      simp only [Pi.add_apply, Pi.sub_apply, co, Function.comp_apply,
        linear.Split.cof.map_add, sub_add_eq_add_sub])
    exact ⟨filter_all _ => ¡e ▸ ¡a.fine,
      fun hx => (a.val hx).congr (filter_all _ => congrFun ¡e _)⟩
  · simpa only [sub_add_eq_add_sub] using hu.away.add (hg.shrink away_sub)

/-- Recovery on a projected residual y, after scalar normalization. -/
lemma restore [DivAPI] [LocAPI] [SlabAPI] (hk : 6 ≤ k) (r : Rough u) (hu : Shallow k u)
    (hy : Ev (Fine y)) (hknown : Ev (known.EqOn y 0)) {c : Hy ℝ}
    (h : Ghost (Spot active 2) (c • y - c • T u))
    (hp : Ev (slab.EqOn (project (co u) y) 0)) :
    Drowned k (c • y) := by
  have hq : Ev (Quiet y) := filter_all _ =>
    ⟨¡hy,fun _ hx => (¡hknown) (rest_known ¡span hx)⟩
  have eq : Ev (known.EqOn (c • y) 0) := filter_all _ => fun _ hx => by
    rw [Pi.smul_apply, (¡hknown) hx, Pi.zero_apply, smul_zero]
  have hf := compatible hk hu (filter_all _ => (¡hy).smul c) eq h
  have q : Ev (Quiet (c • y)) := filter_all _ => quiet_smul ¡hq _
  refine high hk r hu q hf.1 hf.2 (fun v l _ => zero_zone
    (filter_all _ => (¡span).start)
    (filter_all _ => (quiet_wash (weave.quiet ¡r.peak_co.fine ¡q)).toFine)
    ?_ l v)
  exact filter_all _ => fun _ hx => by
    change flag (co u) (c • y) _ = _
    rw [flag_smul ¡r.peak_co.fine ¡hy, Pi.smul_apply, flag,
      ← project_eq ¡span ¡r.peak_co.fine ¡hq hx, (¡hp) hx, Pi.zero_apply, smul_zero]

end Rescue
open Rescue

theorem rescue_provider [DivAPI] [SlabAPI] [LocAPI] : RecoveryAPI where
  exact := exact_recovery
  through := by
    intro _ _ _ k hk u hu huK δ _ ht hY hT s hs v hv hvK hb hr
    -- Regularity hypotheses for order k recovery.
    have fu := (pad_spot hu).fine
    have fv : Ev (Fine v) := filter_all _ => (¡hv).toFine
    have tiny : Depth k d₀ v := (size_burden_sea fv).mp (Size.of_le
      (filter_all _ => by
        rw [Real.norm_of_nonneg burden.nonneg]
        exact (¡hb).trans ((le_abs_self _).trans ¡(ht.test d₀))))
    have r : Rough (u+v) := (pad_rough hu).add (tiny.peak (l := []) (by simp; omega))
    have f : Shallow k (u+v) :=
      (Shallow.spot (by norm_num : (0:ℝ) ≤ 2) (pad_spot hu)).add ⟨_,tiny⟩
    -- Residual.
    let y : HF Res := T (u+v) - T u - s • (target - T u)
    have hy : Ev (Fine y) := filter_all _ =>
      ((fine_T ¡f.fine).sub (fine_T ¡fu)).sub (((¡sound).targetFine.sub (fine_T ¡fu)).smul _)
    have ek : Ev (known.EqOn y 0) := filter_all _ => fun _ hx => by
      have e := sub_eq_zero.mp (mismatch ¡sound ¡fu ¡huK hx)
      have g : known.EqOn (u+v) u := fun _ hx => by
        rw [Pi.add_apply, (¡hvK) hx, Pi.zero_apply, add_zero]
      simp only [y, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
      rw [eq_T (¡sound).startKnown ¡f.fine ¡fu g hx, e, sub_self, smul_zero, sub_self]
    -- Compatibility on active region and recovery.
    have scale : Size 0 s := Size.of_le (filter_all _ => by
      rw [Real.norm_of_nonneg (¡hs).1, Real.rpow_zero]; exact (¡hs).2)
    have hg : Ghost (Spot slab 2) (δ⁻¹ • (s • (target - T u))) := by
      intro z
      refine (((Spot.const scale).bi biSMul (hY z).neg).mono (zero_add _).ge).congr
        (.of_forall ?_)
      intro _
      change s • -(δ⁻¹ • (T u - target)) = _
      rw [← smul_neg, neg_sub, smul_comm s]
    have err : Ghost (Spot active 2) (δ⁻¹ • y - δ⁻¹ • T (u+v)) := by
      intro z
      have sub : Ev (active ⊆ slab) := .of_forall fun h => h.1
      refine ((((hY z).shrink sub).add (hT z)).neg.sub ((hg z).shrink sub)).congr
        (.of_forall ?_)
      intro _
      simp only [y, smul_sub]
      abel
    have recovered := restore (by omega : 6 ≤ k) r f hy ek err
      (filter_all _ => (¡hr).projected)
    -- Add back the negligible term.
    intro z
    have b : Depth k z (δ⁻¹ • (s • (target - T u))) :=
      (Depth.spot (by norm_num : (0:ℝ) ≤ 2) (hg (z+2*k))).mono (by rarith)
    simpa only [y, smul_sub, sub_add_cancel] using ((recovered z).add b).size

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.rescue_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
