module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Rime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal.Causal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The Einstein reduction and constraints

The causal solvability (PRS I.G.3). Use a gauge à la harmonic
coordinates on the DeWitt-image of the unknown; at principal level the
gauge is just Lorenz. This temporary reduction is distinct from Render's
permanent gauge fixing. If the target is conserved and the launch constraints
are fulfilled, positive-system uniqueness lets us undo the gauge fixing
exactly.

We also solve the constraints. Here we use an ansatz that permits a
symmetric-positive PDE solution for the data. This is adapted to solving
even the inner cap in punctured space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Cyl
open scoped ContDiff Topology FastInstances
open scoped FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open EAlg Render

/-! ## Lower-order coefficients -/

section
variable {n : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {ι : Type} [Fintype ι]

/-- Linear with tame coefficients. We use this to extract bundled operators
from formulas. -/
structure Form (k : ℕ) (f : V n → E → F) : Prop where
  plus x v w : f x (v + w) = f x v + f x w
  mult x (a : ℝ) v : f x (a • v) = a • f x v
  tame v : Tame k (fun x => f x v)

open Classical in
def model (f : E → F) : E →L[ℝ] F :=
  if h : ∃ L : E →L[ℝ] F, ∀ v, L v = f v then h.choose else 0

namespace Form

variable {f g : V n → E → F}

lemma eval [FiniteDimensional ℝ E] (h : Form k f) (x : V n) :
    ∀ v, model (f x) v = f x v := by
  let L := IsLinearMap.mk' (R := ℝ) (f x) ⟨h.plus x, h.mult x⟩
  have he : ∃ L : E →L[ℝ] F, ∀ v, L v = f x v :=
    ⟨L.toContinuousLinearMap, fun _ => rfl⟩
  unfold model
  rw [dite_eq_left he]
  exact he.choose_spec

lemma coeff [FiniteDimensional ℝ E] (h : Form k f) :
    Tame k (fun x => model (f x)) :=
  .clm fun v => (h.tame v).congr (fun x _ => (h.eval x v).symm)

lemma good [FiniteDimensional ℝ E] (h : Form k f) {L : Cloak n} {u : V n → E}
    (hu : Good L k u) : Good L k (fun x => f x (u x)) := by
  simpa only [h.eval] using hu.act h.coeff

lemma low (h : Form k f) {l : ℕ} (hl : l ≤ k := by omega) : Form l f :=
  ⟨h.plus, h.mult, fun v => (h.tame v).low hl⟩

lemma ident : Form k (fun _ : V n => fun v : E => v) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => .const _⟩

lemma pair (hf : Form k f) {g : V n → E → G} (hg : Form k g) :
    Form k (fun x v => (f x v, g x v)) :=
  ⟨fun _ _ _ => Prod.ext (hf.plus ..) (hg.plus ..),
    fun _ _ _ => Prod.ext (hf.mult ..) (hg.mult ..),
    fun v => (hf.tame v).pair (hg.tame v)⟩

lemma pi {p : V n → E → ι → F} (hp : ∀ i, Form k (fun x v => p x v i)) :
    Form k p :=
  ⟨fun _ _ _ => funext fun i => (hp i).plus ..,
    fun _ _ _ => funext fun i => (hp i).mult ..,
    fun v => .pi fun i => (hp i).tame v⟩

lemma act (h : Form k f) {L : V n → F →L[ℝ] G} (hL : Tame k L) :
    Form k (fun x v => L x (f x v)) :=
  ⟨fun _ _ _ => by rw [h.plus, map_add], fun _ _ _ => by rw [h.mult, map_smul],
    fun v => hL.app (h.tame v)⟩

lemma map (h : Form k f) (L : F →L[ℝ] G) : Form k (fun x v => L (f x v)) :=
  h.act (.const L)

lemma zero : Form k (fun _ : V n => fun _ : E => (0 : F)) :=
  ident.map 0

lemma fst {p : V n → E → F × G} (hp : Form k p) : Form k (fun x v => (p x v).1) :=
  hp.map (.fst ℝ F G)

lemma snd {p : V n → E → F × G} (hp : Form k p) : Form k (fun x v => (p x v).2) :=
  hp.map (.snd ℝ F G)

lemma val {p : V n → E → ι → F} (hp : Form k p) (i : ι) : Form k (fun x v => p x v i) :=
  hp.map (.proj i)

lemma add (hf : Form k f) (hg : Form k g) :
    Form k (fun x v => f x v + g x v) :=
  (hf.pair hg).map (ContinuousLinearMap.fst ℝ F F + .snd ℝ F F)

lemma sub (hf : Form k f) (hg : Form k g) :
    Form k (fun x v => f x v - g x v) :=
  (hf.pair hg).map (ContinuousLinearMap.fst ℝ F F - .snd ℝ F F)

lemma neg (hf : Form k f) : Form k (fun x v => -f x v) :=
  hf.map (-.id ℝ F)

lemma smul (hf : Form k f) {c : V n → ℝ} (hc : Tame k c) :
    Form k (fun x v => c x • f x v) :=
  hf.act (hc.map (.lsmul ℝ ℝ))

lemma mul {p : V n → E → ℝ} (hp : Form k p) {c : V n → ℝ} (hc : Tame k c) :
    Form k (fun x v => c x * p x v) :=
  hp.smul hc

lemma sum {p : ι → V n → E → F} (hp : ∀ i, Form k (p i)) :
    Form k (fun x v => ∑ i, p i x v) where
  plus x v w := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hp i).plus ..
  mult x a v := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (hp i).mult ..
  tame v := .sum_all fun i => (hp i).tame v

lemma comp [FiniteDimensional ℝ F] {p : V n → F → G} (hp : Form k p) (hf : Form k f) :
    Form k (fun x v => p x (f x v)) := by
  simpa only [hp.eval] using hf.act hp.coeff

end Form

/-! ## Differentiating a change of unknown -/

variable (C : V n → E →L[ℝ] F)

def jetForm (x : V n) (z : Data1 n E) : Data1 n F :=
  (C x z.1, fun i => rpd i C x z.1 + C x (z.2 i))

def bendTail (x : V n) (z : Data1 n E) (i j : Fin n) : F :=
  bend C x i j z.1 + rpd j C x (z.2 i) + rpd i C x (z.2 j)

variable {C}
variable {u : V n → E} {x : V n}

lemma Tame.jetForm (h : Tame (k+1) C) : Form k (jetForm C) := by
  have hs := Form.ident (n := n) (E := Data1 n E) (k := k)
  exact (hs.fst.act h.low).pair (.pi fun i =>
    (hs.fst.act (h.D i)).add ((hs.snd.val i).act h.low))

lemma Tame.bend {f : V n → E} (h : Tame (k+2) f) : Tame k (bend f) :=
  .pi fun i => .pi fun j => ((h.D (l := k+1) j).D i).sub ((dir.val i).smul (h.D j))

lemma Tame.bendTail (h : Tame (k+2) C) : Form k (bendTail C) := by
  have hs := Form.ident (n := n) (E := Data1 n E) (k := k)
  exact .pi fun i => .pi fun j =>
    ((hs.fst.act ((h.bend.val i).val j)).add ((hs.snd.val i).act (h.D j))).add
      ((hs.snd.val j).act (h.D i))

lemma jet_app (hc : DF C x) (hu : DF u x) :
    jet (fun y => C y (u y)) x = jetForm C x (jet u x) :=
  Prod.ext rfl (funext fun _ => D_app hc hu)

lemma bend_app (hc : Tame 2 C) {L} (hu : Good L 2 u) (x : V n) (i j : Fin n) :
    bend (fun y => C y (u y)) x i j =
      C x (bend u x i j) + bendTail C x (jet u x) i j := by
  have e : rpd j (fun y => C y (u y)) = _ := funext fun _ => D_app hc.d hu.d
  have hc' := hc.D (l := 1) j
  have hu' := hu.D (l := 1) j
  unfold bendTail bend
  rw [e, D_add (hu.low.act hc').d (hu'.act hc.low).d,
    D_app hc'.d hu.d, D_app hc.d hu'.d, map_sub, map_smul,
    sub_apply, smul_apply, smul_add]
  simp only [jet, slope]
  abel

lemma Good.one {L} (hu : Good L k u) (hk : 1 ≤ k := by omega) : IsCd 1 u := by
  simpa only [Nat.cast_one] using (hu.low hk).isCd

lemma Good.two {L} (hu : Good L k u) (hk : 2 ≤ k := by omega) : IsCd 2 u := by
  simpa only [Nat.cast_ofNat] using (hu.low hk).isCd

end

/-! ## Background geometry -/

local notation "G" => Ten ℝ
local notation "X" => V 4

structure Ground (k : ℕ) (g : Tensor) : Prop where
  tl : TimeLike g
  field : Good 0 k g

def sharpMat (g : Tensor) (x : X) := (mat (g x))⁻¹
def metricSlot (g : Tensor) (x : X) : G →L[ℝ] G := mulVecB (dewitt (g x))⁻¹
def gaugeSlot (g : Tensor) (i : Ix) (x : X) : X →L[ℝ] G :=
  mulVecB ((2 : ℝ) • (lorenz (g x) (Pi.single i 1))ᵀ)
def row (i : Ix) : G →L[ℝ] X := mulVecB (q i)

variable {g : Tensor} {x : X} {k : ℕ}

namespace Ground
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma down (h : Ground k g) {l} (hl : l ≤ k := by omega) : Ground l g :=
  ⟨h.tl, h.field.low hl⟩

lemma sliced (h : Ground k g) (hx : x ≠ 0) : Sliced (mat (g x)) := by
  obtain ⟨_,_,s,r⟩ := h.tl
  exact s _ (r _ hx)

lemma good (h : Ground k g) : Cyl.Good g := fun _ hx => h.sliced hx

lemma det (h : Ground k g) (hx : x ≠ 0) : (mat (g x)).det ≠ 0 :=
  (h.sliced hx).det_ne

lemma tame (h : Ground k g) : Tame k g := h.field.tame

lemma post (h : Ground k g) (φ : G → E) (hp : ∀ z, Sliced (mat z) → ContDiffAt ℝ k φ z) :
    Tame k (fun x => φ (g x)) := by
  obtain ⟨_,c,s,r⟩ := h.tl
  exact h.tame.postOn φ c r (fun z hz => hp z (s z hz))

lemma postJet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {l : ℕ} (h : Ground k g)
    {f : X → F} (hf : Tame l f) (p : F → G) (hp : Continuous p) (he : ∀ x, p (f x) = g x)
    (φ : F → E) (hc : ∀ z, Sliced (mat (p z)) → ContDiffAt ℝ l φ z) :
    Tame l (fun x => φ (f x)) := by
  obtain ⟨_,c,s,r⟩ := h.tl
  obtain ⟨_,d,e⟩ := hf.compact
  exact hf.postOn φ (d.inter_right (c.isClosed.preimage hp))
    (fun x hx => ⟨e x, Set.mem_preimage.mpr ((he x).symm ▸ r x hx)⟩)
    (fun z hz => hc z (s _ hz.2))

lemma sharp (h : Ground k g) : Tame k (sharpMat g) :=
  h.post (fun z => (mat z)⁻¹) (fun _ hz => mat.contDiff.contDiffAt.matrix_inv hz.det_ne)

lemma entry (h : Ground k g) (i j : Ix) : Tame k (fun x => sharpMat g x i j) :=
  h.sharp.map (entryL i j)

lemma inv00 (h : Ground k g) : Tame k (fun x => (sharpMat g x 0 0)⁻¹) :=
  h.post (fun z => ((mat z)⁻¹ 0 0)⁻¹) (fun _ hz =>
    ((entryL (0:Ix) (0:Ix)).contDiff.contDiffAt.comp _
      (mat.contDiff.contDiffAt.matrix_inv hz.det_ne)).inv hz.inv_neg.ne)

lemma time (h : Ground k g) (W : Wave 4 E) (he : W.A = sharpMat g) (b : Bool) :
    W.Time (side b) := by
  obtain ⟨K,c,s,r⟩ := h.tl
  let f := fun z : G => ((mat z)⁻¹, (sign b • Pi.single 0 1 : X))
  refine ⟨f '' K, c.image_of_continuousOn ?_, ?_, ?_⟩
  · intro z hz
    exact ((mat.contDiff.contDiffAt.matrix_inv (k := 0) (s z hz).det_ne).continuousAt.prodMk
      continuousAt_const).continuousWithinAt
  · rintro _ ⟨z,hz,rfl⟩
    dsimp only [f, Wave.Proper]
    constructor
    · exact (s z hz).inv
    rw [bil_smul_left, bil_smul_right, bil_single]
    cases b <;> simpa [sign] using (s z hz).inv_neg
  · intro x hx
    exact ⟨_, r x hx, by rw [he, side_e b hx]; rfl⟩

lemma slot (h : Ground k g) : Tame k (metricSlot g) :=
  (h.post (fun z => (dewitt z)⁻¹) (fun _ hz =>
    (dewitt_cd contDiffAt_id hz.det_ne).matrix_inv (dewitt_det hz.det_ne))).map mulVecB

lemma gauge (h : Ground k g) (i : Ix) : Tame k (gaugeSlot g i) :=
  (h.post (fun z => (2 : ℝ) • (lorenz z (Pi.single i 1))ᵀ) (fun _ hz =>
    (lorenz_cd contDiffAt_id contDiffAt_const hz.det_ne).matrix_transpose.const_smul _)).map
    mulVecB

lemma conn (h : Ground (k+1) g) : Tame k (fun x => mulVecB (chr (jet g x))) :=
  (h.postJet (h.field.jet (s := k)).tame Prod.fst continuous_fst (fun _ => rfl)
    chr (fun _ hz => chr_cd contDiffAt_id hz.det_ne)).map mulVecB

lemma de (h : Ground (k+2) g) : Tame k (fun x => fderiv ℝ (ein 0) (rj2 g x)) := by
  have hj : Tame k (rj2 g) :=
    (h.field.jet.pair h.field.bend).tame.congr (fun x _ => (rj2_eq h.field.two x).symm)
  exact h.postJet hj (fun z => z.1.1) continuous_fst.fst (fun _ => rfl)
    (fderiv ℝ (ein 0)) (fun _ hz => Gravity.ein_fderiv_cd contDiffAt_id hz.det_ne)

end Ground

/-! ## Principal symbol identities -/

section
open Matrix

lemma einA_slot (hd : (mat (g x)).det ≠ 0) (i j : Ix) (v : G) :
    einA (g x) i j *ᵥ metricSlot g x v =
      sharpMat g x i j • v - gaugeSlot g j x (row i v) := by
  have e :
      dewitt (g x) * symGauge (Pi.single j 1) * lorenz (g x) (Pi.single i 1) =
      (2 : ℝ) • (lorenz (g x) (Pi.single j 1))ᵀ * (q i * dewitt (g x)) := by
    rw [q, dewitt_symGauge hd, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      transpose_symGauge_dewitt, Matrix.mul_smul, smul_inv_smul₀ two_ne_zero,
      Matrix.mul_smul, Matrix.mul_assoc]
  rw [einA, e, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, metricSlot,
    mulVecB_apply, mv_inv (dewitt_det hd)]
  rfl

/-- For two bilinear expressions equal on the diagonal one gets equality
of their symmetrizations. -/
private lemma polar_add {E : Type} [AddCommGroup E] {b c b' c' : E} (a d : E)
    (e : a + b + (c + d) = a + b' + (c' + d)) : b + c = b' + c' :=
  add_right_cancel <| add_left_cancel <| by simpa only [add_assoc] using e

lemma lor_sym {z : G} (hd : (mat z).det ≠ 0) (v w : X) :
    lorenz z v * symGauge w + lorenz z w * symGauge v =
      bil (mat z)⁻¹ v w • (1 : Mat 4 4) + bil (mat z)⁻¹ w v • (1 : Mat 4 4) := by
  have e (u : X) : lorenz z u * symGauge u = bil (mat z)⁻¹ u u • (1 : Mat 4 4) :=
    lorenz_symGauge hd u
  have h := e (v+w)
  rw [lorenz_add, symGauge_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e, e,
    bil_add_left, bil_add_right, bil_add_right, add_smul, add_smul, add_smul] at h
  exact polar_add _ _ h

lemma row_gauge (hd : (mat (g x)).det ≠ 0) (i j : Ix) (v : X) :
    row i (gaugeSlot g j x v) + row j (gaugeSlot g i x v) =
      sharpMat g x i j • v + sharpMat g x j i • v := by
  have e (i j : Ix) : row i (gaugeSlot g j x v) =
      (lorenz (g x) (Pi.single j 1) * symGauge (Pi.single i 1))ᵀ *ᵥ v := by
    rw [row, gaugeSlot, mulVecB_apply, mulVecB_apply, q, mulVec_mulVec, Matrix.smul_mul,
      Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, transpose_mul]
  rw [e, e, add_comm, ← add_mulVec, ← transpose_add, lor_sym hd]
  simp only [bil_single, transpose_add, transpose_smul, transpose_one, add_mulVec, smul_mulVec,
    one_mulVec, sharpMat]

end

/-! ## Gauge addition -/

/-- Gauge condition, on first jets. -/
def checkJet (z : Data1 4 G) : X := ∑ i, row i (z.2 i)

def checkGauge (u : Tensor) (x : X) : X := checkJet (jet u x)

def force (g : Tensor) (w : X → X) (x : X) : G :=
  ∑ i, gaugeSlot g i x (rpd i w x)

/-- Radius-derivative surcharge. -/
def slip (g : Tensor) (x : X) (z : Data1 4 G) : G :=
  ∑ j, gaugeSlot g j x (dir x j • checkJet z)

variable {L : Cloak 4} {u : Tensor} {w : X → X} {l : ℕ}

lemma Good.check (h : Good L k u) (hl : l+1 ≤ k := by omega) :
    Good L l (checkGauge u) :=
  .sum_all fun i => (h.D i hl).map (row i)

lemma Good.force (h : Good L k w) (hg : Ground l g) (hl : l+1 ≤ k := by omega) :
    Good L l (force g w) :=
  .sum_all fun i => (h.D i hl).act (hg.gauge i)

lemma force_zero (g : Tensor) : force g 0 = 0 := by
  funext x
  simp [force, show ∀ i, rpd i (0 : X → X) x = 0 from fun i => D_const 0]

lemma D_check (h : Good L 2 u) (x : X) (j : Ix) :
    rpd j (checkGauge u) x =
      (∑ i, row i (bend u x i j)) + dir x j • checkGauge u x := by
  unfold checkGauge checkJet jet slope
  rw [D_sum (fun i => ((h.D (l := 1) i).map (row i)).d), Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [D_map (h.D (l := 1) i).d, h.comm, bend, map_sub, map_smul, sub_add_cancel]

lemma force_check (h : Good L 2 u) (g : Tensor) (x : X) :
    force g (checkGauge u) x =
      (∑ i, ∑ j, gaugeSlot g j x (row i (bend u x i j))) + slip g x (jet u x) := by
  simp only [force, D_check h, map_add, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rfl

/-! ## Reduced equation -/

/-- Lower-order terms of the reduced equation. -/
def tail (g : Tensor) (x : X) (z : Data1 4 G) :=
  fderiv ℝ (ein 0) (rj2 g x) (jetForm (metricSlot g) x z, bendTail (metricSlot g) x z) -
    slip g x z

def reduced (g : Tensor) : Wave 4 G :=
  ⟨sharpMat g, fun x => model (tail g x)⟩

lemma check_form : Form k (fun _ : X => checkJet) :=
  .sum fun i => (Form.ident.snd.val i).map (row i)

lemma Ground.tail_form (h : Ground (k+2) g) : Form k (tail g) :=
  (((h.slot.low.jetForm).pair h.slot.bendTail).act h.de).sub
    (.sum fun i => (check_form.smul (Tame.dir.val i)).act (h.gauge i).low)

lemma Ground.sound (h : Ground (k+2) g) : (reduced g).Sound k :=
  ⟨fun i j => (h.entry i j).low, h.tail_form.coeff⟩

lemma Ground.transverse (h : Ground k g) : (reduced g).Transverse k :=
  ⟨fun _ hx => (h.sliced hx).inv_neg.ne, h.inv00⟩

lemma Good.shoot {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : V n → E} {L : Cloak n}
    (hf : Good L k f) {C : V n → E →L[ℝ] F} (hc : Tame k C) :
    Good L k (shoot C f) := hf.act hc

lemma rj_slot (hg : Ground 2 g) (hu : Good L 2 u) (x : X) :
    rj2 (shoot (metricSlot g) u) x =
      (0, (fun i j => metricSlot g x (bend u x i j))) +
      (jetForm (metricSlot g) x (jet u x), bendTail (metricSlot g) x (jet u x)) := by
  rw [rj2_eq (hu.shoot hg.slot).two]
  refine Prod.ext ?_ (funext fun i => funext fun j => bend_app hg.slot hu x i j)
  rw [Prod.fst_add, zero_add]
  exact jet_app hg.slot.d hu.d

/-- Splitting the linearized Einstein operator into the wave part plus the
gauge fixing term. -/
theorem reduced_eq (hg : Ground (0+2) g) (hu : Good L 2 u) :
    gravLin g (shoot (metricSlot g) u) = (reduced g).op u + force g (checkGauge u) := by
  funext x
  by_cases hx : x = 0
  · rw [hx, gravLin_at_zero]
    exact ((hg.sound.op hu).add ((hu.check (l := 1)).force hg.down)).az.symm
  rw [gravLin, puncture_eq _ hx, rj_slot hg hu, map_add, fderiv_ein_hess _ (rj2 g x) (hg.det hx),
    rj2_fst, rj1_fst, Pi.add_apply, force_check hu]
  simp only [einA_slot (hg.det hx), Finset.sum_sub_distrib, Wave.op, reduced, hg.tail_form.eval,
    tail]
  abel

/-! ## The propagation equation -/

/- Divergence of `force` gives, up to overall sign, a wave operator
on the gauge variable. The key symbolic identity is `row_gauge`. -/

def propTail (g : Tensor) (x : X) (z : Data1 4 X) : X :=
  let f := ∑ j, gaugeSlot g j x (z.2 j)
  mulVecB (chr (jet g x)) f +
    ∑ i, row i ((∑ j, rpd i (gaugeSlot g j) x (z.2 j)) - dir x i • f)

def gaugeWave (g : Tensor) : Wave 4 X :=
  ⟨sharpMat g, fun x => model (fun z => -propTail g x z)⟩

lemma Ground.prop_form (h : Ground (k+1) g) :
    Form k (fun x z => -propTail g x z) := by
  have hp := (Form.ident (n := 4) (k := k) (E := Data1 4 X)).snd
  have hf := Form.sum (fun j => (hp.val j).act (h.gauge j).low)
  exact .neg ((hf.act h.conn).add (.sum fun i =>
    ((Form.sum (fun j => (hp.val j).act ((h.gauge j).D i))).sub
      (hf.smul (Tame.dir.val i))).map (row i)))

lemma Ground.wave_sound (h : Ground (k+1) g) : (gaugeWave g).Sound k :=
  ⟨fun i j => (h.entry i j).low, h.prop_form.coeff⟩

lemma D_force (hg : Ground 1 g) (hw : Good L 2 w) (x : X) (i : Ix) :
    rpd i (force g w) x - (2 * dir x i) • force g w x =
      ((∑ j, rpd i (gaugeSlot g j) x (rpd j w x)) - dir x i • force g w x) +
      (∑ j, gaugeSlot g j x (bend w x i j)) := by
  unfold force
  rw [D_sum (fun j => ((hw.D j).act (hg.gauge j)).d)]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [D_app (hg.gauge j).d (hw.D (l := 1) j).d, bend, map_sub, map_smul, mul_smul, two_smul ℝ]
  abel

lemma double_sum_symm {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {f g : ι → ι → E} (h : ∀ i j, f i j + f j i = g i j + g j i) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  have e (p : ι → ι → E) : (2 : ℝ) • (∑ i, ∑ j, p i j) = ∑ i, ∑ j, (p i j + p j i) := by
    simp only [two_smul, Finset.sum_add_distrib, add_right_inj]
    exact Finset.sum_comm
  apply smul_right_injective _ (two_ne_zero' ℝ)
  simp only [e, h]

lemma divert_eq (g s : Tensor) (hx : x ≠ 0) :
    divert g s x =
      mulVecB (chr (jet g x)) (s x) +
      ∑ i, row i (rpd i s x - (2 * dir x i) • s x) := by
  rw [divert, puncture_eq _ hx, Gravity.dJet_eq]
  rfl

theorem wave_eq (hg : Ground (0+1) g) (hw : Good L 2 w) :
    (gaugeWave g).op w = -divert g (force g w) := by
  funext x
  rw [Pi.neg_apply]
  by_cases hx : x = 0
  · rw [hx, divert_at_zero, neg_zero, (hg.wave_sound.op hw).az]
  have e :
      ∑ i, ∑ j, row i (gaugeSlot g j x (bend w x i j)) =
      ∑ i, ∑ j, sharpMat g x i j • bend w x i j :=
    double_sum_symm (fun i j => by rw [hw.comm x j i, row_gauge (hg.det hx)])
  rw [divert_eq _ _ hx]
  simp only [D_force hg hw, map_add, map_sum, Finset.sum_add_distrib, e, Wave.op, gaugeWave,
    hg.prop_form.eval]
  rw [← add_assoc, neg_add_rev]
  rfl

theorem Ground.propagation (hg : Ground 2 g) :
    ∀ᶠ a in atTop, (gaugeWave g).Unique a :=
  hg.wave_sound.unique (hg.time _ rfl)

/-- Gauge removal from the wave solution. The conservation premise
`ward` will include the linearized gas stress `s`; no causality of that
stress is needed here. -/
theorem remove_gauge {a : ℝ} {s F : Tensor}
    (hg : Ground 2 g) (hp : (gaugeWave g).Unique a) (hu : Good (Cloak.power a) 3 u)
    (he : (reduced g).op u - s = F) (hd : Data 0 0 (checkGauge u))
    (hF : IsCd 1 F) (hz : divert g F = 0)
    (ward : divert g (gravLin g (shoot (metricSlot g) u) - s) = 0) :
    gravLin g (shoot (metricSlot g) u) - s = F := by
  have hc := hu.check (l := 2)
  have hf := hc.force (hg.down (l := 1))
  rw [reduced_eq hg hu.low, add_sub_right_comm, he] at ward ⊢
  rw [(divert_linear g).add hF hf.one, hz, zero_add] at ward
  have h := hp _ hc (by rw [wave_eq hg.down hc, ward, neg_zero]) hd
  rw [h, force_zero, add_zero]

/-!
## Launch constraints

We need upper-triangularity here. The `00` component will give a
second-order scalar equation (via a one-scalar ansatz for launch values).
The `0i` components give a first-order system for momenta. We choose the
launch velocity to ensure there is **no** second-order coupling elsewhere.
Thus the launch constraints themselves can be solved with the positive
system solver.
-/

local notation "Y" => V 3

/-! ### Splitting off time -/

def pan {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × (Fin 3 → E) →L[ℝ] (Ix → E) :=
  .pi (Fin.cases (.fst ..) (fun b => (.proj b : _ →L[ℝ] E).comp (.snd ..)))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma pan_zero (z : E × (Fin 3 → E)) : pan z 0 = z.1 := rfl
lemma pan_succ (z : E × (Fin 3 → E)) (b : Fin 3) : pan z b.succ = z.2 b := rfl
end

def axisTime : ℝ →L[ℝ] X := pan.comp (.inl ..)
def splitTime : X →L[ℝ] ℝ × Y :=
  (ContinuousLinearMap.proj (0 : Ix)).prod land

lemma pan_split (v : X) : pan (splitTime v) = v :=
  funext (Fin.cases rfl fun _ => rfl)

lemma pan_pair (t : ℝ) (v : Y) : pan (t,v) = axisTime t + shore v := by
  funext i
  rw [Pi.add_apply, axisTime, ContinuousLinearMap.comp_apply]
  cases i using Fin.cases
  · exact (add_zero t).symm
  · exact (zero_add _).symm

/-- Assemble a stress with first row and spatial block given. -/
def blockMat : X × (Fin 3 → Y) →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun z := Matrix.of (pan (z.1, fun b => pan (z.1 b.succ, z.2 b)))
    map_add' v w := Matrix.ext (fun i j => by
      cases i using Fin.cases
      · rfl
      · cases j using Fin.cases <;> rfl)
    map_smul' r v := Matrix.ext (fun i j => by
      cases i using Fin.cases
      · rfl
      · cases j using Fin.cases <;> rfl)
  }

lemma row_block (v : X) (D : Fin 3 → Y) (hs : ∀ i j, D i j = D j i) (i : Ix) :
    row i (dualTen (blockMat (v,D))) = blockMat (v,D) i := by
  have he : (blockMat (v,D)).IsSymm := .ext fun a b => by
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · rfl
    · rfl
    · exact hs _ _
  funext j
  rw [row, mulVecB_apply, q_mulVec, dualMat_dualTen_of_isSymm he]

def edge : X →L[ℝ] G :=
  dualTen.comp (blockMat.comp (.inl ..))

def sheet : (Fin 3 → Y) →L[ℝ] G :=
  dualTen.comp (blockMat.comp (.inr ..))

lemma edge_zero (v : X) : row 0 (edge v) = v :=
  row_block v 0 (fun _ _ => rfl) 0

lemma edge_succ (v : X) (b : Fin 3) : row b.succ (edge v) = axisTime (v b.succ) :=
  row_block v 0 (fun _ _ => rfl) b.succ

lemma sheet_zero (D : Fin 3 → Y) (hs : ∀ i j, D i j = D j i) : row 0 (sheet D) = 0 :=
  row_block 0 D hs 0

lemma sheet_succ (D : Fin 3 → Y) (hs : ∀ i j, D i j = D j i) (b : Fin 3) :
    row b.succ (sheet D) = shore (D b) :=
  (row_block 0 D hs b.succ).trans (funext (Fin.cases rfl fun _ => rfl))

/-! ### The scalar constraint -/

namespace Ramp
open scoped RealArith

def flip (v : Y) : Mat 3 3 :=
  1 - (2 : ℝ) • Matrix.vecMulVec v v

lemma flip_symm (v : Y) : (flip v).IsSymm :=
  Matrix.isSymm_one.sub (.smul (.ext fun _ _ => mul_comm _ _) _)

lemma flip_proper {v : Y} (hv : rad v = 1) : Wave.Proper (flip v, v) := by
  have e (w : Y) : bil (flip v) w w = w ⬝ᵥ w - 2 * ((v ⬝ᵥ w) * (v ⬝ᵥ w)) := by
    rw [flip, sub_bil, smul_bil, bil_vecMulVec, bil_one]
  have ht : bil (flip v) v v < 0 := by rw [e, rad_eq_one.mp hv]; norm_num
  have hs : SpacelikeKer (flip v) v := by
    intro w hw hn
    rw [e, hw, zero_mul, mul_zero, sub_zero, ← rad_sq]
    exact pow_pos (rad_pos_iff.mpr hn) _
  exact ⟨hs.lorentz (flip_symm v) ⟨v,ht⟩, ht⟩

def clockWave : Wave 3 ℝ :=
  ⟨fun y => flip (dir y), fun _ => 0⟩

lemma clock_sound : clockWave.Sound k :=
  ⟨fun i j => (.const ((1 : Mat 3 3) i j) : Tame k (fun _ : Y => _)).sub
    (Tame.mul (.const 2) ((Tame.dir.val i).mul (Tame.dir.val j))), .zero⟩

lemma clock_time : clockWave.Time (radial 3) := by
  have hf : Continuous flip := continuous_matrix fun i j =>
    continuous_const.sub (continuous_const.mul ((continuous_apply i).mul (continuous_apply j)))
  refine ⟨_, (isCompact_rad_eq 1).image (hf.prodMk continuous_id), ?_, fun y hy => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact flip_proper hv
  rw [radial_e]
  exact ⟨_, rad_dir hy, rfl⟩

def reflect (y : Y) (b : Fin 3) : Y := fun c => clockWave.A y b c

lemma reflect_symm (y : Y) (b c : Fin 3) : reflect y b c = reflect y c b :=
  (flip_symm (dir y)).apply c b

/-- The launch value uses a scalar multiple of the same reflection. -/
def value (y : Y) : ℝ →L[ℝ] G :=
  ContinuousLinearMap.smulRightL ℝ ℝ G (.id ℝ ℝ) (sheet (reflect y))

lemma value_tame : Tame k value :=
  ((Tame.pi (fun b => Tame.pi (fun c => clock_sound.A b c))).map sheet).map _

lemma value_null (y : Y) (t : ℝ) : row 0 (value y t) = 0 := by
  change row 0 (t • sheet _) = _
  rw [map_smul, sheet_zero _ (reflect_symm y), smul_zero]

lemma value_entry (y : Y) (t : ℝ) (b c : Fin 3) :
    row c.succ (value y t) b.succ = clockWave.A y b c * t := by
  change row c.succ (t • sheet _) b.succ = _
  rw [map_smul, sheet_succ _ (reflect_symm y), Pi.smul_apply, shore_succ,
    smul_eq_mul, mul_comm]
  exact congrArg (· * t) (reflect_symm y c b)

/-! ### Momentum system -/

/-- Symmetric divergence symbol. Contraction with the radial covector
`n` gives `I + 2nnᵀ`. -/
def momentum : Sys 3 Y where
  B b y := dir y b • (.id ℝ Y) +
    (ContinuousLinearMap.proj b).smulRight (dir y) +
    (dotProductB (dir y)).smulRight (Pi.single b 1)
  C _ := 0

lemma momentum_eval (b : Fin 3) (y w : Y) :
    momentum.B b y w =
      dir y b • w + w b • dir y + (dir y ⬝ᵥ w) • Pi.single b 1 := rfl

lemma momentum_symm (y w : Y) (b c : Fin 3) :
    momentum.B b y w c = momentum.B c y w b := by
  simp only [momentum_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [eq_comm (a := c)]
  rarith

lemma momentum_dot (b : Fin 3) (y v w : Y) :
    dotProductB v (momentum.B b y w) =
      dir y b * (v ⬝ᵥ w) + w b * (dir y ⬝ᵥ v) + v b * (dir y ⬝ᵥ w) := by
  change v ⬝ᵥ _ = _
  simp only [momentum_eval, dotProduct_add, dotProduct_smul, dotProduct_single_one,
    smul_eq_mul, dotProduct_comm v (dir y)]
  rw [mul_comm (dir y ⬝ᵥ w)]

lemma momentum_sound : momentum.Sound dotProductB k where
  sym y _ b v w := by rw [momentum_dot, momentum_dot, dotProduct_comm v w, add_right_comm]
  B b := by
    refine .clm fun w =>
      (((Tame.dir.val b).smul (.const w)).add ((Tame.const (w b)).smul Tame.dir)).add
        (((Tame.dir.map dotProductB).app (.const w)).smul (.const (Pi.single b 1)))
  C := .zero

lemma momentum_time : momentum.Time (radial 3) dotProductB := by
  refine ⟨1, one_pos, fun y hy w => ?_⟩
  simp only [radial_e, Sys.symbol, sum_apply, smul_apply, map_sum, map_smul, momentum_dot,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, one_mul]
  change _ ≤ (dir y ⬝ᵥ dir y) * (w ⬝ᵥ w) +
    (dir y ⬝ᵥ w) * (dir y ⬝ᵥ w) + (dir y ⬝ᵥ w) * (dir y ⬝ᵥ w)
  rw [rad_eq_one.mp (rad_dir hy), one_mul, ← rad_sq]
  rarith [pow_le_pow_left₀ (norm_nonneg w) (norm_le_rad w) 2, sq_nonneg (dir y ⬝ᵥ w)]

def impulse (y : Y) : Y →L[ℝ] G :=
  sheet.comp (.pi (fun b => momentum.B b y))

lemma impulse_tame : Tame k impulse :=
  .clm fun w => (Tame.pi (fun b => (momentum_sound.B b).app (.const w))).map sheet

lemma impulse_null (y w : Y) : row 0 (impulse y w) = 0 :=
  sheet_zero _ (momentum_symm y w)

/-! ### Shift cancellation

`lock` applies to launch velocity when computing the normal derivative of
the constraint; it includes the shift term from the wave equation.
`lift` feeds derivatives into that velocity. The algebra here is the reason
for our ansatz.
-/

variable (g) (y : Y)

def beta (b : Fin 3) (y : Y) :=
  (sharpMat g (shore y) 0 0)⁻¹ * (2 * sharpMat g (shore y) 0 b.succ)

/-- The `b` coefficient acting on velocity is the spatial row minus the
`0` row times the shift `beta`. -/
def lock (b : Fin 3) (y : Y) : G →L[ℝ] X :=
  row b.succ - beta g b y • row 0

def lift (b : Fin 3) (y : Y) : G →L[ℝ] G :=
  -(edge.comp (lock g b y)) - beta g b y • .id ℝ G

lemma lock_eval (b : Fin 3) (v : G) :
    lock g b y v = row b.succ v - beta g b y • row 0 v := rfl

lemma lift_eval (b : Fin 3) (v : G) :
    lift g b y v = -edge (lock g b y v) - beta g b y • v := rfl

lemma row_lift (b : Fin 3) (v : G) :
    row 0 (lift g b y v) = -row b.succ v := by
  rw [lift_eval, map_sub, map_neg, edge_zero, map_smul, lock_eval]
  abel

lemma lock_impulse (b : Fin 3) (w : Y) :
    lock g b y (impulse y w) = shore (momentum.B b y w) := by
  rw [lock_eval, impulse_null, smul_zero, sub_zero]
  exact sheet_succ _ (momentum_symm y w) b

/-- Top cancellation for second derivatives of the scalar field.
Using `value` to denote the launch position coefficient, we compute
`lock_b ∘ lift_c ∘ value` against a symmetric Hessian: only the
constraint-0 component survives, and this is precisely our chosen scalar
wave. -/
lemma top_scalar {H : Fin 3 → Fin 3 → ℝ} (hs : ∀ b c, H b c = H c b) :
    ∑ b, ∑ c, lock g b y (lift g c y (value y (H b c))) =
      axisTime (-(∑ b, ∑ c, clockWave.A y b c * H b c)) := by
  have e (b c : Fin 3) (t : ℝ) :
      lock g b y (lift g c y (value y t)) =
        axisTime (-(clockWave.A y b c * t)) - beta g c y • row b.succ (value y t) -
          -(beta g b y • row c.succ (value y t)) := by
    rw [lock_eval, row_lift, lift_eval, map_sub, map_neg, edge_succ, map_smul,
      lock_eval, value_null, smul_zero, sub_zero, value_entry, map_neg, smul_neg]
  simp only [← Finset.sum_neg_distrib, map_sum]
  refine double_sum_symm (fun i j => ?_)
  rw [e, e, hs i j]
  abel

variable {g}

lemma beta_tame (h : Ground k g) (b : Fin 3) : Tame k (beta g b) :=
  (h.inv00.mul ((Tame.const 2).mul (h.entry 0 b.succ))).trace

lemma lock_tame (h : Ground k g) (b : Fin 3) : Tame k (lock g b) :=
  .sub (.const (row b.succ)) ((beta_tame h b).smul (.const _))

lemma lift_tame (h : Ground k g) (b : Fin 3) : Tame k (lift g b) :=
  .clm fun v =>
    (((lock_tame h b).app (.const v)).map edge).neg.sub ((beta_tame h b).smul (.const v))

/-! ### Launch data -/

abbrev State := Data1 3 ℝ × Y

variable {y} (g)

/-- Normal velocity for the launch: the momentum plus an explicit
correction acting on first derivatives of the scalar unknown. -/
def kick (y : Y) (z : State) : G :=
  impulse y z.2 + ∑ c, lift g c y ((jetForm value y z.1).2 c)

/-- Solution first jet in terms of the State. -/
def tag (y : Y) (z : State) : Data1 4 G :=
  let p := jetForm value y z.1
  (p.1, pan (kick g y z, p.2))

lemma tag_check (y : Y) (z : State) : checkJet (tag g y z) = 0 := by
  rw [checkJet, Fin.sum_univ_succ]
  simp only [tag, pan_zero, pan_succ, kick, map_add, map_sum, impulse_null, row_lift,
    zero_add, Finset.sum_neg_distrib, neg_add_cancel]

/-- Lower-order terms from differentiating `kick`. -/
def skid (y : Y) (z : State) (b : Fin 3) : G :=
  (rpd b impulse y z.2 - dir y b • impulse y z.2) +
    ∑ c, (rpd b (lift g c) y ((jetForm value y z.1).2 c) +
      lift g c y (bendTail value y z.1 b c))

variable {g}

lemma value_form : Form k (fun y (z : State) => jetForm value y z.1) :=
  value_tame.jetForm.comp Form.ident.fst

lemma impulse_form : Form k (fun y (z : State) => impulse y z.2) :=
  Form.ident.snd.act impulse_tame

lemma kick_form (h : Ground k g) : Form k (kick g) :=
  impulse_form.add (.sum fun c => (value_form.snd.val c).act (lift_tame h c))

lemma tag_form (h : Ground k g) : Form k (tag g) :=
  value_form.fst.pair (((kick_form h).pair value_form.snd).map pan)

lemma skid_form (h : Ground (k+1) g) : Form k (skid g) := by
  have hs := Form.ident (n := 3) (E := State) (k := k)
  refine .pi fun b =>
    ((hs.snd.act ((impulse_tame (k := k+1)).D b)).sub
      (impulse_form.smul (Tame.dir.val b))).add (.sum fun c => ?_)
  exact ((value_form.snd.val c).act ((lift_tame h c).D b)).add
    ((((value_tame.bendTail.comp hs.fst).val b).val c).act (lift_tame h.down c))

def state (p : Y → ℝ) (m : Y → Y) (y : Y) : State := (jet p y, m y)
def speed (g : Tensor) (p : Y → ℝ) (m : Y → Y) (y : Y) := kick g y (state p m y)

variable {K : Cloak 3} {p : Y → ℝ} {m : Y → Y}

lemma speed_good (hg : Ground k g) (hp : Good K (k+1) p) (hm : Good K k m) :
    Good K k (speed g p m) :=
  (kick_form hg).good (hp.jet.pair hm)

lemma speed_eq (hp : Good K 1 p) (g : Tensor) (m : Y → Y) :
    speed g p m = fun y =>
      impulse y (m y) + ∑ c, lift g c y (rpd c (shoot value p) y) := by
  funext y
  have e : jet (shoot value p) y = jetForm value y (jet p y) :=
    jet_app (value_tame (k := 1)).d hp.d
  unfold speed kick state
  rw [← e]
  rfl

lemma speed_grad (hg : Ground 1 g) (hp : Good K 2 p) (hm : Good K 1 m)
    (y : Y) (b : Fin 3) :
    rpd b (speed g p m) y - dir y b • speed g p m y =
      skid g y (state p m y) b +
      ((∑ c, lift g c y (value y (bend p y b c))) + impulse y (rpd b m y)) := by
  have hd (c : Fin 3) := (hp.shoot value_tame).D (l := 1) c
  have hf (c : Fin 3) := (hd c).act (lift_tame hg c)
  rw [speed_eq hp.low, D_add (hm.act impulse_tame).d (Good.sum_all hf).d,
    D_sum (fun c => (hf c).d), D_app (impulse_tame (k := 1)).d hm.d,
    smul_add, add_sub_add_comm, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [skid, state]
  -- Rearrange to cancel impulse terms.
  rw [add_sub_right_comm, add_comm (∑ c, lift g c y (value y (bend p y b c))),
    add_add_add_comm (rpd b impulse y (m y) - _)
      (∑ c, (rpd b (lift g c) y _ + _)), ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun c _ => ?_))
  have e : jet (shoot value p) y = jetForm value y (jet p y) :=
    jet_app (value_tame (k := 1)).d hp.d
  have f : bend (shoot value p) y b c = _ := bend_app value_tame hp y b c
  rw [D_app (lift_tame hg c).d (hd c).d, ← map_smul, add_sub_assoc, ← map_sub, ← bend,
    f, add_comm (value y _), map_add, ← add_assoc, ← e]
  rfl

/-- When computing `D₀ checkGauge`, differentiations of the launch velocity
contribute as on the left. Here we show this has the desired principal part. -/
lemma speed_principal (hg : Ground 1 g) (hp : Good K 2 p) (hm : Good K 1 m) (y : Y) :
    ∑ b, lock g b y (rpd b (speed g p m) y - dir y b • speed g p m y) =
    (∑ b, lock g b y (skid g y (state p m y) b)) +
    pan (clockWave.op p y, momentum.op m y) := by
  simp only [speed_grad hg hp hm, map_add, map_sum, Finset.sum_add_distrib,
    lock_impulse, top_scalar g y (fun b c => hp.comm y b c)]
  rw [pan_pair, Wave.op, Sys.op]
  have hw : clockWave.low y (jet p y) = 0 := rfl
  have hm' : momentum.C y (m y) = 0 := rfl
  rw [hw, hm', add_zero, add_zero, map_sum]
  rfl

lemma jet_shore (hp : Good K 1 p) (hu : Good L 1 u)
    (hd : Data (shoot value p) (speed g p m) u) (y : Y) :
    jet u (shore y) = tag g y (state p m y) := by
  have e : jet (shoot value p) y = jetForm value y (jet p y) :=
    jet_app (value_tame (k := 1)).d hp.d
  unfold tag state
  simp only [← e]
  exact Prod.ext (hd.1 y) (funext (Fin.cases (hd.2 y) (hd.spatial hu.d)))

/-! ### Evaluating the constraint on wave solutions -/

lemma null_gradient (hu : Good L 1 u) (h : ∀ y, row 0 (u (shore y)) = 0)
    (b : Fin 3) (y : Y) : row 0 (rpd b.succ u (shore y)) = 0 := by
  rw [← D_map hu.d, ← D_shore (hu.map (row 0)).d, funext h, D_const]

lemma null_hess (hu : Good L 2 u) (h : ∀ y, row 0 (u (shore y)) = 0)
    (y : Y) (b c : Fin 3) : row 0 (bend u (shore y) b.succ c.succ) = 0 := by
  have e := null_gradient hu.low h c
  rw [bend, map_sub, map_smul, e, null_gradient (hu.D _) e, smul_zero, sub_zero]

lemma mixed (hu : Good L 2 u) {v : Y → G} (hd : ∀ y, rpd 0 u (shore y) = v y)
    (y : Y) (b : Fin 3) :
    bend u (shore y) b.succ 0 = rpd b v y - dir y b • v y := by
  rw [bend, ← D_shore (hu.D (l := 1) 0).d, funext hd, hd, dir_shore, shore_succ]

/-- Projection of forcing into the constraints. -/
def feed (g : Tensor) (y : Y) : G →L[ℝ] X :=
  (sharpMat g (shore y) 0 0)⁻¹ • row 0

lemma feed_tame (hg : Ground k g) : Tame k (feed g) :=
  hg.inv00.trace.smul (.const _)

lemma corner {E : Type} [AddCommMonoid E] (f : Ix → Ix → E)
    (hz : ∀ b c : Fin 3, f b.succ c.succ = 0) :
    ∑ i, ∑ j, f i j = f 0 0 + ∑ b : Fin 3, (f 0 b.succ + f b.succ 0) := by
  simp only [Fin.sum_univ_succ (n := 3), hz, Finset.sum_const_zero, add_zero,
    Finset.sum_add_distrib, add_assoc]

lemma time_bend (hg : Ground k g) (hu : Good L 2 u)
    (h : ∀ y, row 0 (u (shore y)) = 0) (hy : y ≠ 0) :
    feed g y ((reduced g).low (shore y) (jet u (shore y)) - (reduced g).op u (shore y)) =
      row 0 (bend u (shore y) 0 0) + ∑ b, beta g b y • row 0 (bend u (shore y) b.succ 0) := by
  rw [Wave.op, add_comm, sub_add_cancel_left]
  simp only [neg_neg, feed, smul_apply, reduced, map_sum, map_smul]
  rw [corner]
  · have hs : (sharpMat g (shore y)).IsSymm := (isSymm_mat _).inv
    have hn : sharpMat g (shore y) 0 0 ≠ 0 := hg.transverse.1 _ (shore_ne hy)
    rw [smul_inv_smul₀ hn]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun b _ => ?_)
    rw [hu.comm, hs.apply 0 b.succ, beta, mul_comm, mul_smul, mul_smul, two_smul ℝ]
  · intro b c
    rw [null_hess hu h, smul_zero, smul_zero]

lemma time_check (hg : Ground k g) (hu : Good L 2 u)
    (h : ∀ y, row 0 (u (shore y)) = 0) {v : Y → G} (hd : ∀ y, rpd 0 u (shore y) = v y)
    (hy : y ≠ 0) :
    rpd 0 (checkGauge u) (shore y) =
      feed g y ((reduced g).low (shore y) (jet u (shore y)) - (reduced g).op u (shore y)) +
      ∑ b, lock g b y (rpd b v y - dir y b • v y) := by
  rw [D_check hu, dir_shore, shore_zero, zero_smul, add_zero, Fin.sum_univ_succ,
    time_bend hg hu h hy, add_assoc]
  simp only [lock_eval, mixed hu hd, Finset.sum_sub_distrib, add_sub_cancel]

/-- Combined lower-order terms of constraint operator.
`Z` is the zero-order stress response on the launch surface. -/
def charge (g : Tensor) (Z : Y → G →L[ℝ] G) (y : Y) (z : State) : X :=
  feed g y ((reduced g).low (shore y) (tag g y z) - Z y (tag g y z).1) +
    ∑ b, lock g b y (skid g y z b)

variable {Z : Y → G →L[ℝ] G}

lemma charge_form (hg : Ground (k+2) g) (hz : Tame k Z) :
    Form k (charge g Z) := by
  have ht := tag_form (hg.down (l := k))
  exact (((ht.act hg.sound.low.trace).sub (ht.fst.act hz)).act (feed_tame hg.down)).add
    (.sum fun b => ((skid_form hg.down).val b).act (lock_tame hg.down b))

/-- The constraint system: a scalar wave and the momentum system, with
joint lower-order coupling. -/
def Balanced (g : Tensor) (Z : Y → G →L[ℝ] G) (F : Tensor) (p : Y → ℝ) (m : Y → Y) : Prop :=
  ∀ y, pan (clockWave.op p y, momentum.op m y) + charge g Z y (state p m y) =
    feed g y (F (shore y))

lemma Balanced.data {F : Tensor} (hb : Balanced g Z F p m)
    (hg : Ground 1 g) (hp : Good K 2 p) (hm : Good K 1 m) (hu : Good L 2 u)
    (hd : Data (shoot value p) (speed g p m) u)
    (he : ∀ y, y ≠ 0 → (reduced g).op u (shore y) = Z y (u (shore y)) + F (shore y)) :
    Data 0 0 (checkGauge u) := by
  have hj := jet_shore hp.low hu.low hd
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [checkGauge, hj, tag_check, Pi.zero_apply]
  rw [Pi.zero_apply]
  by_cases hy : y = 0
  · simp [hy]
  have hr (z : Y) : row 0 (u (shore z)) = 0 := by
    rw [hd.1]
    exact value_null ..
  have hv : u (shore y) = _ := congrArg Prod.fst (hj y)
  rw [time_check hg hu hr hd.2 hy, speed_principal hg hp hm, he y hy, hj, hv,
    sub_add_eq_sub_sub, map_sub, ← hb]
  unfold charge
  abel

/-- The launch solve (positive system in the spatial radial direction). -/
theorem balance [Micro.TorBoxAPI] [DilationAPI]
    (hk : 2 ≤ k) (hg : Ground (k+2+2) g) (hz : Tame (k+2) Z) :
    ∀ᶠ a in atTop, ∀ F, Good (Cloak.power a) (k+2) F →
      ∃ p m, Good (Cloak.power a) k p ∧ Good (Cloak.power a) k m ∧ Balanced g Z F p m := by
  have hc := (charge_form hg hz).map splitTime
  have h := clock_sound.joint_solve clock_time momentum_sound momentum_time hc.coeff
    (by push_cast; exact add_lt_add_right (by norm_num) _) hk
  filter_upwards [h] with a ha F hf
  obtain ⟨p,m,hp,hm,e⟩ := ha _ ((hf.trace.act (feed_tame hg.down)).map splitTime)
  refine ⟨p,m,hp,hm, fun y => ?_⟩
  have i := congrArg pan (e y)
  rw [map_add, hc.eval, pan_split, pan_split] at i
  exact i

end Ramp

/-! ## Solution with a given stress feedback -/

/-- An admissible feedback term. Operates on the new wave unknown (DeWitt
variable). -/
structure Spray (j : ℕ) (g : Tensor) (Z : Y → G →L[ℝ] G) (a : ℝ)
    (T : Tensor → Tensor) : Prop where
  driven : (reduced g).Driven (Cloak.power a) j T
  shore : ∀ u, Good (Cloak.power a) (j+5) u → ∀ y, y ≠ 0 →
    T u (shore y) = Z y (u (shore y))
  ward : ∀ u, Good (Cloak.power a) (j+5) u →
    divert g (gravLin g (shoot (metricSlot g) u) - T u) = 0

open Ramp in
theorem Ground.solve [Micro.TorBoxAPI] [DilationAPI]
    {j : ℕ} {Z : Y → G →L[ℝ] G}
    (hg : Ground (10*j) g) (hj : 200 ≤ j) (hz : Tame (9*j+3) Z) :
    ∀ᶠ a in atTop, ∀ T, Spray j g Z a T → ∀ F,
      Good (Cloak.power a) (10*j) F → divert g F = 0 →
        ∃ u, Good (Cloak.power a) (j+5) u ∧ gravLin g (shoot (metricSlot g) u) - T u = F := by
  have hb := Ramp.balance (k := 9*j+1) (by omega) hg.down hz
  filter_upwards [hg.down.propagation, hb] with a hprop ha T hT F hF hd
  obtain ⟨p,m,hp,hm,he⟩ := ha F hF.low
  obtain ⟨u,hu,eqn,data⟩ :=
    hT.driven.launch hj hg.down.sound hg.down.transverse hF.low
      (hp.low.shoot value_tame) (speed_good hg.down hp hm.low)
  refine ⟨u,hu,remove_gauge hg.down hprop hu.low eqn
    (he.data hg.down hp.low hm.low hu.low data ?_) hF.one hd (hT.ward u hu)⟩
  intro y hy
  rw [← eqn, Pi.sub_apply, hT.shore _ hu y hy, add_sub_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal
