module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Silk.Windings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalAPITurn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Normal derivatives at the wall

Normalize the normal component of the connection: prescribe successively the zeroth
through second normal derivatives using changes preserving the traces.

* `even_of_hem`: the triangular curvature equation then gives the desired vanishing
  of wall jets of the connection. (Already the wall curvature vanishes modulo p;
  the solder slot of the curvature vanishes structurally.)
* `raise`: to improve one order apply a change with parameter z^(k+1) times an extension
  with prescribed boundary value. Even the first step is exact, since the jacobian at
  the wall differs from identity by a tangential shear.
* `depth_fixes`: the prescription is compatible with stabilizing
  the infinity tractor on the slab, so the extension can stay
  inside this stabilizer.

Second half: Putting it together, supplying SilkAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Silk

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped PolyFamily

open Set CEFE Action Action.Adapter MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open scoped Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ESU → E} {p : ESU}

/-! ### Differentiating cylinder fields -/

lemma edge_linear (P : NL E F) (h : Cm ESU ∞ u) (i) :
    Ederiv i (fun q => P (u q)) = fun q => P (Ederiv i u q) :=
  funext fun q => frD_clm _ (h.one q) P i

lemma edge_linear2 (P : NL E F) (h : Cm ESU ∞ u) (i j) :
    Ederiv i (Ederiv j (fun q => P (u q))) p = P (Ederiv i (Ederiv j u) p) := by
  rw [edge_linear P h, edge_linear P (h.Ederiv j)]

lemma edge_add {v : ESU → E} (h : Cm ESU ∞ u) (g : Cm ESU ∞ v) (i) :
    Ederiv i (fun q => u q + v q) = fun q => Ederiv i u q + Ederiv i v q :=
  funext fun q => frD_add _ (h.one q) (g.one q) i

section
variable {L : ESU → NL E F}

lemma edge_act (l : Cm ESU ∞ L) (h : Cm ESU ∞ u) (i) :
    Ederiv i (fun q => L q (u q)) =
      fun q => (Ederiv i L q) (u q) + L q (Ederiv i u q) :=
  funext fun q => frD_clm_apply _ (l.one q) (h.one q) i

lemma edge_act0 (l : Cm ESU ∞ L) (h : Cm ESU ∞ u) (hp : u p = 0) (i) :
    Ederiv i (fun q => L q (u q)) p = L p (Ederiv i u p) := by
  rw [edge_act l h]
  dsimp only
  rw [hp, map_zero, zero_add]

lemma edge_act2 (l : Cm ESU ∞ L) (h : Cm ESU ∞ u) (hp : u p = 0)
    (he : ∀ i, Ederiv i u p = 0) (i j) :
    Ederiv i (Ederiv j (fun q => L q (u q))) p = L p (Ederiv i (Ederiv j u) p) := by
  rw [edge_act l h, edge_add ((l.Ederiv j).clm_apply h) (l.clm_apply (h.Ederiv j))]
  dsimp only
  rw [edge_act0 (l.Ederiv j) h hp, he, map_zero, zero_add, edge_act0 l (h.Ederiv j) (he j)]

end

/-- Canonical oriented faces. -/
inductive Face
| side (i : Fin 3)
| top (i : Fin 3)

namespace Face

def l : Face → Fin 4
| side _ => 0
| top k => row3 2 3 1 k

def r : Face → Fin 4
| side k => k.succ
| top k => row3 3 1 2 k

def read {G : Type} (f : Face) (a : Two G) : G :=
  match f with
  | side k => a.1 k
  | top k => a.2 k

lemma read_two {G : Type} (f : Face) (a : Fin 4 → Fin 4 → G) :
    f.read (two a) = a f.l f.r := by
  cases f with
  | side => rfl
  | top k => fin_cases k <;> rfl

lemma symmetry {G : Sort*} {a : Fin 4 → Fin 4 → G}
    (h : ∀ f : Face, a f.l f.r = a f.r f.l) (i j : Fin 4) : a i j = a j i := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact h (.side 0)
  · exact h (.side 1)
  · exact h (.side 2)
  · exact (h (.side 0)).symm
  · rfl
  · exact h (.top 2)
  · exact (h (.top 1)).symm
  · exact (h (.side 1)).symm
  · exact (h (.top 2)).symm
  · rfl
  · exact h (.top 0)
  · exact (h (.side 2)).symm
  · exact h (.top 1)
  · exact (h (.top 0)).symm
  · rfl

end Face

lemma grad_cm (h : Cm ESU ∞ u) : Cm ESU ∞ (Ed u) :=
  cm_pi.mpr fun i => h.Ederiv i

lemma grad_cell (h : Cm ESU ∞ u) (p) (i j) :
    Ederiv i (Ed u) p j = Ederiv i (Ederiv j u) p :=
  (congrFun (edge_linear (ContinuousLinearMap.proj j) (grad_cm h) i) p).symm

lemma edge_comm [FiniteDimensional ℝ E] [GeoExterior] (h : Cm ESU ∞ u)
    (he : ∀ i, Ederiv i u p = 0) (i j) :
    Ederiv i (Ederiv j u) p = Ederiv j (Ederiv i u) p := by
  apply Face.symmetry (a := fun i j => Ederiv i (Ederiv j u) p) _ i j
  intro f
  have hg : Ed u p = 0 := funext he
  have eq := congrArg f.read (GeoExterior.Ed₁_Ed ((h p).of_le (by decide)))
  have hz : f.read (0 : Two E) = 0 := by cases f <;> rfl
  rw [hz, Ed₁, d₁, f.read_two] at eq
  simpa only [ED₁, hg, sum4, Pi.zero_apply, smul_zero, add_zero, sub_zero,
    sub_eq_zero, grad_cell h] using eq

/-! ### Normal contraction -/

def n (p : ESU) := Ed ESU.z p

lemma n_cm : Cm ESU ∞ n := grad_cm ESU.cm_z

def row (p : ESU) : NL (Frm E) E :=
  ∑ i, n p i • (ContinuousLinearMap.proj i : NL (Frm E) E)

lemma row_cm : Cm ESU ∞ (row (E := E)) :=
  Cm.sum fun i _ => (n_cm.apply i).smul cm_const

lemma row_apply (p : ESU) (a : Frm E) : row p a = ∑ i, n p i • a i := by
  rw [row, sum_apply]
  rfl

lemma row_map (P : NL E F) (p : ESU) (a : Frm E) :
    P (row p a) = row p (fun i => P (a i)) := by
  simp only [row_apply, map_sum, map_smul]

lemma n_xyz (p : ESU) : n p = vecT 0 (-S3.xyz p.2) :=
  funext (Ederiv_z p)

lemma unit (hz : ESU.z p = 0) : row p (n p) = 1 := by
  have s := S3.sq_xyz_add_sq_z p.2
  change S3.z p.2 = 0 at hz
  rw [hz, rad_sq, dotProduct, Fin.sum_univ_three, zero_pow (by decide), add_zero] at s
  rw [row_apply, n_xyz, Fin.sum_univ_four]
  let v := S3.xyz p.2
  change 0*0 + -(v 0) * -(v 0) + -(v 1) * -(v 1) + -(v 2) * -(v 2) = _
  simpa using s

lemma row_scale (p : ESU) (a : V 4) (e : E) :
    row p (fun i => a i • e) = row p a • e := by
  simp only [row_apply, Finset.sum_smul, smul_assoc]

lemma tangent_null [GeoExterior] {a : Frm E} (hz : ESU.z p = 0)
    (ha : pull₁ (tangent p) a = 0) (i : Fin 4) : a i = n p i • row p a := by
  change pull₁ (ESU.tanProj p) a = 0 at ha
  rw [GeoExterior.tanProj_eq hz] at ha
  let M := (1 : Mat 4 4) - Matrix.vecMulVec (n p) (n p)
  have h : ∑ j, M j i • a j = 0 := by
    rw [Fin.sum_univ_four]; exact congrFun ha i
  simp only [M, Matrix.sub_apply, Matrix.vecMulVec_apply, sub_smul, Finset.sum_sub_distrib,
    sub_eq_zero] at h
  rw [row_apply, Finset.smul_sum]
  simp_rw [smul_smul, mul_comm (n p i)]
  simpa [Matrix.one_apply] using h

section
variable [FiniteDimensional ℝ E] [GeoExterior] {I : Set ℝ}

/-- A wall point with margin. -/
def Rim (I : Set ℝ) (p : ESU) : Prop := p.1 ∈ interior I ∧ ESU.z p = 0

lemma bare (h : Cm ESU ∞ u) (zero : ∀ q, Rim I q → u q = 0)
    (hp : Rim I p) (hr : row p (Ed u p) = 0) (i : Fin 4) : Ederiv i u p = 0 := by
  have hw := GeoExterior.tangent_Ed (h.one p) hp.2
    ((continuous_fst.continuousAt.eventually
      (isOpen_interior.eventually_mem hp.1)).mono fun q hq hz => zero q ⟨hq, hz⟩)
  exact (tangent_null hp.2 hw i).trans (by rw [hr, smul_zero])

/-- All first derivatives of a form vanish at rim if its values vanish there,
its derivative is symmetric and contraction against n vanishes. -/
lemma bare_form {a : ESU → Frm E} (h : Cm ESU ∞ a) (zero : ∀ q, Rim I q → a q = 0)
    (hp : Rim I p) (hr : ∀ j, row p (Ederiv j a p) = 0)
    (sym : ∀ i j, Ederiv i a p j = Ederiv j a p i)
    (i : Fin 4) : Ederiv i a p = 0 := by
  apply bare h zero hp _ i
  funext j
  change (ContinuousLinearMap.proj j : NL (Frm E) E) (row p (Ed a p)) = 0
  rw [row_map]
  exact (congrArg (row p) (funext fun i => sym i j)).trans (hr j)

end

/-- Covariant derivative along the extended normal. -/
def sweep (u : ESU → TAlg) (p : ESU) := row p (connDiff₀ u p)

lemma sweep_cm {u : ESU → TAlg} (h : Cm ESU ∞ u) : Cm ESU ∞ (sweep u) :=
  row_cm.clm_apply (smooth_diff h)

section
variable [GeoExterior] {u : ESU → TAlg} {I : Set ℝ}

omit [GeoExterior] in
lemma diff_unwrap (hz : u p = 0) : connDiff₀ u p = Ed u p := by
  funext j
  rw [connDiff_eq, hz, map_zero, add_zero]
  rfl

lemma sweep_one (h : Cm ESU ∞ u) (zero : ∀ q, Rim I q → u q = 0)
    (hp : Rim I p) (hs : sweep u p = 0) (i : Fin 4) : Ederiv i u p = 0 := by
  rw [sweep, diff_unwrap (zero p hp)] at hs
  exact bare h zero hp hs i

omit [GeoExterior] in
lemma diff_edge (h : Cm ESU ∞ u) (i) (he : Ederiv i u p = 0) :
    Ederiv i (connDiff₀ u) p = Ederiv i (Ed u) p := by
  let L : NL TAlg Connection := ContinuousLinearMap.pi fun j => adjoint (ESU.A₀ j)
  change Ederiv i (fun q => Ed u q + L (u q)) p = _
  have g : Cm ESU ∞ (fun q => L (u q)) := h.postcomp L.contDiff
  simp only [edge_add (grad_cm h) g, edge_linear L h, he, map_zero, add_zero]

lemma sweep_two (h : Cm ESU ∞ u) (zero : ∀ q, Rim I q → u q = 0)
    (first : ∀ q, Rim I q → sweep u q = 0)
    (hp : Rim I p) (hs : sweep (sweep u) p = 0) (i j : Fin 4) : Ederiv i (Ederiv j u) p = 0 := by
  have e q (hq : Rim I q) := sweep_one h zero hq (first q hq)
  have ez q (hq : Rim I q) : Ed u q = 0 := funext (e q hq)
  rw [← grad_cell h]
  apply congrFun (bare_form (grad_cm h) ez hp _ _ i) j
  · intro k
    have f := sweep_one (sweep_cm h) first hp hs k
    change Ederiv k (fun q => row q (connDiff₀ u q)) p = 0 at f
    rwa [edge_act0 row_cm (smooth_diff h)
      (by rw [diff_unwrap (zero p hp), ez p hp]), diff_edge h k (e p hp k)] at f
  · intro i j
    rw [grad_cell h, grad_cell h, edge_comm h (e p hp)]

end

/-! ### The curvature equation -/

/-- Quotient out the p slot. -/
def shell : NL TAlg (V 4 × ℝ × LorAlg) :=
  Energy.linear (fun x => (x.e, x.lam, x.γ)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def solder : NL TAlg (V 4) :=
  Energy.linear TAlg.e ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma adjoint_solder (a b : TAlg) (h : shell b = 0) :
    solder (adjoint a b) = 0 := by
  have e : b.e = 0 := congrArg Prod.fst h
  have l : b.lam = 0 := congrArg (Prod.fst ∘ Prod.snd) h
  have g : b.γ = 0 := congrArg (Prod.snd ∘ Prod.snd) h
  rw [← map_zero solder, ← map_zero (adjoint a)]
  change a.γ.act b.e - b.γ.act a.e + a.lam • b.e - b.lam • a.e = _
  rw [e, l, g]
  rfl

def commutes : NL TAlg (NL TAlg TAlg) :=
  Energy.linear adjoint (by
    constructor
    · intro a b
      apply ContinuousLinearMap.ext
      intro v
      change (a+b).br v = a.br v + b.br v
      apply TAlg.mat_injective
      simp only [TAlg.mat_add, TAlg.mat_br, add_mul, mul_add]
      abel
    · intro r a
      apply ContinuousLinearMap.ext
      intro v
      change (r • a).br v = r • a.br v
      apply TAlg.mat_injective
      simp only [TAlg.mat_smul, TAlg.mat_br, smul_mul_assoc, mul_smul_comm, smul_sub])

def frameFee (i j : Fin 4) : NL Connection TAlg :=
  (∑ k, ESU.gamma i j k • ContinuousLinearMap.proj k)

def oldFee (i j : Fin 4) : NL Connection TAlg :=
  (adjoint (ESU.A₀ i)).comp (ContinuousLinearMap.proj j)

/-- Zeroth-order terms to add to the naive frame curl. -/
def debt (i j : Fin 4) (a : Connection) : NL Connection TAlg :=
  -frameFee i j + frameFee j i + oldFee i j - oldFee j i +
    (commutes (a i)).comp (ContinuousLinearMap.proj j)

lemma debt_cm (i j : Fin 4) {a : ESU → Connection} (ha : Cm ESU ∞ a) :
    Cm ESU ∞ (fun p => debt i j (a p)) :=
  cm_const.add ((ha.apply i).postcomp (commutes.contDiff.clm_comp contDiff_const))

lemma frame_apply (i j : Fin 4) (a : Connection) :
    frameFee i j a = ∑ k, ESU.gamma i j k • a k := by
  rw [frameFee, sum_apply]
  rfl

lemma debt_wall (i j : Fin 4) (a : Connection) (hz : ∀ k, shell (a k) = 0) :
    solder (debt i j 0 a) = 0 := by
  have old i j : solder (oldFee i j a) = 0 := adjoint_solder _ _ (hz j)
  have body k : solder (a k) = 0 := congrArg Prod.fst (hz k)
  have fee i j : solder (frameFee i j a) = 0 := by simp [frame_apply, body]
  rw [debt, Pi.zero_apply, map_zero]
  change solder (-frameFee i j a + frameFee j i a + oldFee i j a - oldFee j i a + 0) = 0
  rw [add_zero, map_sub, map_add, map_add, map_neg, fee, fee, old, old]; simp

/-- The one part of the curvature equation we use. -/
def Shape (g : Reel) (p : ESU) :=
  connDiff (conn g) p =
    map₂ (insertJ (ESU.I₀ p)) (weyl g p) - tSquare (conn g p)

namespace Face

lemma read_add (f : Face) (a b : Two TAlg) : f.read (a+b) = f.read a + f.read b :=
  by cases f <;> rfl

lemma read_sub (f : Face) (a b : Two TAlg) : f.read (a-b) = f.read a - f.read b :=
  by cases f <;> rfl

lemma read_insert (f : Face) (I : Tcr) (b : Curvature) :
    f.read (map₂ (insertJ I) b) = insertJ I (f.read b) := by cases f <;> rfl

end Face

lemma Shape.issue {g : Reel} (h : Shape g p) (f : Face) :
    Ederiv f.l (conn g) p f.r - Ederiv f.r (conn g) p f.l +
      debt f.l f.r (conn g p) (conn g p) =
      insertJ (ESU.I₀ p) (f.read (weyl g p)) := by
  have e := congrArg f.read h
  simp only [connDiff, Ed₁, d₁, w11, tSquare, f.read_add, f.read_sub, f.read_two,
    f.read_insert] at e
  have edge i j : ED₁ (conn g) p i j =
      Ederiv i (conn g) p j - frameFee i j (conn g p) := by
    rw [frame_apply, Fin.sum_univ_four]
    rfl
  rw [edge, edge, eq_sub_iff_add_eq] at e
  rw [← e]
  let i := f.l
  let j := f.r
  let a := conn g p
  have : debt i j a a = -frameFee i j a + frameFee j i a +
      (ESU.A₀ i).br (a j) - (ESU.A₀ j).br (a i) + (a i).br (a j) := rfl
  rw [this]
  dsimp only [i, j, a]
  abel

lemma Shape.first {g : Reel} (h : Shape g p) (hp : ESU.z p = 0) (hz : conn g p = 0)
    (i j : Fin 4) :
    shell (Ederiv i (conn g) p j) = shell (Ederiv j (conn g) p i) := by
  apply Face.symmetry (a := fun i j => shell (Ederiv i (conn g) p j)) _ i j
  intro f
  have s := congrArg shell (h.issue f)
  rw [hz, map_zero, add_zero, map_sub] at s
  apply sub_eq_zero.mp
  rw [s]
  change (0, 0, ESU.z p • _) = (0, 0, 0)
  rw [hp, zero_smul]

lemma edge_local {v : ESU → E} {S : Set ESU} (h : Cm ESU ∞ u) (g : Cm ESU ∞ v)
    (eq : EqOn u v S) (hp : p ∈ closure (interior S)) (i) :
    Ederiv i u p = Ederiv i v p := by
  apply (isClosed_eq (h.Ederiv i).continuous (g.Ederiv i).continuous).closure_subset_iff.mpr _ hp
  exact fun _ hq => frD_congr _ _
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hq) fun _ m => eq m)

lemma thick [SplitAPI] {I : Set ℝ} (hp : p ∈ iSlab (interior I)) :
    p ∈ closure (interior (iSlab (interior I))) := by
  rw [mem_closure_iff]
  intro o ho hop
  let U : Set ESU := Prod.fst ⁻¹' interior I
  have hu : IsOpen U := isOpen_interior.preimage continuous_fst
  have h := slab_thick p.1 (show p ∈ iSlab (Iic p.1) from ⟨le_refl p.1, hp.2⟩)
  obtain ⟨q, ⟨hqo, hqu⟩, hqi⟩ := mem_closure_iff.mp h (o ∩ U) (ho.inter hu) ⟨hop, hp.1⟩
  refine ⟨q, hqo, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hu.mem_nhds hqu, mem_interior_iff_mem_nhds.mp hqi] with x hx hx'
  exact ⟨hx, hx'.2⟩

lemma shape_second [SplitAPI] {I : Set ℝ} {g : Reel}
    (ha : Cm ESU ∞ (conn g)) (h : ∀ p ∈ iSlab I, Shape g p) (hp : Rim I p)
    (hz : conn g p = 0) (hs : ∀ i j, shell (Ederiv i (conn g) p j) = 0)
    (k i j : Fin 4) :
    solder (Ederiv k (Ederiv i (conn g)) p j) = solder (Ederiv k (Ederiv j (conn g)) p i) := by
  apply Face.symmetry
    (a := fun i j => solder (Ederiv k (Ederiv i (conn g)) p j)) _ i j
  intro f
  let P (j : Fin 4) : NL Connection (V 4) := solder.comp (ContinuousLinearMap.proj j)
  have eq : EqOn
      (fun q => P f.r (Ederiv f.l (conn g) q) +
        solder (debt f.l f.r (conn g q) (conn g q)))
      (fun q => P f.l (Ederiv f.r (conn g) q)) (iSlab (interior I)) := by
    intro q hq
    have e := congrArg solder ((h q ⟨show q.1 ∈ I from interior_subset hq.1, hq.2⟩).issue f)
    rw [map_add, map_sub, sub_add_eq_add_sub] at e
    exact sub_eq_zero.mp e
  have sl i j : Cm ESU ∞ (fun q => P j (Ederiv i (conn g) q)) :=
    (ha.Ederiv i).postcomp (P j).contDiff
  have d := debt_cm f.l f.r ha
  have du := d.clm_apply ha
  have sd : Cm ESU ∞ (fun q => solder (debt f.l f.r (conn g q) (conn g q))) :=
    du.postcomp solder.contDiff
  have mem : p ∈ iSlab (interior I) := ⟨hp.1, hp.2.ge⟩
  have e := edge_local ((sl _ _).add sd) (sl _ _) eq (thick mem) k
  simp only [edge_add (sl _ _) sd, edge_linear (P _) (ha.Ederiv _),
    edge_linear solder du, edge_act0 d ha hz, hz, debt_wall _ _ _ (hs k), add_zero] at e
  exact e

/-! ### Normal conditions imply the needed wall jets -/

def depth (a : ESU → Connection) : ℕ → ESU → TAlg
| 0 => fun p => row p (a p)
| k+1 => sweep (depth a k)

lemma depth_cm {a : ESU → Connection} (ha : Cm ESU ∞ a) (k : ℕ) :
    Cm ESU ∞ (depth a k) := by
  induction k with
  | zero => exact row_cm.clm_apply ha
  | succ k ih => exact sweep_cm ih

/-- Calibrated normal derivatives through depths < k, at a point. -/
def Hem (k : ℕ) (g : Reel) (p : ESU) := ∀ j < k, depth (conn g) j p = 0

variable {g : Reel} {l r : ℝ}

lemma side [GeoExterior] (h : Live l r g) (hp : p.1 ∈ Icc l r) (hz : ESU.z p = 0)
    (i : Fin 4) : conn g p i = n p i • depth (conn g) 0 p :=
  tangent_null hz (h.wall p hp hz).vanishes i

lemma Hem.zero [GeoExterior] {k : ℕ} (he : Hem k g p) (h : Live l r g)
    (hp : p.1 ∈ Icc l r) (hz : ESU.z p = 0) (hk : 0 < k) : conn g p = 0 := by
  funext i; rw [side h hp hz, he 0 hk, smul_zero]; rfl

def across (L : NL E F) : NL (Frm E) (Frm F) :=
  ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)

/-- Use bare_form on connection modulo p for first derivatives; and on
first derivatives projected to solder slot for second derivatives. Symmetries
follow from the curvature equation; contraction conditions from normalized
normal derivatives (the normal component itself vanishes through second order
by sweep_one and sweep_two). -/
theorem even_of_hem [StillAPI] [SplitAPI] [GeoExterior] (h : Live l r g)
    (he : ∀ q, Rim (Icc l r) q → Hem 3 g q)
    (hp : Rim (Icc l r) p) : EvenJet g p := by
  have shape : ∀ q ∈ iSlab (Icc l r), Shape g q := fun _ hq => h.connDiff hq
  let a := conn g
  have ha : Cm ESU ∞ a := cm_conn h.smooth
  let D := depth a 0
  have hd : Cm ESU ∞ D := depth_cm ha _
  have z q (hq : Rim (Icc l r) q) : a q = 0 :=
    (he q hq).zero h (interior_subset hq.1) hq.2 (by decide)
  have d q (hq : Rim (Icc l r) q) : D q = 0 := he q hq 0 (by decide)
  have e q (hq : Rim (Icc l r) q) : sweep D q = 0 := he q hq 1 (by decide)
  have low q (hq : Rim (Icc l r) q) (i j) : shell (Ederiv i a q j) = 0 := by
    let B x := across shell (a x)
    have hb : Cm ESU ∞ B := ha.postcomp (across shell).contDiff
    have bz x (hx : Rim (Icc l r) x) : B x = 0 := by unfold B; rw [z x hx, map_zero]
    have cell i : Ederiv i B q = across shell (Ederiv i a q) :=
      congrFun (edge_linear _ ha i) q
    have sq := shape q ⟨show q.1 ∈ Icc l r from interior_subset hq.1, hq.2.ge⟩
    change across shell (Ederiv i a q) j = 0
    rw [← cell]
    refine congrFun (bare_form hb bz hq ?_ ?_ i) j
    · intro i
      have dz : row q (Ederiv i a q) = 0 :=
        (edge_act0 row_cm ha (z q hq) i).symm.trans (sweep_one hd d hq (e q hq) i)
      rw [cell]
      exact (row_map shell q (Ederiv i a q)).symm.trans (by rw [dz, map_zero])
    · intro i j
      rw [cell, cell]
      exact sq.first hq.2 (z q hq) i j
  let B x := across solder (a x)
  have hb : Cm ESU ∞ B := ha.postcomp (across solder).contDiff
  have bz : B p = 0 := by unfold B; rw [z p hp, map_zero]
  have be i q (hq : Rim (Icc l r) q) : Ederiv i B q = 0 := by
    exact (congrFun (edge_linear (across solder) ha i) q).trans
      (funext fun j => congrArg Prod.fst (low q hq i j))
  have cell i j : Ederiv i (Ederiv j B) p = across solder (Ederiv i (Ederiv j a) p) :=
    edge_linear2 _ ha i j
  refine ⟨z p hp, fun i => funext fun j => congrArg Prod.snd (low p hp i j), ?_⟩
  intro w hw
  match w with
  | [] => exact bz
  | [i] => exact funext fun j => congrArg Prod.fst (low p hp i j)
  | i :: j :: [] =>
    change across solder (Ederiv i (Ederiv j a) p) = 0
    rw [← cell]
    have bn : ∀ i, Ederiv i B p = 0 := fun i => be i p hp
    apply bare_form (hb.Ederiv j) (be j) hp _ _ i
    · intro i
      rw [← edge_act2 row_cm hb bz bn,
        show (fun x => row x (B x)) = fun x => solder (D x)
          from funext fun x => (row_map solder x (a x)).symm,
        edge_linear2 solder hd, sweep_two hd d e hp (he p hp 2 (by decide)), map_zero]
    · intro i k
      rw [edge_comm hb bn i, edge_comm hb bn k, cell, cell]
      exact shape_second ha shape hp (z p hp) (low p hp) j i k
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hw; omega

section

/-! ### Raising normal order -/

open Filter

def paint (k : ℕ) (b : ESU → E) (p : ESU) :=
  ESU.z p ^ k • b p

lemma paint_cm (h : Cm ESU ∞ u) (k : ℕ) : Cm ESU ∞ (paint k u) :=
  (ESU.cm_z.pow k).smul h

lemma paint_wall (hp : ESU.z p = 0) (u : ESU → E) (k : ℕ) :
    paint (k+1) u p = 0 := by simp [paint, hp]

/-- Covariant derivative of the weighted field, with a power factored out. -/
def crossings (k : ℕ) (b : ESU → TAlg) (p : ESU) (i : Fin 4) :=
  n p i • (((k:ℝ)+1) • b p) + ESU.z p • connDiff₀ b p i

variable {b : ESU → TAlg}

lemma crossings_cm (k : ℕ) (h : Cm ESU ∞ b) : Cm ESU ∞ (crossings k b) :=
  cm_pi.mpr fun i =>
    ((n_cm.apply i).smul (cm_const.smul h)).add
      (ESU.cm_z.smul ((smooth_diff h).apply i))

lemma diff_paint (k : ℕ) (h : Cm ESU ∞ b) :
    connDiff₀ (paint (k+1) b) = paint k (crossings k b) := by
  funext p i
  have step : Ederiv i (paint (k+1) b) p =
      Ederiv i (fun p => ESU.z p ^ (k+1)) p • b p + ESU.z p ^ (k+1) • Ederiv i b p :=
    frD_smul _ (((ESU.cm_z (k := ∞)).pow _).one p) (h.one p) i
  rw [connDiff_eq, step, edge_power, paint, paint, map_smul, Pi.smul_apply,
    crossings, connDiff_eq, pow_succ, mul_smul,
    mul_comm (_+1) (Ederiv i ESU.z p), mul_smul]
  simp only [mul_smul, smul_add, add_assoc]
  rfl

lemma crossings_wall (hp : ESU.z p = 0) (k : ℕ) (b : ESU → TAlg) :
    crossings k b p = fun i => n p i • (((k:ℝ)+1) • b p) :=
  funext fun _ => by rw [crossings, hp, zero_smul, add_zero]

lemma row_crossings (hp : ESU.z p = 0) (k : ℕ) (b : ESU → TAlg) :
    row p (crossings k b p) = ((k:ℝ)+1) • b p := by
  rw [crossings_wall hp, row_scale, unit hp, one_smul]

lemma depth_rec (a : ESU → Connection) (j : ℕ) :
    depth a (j+1) = depth (connDiff₀ (depth a 0)) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg sweep ih

lemma diff_local {x y : ESU → TAlg} (hy : Cm ESU ∞ y)
    (hb : Cm ESU ∞ b) (eq : ∀ᶠ q in 𝓝 p, x q = y q + b q) :
    ∀ᶠ q in 𝓝 p, connDiff₀ x q = connDiff₀ y q + connDiff₀ b q := by
  filter_upwards [eq, eq.eventually_nhds] with q e he
  funext i
  have d : Ederiv i x q = Ederiv i y q + Ederiv i b q :=
    (frD_congr _ _ (show x =ᶠ[𝓝 q] fun v => y v + b v from he)).trans
      (congrFun (edge_add hy hb i) q)
  rw [Pi.add_apply, connDiff_eq, connDiff_eq, connDiff_eq, d, e, map_add]
  abel

/-- Read off change of normal data through order k from a change with a z^k factor. -/
lemma depth_change {x y b : ESU → Connection} (hp : ESU.z p = 0)
    {k : ℕ} (hy : Cm ESU ∞ y) (hb : Cm ESU ∞ b)
    (eq : ∀ᶠ q in 𝓝 p, x q = y q + paint k b q)
    (j : ℕ) (hj : j ≤ k) :
    depth x j p = depth y j p + if j = k then (k.factorial : ℝ) • row p (b p) else 0 := by
  induction j generalizing x y b k with
  | zero =>
    simp only [depth]
    rw [eq.self_of_nhds, map_add]
    cases k with
    | zero => simp [paint]
    | succ k => simp [paint_wall hp]
  | succ j ih =>
    obtain _|k := k
    · omega
    have d : ∀ᶠ q in 𝓝 p, connDiff₀ (depth x 0) q = connDiff₀ (depth y 0) q +
        paint k (crossings k (depth b 0)) q := by
      rw [← diff_paint k (depth_cm hb 0)]
      apply diff_local (depth_cm hy 0) (paint_cm (depth_cm hb 0) _)
      filter_upwards [eq] with q e
      simp only [depth, e, paint, map_add, map_smul]
    rw [depth_rec, depth_rec, ih (smooth_diff (depth_cm hy 0))
        (crossings_cm k (depth_cm hb 0)) d (Nat.le_of_succ_le_succ hj),
      row_crossings hp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm,
      mul_smul]
    simp [depth]

private lemma lanes [CompleteSpace F]
    {L : E → F} (l : ContDiff ℝ ∞ L) (h : Cm ESU ∞ u) (k : ℕ) :
    ∃ v, Cm ESU ∞ v ∧ ∀ q, L (paint k u q) = L 0 + ESU.z q ^ k • v q := by
  let B (t : ℝ) q := fderiv ℝ L (t • paint k u q) (u q)
  have fst : Cd (ESU ×ᵐ line) ESU ∞ Prod.fst := cd_fst ESU.reg
  have j : Joint line B :=
    (((cd_snd reg_line).cm.smul ((paint_cm h k).comp fst)).postcomp
      (l.fderiv_right (by simp))).clm_apply (h.comp fst)
  refine ⟨_, j.cm_mean (N := line) (μ := volume) (s := Icc (0:ℝ) 1) isCompact_Icc, fun q => ?_⟩
  have d (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun t : ℝ => L (t • paint k u q))
      (ESU.z q ^ k • B t q) t := by
    refine (((l.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const _))).congr_deriv ?_
    unfold B paint
    rw [one_smul, map_smul]
  rw [← integral_smul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((continuous_const.smul (j.cross q)).intervalIntegrable _ _),
    one_smul, zero_smul, add_sub_cancel]

variable [Kinematics] [ChangeAPI]

/-- Higher order steps: variation at calibrated order purely connection shift. -/
private lemma higher (ha : Cm ESU ∞ (conn g)) (hb : Cm ESU ∞ b) (hz : ESU.z p = 0)
    (zero : conn g p = 0) {k : ℕ} (hk : k ≠ 0) :
    let σ := paint (k+1) b
    ∃ x, Cm ESU ∞ x ∧ x p = crossings k b p ∧
      ∀ᶠ q in 𝓝 p, conn (changeRaw σ g) q = conn g q + paint k x q := by
  intro σ
  let D := crossings k b
  let Y (q) := (ESU.z q • b q, D q)
  have hd : Cm ESU ∞ D := crossings_cm k hb
  have hy : Cm ESU ∞ Y := (ESU.cm_z.smul hb).prodMk hd
  have hs : Cm ESU ∞ σ := paint_cm hb _
  have eq q : jet σ q = paint k Y q := by
    rw [jet, diff_paint k hb]
    exact Prod.ext (show ESU.z q ^ (k+1) • b q = ESU.z q ^ k • ESU.z q • b q by
      rw [pow_succ, mul_smul]) rfl
  have hj : Cm ESU ∞ (jet σ) := hs.prodMk (smooth_diff hs)
  have jp : jet σ p = 0 := by rw [eq, paint, hz, zero_pow hk, zero_smul]
  have sp : σ p = 0 := paint_wall hz b k
  have mp : moved σ p = p := by rw [moved, sp, via_zero]
  obtain ⟨L, hL, eL⟩ := lanes actA_smooth hy k
  let z q := swing (jet σ q) (D q)
  let m q := conn g (moved σ q)
  let e q := ESU.z q • slip σ b (conn g) q
  refine ⟨fun q => e q + z q + L q (m q), ?_, ?_, ?_⟩
  · exact (((ESU.cm_z.smul (slip_smooth hs hb ha)).add
        ((hj.postcomp swing_smooth).clm_apply hd)).add
          (hL.clm_apply (cm_pull ha hs)))
  · dsimp only [e, z, m]
    rw [mp, zero, map_zero, jp, swing_zero, hz, zero_smul, zero_add, add_zero]
    rfl
  · have hr : ‖σ p‖ < radius := by rw [sp, norm_zero]; exact radius_pos
    filter_upwards [hs.continuous.norm.continuousAt.eventually (gt_mem_nhds hr)] with q hq
    have dif : m q - conn g q = ESU.z q ^ k • e q := by
      unfold e
      rw [← mul_smul, ← pow_succ]
      exact slip_path hs ha hq rfl
    have la : actA (jet σ q) (m q) = m q + ESU.z q ^ k • L q (m q) := by
      rw [eq, eL, actA_zero]; rfl
    rw [conn_change, diff_paint k hb, paint, map_smul]
    change ESU.z q ^ k • z q + actA (jet σ q) (m q) = _
    rw [la, paint, smul_add, smul_add, ← dif]
    abel

private lemma wall_jac (v : Connection) :
    jacWarp 0 v = 1 + legsMat (legs v) := by
  have h := jacWarp_zero
  simp only [jacWarp, tilt_zero] at h ⊢
  rw [show legsMat (legs (0 : Connection)) = 0 from rfl, add_zero, mul_one] at h
  rw [h, one_mul]

omit [Kinematics] [ChangeAPI] in
private lemma across_wall (s : TAlg) (hs : Fixes p s) (hz : ESU.z p = 0) :
    ∑ j, s.e j * n p j = 0 := by
  have h : s.lam * ESU.z p - mdot s.e (n p) = 0 := by
    rw [n_xyz]; exact congrArg Prod.fst hs
  rw [hz, mul_zero, sub_eq_zero] at h
  rw [Fin.sum_univ_four, add_assoc, add_assoc]
  rw [h]
  have e : n p 0 = 0 := by rw [n_xyz]; rfl
  rw [mdot, e, mul_zero, neg_zero]
  change (0:ℝ) + (_ + (_ + _)) = 0 + (_ + _ + _)
  rw [← add_assoc (_ * _)]
  rfl

/-- Initial step: exact cancellation since Jacobian is just a tangential shear. -/
lemma wall_warp {a : Connection} (hz : ESU.z p = 0)
    (fix : ∀ i, Fixes p (a i))
    (side : ∀ i, a i = n p i • row p a) :
    diffWarp 0 (-a) a = 0 := by
  funext i
  have col : ∑ j, (-(a i)).e j • a j = 0 := by
    calc
      _ = (∑ j, -((a i).e j * n p j)) • row p a := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => by rw [side j, ← neg_mul, mul_smul]; rfl
      _ = 0 := by rw [Finset.sum_neg_distrib, across_wall _ (fix i) hz, neg_zero, zero_smul]
  have back : pull₁ (jacWarp 0 (-a)) a i = a i := by
    have z : ∑ j, jacWarp 0 (-a) j i • a j = a i := by
      rw [wall_jac]
      simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      rw [show ∑ j, legsMat (legs (-a)) j i • a j = 0 from col, add_zero]
      simp [Matrix.one_apply]
    rw [Fin.sum_univ_four] at z
    exact z
  rw [diffWarp, tilt_zero, back, rotor_zero, gaugeA, one_mul, sub_zero, inv_one,
    mul_one, TAlg.ofMat_mat, Pi.neg_apply, neg_add_cancel]
  rfl

/-- Correct one more normal derivative using data of the current normal defect. -/
theorem raise [StillAPI] [GeoExterior] (live : Live l r g)
    {k : ℕ} (hb : Cm ESU ∞ b) (he : Hem k g p) (hp : p.1 ∈ Icc l r) (hz : ESU.z p = 0)
    (hw : ((k+1).factorial : ℝ) • b p = -depth (conn g) k p) :
    Hem (k+1) (changeRaw (paint (k+1) b) g) p := by
  intro j hj
  by_cases hk : k = 0
  · subst k
    obtain rfl : j = 0 := by omega
    let σ := paint (0+1) b
    have d : connDiff₀ σ p = -conn g p := by
      funext i
      rw [show σ = _ from rfl, diff_paint 0 hb, paint, pow_zero, one_smul,
        crossings_wall hz, Pi.neg_apply]
      simpa [show b p = _ from by simpa using hw] using congrArg Neg.neg (side live hp hz i).symm
    have e : conn (changeRaw σ g) p = 0 := by
      have sp : σ p = 0 := paint_wall hz _ _
      rw [conn, changeRaw, moved, sp, via_zero, d, diff_warp]
      exact wall_warp hz (live.good p ⟨hp, hz.ge⟩).fixes (side live hp hz)
    exact show row p (conn (changeRaw σ g) p) = 0 from by rw [e, map_zero]
  have ha := cm_conn live.smooth
  obtain ⟨x, hx, xp, eq⟩ := higher ha hb hz (he.zero live hp hz (Nat.pos_of_ne_zero hk)) hk
  rw [depth_change hz ha hx eq j (by omega)]
  obtain rfl|lt := (show j ≤ k by omega).eq_or_lt
  · rw [ite_eq_left rfl, xp, row_crossings hz, ← mul_smul, mul_comm,
      ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, hw, add_neg_cancel]
  · rw [ite_eq_right lt.ne, add_zero]
    exact he j lt

end

/-! ### Stabilizer -/

def anchor (p : ESU) : NL TAlg Tcr :=
  Energy.linear (fun a => a.act (ESU.I₀ p)) (by poly_fam)

lemma fixes_anchor {p : ESU} {a : TAlg} : Fixes p a ↔ anchor p a = 0 := Iff.rfl

lemma row_fixes (a : Connection) (h : ∀ i, Fixes p (a i)) : Fixes p (row p a) := by
  simp only [fixes_anchor] at h ⊢
  rw [row_map, show (fun i => anchor p (a i)) = 0 from funext h, map_zero]

lemma depth_fixes [StillAPI] [Kinematics] [ChangeAPI] [SplitAPI] (h : Live l r g)
    (k : ℕ) (hp : p ∈ iSlab (interior (Icc l r))) : Fixes p (depth (conn g) k p) := by
  induction k generalizing p with
  | zero =>
    exact row_fixes _ (h.good p ⟨show p.1 ∈ Icc l r from interior_subset hp.1, hp.2⟩).fixes
  | succ k ih =>
    exact row_fixes _ (fixes_connDiff₀ ((depth_cm (cm_conn h.smooth) k).one p)
      (closure_mono (interior_mono (fun _ => ih)) (thick hp)))

end

/-!
# Putting it together

Use three smoothing changes, successively raising the normalized order, to obtain
a hemmed reel. The smoothing operator is symmetrized with respect to inversion,
and the prescription at each stage respects parity (inversion with time shift).
Consequently it preserves local parity bounds for connections, to quadratic order.
`Spool.reel`: final connection and Weyl price accounting; then invoke `voyage`.
-/

open Set CEFE Action Action.Adapter MeasureTheory Ultra Action.Energy Reflection
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Inversion -/

abbrev Scalar := ESU → TAlg
abbrev Form := ESU → Connection
abbrev mirror : Scalar → Scalar := inversion.pull turnAlg
abbrev next (u : Scalar) := mirror (u ∘ ahead)
abbrev sidecar (a : Form) := inversion.pull (turnOne turnAlg) (a ∘ ahead)

lemma diff_add {u v : Scalar} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) :
    connDiff₀ (u + v) = connDiff₀ u + connDiff₀ v :=
  funext fun _ => (diff_local hu hv (.of_forall fun _ => rfl)).self_of_nhds

lemma diff_shift (u : Scalar) : connDiff₀ (u ∘ ahead) = connDiff₀ u ∘ ahead := by
  funext p
  exact congrArg (· + _) (funext fun i => Ederiv_shift _ i u p)

section
variable [ReflectionAPI]

lemma z_invariant (p) : ESU.z (inversion.map p) = ESU.z p := by
  rw [ReflectionAPI.map_z]
  exact one_mul _

lemma mirror_mirror (u) : mirror (mirror u) = u :=
  ReflectionAPI.pull_inv ReflectionAPI.turnAlg_unit.toTurns inversion u

lemma mirror_add (u v) : mirror (u + v) = mirror u + mirror v :=
  funext fun _ => (ReflectionAPI.turnAlg_unit.lin _).map_add _ _

lemma mirror_cm {u} (h : Cm ESU ∞ u) : Cm ESU ∞ (mirror u) :=
  fun _ => ReflectionAPI.pull_smooth le_rfl ReflectionAPI.turnAlg_unit.toTurns inversion (h _)

lemma next_cm {u} (h : Cm ESU ∞ u) : Cm ESU ∞ (next u) :=
  mirror_cm (h.comp (ESU.cd_shift _))

lemma paint_mirror (k) (u) : paint k (mirror u) = mirror (paint k u) := by
  funext p
  change _ = turnAlg p.2 (paint k u (inversion.map p))
  rw [paint, paint, z_invariant]
  exact ((ReflectionAPI.turnAlg_unit.lin _).map_smul _ _).symm

lemma side_add (a b) : sidecar (a + b) = sidecar a + sidecar b :=
  funext fun _ =>
    ((ReflectionAPI.turnOne_turns ReflectionAPI.turnAlg_unit.toTurns).lin _).map_add _ _

lemma pair_add (a b) :
    a + sidecar a + (b + sidecar b) = a + b + sidecar (a + b) := by
  rw [side_add]
  exact add_add_add_comm ..

lemma settle (a b x) :
    (x-b-a) + sidecar (x-b-a) + (a + sidecar a + (b + sidecar b)) = x + sidecar x := by
  rw [pair_add a, pair_add, ← add_assoc (x-b-a), sub_add_cancel, sub_add_cancel]

lemma side_cm {a} (ha : Cm ESU ∞ a) : Cm ESU ∞ (sidecar a) :=
  fun _ => ReflectionAPI.pull_smooth le_rfl
    (ReflectionAPI.turnOne_turns ReflectionAPI.turnAlg_unit.toTurns) inversion
      ((ha.comp (ESU.cd_shift _)) _)

variable [GeoExterior]

omit [ReflectionAPI] in
lemma diff_next {u} (hu : Cm ESU ∞ u) : connDiff₀ (next u) = sidecar (connDiff₀ u) := by
  rw [sidecar, ← diff_shift]
  exact funext fun _ => GeoExterior.connDiff₀_reflect inversion
    ((hu.comp (ESU.cd_shift _)).one _)

lemma n_next (p) (j) :
    n (ahead (inversion.map p)) j = ∑ i, rot4 p.2 j i * n p i := by
  have h := GeoExterior.Ed_reflect inversion (ESU.cm_z.one (inversion.map (inversion.map p)))
  rw [funext z_invariant, ReflectionAPI.map_inv] at h
  have s : n (ahead (inversion.map p)) = n (inversion.map p) := by
    rw [n_xyz, n_xyz]; rfl
  change n _ = pull₁ (rot4 (inversion.space p.2)) _ at h
  rw [ReflectionAPI.rot4_space] at h
  rw [s, h, Fin.sum_univ_four]
  rfl

lemma row_next (a : Form) (p) :
    row p (sidecar a p) = next (fun q => row q (a q)) p := by
  let q := ahead (inversion.map p)
  let T : NL TAlg TAlg := linear _ (ReflectionAPI.turnAlg_unit.lin p.2)
  have col i : sidecar a p i = ∑ j, rot4 p.2 j i • T (a q j) := by
    rw [Fin.sum_univ_four]
    rfl
  change _ = T (row q (a q))
  rw [row_map, row_apply, row_apply]
  simp_rw [col, Finset.smul_sum, smul_smul, mul_comm (n p _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← n_next]
  rfl

lemma depth_pair {a : Form} (ha : Cm ESU ∞ a) (k) :
    depth (a + sidecar a) k = depth a k + next (depth a k) := by
  induction k with
  | zero =>
    funext p
    exact (map_add (row p) _ _).trans (congrArg (_ + ·) (row_next a p))
  | succ k ih =>
    have hk := depth_cm ha k
    rw [depth, ih]
    funext p
    rw [sweep, diff_add hk (next_cm hk), diff_next hk, Pi.add_apply, map_add, row_next]
    rfl

end

/-! ## Scissors -/

section
variable [StabilizerAPI]

def trimMap (k : ℕ) (p : ESU) : NL TAlg TAlg :=
  (-1 / (2 * ((k+1).factorial : ℝ))) • linear _ (StabilizerAPI.projectAlg_lin p)

lemma trim_act (k) (p) (a) :
    trimMap k p a = (-1 / (2 * ((k+1).factorial : ℝ))) • projectAlg p a := rfl

lemma trim_cm [GeoExterior] (k) : Cm ESU ∞ (trimMap k) := by
  intro p
  apply cmAt_of_apply_CLM
  intro x
  simp only [trim_act]
  have c :=
    (GeoExterior.cm_I₀.prodMk (show Cm ESU ∞ (fun _ => x) from cm_const)).postcomp
      StabilizerAPI.projectAlg_smooth
  exact cmAt_const.smul (c p)

lemma trim_wall (k) {p a} (h : Fixes p a) :
    (((k+1).factorial : ℝ)) • trimMap k p (a + a) = -a := by
  rw [← two_smul ℝ a, map_smul, trim_act, StabilizerAPI.projectAlg_eq h, smul_smul, smul_smul]
  have hn : (((k+1).factorial : ℝ)) ≠ 0 := by positivity
  convert neg_one_smul ℝ a using 2
  field_simp

lemma trim_next [CovarianceAPI] [ReflectionAPI] (k) (u) (p) :
    trimMap k p (next u p) = next (fun q => trimMap k q (u q)) p := by
  change trimMap _ _ (turnAlg _ _) = turnAlg p.2 (trimMap _ _ _)
  rw [trim_act, trim_act, CovarianceAPI.projectAlg_turn inversion,
    (ReflectionAPI.turnAlg_unit.lin _).map_smul]
  rfl

end

section
variable [Kinematics]

/-- Fixed averaging parameters. -/
structure Spool where
  r : ℝ
  χ : Disk → ESU → ℝ
  safe : Cutoff r
  weight : Weight r χ
  mass : ∀ p, (∫ x in cut r, χ x p) = 1

namespace Spool
variable (s : Spool)

/-- Symmetrize by the involution (up to factor 2). -/
def stretch (u : Scalar) : Scalar :=
  weave s.r s.χ u + mirror (weave s.r s.χ (mirror u))

section
variable [ReflectionAPI]

lemma stretch_next (u) : s.stretch (next u) = next (s.stretch u) := by
  have shift (v : Scalar) : weave s.r s.χ (v ∘ ahead) = weave s.r s.χ v ∘ ahead :=
    s.weight.weave_shift _
  rw [stretch, next, mirror_mirror, shift]
  change weave _ _ (mirror u ∘ ahead) + _ =
    mirror (weave s.r s.χ u ∘ ahead + mirror (weave s.r s.χ (mirror u) ∘ ahead))
  rw [mirror_add, mirror_mirror, shift]
  exact add_comm ..

variable [ChangeAPI]

lemma stretch_pair {u} (h : Cm ESU ∞ u) :
    s.stretch (u + next u) = s.stretch u + next (s.stretch u) := by
  rw [← stretch_next]
  dsimp only [stretch]
  rw [mirror_add, s.weight.weave_add h (next_cm h),
    s.weight.weave_add (mirror_cm h) (mirror_cm (next_cm h)), mirror_add]
  exact add_add_add_comm ..

lemma stretch_cm {u} (h : Cm ESU ∞ u) : Cm ESU ∞ (s.stretch u) :=
  (s.weight.weave_smooth h).add (mirror_cm (s.weight.weave_smooth (mirror_cm h)))

lemma stretch_wall (u) {p} (hp : ESU.z p = 0) : s.stretch u p = u p + u p := by
  have hz : ESU.z (inversion.map p) = 0 := (z_invariant p).trans hp
  rw [stretch, Pi.add_apply, weave_wall p hp (s.mass p)]
  change _ + turnAlg p.2 (weave _ _ (mirror u) (inversion.map p)) = _
  rw [weave_wall _ hz (s.mass _)]
  exact congrArg (_ + ·) (congrFun (mirror_mirror u) p)

end

variable [StabilizerAPI]

def knot (a : Form) (k : ℕ) : Scalar := fun p =>
  trimMap k p (s.stretch (depth a k) p)

/-- Parameter to normalize the next normal derivative. -/
def string (a : Form) (k : ℕ) := paint (k+1) (s.knot a k)

lemma string_fixes (a k p) : Fixes p (s.string a k p) := by
  rw [fixes_anchor, string, paint, map_smul]
  have h v : anchor p (projectAlg p v) = 0 := StabilizerAPI.projectAlg_act ..
  dsimp only [knot]
  rw [trim_act, map_smul, h, smul_zero, smul_zero]

variable [GeoExterior] [ChangeAPI] [ReflectionAPI]

lemma knot_cm {a} (ha : Cm ESU ∞ a) (k) : Cm ESU ∞ (s.knot a k) :=
  (trim_cm k).clm_apply (s.stretch_cm (depth_cm ha k))

lemma improve [StillAPI] [SplitAPI] {g : Reel} {l r} (h : Live l r g)
    (k) (p) (hp : Rim (Icc l r) p) (he : Hem k g p) :
    Hem (k+1) (changeRaw (s.string (conn g) k) g) p := by
  apply raise h (s.knot_cm (cm_conn h.smooth) k) he (interior_subset hp.1) hp.2
  dsimp only [knot]
  rw [s.stretch_wall _ hp.2]
  exact trim_wall k (depth_fixes h k ⟨hp.1, hp.2.ge⟩)

variable [CovarianceAPI]

lemma string_pair {a} (ha : Cm ESU ∞ a) (k) :
    s.string (a + sidecar a) k = s.string a k + next (s.string a k) := by
  have h : s.knot (a + sidecar a) k = s.knot a k + next (s.knot a k) := by
    funext p
    dsimp only [knot]
    rw [depth_pair ha, stretch_pair _ (depth_cm ha k), Pi.add_apply, map_add, trim_next]
    rfl
  have z : paint (k+1) (next (s.knot a k)) = next (s.string a k) :=
    paint_mirror (k+1) _
  rw [string, h, ← z]
  exact funext fun _ => smul_add ..

lemma tie {a} (ha : Cm ESU ∞ a) (k) :
    connDiff₀ (s.string (a + sidecar a) k) =
      connDiff₀ (s.string a k) + sidecar (connDiff₀ (s.string a k)) := by
  have h : Cm ESU ∞ (s.string a k) := paint_cm (s.knot_cm ha k) _
  rw [s.string_pair ha, diff_add h (next_cm h), diff_next h]

end Spool

end

/-! ## Costs of the repair and effect on parity -/

variable {w v : Box} {d j k m : ℕ} {ε t c : Hy ℝ} {g : Hy Reel} {a : Hy Form}

section
variable [ReflectionAPI]

lemma mirror_fee {u : Hy Scalar} (h : Big w d u c) : Big w d (mirror u) c :=
  h.pull ReflectionAPI.turnAlg_unit.toTurns

lemma side_fee (h : Big (halo t (m+6)) d a c) : Big (halo t m) d (sidecar a) c := by
  have sub : ((halo t m).slide Real.pi).Sub (halo t (m+6)) :=
    .of_forall (by
      intro
      change t - ((m+6 : ℕ) : ℝ) ≤ (t:ℝ) - m + Real.pi ∧
        t+1+m+Real.pi ≤ (t:ℝ)+1+((m+6 : ℕ) : ℝ)
      push_cast
      constructor <;> linarith [Real.pi_pos, Real.pi_le_four])
  exact (h.shrink sub).shift.pull
    (ReflectionAPI.turnOne_turns ReflectionAPI.turnAlg_unit.toTurns)

end

variable [Height.System] [Height.API]

lemma row_fee (hw : Fair w) (ha : Big w j a c) :
    Big w j (fun p => row p (a p)) c := by
  have h : Big w (j+6) (row (E := TAlg)) 1 := Cost.stationary hw.short _ row_cm fun s q => by
    rw [row, row, n_xyz, n_xyz]
    rfl
  exact (h.act ha hw.wide (by omega) (by omega)).pay (.of_ev_eq (.of_forall (one_mul _)))

lemma depth_fee (hw : Fair w) (ha : Big w d a c) (hj : j+k ≤ d) :
    Big w j (depth a k) c := by
  induction k generalizing j with
  | zero => exact row_fee hw (ha.down hj)
  | succ k ih => exact row_fee hw (diff_price (ih (by omega)))

variable [Kinematics] [ChangeAPI] [RM.LocalPWAPI] [ReflectionAPI]

namespace Spool
open scoped RealLinear
variable (s : Spool)

lemma stretch_fee (hp : Pairing w v) {u : Hy Scalar}
    (hj : 6 ≤ j) (h : Big w j u c) (i) :
    Big v (j+i) (paint i (s.stretch u)) c := by
  apply ((weave_gain hp hj s.safe s.weight h i).add
    (mirror_fee (weave_gain hp hj s.safe s.weight (mirror_fee h) i))).congr
  apply Ev.of_forall
  intro
  change _ + mirror (paint i (weave s.r s.χ (mirror u))) = _
  rw [← paint_mirror]
  exact funext fun _ => (smul_add ..).symm

variable [StabilizerAPI] [GeoExterior]

lemma string_fee (hp : Pairing w v) (hk : 6+k ≤ d) (ha : Big w d a c) :
    Big v (d+1) (s.string a k) c := by
  have cut : Big v (d+1) (trimMap k) 1 :=
    Cost.stationary hp.small.short _ (trim_cm k) (fun _ _ => rfl)
  have bill := s.stretch_fee hp (show 6 ≤ d-k by omega)
    (depth_fee (k := k) hp.big ha (by omega)) (k+1)
  rw [show d-k+(k+1) = d+1 by omega] at bill
  exact (((cut.act bill hp.small.wide (by omega) le_rfl).pay
    (.of_ev_eq (.of_forall (one_mul _)))).congr
      (.of_forall (funext fun p => map_smul (trimMap k p) _ _)))

def mend (g : Reel) (k : ℕ) := changeRaw (s.string (conn g) k) g

lemma invoice (r : Regime d ε) (hk : 6+k ≤ d)
    (h : Station d ε (halo t (m+8)) g) :
    Invoice d ε (halo t (m+7)) (halo t (m+6)) g (s.string (conn g) k) where
  toRegime := r
  start := h.shrink (halo_sub (by omega))
  pay := s.string_fee (halo_pair (by omega)) (by omega) h.conn
  boxes := halo_pair (by omega)
  wall := .of_forall (fun _ hp => paint_wall hp _ _)
  fixes := .of_forall (s.string_fixes _ _)

variable [CovarianceAPI] [SplitAPI]

/-- Single-stage price accounting, now including preservation of the parity estimate. -/
lemma trip (r : Regime d ε) (hk : 6+k ≤ d)
    (h : Station d ε (halo t (m+8)) g) :
    Flight d ε t (m+8) m 1 g (s.mend g k) := by
  have z := s.invoice r hk h
  apply z.flight
  intro p
  have e := z.conn_close
  apply (((e.shrink (halo_sub (by omega))).add (side_fee e)).add
    ((p.shrink (halo_sub (by omega))).add
      (diff_price (s.string_fee (halo_pair (by omega)) hk p)))).congr
  apply Ev.mono h.conn.sm
  intro i ha
  dsimp only [Δconn]
  rw [s.tie ha]
  exact settle ..

/-! ## Three mends -/

def Calibrated (w : Box) (k : ℕ) (g : Hy Reel) :=
  Ev (∀ p, Rim w.I p → Hem k g p)

variable [StillAPI]

lemma stage (r : Regime d ε) (hk : k < 3)
    (h : Station d ε (halo t (m+8)) g) (hz : Calibrated (halo t (m+8)) k g) :
    Flight d ε t (m+8) m 1 g (s.mend g k) ∧ Calibrated (halo t m) (k+1) (s.mend g k) := by
  refine ⟨s.trip r (by have := r.high; omega) h, ?_⟩
  have sub : (halo t m).Sub (halo t (m+8)) := halo_sub (by omega)
  filter_upwards [h.live, hz, sub] with i live z g' p hp
  have hp' : Rim (halo t (m+8)).I p :=
    ⟨interior_mono (Icc_subset_Icc g'.1 g'.2) hp.1, hp.2⟩
  exact s.improve live k p hp' (z p hp')

def hemmed (g : Reel) := s.mend (s.mend (s.mend g 0) 1) 2

theorem reel (r : Regime d ε) (h : Station d ε (halo t 27) g) :
    Flight d ε t 27 3 3 g (s.hemmed g) ∧ Ev (EvenWall (s.hemmed g) t (t+1)) := by
  have z : Calibrated (halo t 27) 0 g := .of_forall (by intro _ _ _ i hi; omega)
  have x := s.stage (m := 19) r (by decide) h z
  have y := s.stage (m := 11) r (by decide) x.1.finish x.2
  have w := s.stage (m := 3) r (by decide) y.1.finish y.2
  refine ⟨(x.1.then_do y.1).then_do w.1, ?_⟩
  filter_upwards [w.1.finish.live, w.2] with i l e p hp hz
  apply even_of_hem l e
  exact ⟨show p.1 ∈ interior (Icc (t-(3:ℕ)) (t+1+(3:ℕ))) from by
    rw [interior_Icc]
    push_cast
    rlinear [hp], hz⟩

end Spool

theorem provider [StabilizerAPI] [GeoExterior] [CovarianceAPI] [SplitAPI] [StillAPI] :
    SilkAPI where
  trim hd _ _ _ _ pos tiny wide live cool := by
    obtain ⟨r, hr⟩ := cutoff_exists
    obtain ⟨χ, hχ, mass⟩ := weight_exists hr.pos
    let s : Spool := ⟨r, χ, hr, hχ, mass⟩
    have regime : Regime _ _ := ⟨hd, pos, tiny.little⟩
    exact ⟨_, voyage regime wide live cool
      (live.mono fun h => (cm_conn h.smooth).add (side_cm (cm_conn h.smooth)))
      (fun _ => s.reel regime)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Silk.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Silk
