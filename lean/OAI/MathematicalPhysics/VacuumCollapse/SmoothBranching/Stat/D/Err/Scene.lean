module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.QuietProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCrossWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI

/-!
# Statistical waves after a realization (V.D4–5,D7)

On a draw of the Gaussian, the waves give fields as in `Scene`.
To analyze the residual we unpack `balance`. Here we set up
the algebraic identities representing bills for the first
two groups of terms (wave debts; critical interactions):

* Insertion identities, including a channel for one wire, with
  wave `pulse` and equation error `force`.
* Bills for payment of the errors at the white orientations
  (`seedBill`, `hBill1`, `wBill1` etc.).
* Bills with offsets on a set of active dyads (`Current`), used
  where terms are paid dyad-by-dyad; also includes cutting
  at inactive dyads to improve the cost.
* Exact echo, needed for Wick realization.
* Identities: realized bills yield debts, and interactions
  split into wires for payment.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Render

/-! ## Fields -/

/-- Main fields and some auxiliaries. -/
structure Scene where
  A : Tensor
  H : Tensor
  W : Tensor
  z : ℕ → Tensor
  v : ℕ → Tensor
  μ : Tensor
  /-- mean -/
  M : Tensor
  /-- high local response -/
  J : Tensor

namespace Scene

variable (s : Scene) (N : ℝ) (d : Core) (u : Parts)

def B := s.H + s.W
def r := ∑ i ∈ lower N, s.z i
def Z := ∑ i ∈ active N, s.z i
def V := ∑ i ∈ active N, s.v i
def Dsum := s.Z N + s.V N
def X := s.A + s.B + s.Dsum N

/-! ### Equation pieces in `balance` -/

local notation "w" => Parts.w N u
local notation "o" => cool N u
local notation "twice " x:max => (2 : ℝ) • x

def debtA := move d w s.A + (3 : ℝ) • T d w w s.A + s.μ

def debtZ := move d o (s.Z N) + (sprayL d w s.A s.A - s.M)

def debtH := move d w s.H + twice (Q d (s.r N) s.A)

def debtV := move d o (s.V N) + (cube d s.A + twice (Q d s.A s.J) - s.μ)

def debtW := move d w s.W + twice (Q d (s.r N) s.H)

end Scene

/-! ## Linear readout -/

section

variable {K I : Type} [Fintype K] [Fintype I]
  {d : ℕ} (σ : I ≃ (Fin d → K)) (g : K → ℝ)

theorem wick_add (x y : I → Tensor) :
    wickEval σ g (fun i => x i + y i) = wickEval σ g x + wickEval σ g y :=
  map_add _ x y

theorem wick_sub (x y : I → Tensor) :
    wickEval σ g (fun i => x i - y i) = wickEval σ g x - wickEval σ g y :=
  map_sub _ x y

theorem wick_smul (a : ℝ) (x : I → Tensor) :
    wickEval σ g (fun i => a • x i) = a • wickEval σ g x :=
  map_smul _ a x

theorem wick_sum {J : Type} (s : Finset J) (x : J → I → Tensor) :
    wickEval σ g (fun i => ∑ j ∈ s, x j i) = ∑ j ∈ s, wickEval σ g (x j) := by
  simpa only [← Finset.sum_apply] using map_sum (wickEval σ g) x s

theorem wick_map (M : Unary) (x : I → Tensor) :
    wickEval σ g (fun i => M (x i)) = M (wickEval σ g x) :=
  (map_wickEval ..).symm

end

/-! ## Evaluation -/

namespace Engine

variable {K : Type} [Fintype K] (e : Engine K) (N : ℝ) (d : Core) (u : Parts)
    (g : K → ℝ)

local notation "w" => Parts.w N u
local notation "p" => e.master N d u

def scene : Scene where
  A := (p).readA g
  H := (p).readH g
  W := (p).readW g
  z := (p).readZ g
  v := (p).readV g
  μ := wick1 g (e.μ N d u)
  M := (e.troupe d).mean d w (controls N u)
  J := wick2 g (e.zHigh N d u)

local notation "s" => e.scene N d u g

theorem image_X : (p).X N g = (s).X N := by
  rw [Pieces.X, Finset.sum_add_distrib]; rfl

theorem image_r : (s).r N = wick2 g (e.r N d u) :=
  (wick_sum slots2 g (lower N) (e.Z N d u)).symm

/-- What remains for the critical A-Z estimate is only
on the high band and only the long wave. -/
theorem high_long :
    (s).Z N - (s).r N - (s).J =
      ∑ i ∈ upper N, wick2 g (e.zLong N d u i) := by
  have eJ : (s).J = ∑ i ∈ upper N, wick2 g (e.zShort N d u i) :=
    wick_sum ..
  rw [eJ, Scene.Z, Scene.r, ← sum_lower_add_sum_upper, add_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => sub_eq_of_eq_add' ?_
  exact wick_add ..

/-! ### Insertion identities -/

variable {P n : ℕ}

theorem image_singleton (h : (e.troupe d).Exact P n) (a : K) :
    (p).singleton g a =
      linDiff (fun v => (e.troupe d).wave v a) (controls N u) ((s).r N, 0) := by
  rw [image_r]
  exact wick_map slots2 g
    ((h.poly_slot .wave a).diffLinear (controls N u) ∘ₗ LinearMap.inl ..) (e.r N d u)

/-- In the critical interaction Q(A,H₃), the contraction against the singleton of H₃
is half the variation of the quadratic mean. -/
theorem image_head (h : (e.troupe d).Exact P n) :
    (2 : ℝ) • wick2 g (cross13₂head (fun a b => Q d (e.A N d u a) (e.H3 N d u b))) =
      linDiff ((e.troupe d).mean d 0) (controls N u) ((s).r N, 0) := by
  rw [h.diff_mean]
  refine congrArg (_ • ·) ?_
  refine (wick_sum ..).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spray_zero]
  exact (wick_map ..).trans
    (congrArg _ ((image_singleton _ _ _ _ _ h a).trans (h.diff_slot ..)))

/-! #### Inserting a single dyadic piece

Here we compute the equation error exactly, for arbitrary wires
(thus including the case of internal contraction). Feed a dyadic direction
`f` into the launch perturbation, and differentiate the wave field and
the mass. Wire up all terms with the same wire.
-/

section
variable {J I C : Type} [Fintype C]

/-- Wired derivative. -/
def pulse (W : Wire K J I C) (f : J → Tensor) :=
  W.run fun a b => linDiff (e.troupe d).wave (controls N u) (f b, 0) a

/-- Coupling to cancel. -/
def carry (W : Wire K J I C) (f : J → Tensor) :=
  W.run fun a b => Q d (e.A N d u a) (f b)

/-- Debt. -/
def force (W : Wire K J I C) (f : J → Tensor) (i : I) :=
  move d w (e.pulse N d u W f i) + (2 : ℝ) • e.carry N d u W f i

omit [Fintype K] in
/-- Differentiated equation: right side will already be small. -/
theorem force_eq (h : (e.troupe d).Exact P n)
    (W : Wire K J I C) (f : J → Tensor) (i : I) :
    e.force N d u W f i =
      W.run (fun a b => linDiff ((e.troupe d).defect d) (controls N u) (f b, 0) a) i -
      W.run (fun a b => linDiff (e.troupe d).mass (controls N u) (f b, 0) a) i -
      (3 : ℝ) • T d w w (e.pulse N d u W f i) -
      (6 : ℝ) • W.run (fun a b => T d w (e.A N d u a) (f b)) i := by
  simp only [force, pulse, carry, Wire.run, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.diff_defect, spray_comm, spray, insertOp]
  rw [add_right_comm _ (linDiff (e.troupe d).mass _ _ _), add_sub_cancel_right]
  have alg (x y z t : Tensor) :
      x + (2 : ℝ) • y =
        x + (3 : ℝ) • z + (2 : ℝ) • (y + (3 : ℝ) • t) - (3 : ℝ) • z - (6 : ℝ) • t := by
    module
  exact alg _ _ _ _

omit [Fintype K] in
private theorem diffDirections {f : Seed → K → Tensor} (h : LinePoly n f)
    (v : Seed) (S : Finset ℕ) (x : ℕ → Tensor) (k : K) :
    linDiff f v (∑ j ∈ S, x j, 0) k =
      ∑ j ∈ S, linDiff f v (x j, 0) k := by
  simpa only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.proj_apply,
    LinePoly.diffLinear_apply] using
    map_sum (LinearMap.proj k ∘ₗ h.diffLinear v ∘ₗ LinearMap.inl ..) x S

omit [Fintype K] in
theorem pulse_sum (h : (e.troupe d).Exact P n)
    (W : Wire K (K × K) I C) (i : I) :
    e.pulse N d u W (e.r N d u) i =
      ∑ j ∈ lower N, e.pulse N d u W (e.Z N d u j) i := by
  simp only [pulse, Wire.run]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact diffDirections (h.poly .wave) ..

omit [Fintype K] in
theorem force_sum (h : (e.troupe d).Exact P n)
    (W : Wire K (K × K) I C) (i : I) :
    e.force N d u W (e.r N d u) i =
      ∑ j ∈ lower N, e.force N d u W (e.Z N d u j) i := by
  simp only [force, Finset.sum_add_distrib, ← Finset.smul_sum, pulse_sum e N d u h, map_sum]
  refine congrArg _ (congrArg _ ?_)
  simp only [carry, Wire.run, r, map_sum]
  exact Finset.sum_comm

end

/-! ## Bills

White expressions to be read out and paid as wave debts.
-/

section

def seedBill (k : K) :=
  (e.troupe d).defect d (controls N u) k

def hLoad (a : K) (b : K × K) :=
  Q d (e.A N d u a) (e.r N d u b)

def hBill1 (k : K) :=
  move d w (e.H1 N d u k) + (2 : ℝ) • cross12₁ (e.hLoad N d u) k

def hBill3 (k : K × K × K) :=
  move d w (e.H3 N d u k) + (2 : ℝ) • cross12₃ (e.hLoad N d u) k

omit [Fintype K] in
theorem insert_eq (h : (e.troupe d).Exact P n) :
    e.insert N d u = fun a b => linDiff (e.troupe d).wave (controls N u) (e.r N d u b, 0) a :=
  funext fun a => funext fun _ => h.diff_slot .wave a ..

omit [Fintype K] in
theorem H3_eq (h : (e.troupe d).Exact P n) :
    e.H3 N d u = e.pulse N d u Wire.zip (e.r N d u) := by
  simp only [H3, cross12₃_eq, pulse, insert_eq e N d u h]

omit [Fintype K] in
theorem hBill3_eq (h : (e.troupe d).Exact P n) :
    e.hBill3 N d u = e.force N d u Wire.zip (e.r N d u) := by
  funext k
  rw [hBill3, H3_eq e N d u h, cross12₃_eq]
  rfl

theorem H1_eq (h : (e.troupe d).Exact P n) (k : K) :
    e.H1 N d u k = ∑ t, e.pulse N d u (wire12₁ t) (e.r N d u) k := by
  simp only [H1, cross12₁_eq, Finset.sum_apply, pulse, insert_eq e N d u h]

theorem hBill1_eq (h : (e.troupe d).Exact P n) (k : K) :
    e.hBill1 N d u k = ∑ t, e.force N d u (wire12₁ t) (e.r N d u) k := by
  rw [hBill1, H1_eq e N d u h, cross12₁_eq, map_sum, Finset.sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  rfl

def wBill1 (k : K) :=
  move d w (e.W1 N d u k) + e.wLoad1 N d u k

def wBill3 (k : K × K × K) :=
  move d w (e.W3 N d u k) + e.wLoad3 N d u k

def wBill5 (k : K × K × K × K × K) :=
  move d w (e.W5 N d u k) + e.wLoad5 N d u k

end

end Engine

/-! ## Bills with corrections

To read out an equation paid for dyad-by-dyad, we will combine a
source across all frequencies with offsets for active dyads. At inactive
dyads there can also be a cut (a short approximation to use in a
payment with improvement).
-/

/-- Three channels for a bill with corrections. -/
structure Current (I : Type) where
  raw : I → Tensor
  off : ℕ → I → Tensor
  cut : ℕ → I → Tensor

namespace Current

variable {I : Type} (c : Current I)

/-- Active dyad. -/
def due (i : ℕ) (k : I) :=
  lp i (c.raw k) + c.off i k

/-- Inactive dyad, after cutting. -/
def back (d : Core) (i : ℕ) (k : I) :=
  lp i (c.raw k) - L d (c.cut i k)

variable {K : Type} [Fintype K] [Fintype I] {n : ℕ}

/-- Readout, including offsets on `s`. -/
def read (σ : I ≃ (Fin n → K)) (s : Finset ℕ) (g : K → ℝ) :=
  wickEval σ g c.raw + ∑ i ∈ s, wickEval σ g (c.off i)

theorem read_empty (σ : I ≃ (Fin n → K)) (g : K → ℝ) :
    c.read σ ∅ g = wickEval σ g c.raw := by rw [read, Finset.sum_empty, add_zero]

end Current

namespace Engine

variable {K : Type} [Fintype K] (e : Engine K) (N : ℝ) (d : Core) (u : Parts)

def zCurrent : Current (K × K) where
  raw := e.pairLoad N d u
  off i k := move d (cool N u) (e.Z N d u i k)
  cut i k := -e.zShort N d u i k

def vCurrent1 : Current K where
  raw := e.p1 N d u
  off i k := move d (cool N u) (e.V1 N d u i k)
  cut _ _ := 0

def vCurrent3 : Current (K × K × K) where
  raw := e.p3 N d u
  off i k := move d (cool N u) (e.V3 N d u i k)
  cut _ _ := 0

def interaction {J I C : Type} [Fintype C] (W : Wire K J I C) (q : ℝ) (f : J → Tensor) :
    Current I where
  raw := W.run fun a b => Q d (e.A N d u a) (f b)
  off _ _ := 0
  cut i := W.run fun a b => e.divide d N q i (e.A N d u a) (f b)

end Engine

/-! ## Exact echo -/

section

variable {I : Type}

def Links (j : ℤ) (f : Parts → I → Tensor) :=
  ∀ (k : I) (u : Parts), f (scroll j u) k = scroll j (f u k)

theorem links {j : ℤ} {f : Parts → I → Tensor} {n a : ℕ}
    (h : ∀ k, Tracked n j a (fun u => f u k)) : Links j f :=
  fun k => (h k).echo

variable {j : ℤ} {f : Parts → I → Tensor}

theorem Links.lp (h : Links j f) (i : ℕ) :
    Links j (fun u k => lp i (f u k)) := by
  intro k u
  beta_reduce
  rw [h k u]
  exact cLP_recenter ..

theorem Links.lhs (h : Links j f) {d : Core}
    (el : ∀ x, L d (scroll j x) = scroll j (L d x)) :
    Links j (fun u k => L d (f u k)) := by
  intro k u
  beta_reduce
  rw [h k u, el]

theorem Links.diff_zero (h : Links j f) : Links j (fun u k => f u k - f 0 k) := by
  intro k u
  beta_reduce
  rw [map_sub, h k u, ← h k 0, map_zero]

structure Current.Sync (j : ℤ) (c : Parts → Current I) : Prop where
  raw : Links j (fun u => (c u).raw)
  off (i : ℕ) : Links j (fun u => (c u).off i)
  cut (i : ℕ) : Links j (fun u => (c u).cut i)

variable {c : Parts → Current I}

theorem Current.Sync.due (hc : Sync j c) (i : ℕ) :
    Links j (fun u => (c u).due i) := by
  intro k u
  beta_reduce
  rw [Current.due, Current.due, map_add]
  exact congrArg₂ _ (hc.raw.lp i k u) (hc.off i k u)

theorem Current.Sync.back (hc : Sync j c) {d : Core}
    (el : ∀ x, L d (scroll j x) = scroll j (L d x)) (i : ℕ) :
    Links j (fun u => (c u).back d i) := by
  intro k u
  beta_reduce
  rw [Current.back, Current.back, map_sub]
  exact congrArg₂ _ (hc.raw.lp i k u) ((hc.cut i).lhs el k u)

end

namespace Engine.Law

variable {K : Type} {e : Engine K} {d : Core} {n : ℕ} {j : ℤ}
    (h : e.Law d n j) (N : ℝ)

include h

theorem seedBill : Links j (fun u => e.seedBill N d u) :=
  let w := tracked_w n j N
  links fun k =>
    ((h.perturbed w (h.A N k)).add ((h.cubic w w (h.A N k)).smul 3)).add (h.μ N k)

theorem zCurrent : Current.Sync j (fun u => e.zCurrent N d u) where
  raw := links (h.pairLoad N)
  off i := links fun k => h.perturbed (tracked_cool n j N) (h.Z N i k)
  cut i := links fun k => (h.zShort N i k).neg

theorem hBill3 : Links j (fun u => e.hBill3 N d u) :=
  links fun k =>
    (h.perturbed (tracked_w n j N) (h.H3 N k)).add
      ((h.quad (h.A N k.1) (h.r N k.2)).smul 2)

theorem vCurrent3 : Current.Sync j (fun u => e.vCurrent3 N d u) where
  raw := links (h.p3 N)
  off i := links fun k => h.perturbed (tracked_cool n j N) (h.V3 N i k)
  cut _ _ _ := (map_zero _).symm

theorem wBill5 : Links j (fun u => e.wBill5 N d u) :=
  links fun k => (h.perturbed (tracked_w n j N) (h.W5 N k)).add (h.wLoad5 N k)

theorem interaction {J I C : Type} [Fintype C] (W : Wire K J I C) (q : ℝ)
    {f : Parts → J → Tensor} (hf : Links j f) :
    Current.Sync j (fun u => e.interaction N d u W q (f u)) where
  raw := by
    intro k u
    simp only [Engine.interaction, Wire.run, hf _ u, links (h.A N) _ u, h.echo_Q, map_sum]
  off _ _ _ := (map_zero _).symm
  cut i := by
    intro k u
    simp only [Engine.interaction, Wire.run, hf _ u, links (h.A N) _ u, h.echo_divide, map_sum]

theorem hLoad (a : K) (b : K × K) : Tracked n j 5 (fun u => e.hLoad N d u a b) :=
  h.quad (h.A N a) (h.r N b)

variable [Fintype K]

theorem hBill1 : Links j (fun u => e.hBill1 N d u) :=
  links fun k =>
    (h.perturbed (tracked_w n j N) (h.H1 N k)).add
      ((Tracked.cross12 (h.hLoad N) k).smul 2)

theorem vCurrent1 : Current.Sync j (fun u => e.vCurrent1 N d u) where
  raw := links (h.p1 N)
  off i := links fun k => h.perturbed (tracked_cool n j N) (h.V1 N i k)
  cut _ _ _ := (map_zero _).symm

theorem wBill1 : Links j (fun u => e.wBill1 N d u) :=
  links fun k => (h.perturbed (tracked_w n j N) (h.W1 N k)).add (h.wLoad1 N k)

theorem wBill3 : Links j (fun u => e.wBill3 N d u) :=
  links fun k => (h.perturbed (tracked_w n j N) (h.W3 N k)).add (h.wLoad3 N k)

end Engine.Law

/-! ## Readout identities -/

namespace Engine

variable {K : Type} [Fintype K] (e : Engine K) (N : ℝ) (d : Core) (u : Parts) (g : K → ℝ)

local notation "s" => e.scene N d u g
local notation "p" => e.master N d u
local notation "w" => Parts.w N u

theorem read_seedBill :
    (s).debtA N d u = wick1 g (e.seedBill N d u) := by
  change _ = wickEval slots1 g (fun k =>
    move d w (e.A N d u k) + (3 : ℝ) • T d w w (e.A N d u k) + e.μ N d u k)
  rw [wick_add, wick_add, wick_map, wick_smul, wick_map]
  rfl

variable [WickTheory]

theorem origin {P n : ℕ} (h : (e.troupe d).Exact P n) :
    Origin N (e.troupe d).wave u p where
  A := rfl
  H3 _ _ := rfl
  singleton g a := image_singleton e N d u g h a
  readH g := by
    rw [← wick1_apply, Pieces.readH, add_comm]
    exact (wick_iter12 g (e.insert N d u)).symm

theorem read_zCurrent :
    (s).debtZ N d u = (e.zCurrent N d u).read slots2 (active N) g := by
  rw [Scene.debtZ, Scene.Z, map_sum, Current.read, add_comm]
  refine congrArg₂ (· + ·) (sub_eq_of_eq_add ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · exact wick_mul11 (sprayL d w) g (e.A N d u) (e.A N d u)
  · exact (wick_map slots2 g (move d (cool N u)) (e.Z N d u i)).symm

theorem read_hBill :
    (s).debtH N d u = wick1 g (e.hBill1 N d u) + wick3 g (e.hBill3 N d u) := by
  have eH : (s).H = wick1 g (e.H1 N d u) + wick3 g (e.H3 N d u) := rfl
  rw [Scene.debtH, image_r, Q_comm, eH, map_add]
  unfold hBill1 hBill3 wick1 wick3
  rw [wick_add, wick_add, wick_map, wick_map, wick_smul, wick_smul]
  rw [add_add_add_comm (move d _ _) ((2 : ℝ) • _), ← smul_add]
  refine congrArg _ (congrArg _ ?_)
  rw [add_comm]
  exact wick_mul12 (Q d) g (e.A N d u) (e.r N d u)

theorem image_p :
    cube d (s).A + (2 : ℝ) • Q d (s).A (s).J - (s).μ =
      wick1 g (e.p1 N d u) + wick3 g (e.p3 N d u) := by
  have eq : Q d (s).A (s).J =
      wick3 g (cross12₃ (e.kick N d u)) + wick1 g (cross12₁ (e.kick N d u)) :=
    wick_mul12 (Q d) g (e.A N d u) (e.zHigh N d u)
  have et : cube d (s).A =
      wick3 g (fun k => e.triple N d u k.1 k.2.1 k.2.2) +
      wick1 g (fun i => (3 : ℝ) • ∑ j, e.triple N d u i j j) := by
    refine (wick_sym111 (T d) (T_rotate d) g (e.A N d u)).trans (congrArg _ ?_)
    refine congrArg _ (funext fun _ => ?_)
    exact (ofNat_smul_eq_nsmul ℝ 3 _).symm
  rw [eq, et, smul_add, show (s).μ = wick1 g (e.μ N d u) from rfl]
  unfold p1 p3 wick1 wick3
  simp only [wick_add, wick_sub, wick_smul]
  abel

theorem read_vCurrent :
    (s).debtV N d u =
      (e.vCurrent1 N d u).read slots1 (active N) g +
      (e.vCurrent3 N d u).read slots3 (active N) g := by
  rw [Current.read, Current.read, add_add_add_comm,
    Scene.debtV, image_p, add_comm, Scene.V, map_sum,
    ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hv : (s).v i = wick1 g (e.V1 N d u i) + wick3 g (e.V3 N d u i) := rfl
  rw [hv, map_add, wick1, wick3, ← wick_map, ← wick_map]
  rfl

theorem image_wLoad :
    (2 : ℝ) • Q d ((s).r N) (s).H =
      wick1 g (e.wLoad1 N d u) + wick3 g (e.wLoad3 N d u) + wick5 g (e.wLoad5 N d u) := by
  have eH : (s).H = wick1 g (e.H1 N d u) + wick3 g (e.H3 N d u) := rfl
  have h₁ : Q d (wick1 g (e.H1 N d u)) (wick2 g (e.r N d u)) =
      wick3 g (cross12₃ (e.return1 N d u)) + wick1 g (cross12₁ (e.return1 N d u)) :=
    wick_mul12 (Q d) g _ _
  have h₃ : Q d (wick2 g (e.r N d u)) (wick3 g (e.H3 N d u)) =
      wick5 g (cross23₅ (e.return3 N d u)) + wick3 g (cross23₃ (e.return3 N d u)) +
        wick1 g (cross23₁ (e.return3 N d u)) :=
    wick_mul23 (Q d) g _ _
  rw [image_r, eH, map_add, Q_comm, h₁, h₃]
  unfold wLoad1 wLoad3 wLoad5 wick1 wick3 wick5
  simp only [wick_smul, wick_add, ← smul_add]
  refine congrArg _ ?_
  abel

theorem read_wBill :
    (s).debtW N d u =
      wick1 g (e.wBill1 N d u) + wick3 g (e.wBill3 N d u) + wick5 g (e.wBill5 N d u) := by
  have eW : (s).W =
      wick1 g (e.W1 N d u) + wick3 g (e.W3 N d u) + wick5 g (e.W5 N d u) := rfl
  rw [Scene.debtW, eW, map_add, map_add, image_wLoad]
  unfold wBill1 wBill3 wBill5 wick1 wick3 wick5
  simp only [wick_add, wick_map]
  abel

/-! ### Critical interactions, expanded into currents -/

def slots0 : Unit ≃ (Fin 0 → K) where
  toFun _ := Fin.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim ..

omit [WickTheory] in
theorem wick0 (f : Unit → Tensor) : wickEval slots0 g f = f () := by
  rw [wickEval_apply, Fintype.sum_unique, wickWeight_zero, one_smul]

def head (f : K × K × K → Tensor) :=
  wick2 g (cross13₂head (fun a b => Q d (e.A N d u a) (f b)))

theorem critical1 (q : ℝ) (f : K → Tensor) :
    Q d (s).A (wick1 g f) =
      (e.interaction N d u Wire.zip q f).read slots2 ∅ g +
      (e.interaction N d u Wire.pair q f).read slots0 ∅ g := by
  refine (wick_mul11 (Q d) g _ f).trans ?_
  rw [Current.read_empty, Current.read_empty, wick0, cross11₂_eq, cross11₀_eq]
  rfl

theorem critical2 (q : ℝ) (f : K × K → Tensor) :
    Q d (s).A (wick2 g f) =
      (e.interaction N d u Wire.zip q f).read slots3 ∅ g +
      ((e.interaction N d u (wire12₁ true) q f).read slots1 ∅ g +
       (e.interaction N d u (wire12₁ false) q f).read slots1 ∅ g) := by
  refine (wick_mul12 (Q d) g _ f).trans ?_
  simp only [Current.read_empty]
  rw [cross12₃_eq, cross12₁_eq, Fintype.sum_bool, map_add]
  rfl

theorem critical3 (q : ℝ) (f : K × K × K → Tensor) :
    Q d (s).A (wick3 g f) - e.head N d u g f =
      (e.interaction N d u Wire.zip q f).read slots4 ∅ g +
      ((e.interaction N d u (wire13₂rest true) q f).read slots2 ∅ g +
       (e.interaction N d u (wire13₂rest false) q f).read slots2 ∅ g) := by
  refine sub_eq_of_eq_add ((wick_mul13 (Q d) g _ f).trans ?_)
  simp only [Current.read_empty]
  rw [cross13₄_eq, cross13₂rest_eq, Fintype.sum_bool, map_add]
  rfl

omit [WickTheory] in
theorem head_eq (q : ℝ) (f : K × K × K → Tensor) :
    e.head N d u g f = (e.interaction N d u wire13₂head q f).read slots2 ∅ g := by
  rw [Current.read_empty]
  rfl

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
