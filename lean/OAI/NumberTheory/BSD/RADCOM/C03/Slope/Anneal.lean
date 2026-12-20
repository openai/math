module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Heat
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagLattice
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FreshEstimate
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagRules
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltCompat
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Panel
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorFlag
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Simulating a tilt by lattice modifications

`walk`: trajectory through repeated flag lattice modifications at
chosen places. Depends on the particular path. By the fresh-place
estimate these are annealing steps, so the final slope tends to the
initial tilted slope along a schedule filter.

The trajectory is functorial for tensor and for coherent maps.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

variable {W : Coh} [W.Strict] [W.Metric] {A B : W.C.Ob} {X Y : W.G.Ob}
    {x : X.Flag} {y : Y.Flag}

public lemma Comm.rFlag (c : W.Comm A B) (h : W.RFlag A x) : W.RFlag B x where
  bundle := c.right
  eta := c.eta.symm.trans h.eta
  simple := h.simple
  reg t := c.reg_iff.mp (h.reg t)

namespace Anneal

def scale (v : W.Place) (N : ℕ) := 1 / ((N:ℝ) * v.weight)

def move (x : X.Flag) (A : W.C.Ob) (v : W.Place) (N : ℕ) : W.C.Ob :=
  v.flagMod A (dil (scale v N) x)

public def walk (A : W.C.Ob) (x : X.Flag) (v : ℕ → W.Place) (N : ℕ) : List ℕ → W.C.Ob
  | [] => A
  | i :: l => move x (walk A x v N l) (v i) N

omit [W.Strict] [W.Metric] in
lemma scale_nonneg (v : W.Place) (N : ℕ) : 0 ≤ scale v N := by
  unfold scale
  have := v.pos
  positivity

lemma move_comm (h : W.RFlag A x) (v : W.Place) (N : ℕ) :
    W.Comm A (move x A v N) :=
  ((h.dil (scale_nonneg v N)).lattice v).comm

public lemma walk_comm (h : W.RFlag A x) (v : ℕ → W.Place) (N : ℕ) (l : List ℕ) :
    W.Comm A (walk A x v N l) := by
  induction l with
  | nil => rw [walk]; exact h.bundle.comm
  | cons i l ih =>
    rw [walk]
    exact ih.trans (move_comm (ih.rFlag h) _ _)

public lemma walk_mul (h : W.RFlag A x) (k : W.RFlag B y) (v : ℕ → W.Place)
    (N : ℕ) (l : List ℕ) :
    walk (A * B) (X.tensorFlag Y x y) v N l =
      walk A x v N l * walk B y v N l := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    simp only [walk]
    rw [ih, move, X.dil_tensorFlag]
    exact (((walk_comm h v N l).rFlag h).dil (scale_nonneg _ _)).flagMod_tensor
      (((walk_comm k v N l).rFlag k).dil (scale_nonneg _ _)) _

public lemma walk_map {V : Coh} [V.Strict] [V.Metric] (F : W.Map V) (h : W.RFlag A x)
    {v : ℕ → W.Place} {w : ℕ → V.Place} (p : ∀ i, F.Places (v i) (w i))
    (N : ℕ) (l : List ℕ) :
    walk (F.c.ob A) (F.g.flag X x) w N l = F.c.ob (walk A x v N l) := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    have k := (walk_comm h v N l).rFlag h
    have via := F.g.via_flag (Sheet.Map.Total.all X)
    simp only [walk, move]
    rw [(p i).flagMod (k.dil (scale_nonneg _ _)), via.map_dil, ih]
    unfold scale
    rw [(p i).weight]

variable {n : ℕ} (z : Fin (n+1) → X.Flag)

def frac (N k : ℕ) : ℝ := ((N:ℝ)-k)/N

lemma frac_nn {N k : ℕ} (h : k ≤ N) : 0 ≤ frac N k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)

def residual (N k : ℕ) : Fin (n+1) → X.Flag :=
  Fin.cons (dil (frac N k) (z 0)) (fun i => z i.succ)

def atStep (N k : ℕ) (A : W.C.Ob) := (W.D A).tilt (residual z N k)

variable {N k : ℕ}

omit [W.Strict] in
lemma start (h : 0 < N) : atStep z N 0 A = (W.D A).tilt z := by
  have one : frac N 0 = 1 := by simp [frac, (by positivity : (N:ℝ) ≠ 0)]
  have eq : residual z N 0 = z := by
    funext i
    cases i using Fin.cases <;> simp [residual, one]
  rw [atStep, eq]

omit [W.Strict] in
lemma final_step : atStep z N N A = (W.D A).tilt (fun i : Fin n => z i.succ) := by
  ext U
  · rfl
  · rw [atStep, Deg.deg_tilt, Deg.deg_tilt, Fin.sum_univ_succ]
    simp [residual, frac]

omit [W.Strict] [W.Metric] in
lemma scale_eq (v : W.Place) (N : ℕ) : v.weight * scale v N = 1/(N:ℝ) := by
  rw [scale, ← div_div, mul_div_cancel₀ _ v.pos.ne']

omit [W.Strict] in
lemma diff (v : W.Place) (lt : k < N) (U : W.G.Cut) :
    (atStep z N (k+1) (move (z 0) A v N)).deg U - (atStep z N k A).deg U =
      v.excess A (dil (scale v N) (z 0)) U := by
  simp only [atStep, Deg.deg_tilt, Fin.sum_univ_succ, residual, Fin.cons_zero, Fin.cons_succ,
    move, D_deg, Place.excess, pair_dil_left (frac_nn lt.le),
    pair_dil_left (frac_nn (show k+1 ≤ N from lt)), pair_dil_left (scale_nonneg v N)]
  rw [← mul_assoc v.weight, scale_eq]
  unfold frac
  push_cast
  ring

lemma excess_full (h : W.RFlag A x) (v : W.Place) : v.excess A x X.full = 0 := by
  have da : W.deg A X.full = W.d A := h.eta ▸ W.deg_full A
  have db := W.deg_full (v.flagMod A x)
  rw [← (h.lattice v).comm.eta, h.eta] at db
  have top : indic (X.full.bound X.full) = anchor 1 := by
    rw [show X.full.bound X.full = ⊤ from Subtype.ext (inf_idem _)]
    exact ind_top
  rw [Place.excess, da, db, h.d, top, pair_anchor]
  ring

variable {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
include fresh

lemma move_step (h : W.RFlag A (z 0)) {l u : ℝ} (le : l ≤ u)
    (cap : InCap l u (z 0)) (lt : k < N) :
    Heat.Step ((u-l)/N) (atStep z N k A).slope
      (fun i => (atStep z N (k+1) (move (z 0) A (v i) N)).slope) := by
  have valid (j) (B) (hb : W.RFlag B (z 0)) : (atStep z N j B).FullOn X.full :=
    (hb.bundle.fullOn' hb.eta).tilt _
  have c (i) := move_comm h (v i) N
  have hd (i) := h.dil (scale_nonneg (v i) N)
  refine Heat.step (valid _ _ h) (fun i => valid _ _ ((c i).rFlag h))
    (fun i _ => (c i).reg_iff.symm) ?_
    (fun i => (v i).excess A (dil (scale (v i) N) (z 0)))
    (fun i U _ => diff z (v i) lt U) ?_ ?_ ?_
  · intro i
    rw [← sub_eq_zero, diff z (v i) lt, excess_full (hd i)]
  · exact fun i _ r => (v i).excess_nonneg (hd i) r
  · intro i _ _ r s
    have sc := scale_nonneg (v i) N
    refine ((v i).excess_lip (hd i) (mul_le_mul_of_nonneg_left le sc)
      (cap.dil sc) r s).trans_eq ?_
    rw [← mul_sub, ← mul_assoc (v i).weight, scale_eq]
    ring
  · intro U r
    exact Place.excess_fresh h r fresh fun i => by
      have := (v i).pos
      have : 0 < N := by omega
      unfold scale
      positivity

public theorem limit (h : W.RFlag A (z 0)) :
    Tendsto (fun l : List ℕ =>
      ((W.D (walk A (z 0) v l.length l)).tilt (fun i : Fin n => z i.succ)).slope)
      Heat.schedule (𝓝 ((W.D A).tilt z).slope) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  have p : Heat.Process ((W.D A).tilt z).slope
      (fun N l => (atStep z N l.length (walk A (z 0) v N l)).slope)
      (g.hi-g.lo) := by
    constructor
    · intro N hn
      simp only [List.length_nil, walk, start z hn]
    · intro N l lt
      simp only [walk, List.length_cons]
      exact move_step z fresh ((walk_comm h v N l).rFlag h) g.lo_le_hi hg.cap lt
  simpa only [final_step] using p.limit

end Anneal
end OAI.NumberTheory.BSD.RADCOM.Coh
