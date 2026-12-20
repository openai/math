module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Probe
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tensor

/-!
# Width-polynomial model of moments

`Score` on base axes s (field axes): positive tensorial polynomial system
with tests. One probe outcome is modeled by value of that system (measure
of a joint condition). `Draw.tone` and `Draw.duet` use one and two probes
respectively, with *only* the test edges relevant for those probes.

The conversion to this model from an actual run is done separately.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Eul

/-- Positive tensorial score, on the given field axes at the given point. -/
structure Score (s : Finset ℕ) (W : HMat ℕ) (P : PSys) : Prop where
  supported : W.On s
  system : ∃ J, Test J ∧ Tensorial J s P
  positive : ∃ U, PositiveAt s P U

/-- The two directions are in the base; each test edge is external. -/
structure Tuned (t : Draw) (s : Finset ℕ) : Prop where
  y : t.y ∈ s
  z : t.z ∈ s
  edge (i) : Disjoint s (t.edge i).supp

/-- Disjoint tested edges. -/
def Harmony (t u : Draw) : Prop :=
  ∀ i j, Disjoint (t.edge i).supp (u.edge j).supp

/-- Increase one axis. -/
def toneAxis (j : ℕ) (y : ℚ) : HMat ℕ := y • HMat.diagId {j}

variable {s : Finset ℕ} {t u : Draw} {W : HMat ℕ} {P : PSys}

namespace Width

def den (w : Width) : ℝ := 8 * w.a * w.c

def dy (w : Width) : ℚ := (1/100) * w.a
def dz (w : Width) : ℚ := (1/100) * w.c

lemma den_pos (w : Width) : 0 < w.den :=
  mul_pos (mul_pos (by norm_num) (by exact_mod_cast w.a_pos)) (by exact_mod_cast w.c_pos)

lemma dy_pos (w : Width) : 0 < w.dy := mul_pos (by norm_num) w.a_pos

lemma dz_pos (w : Width) : 0 < w.dz := mul_pos (by norm_num) w.c_pos

/-- Scalar readout from the base polynomial on diagonal shifts.
`f y z` is the value with the widths incremented by y,z. -/
def glow (w : Width) (f : ℚ → ℚ → ℝ) : ℝ :=
  (2 * f w.dy w.dz + δ * (f w.dy 0 + f 0 w.dz)) / w.den

end Width

namespace Draw
variable (t u)

def bump (x y : ℚ) : HMat ℕ := toneAxis t.y x + toneAxis t.z y

abbrev asc (i : Fin 4) (b : Bool) : Probe := (t, true, i, b)
abbrev desc (i : Fin 4) : Probe := (t, false, i, true)

/-- Widths added by one reading in the polynomial model. -/
def note (i : Fin 4) (b : Bool) : HMat ℕ :=
  HMat.diagId (t.edge i).supp + (t.asc i b).d + (t.desc i).d

def tone (P : PSys) (W : HMat ℕ) (i : Fin 4) (b : Bool) : ℝ :=
  P {t.edge i} (W + t.note i b) / t.w.den

def duet (P : PSys) (W : HMat ℕ) (i : Fin 4) (b c : Bool) : ℝ :=
  P {t.edge i, u.edge i} (W + t.note i b + u.note i c) / u.w.den / t.w.den

def chord (i : Fin 4) : DiffOp (HMat ℕ) :=
  br t.y (t.edge i).a * br t.z (t.edge i).b

end Draw

namespace Score

theorem shell (h : Score s W P) : (P ∅).Shell s := by
  obtain ⟨_,_,x⟩ := h.system; exact x.shell_base

theorem move (h : Score s W P) {V : HMat ℕ} (hv : V.On s) : Score s V P :=
  ⟨hv, h.system, h.positive⟩

theorem smul (h : Score s W P) {r : ℝ} (hr : 0 ≤ r) : Score s W (r • P) := by
  obtain ⟨J,j,x⟩ := h.system
  obtain ⟨U,g⟩ := h.positive
  exact ⟨h.supported, ⟨J, j, x.smul r⟩, U, g.smul hr⟩

theorem bind (h : Score s W P) {e : Edge} (he : Disjoint s e.supp) :
    Score (s ∪ e.supp) W (P.bind {e}) := by
  obtain ⟨J,j,x⟩ := h.system
  obtain ⟨U,g⟩ := h.positive
  exact ⟨h.supported.mono Finset.subset_union_left, ⟨J, j, x.bind_single he⟩,
    U, g.bind_single he⟩

end Score

@[simp] theorem toneAxis_zero (j) : toneAxis j 0 = 0 := by simp [toneAxis]

theorem toneAxis_on {j} (hj : j ∈ s) (y) : (toneAxis j y).On s :=
  ((HMat.on_diagId _).rat_smul y).mono (Finset.singleton_subset_iff.mpr hj)

theorem Draw.bump_add (t : Draw) (x y x' y') :
    t.bump x y + t.bump x' y' = t.bump (x+x') (y+y') := by
  simp only [bump, toneAxis, add_smul]; abel

@[simp] theorem Draw.bump_zero (t : Draw) : t.bump 0 0 = 0 := by simp [bump]

namespace Tuned
variable (g : Tuned t s)
include g

theorem bump (x y) : (t.bump x y).On s :=
  (toneAxis_on g.y _).add (toneAxis_on g.z _)

theorem chord (i) : (t.chord i).On (s ∪ (t.edge i).supp) :=
  (br_on (Finset.mem_union_left _ g.y) (Finset.mem_union_right _ (t.edge i).a_mem)).mul
    (br_on (Finset.mem_union_left _ g.z) (Finset.mem_union_right _ (t.edge i).b_mem))

theorem note (i b) : (t.note i b).On (s ∪ (t.edge i).supp) :=
  (((HMat.on_diagId _).mono Finset.subset_union_right).add
    ((t.asc i b).supported (Finset.mem_union_left _ g.y)
      (Finset.mem_union_right _ (t.edge i).a_mem))).add
    ((t.desc i).supported (Finset.mem_union_left _ g.z)
      (Finset.mem_union_right _ (t.edge i).b_mem))

theorem after (hu : Harmony u t) (j) : Tuned t (s ∪ (u.edge j).supp) :=
  ⟨Finset.mem_union_left _ g.y, Finset.mem_union_left _ g.z,
    fun i => Finset.disjoint_union_left.mpr ⟨g.edge i, hu j i⟩⟩

end Tuned

theorem Harmony.symm (h : Harmony t u) : Harmony u t := fun i j => (h j i).symm

variable {D : Finset Draw} {A : HMat ℕ}

theorem Draw.pin_edge (ht : t ∈ D) (i) : (t.edge i).supp ⊆ pins D :=
  supp_subset (in_edges ht (t.edge_mem i))

theorem Plays.tuned (h : Plays D s A) (ht : t ∈ D) : Tuned t (fieldAxes s D) where
  y := vfield (h.each ht).y
  z := hfield (in_legs ht)
  edge i := h.fresh.disjoint.mono_right (Draw.pin_edge ht i)

theorem Compatible.harmony (h : Compatible D) (ht : t ∈ D) (hu : u ∈ D) (hne : t ≠ u) :
    Harmony t u :=
  fun i j => (h ht hu hne).mono
    ((supp_subset (t.edge_mem i)).trans t.test_supp)
    ((supp_subset (u.edge_mem j)).trans u.test_supp)

theorem bipolar_div (f : Bool → ℝ) (k : ℝ) :
    bipolar (fun b => f b / k) = bipolar f / k := by
  unfold bipolar; ring

namespace Width
variable (w : Width)

theorem signal_div (f : Bool → ℝ) (k : ℝ) :
    w.signal (fun b => f b / k) = w.signal f / k := by
  unfold signal; ring

theorem signal_mul (k : ℝ) (f : Bool → ℝ) :
    w.signal (fun b => k * f b) = k * w.signal f := by
  unfold signal; ring

theorem glow_div (f : ℚ → ℚ → ℝ) (k : ℝ) :
    w.glow (fun i j => f i j / k) = w.glow f / k := by
  unfold glow; ring

theorem bipolar_glow (f : Bool → ℚ → ℚ → ℝ) :
    bipolar (fun b => w.glow (f b)) = w.glow (fun i j => bipolar (fun b => f b i j)) := by
  unfold bipolar glow
  ring

end Width

theorem Draw.tone_smul (t : Draw) (r : ℝ) (i b) :
    t.tone (r • P) W i b = r * t.tone P W i b := by
  simp [tone, mul_div_assoc]

theorem Draw.duet_smul (t u : Draw) (r : ℝ) (i b c) :
    t.duet u (r • P) W i b c = r * t.duet u P W i b c := by
  simp [duet, mul_div_assoc]

end OAI.NumberTheory.BSD.RADCOM.Trials
