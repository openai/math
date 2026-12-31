module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JV
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Tactic.Linarith

/-!
# Corner: beam definition and jump

`Window` bundles a single jet-bearing window mod p. A beam is
a family s of vectors, additive in a center variable, with a
single witness at high frequency d in one marker x.
`Label.Fine` measures d, its accuracy and the freshness of x.
Any operator away from x preserves this structure exactly.

The jump formula here identifies the effect on s of a marker displacement.
Use `GraphJet` twice. First force the graph-remainder result to be
the put (agreement at 1 and frequency band).
Then read at the requested center; the beam parameter multiplies by a root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

variable {A : Type} [CommRing A]

structure Window (ℓ : Lens A) where
  E : Point
  V : Type
  [add : AddCommGroup V]
  [module : Module E.R V]
  P : Pens A E.R V
  deep : ℝ → Submodule E.R V
  j : JV ℓ P deep
  torsion : ∀ v : V, ℓ.p • v = 0

attribute [instance] Window.add Window.module

variable {ℓ : Lens A}

namespace Window
variable (W : Window ℓ)

abbrev Space := Submodule W.E.R W.V
abbrev End := Module.End W.E.R W.V
abbrev L := (W.E.length W.V).toReal
def len (M : W.Space) := (W.E.length M).toReal

theorem finite (M : W.Space) : W.E.length M ≠ ⊤ :=
  ((W.E.length_submodule_le M).trans_lt W.j.finite).ne

def Commutes (x : ℕ) (f : W.End) : Prop :=
  ∀ n, Commute f (W.P.run x n)

variable {W} {x y : ℕ} {f g : W.End}

theorem Commutes.read (h : W.Commutes x f) (b : A) : (W.P.read x b).Respects f :=
  fun t => h (.read b t)

theorem Commutes.cut (h : W.Commutes x f) : (W.P.cut x).Respects f :=
  h.read 0

theorem Commutes.mul (h : W.Commutes x f) (k : W.Commutes x g) : W.Commutes x (f * g) :=
  fun n => (h n).mul_left (k n)

variable (W)
theorem run (h : x ≠ y) (n) : W.Commutes x (W.P.run y n) := W.j.commute h.symm _

theorem read (h : x ≠ y) (b t) : W.Commutes x (W.P.read y b t) := W.run h (.read ..)

theorem put (h : x ≠ y) (l w) : W.Commutes x (W.P.put y l w) := W.run h (.put ..)

theorem clip (h : x ≠ y) (l u) : W.Commutes x ((W.P.cut y).clip l u) :=
  fun n => (W.read h 0 u n).sub_left (W.read h 0 l n)

end Window

/-- Beam tag: nominal frequency, backup marker, and uncertainty. -/
structure Label where
  x : ℕ
  d : ℝ
  a : ℝ
  pos : 0 < a
  small : 10 * a ≤ d
  fits : d + a ≤ aperture x

def Label.Fine (L : Label) (n : ℕ) : Prop :=
  n ≤ L.x ∧ n ≤ L.d ∧ n * L.a ≤ L.d

theorem Label.d_pos (L : Label) : 0 < L.d := by
  linarith only [L.pos,L.small]

/-- An additive beam. The low-frequency values are realized by a
witness at the nominal frequency. -/
structure Window.Beam (W : Window ℓ) (L : Label) (s : A → W.V) : Prop where
  add : ∀ b c, s (b + c) = s b + s c
  low : ∀ b, s b ∈ (W.P.cut L.x).low L.a
  witness : ∃ u ∈ (W.P.cut L.x).band (L.d - L.a) (L.d + L.a),
    ∀ b, W.P.read L.x b (L.d - 4 * L.a) u = s b

def Label.Step (L : Label) (D : ℝ) (N : ℕ) (l w l' w' r : ℝ) : Prop :=
  l' ≤ l + (L.d - 2 * L.a) / N ∧
  l + w + (L.d + L.a) / N ≤ l' + w' ∧
  w' + D ≤ (L.d - 5 * L.a) / N ∧
  r + D ≤ (L.d - 5 * L.a) / N

namespace Window.Beam
variable {W : Window ℓ} {L : Label} {s : A → W.V}
variable (h : W.Beam L s)
include h

theorem zero : s 0 = 0 := by simpa using (h.add 0 0).symm

theorem map {f} (hf : W.Commutes L.x f) : W.Beam L (fun b => f (s b)) where
  add b c := by rw [h.add,map_add]
  low b := hf.cut.low (h.low b)
  witness := by
    obtain ⟨u,hu,e⟩ := h.witness
    exact ⟨_,hf.cut.band hu,fun b => by rw [← (hf.read b).comm,e]⟩

variable {y : ℕ} {l w l' w' r : ℝ} {N : ℕ}

/-- Displacement by nominal frequency divided by N, via graph remainder. -/
theorem jump (unit : ∀ b, ∃ i j, ℓ.unit i ∧ ℓ.unit j ∧ i + j = b)
    (zero : ℓ.ge 0 1)
    (hy : L.x ≠ y) (hfit : FitsMark y l w) (hfit' : FitsMark y l' w')
    (band : ∀ b, s b ∈ (W.P.cut y).band l (l+w))
    (power : ∃ k : ℕ, N = ℓ.p ^ k)
    (step : L.Step ℓ.depth N l w l' w' r)
    {β c} (hc : ℓ.ge (β ^ N - c) 1) (b : A) :
    W.P.read y c r (W.P.put y l' w' (s b)) = W.P.read y c r (s (b * β)) := by
  suffices h' : ∀ b, ℓ.unit b →
      W.P.read y c r (W.P.put y l' w' (s b)) = W.P.read y c r (s (b * β)) by
    obtain ⟨i,j,hi,hj,rfl⟩ := unit b
    rw [h.add,map_add,map_add,add_mul,h.add,map_add,h' i hi,h' j hj]
  intro b hb
  obtain ⟨u,hu,e⟩ := h.witness
  have hw := le_add_of_nonneg_right (a:=l) hfit.2.1
  obtain ⟨z,_,hz,H⟩ := W.j.graph hy hb power (by linarith only [L.pos,L.small])
    (by linarith only [L.pos]) L.fits hfit.1 hw (step.2.1.trans hfit'.2.2)
    L.pos.le (by linarith only [L.d_pos]) ((W.clip hy _ _).cut.band hu)
    ((W.j.cut y).band hw u)
  have read {a δ} (had : ℓ.ge (δ ^ N - a) 1) {r' : ℝ}
      (hr : r' + ℓ.depth ≤ (L.d - 5 * L.a) / N) :
      W.P.read y a r' z = W.P.read y a r' (s (b * δ)) := by
    rw [show L.d - 5 * L.a = L.d - 4 * L.a - L.a by ring] at hr
    apply H δ a had (h.low _) (band _).2 hr
    rw [← ((W.clip hy _ _).read _).comm,e,
      ((W.j.cut y).clip_fix hw).mpr (band _)]
    exact (W.j.read_fix _ ((W.j.cut _).low_mono (by linarith only [L.pos,L.small]) (h.low _))).symm
  rw [← read hc step.2.2.2]
  congr 1
  refine (W.j.eq_put hfit' ⟨(W.j.cut y).high_anti ?_ hz.1,
    (W.j.cut y).low_mono step.2.1 hz.2⟩ ?_).symm
  · rw [show L.d - L.a - L.a = L.d - 2 * L.a by ring]
    exact step.1
  · simpa using (read (a:=1) (δ:=1) (by simpa) step.2.2.1)

end Window.Beam

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
