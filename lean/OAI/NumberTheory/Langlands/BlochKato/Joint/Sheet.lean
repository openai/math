module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Call.Line
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Lot

/-!
# Right-endpoint bounds on **raw** intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

/-- Abstract steps of §S5 on an interval. The two width arguments
are given in either order, i specified by first argument to seats.
Auxiliary denominators d encode disappearance in the southwest.
No regularity of the lattice or the interval in the sense of §S6.
-/
structure Sheet (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] where
  S : House L
  lot : Bool → Lot S
  seats : L → Bool → ℝ → ℝ → ℝ≥0∞
  symm (d i a b) : seats d i a b = seats d (!i) b a
  step (d i a b) {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (bound : ∀ z, (lot i).Sight a z → (lot (!i)).Sight b z →
      q * (lot i).ask a z + p * (lot (!i)).ask b z ≤ c) :
    seats d i a b ≤ seats d i (a-p) (b-q) + ENNReal.ofReal c
  vanishes (d i a b)
    (h : ∀ z, (lot i).Sight a z → (lot (!i)).Sight b z → z ≤ d) :
    seats d i a b = 0
  all {d : ℕ → L} (ad : Antitone d) (e : ⨅ n, d n = ⊥) (i a b) :
    seats ⊥ i a b ≤ ⨆ n, seats (d n) i a b

namespace Sheet

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (W : Sheet L)
local notation "r" => rk (⊤ : L)

abbrev A (i) := (W.lot i).call

def H (i a b) := (W.seats ⊥ i a b).toReal

def R (i a b) :=
  W.H i a b - (r*a*b + (W.A i).total*b + (W.A (!i)).total*a)

lemma H_flip i a b : W.H i a b = W.H (!i) b a :=
  congrArg _ (W.symm ..)

lemma R_flip i a b : W.R i a b = W.R (!i) b a := by
  rw [R,R,H_flip,Bool.not_not]
  ring

/-- λ horizontal + vertical. -/
def D (l : ℝ) (hl : 0 < l) := (W.lot false).mix (W.lot true) l hl

abbrev G := (W.D 1 one_pos).call

lemma D_total (l) (hl) :
    (W.D l hl).call.total = l * (W.A false).total + (W.A true).total := rfl

lemma total (i : Bool) :
    W.G.total = (W.A i).total + (W.A (!i)).total := by
  unfold G
  rw [D_total, one_mul]
  cases i; exact rfl; exact add_comm ..

lemma G_test (i : Bool) (t) {z} (hz : W.S.good z) :
    (W.lot i).bill z + (W.lot (!i)).bill z + t * rk z ≤ W.G.A t := by
  refine le_trans (le_of_eq ?_) ((W.D 1 one_pos).test t hz)
  change _ = (1 * _ + _) + _
  rw [one_mul]
  cases i <;> simp [add_comm]

def line (l c : ℝ) (z : L) (t : ℝ) := W.seats z false (t+c) (l*(t-c))

private lemma line_pace {l} (hl : 0 < l) (c z) :
    (W.D l hl).call.Pace l (W.line l c z) := by
  intro t d hd
  unfold line
  rw [show t-d+c=t+c-d by ring, show l*(t-d-c)=l*(t-c)-l*d by ring]
  refine W.step _ _ _ _ hd.le (mul_nonneg hl.le hd.le) (fun y h _ => ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((W.D l hl).test (2*l*t) h.good) hd.le)
  simp [Lot.ask,D,Lot.mix]
  ring

lemma crosses {l} (hl : 0 < l) (c) :
    (W.D l hl).call.Driven l (W.line l c ⊥) := by
  let A := W.lot false
  refine ⟨hl,W.line_pace _ _ _,fun t b k =>
    (W.all A.veil_anti A.dawn ..).trans (iSup_le (fun n => ?_))⟩
  let u := min t (-n-c)
  have low : u+c ≤ -n := add_le_of_le_sub_right (min_le_right ..)
  exact k u (min_le_left ..) _ (W.line_pace hl c _) (W.vanishes _ _ _ _
    fun y h _ => (h.mono low).le)

lemma residual {l} (hl : 0 < l) (c t) :
    (W.D l hl).call.residue l (W.line l c ⊥) t =
      W.R false (t+c) (l*(t-c)) +
      (c*((W.A true).total-l*(W.A false).total) - r*l*c^2) := by
  simp only [Call.residue,R,line,H,D_total,Bool.not_false]
  ring

def diag (t) := W.R false t t

lemma diag_eq (i t) : W.diag t = W.R i t t := by
  cases i; exact rfl; exact W.R_flip false t t

lemma res_diag : W.G.residue 1 (W.line 1 0 ⊥) = W.diag :=
  funext fun t => by simpa [diag] using W.residual one_pos 0 t

def Mild := W.G.Finite

variable {W}

lemma Mild.finite (h : W.Mild) (i a b) : W.seats ⊥ i a b ≠ ∞ := by
  have f x y := (W.crosses one_pos ((x-y)/2)).finite h ((x+y)/2)
  have u x y : W.seats ⊥ false x y ≠ ∞ := by
    have := f x y
    rwa [line, show (x+y)/2+(x-y)/2=x by ring,show 1*((x+y)/2-(x-y)/2)=y by ring] at this
  cases i
  · exact u _ _
  · rw [W.symm]; exact u _ _

lemma Mild.step (h : W.Mild) (i a b) {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (bound : ∀ z, (W.lot i).Sight a z → (W.lot (!i)).Sight b z →
      q * (W.lot i).ask a z + p * (W.lot (!i)).ask b z ≤ c) :
    W.H i a b - W.H i (a-p) (b-q) ≤ c := by
  have pos : 0 ≤ c := by simpa using bound _ ((W.lot i).sight_bot _) ((W.lot (!i)).sight_bot _)
  have := ENNReal.toReal_mono (by simp [h.finite]) (W.step ⊥ i a b hp hq bound)
  rwa [ENNReal.toReal_add (h.finite _ _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal pos, ← sub_le_iff_le_add'] at this

lemma Mild.horizontal (h : W.Mild) (i a b) {p c : ℝ} (hp : 0 ≤ p)
    (bound : ∀ z, (W.lot i).Sight a z → (W.lot (!i)).Sight b z →
      p * (W.lot (!i)).ask b z ≤ c) :
    W.H i a b - W.H i (a-p) b ≤ c := by
  simpa using h.step i a b hp (le_refl 0) (fun z u v => by simpa using bound z u v)

lemma Mild.corner (h : W.Mild) (i c) :
    W.H i c (-c) ≤ W.G.E / 4 := by
  have v b : W.H false b (-b) ≤ W.G.E / 4 := by
    simpa [Call.residue,line,H] using (W.crosses one_pos b).upper h (le_refl 0)
  cases i
  · exact v c
  · rw [W.H_flip]
    simpa using v (-c)

lemma Mild.upper (h : W.Mild) {t} (p : 0 ≤ t) : W.diag t ≤ W.G.E / 4 := by
  rw [← W.res_diag]
  simpa using (W.crosses one_pos 0).upper h p

lemma Mild.converges (h : W.Mild) :
    ∃ x : EReal, x ≤ ↑(W.G.E / 4) ∧ Tendsto (fun t => (W.diag t : EReal)) atTop (𝓝 x) := by
  rw [← W.res_diag]
  simpa using (W.crosses one_pos 0).converges h

lemma Mild.vanish (h : W.Mild) :
    Tendsto (fun t => W.H false t t) atBot (𝓝 0) := by
  simpa [line,H,Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp)).comp ((W.crosses one_pos 0).vanish h)

structure Sunny (W : Sheet L) (x : ℝ) : Prop where
  mild : W.Mild
  limit : Tendsto W.diag atTop (𝓝 x)

def budget (W : Sheet L) (x : ℝ) := W.G.E + max (-x) 0

lemma cost (W : Sheet L) (x) : W.G.E ≤ W.budget x :=
  le_add_of_nonneg_right (le_max_right ..)

lemma budget_nonneg (W : Sheet L) (x) : 0 ≤ W.budget x :=
  W.G.E_nonneg.trans (W.cost _)

lemma Sunny.lower {x} (h : W.Sunny x) {t} (p : 0 ≤ t) : -W.budget x ≤ W.diag t := by
  rw [← W.res_diag]
  refine le_trans ?_ ((W.crosses one_pos 0).lower h.mild
    ((congrArg (fun f => Tendsto f atTop (𝓝 x)) W.res_diag).mpr h.limit) p)
  change -_ ≤ x - W.G.E / _
  unfold budget
  linarith only [le_max_left (-x) 0,W.G.E_nonneg]

end Sheet
end OAI.NumberTheory.Langlands.BlochKato.Joint
