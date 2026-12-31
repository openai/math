module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Slab

/-!
# Comparing leading heights and crossings in K
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith RealLinear TrigBox

open Ultra ZoomCalc Set

open scoped ZoomCalc.Ferry

variable [Zoom]

def firstK (p : ℝ) (y : K) : K :=
  let c := 0.5 + K.real p^7
  c + (0.24-c)*coshK (lapK c y) +
    K.real p^4 * sinhK (lapK c y - lapK c 0.49)

def peakK (p : ℝ) (y : K) : K := max (ridgeK 0.24 y) (firstK p y)

def riseK (p : ℝ) (z : K) := peakK p (crownYK z)

variable {y z : K} {Y : Hy ℝ}

section
variable {p : ℝ} (h : p ∈ Icc 0 0.001)
include h

lemma first_reads (k : Reads y Y) : Reads (firstK p y) (first p Y) := by
  let c : K := 0.5 + K.real p^7
  have j : Reads c (0.5 + p^7) := (Ferry.sci ..).add ((Reads.real _).pow _)
  have v : |c| < 1 := by
    apply lt_of_le_of_lt _ (show (0.6 : K) < 1 by karith)
    dsimp [c]
    ferry []
    trigbox [h]
  have t := lap_reads j k v
  have s : Reads (lapK c 0.49) (lap (0.5 + p^7) 0.49) := lap_reads j (Ferry.sci ..) v
  have a := cosh_reads t ((lap_box ..).trans (by karith))
  have b := sinh_reads (t.sub s) ((abs_sub ..).trans
    ((add_le_add (lap_box ..) (lap_box ..)).trans (by karith)))
  exact (j.add (((Ferry.sci ..).sub j).mul a)).add (((Reads.real _).pow _).mul b)

lemma peak_reads (k : Reads y Y) : Reads (peakK p y) (peak p Y) :=
  (ridge_reads (Ferry.sci ..) k).max (first_reads h k)

lemma rise_reads (k : Reads z Y) : Reads (riseK p z) (rise p Y) :=
  peak_reads h (crownY_reads k)
end

omit [Zoom] in
lemma crownY_bounds (z : ℝ) : crownY z ∈ Icc 0 0.96 := by
  unfold crownY
  have a : 0 ≤ min (Real.sin 0.96) |z| := le_min (by trigbox) (abs_nonneg _)
  refine ⟨Real.arcsin_nonneg.mpr a, ?_⟩
  have e : Real.arcsin (Real.sin 0.96) = 0.96 := Real.arcsin_sin
    (by rlinear [Real.two_le_pi]) (by rlinear [Real.two_le_pi])
  exact (Real.arcsin_le_arcsin (min_le_left ..)).trans e.le

lemma crownYK_bounds (z : K) : crownYK z ∈ Icc 0 0.96 := by
  ferry [z] via [crownY_reads]
  exact crownY_bounds

lemma crownYK_abs (z : K) : crownYK |z| = crownYK z := by
  simp [crownYK]

lemma crownYK_sine (h : |y| < 0.96) : crownYK y.sin = |y| := by
  revert h
  ferry [y] via [crownY_reads]
  intro y h
  unfold crownY
  wlog a : 0 ≤ y generalizing y
  · simpa using this (-y) (by simpa) (by rlinear [a])
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi a (by rlinear [Real.two_le_pi,h])),
    min_eq_right (Real.sin_le_sin_of_le_of_le_pi_div_two (by rlinear [a,Real.two_le_pi])
      (by rlinear [Real.two_le_pi]) (by rlinear [h])),
    abs_of_nonneg a, Real.arcsin_sin]
  all_goals rlinear [h,Real.two_le_pi]

namespace Board

variable (b : Board)

def topK (i : Track) (y : K) := (b.plate i).orbitK (K.real (b.hi i)) y

lemma top_reads (i : Track) (k : Reads y Y) : Reads (b.topK i y) (b.top i Y) :=
  ((b.ready i).orbit_reads (.real _) k).congr (.of_forall (b.orbit_hi i _))

lemma topK_zero (y : K) : b.topK 0 y = ridgeK 0.24 y := by
  ferry [y] via [top_reads,ridge_reads]
  exact b.top_zero

lemma topK_one (y : K) : b.topK 1 y = firstK b.p y := by
  ferry [y] via [top_reads,first_reads]
  · exact b.top_one
  · exact b.budget

lemma peakK (y : K) : Bridge.peakK b.p y = max (b.topK 0 y) (b.topK 1 y) := by
  rw [Bridge.peakK,b.topK_zero,b.topK_one]

lemma hi_boxK (i : Track) : K.real (b.hi i) ∈ Icc 0.145 (0.24:K) := by
  ferry []
  exact b.hi_box i

lemma lo_boxK (i : Track) :
    K.real (b.lo i) ∈ Icc (0.072 : K) (K.real (b.hi i) - K.real b.p^3) := by
  ferry []
  exact b.lo_box i

variable (hy : |y| < 0.97)
include hy

lemma roofK (i : Track) : b.topK i y ≤ 0.24 := by
  revert hy
  ferry [y] via [top_reads]
  exact fun _ h => b.roof i (abs_le.mp h.le)

lemma top_capK (i : Track) (h : 0.42 < y) : b.topK i y ≤ 0.22 := by
  revert hy h
  ferry [y] via [top_reads]
  exact fun _ h k => b.top_bound i ⟨k.le,(abs_le.mp h.le).2⟩

lemma nearK (i : Track) : |b.topK i y - ridgeK 0.24 y| ≤ 11*K.real b.p^4 := by
  revert hy
  ferry [y] via [top_reads,ridge_reads]
  exact fun _ h => (b.near (abs_le.mp h.le) i).1

lemma sandwichK (k : Fin 3) :
    (K.real (b.turn k) + K.real b.p < y →
      b.topK k.castSucc y + 0.5*K.real b.p^6 ≤ b.topK k.succ y) ∧
    (y < K.real (b.turn k) - K.real b.p →
      b.topK k.succ y ≤ b.topK k.castSucc y - 0.5*K.real b.p^6) := by
  revert hy
  ferry [y] via [top_reads]
  intro y hy
  have p := b.sandwich (abs_le.mp hy.le) k
  exact ⟨fun h => p.1 h.le,fun h => p.2 h.le⟩

lemma changeK (i : Track) (h : i ≠ 0) :
    (0.4901 < y → b.topK 0 y + 0.00009*K.real b.p^4 ≤ b.topK i y) ∧
    (y < 0.4899 → b.topK i y ≤ b.topK 0 y - 0.00009*K.real b.p^4) := by
  revert hy
  ferry [y] via [top_reads]
  intro y hy
  have p := b.change (abs_le.mp hy.le) i h
  exact ⟨fun h => p.1 h.le,fun h => p.2 h.le⟩

lemma incidentK {i j : Track} (l : i < j) {R : K}
    (h : |R - b.topK i y| < K.real b.p^6 ∨ |R - b.topK j y| < K.real b.p^6) :
    (b.plate i).speedK R y + 0.04*K.real b.p^5 ≤ (b.plate j).speedK R y := by
  have lemma' :
      |y| < 0.97 → (|R - b.topK i y| < K.real b.p^6 ∨ |R - b.topK j y| < K.real b.p^6) →
      (b.plate i).speedK R y + 0.04*K.real b.p^5 ≤ (b.plate j).speedK R y := by
    ferry [R,y] via [top_reads,Plate.Ready.speed_reads]
    · rintro R y hy (h|h)
      · exact b.incident_left (abs_le.mp hy.le) l h.le
      · exact b.incident_right (abs_le.mp hy.le) l h.le
    all_goals first | exact b.ready _ | exact hy
  exact lemma' hy h

/-- Active if neither neighboring track is significantly higher. -/
def active (i : Track) (y : K) : Prop :=
  ∀ k : Fin 3,
    (i = k.castSucc → b.topK k.succ y < b.topK i y + 0.5*K.real b.p^6) ∧
    (i = k.succ → b.topK k.castSucc y < b.topK i y + 0.5*K.real b.p^6)

def stretchK (y : K) : Track → Prop
| 0 => y ≤ 0.49 + K.real b.p
| 1 => 0.49 - K.real b.p ≤ y ∧ y ≤ K.real b.y₁ + K.real b.p
| 2 => K.real b.y₁ - K.real b.p ≤ y ∧ y ≤ K.real b.y₂ + K.real b.p
| 3 => K.real b.y₂ - K.real b.p ≤ y

lemma on_stretchK {i : Track} (h : b.active i y) : b.stretchK y i := by
  have lo (k : Fin 3) (e : i = k.succ) : K.real (b.turn k) - K.real b.p ≤ y := by
    subst i
    by_contra! z
    karith [(h k).2 rfl,(b.sandwichK hy k).2 z]
  have hi (k : Fin 3) (e : i = k.castSucc) : y ≤ K.real (b.turn k) + K.real b.p := by
    subst i
    by_contra! z
    karith [(h k).1 rfl,(b.sandwichK hy k).1 z]
  have a : K.real (b.turn 0) = (0.49 : K) := by ferry []; rfl
  rcases tracks i with rfl|rfl|rfl|rfl
  · rw [stretchK]
    exact (a ▸ hi 0 rfl)
  · exact ⟨a ▸ lo 0 rfl, hi 1 rfl⟩
  · exact ⟨lo 1 rfl, hi 2 rfl⟩
  · exact lo 2 rfl

omit hy in
lemma launch_leftK (k : Fin 3) :
    K.real (launch k.castSucc) + (0.0006 : K) ≤ K.real (b.turn k) - 2*K.real b.p := by
  ferry []
  fin_cases k <;> norm_num [turn,launch] <;> pencil b [b.loc₁,b.loc₂]

omit hy in
lemma launch_rightK (k : Fin 3) :
    K.real (b.turn k) + 2*K.real b.p ≤ K.real (launch k.succ) - (0.0006 : K) := by
  ferry []
  fin_cases k <;> norm_num [turn,launch] <;> pencil b [b.loc₁,b.loc₂]

omit hy in
lemma overlapK {i j : Fin 4} (l : i < j) (hy : b.stretchK y i) (hz : b.stretchK z j)
    (d : z ≤ y + K.real b.p) :
    ∃ k : Fin 3, i = k.castSucc ∧ j = k.succ ∧
      K.real (launch i) + 0.0006 ≤ y ∧ z ≤ K.real (launch j) - 0.0006 := by
  obtain ⟨k,rfl⟩ : ∃ k : Fin 3, i = k.castSucc :=
    ⟨⟨i.val,by omega⟩,rfl⟩
  obtain ⟨n,rfl⟩ : ∃ n : Fin 3, j = n.succ :=
    ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp; omega)⟩
  have a : K.real (b.turn 0) = (0.49 : K) := by ferry []; rfl
  have y0 : y ≤ K.real (b.turn k) + K.real b.p := by
    fin_cases k
    · change y ≤ K.real (b.turn 0) + K.real b.p
      rw [a]; exact hy
    · exact hy.2
    · exact hy.2
  have z0 : K.real (b.turn n) - K.real b.p ≤ z := by
    fin_cases n
    · change K.real (b.turn 0) - K.real b.p ≤ z
      rw [a]; exact hz.1
    · exact hz.1
    · exact hz
  by_cases m : k = n
  · subst n
    exact ⟨k,rfl,rfl,by karith [z0,d,b.launch_leftK k], by karith [y0,d,b.launch_rightK k]⟩
  · have v : k < n := by change k.val < n.val + 1 at l; omega
    have e : K.real (b.turn k) + 3*K.real b.p + (0.001:K) ≤ K.real (b.turn n) := by
      ferry []
      fin_cases k <;> fin_cases n <;> try exact (absurd v (by decide))
      all_goals norm_num [turn]; pencil b [b.loc₁,b.loc₂]
    exfalso; karith [e,d,y0,z0]

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
