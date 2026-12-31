module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Stroke
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Recognition

/-!
# Echo effects

On a Canvas, short jets (`Light`, cost covers both section norm
and reading it to a jet) give safe reading matrices.

Dually, at a terminal pin, `probe` evaluates echo effects as jets
on the *pole* side by pickup. Given terminal list a, mask s,
use a Concert (`choir`) on these pickups as deck of analytic
functions on the `hall` distant from masked pins. Thus we get
a literal matrix in moving pole location into stack of pins,
whose masked-in rows are the actual probes. Mask can be chosen
locally to include all rows except potentially those at pins
matching in color.

Like `../../Literal/Stage` but on the section geometry
(exterior just outside the Canvas) and in the shorter scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open Literal Panel Filter BLine

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}

variable (c : Canvas U V)

abbrev star := V.focus c.x

lemma fields : ∀ᶠ E in stages p, c.pin.FieldOK V.P E ∧ Over E (star c) :=
  (c.pin.fieldOK _).and (stages_over c.center.2.2)

lemma r_pos : 0 < c.r := (norm_nonneg _).trans_lt c.small

def cap (k : ℕ) := 2/c.r * c.pin.R^k

structure Light (δ : PosReal) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  cost : ∀ᶠ k in atTop, cap c (order δ k) * c.pin.R ^ order δ k ≤ Real.exp (r*k)

lemma light {r : ℝ} (r0 : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ ∀ δ : PosReal, (δ : ℝ) ≤ t → Light c δ r := by
  let L := Real.log c.pin.R
  have L0 : 0 ≤ L := Real.log_nonneg c.pin.R_ge
  refine ⟨(r/4)/(L+1), by positivity, fun δ d => ⟨r0.le, ?_⟩⟩
  have d0 := δ.prop
  have w := r_pos c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (Real.log (2/c.r) / (r/2)))] with k hk
  have x : Real.log (2/c.r) ≤ k * (r/2) :=
    (div_le_iff₀ (by positivity)).mp hk
  have a : (δ : ℝ) * L ≤ r/4 := by
    linarith [(le_div_iff₀ (by positivity : 0 < L+1)).mp d]
  have y : (order δ k : ℝ) * L ≤ k * (r/4) :=
    calc _ ≤ ((δ : ℝ) * k) * L :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) L0
         _ = k * (δ * L) := by ring
         _ ≤ _ := by gcongr
  calc
    _ = Real.exp ((Real.log (2/c.r) + order δ k * L) + order δ k * L) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by positivity), Real.exp_log c.pin.R_pos]
      rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

variable {c} {δ : PosReal} {r : ℝ} {w v : Pt V.P}

lemma good_point (h : w ∈ c.points) : Good w := by
  obtain ⟨_, ⟨_, h⟩, rfl⟩ := h
  exact h.2

lemma good_pole (h : v ∈ c.poles) : Good v := by
  obtain ⟨_, ⟨_, h⟩, rfl⟩ := h
  exact h.2

lemma star_mem : star c ∈ c.points := ⟨_, c.center, rfl⟩

lemma far (hv : v ∈ c.poles) (hw : w ∈ c.points) : c.r ≤ dist v w := by
  obtain ⟨_, ⟨h, _⟩, rfl⟩ := hv
  obtain ⟨_, ⟨k, _⟩, rfl⟩ := hw
  exact c.sep h k

lemma far_guard (c : Canvas U V) (x : Pt V.P) :
    Guard c.pin {y | c.r ≤ dist y x} := by
  simpa only [dist_comm x] using guard_far c.small x

lemma Light.safe (h : Light c δ r) {G : Set (Pt V.P)}
    (hw : w ∈ G) (gw : Good w) (g : Guard c.pin G)
    (f : ∀ n, Fin n → Pt V.P → Cp p)
    (cf : ∀ᶠ E in stages p, ∀ n i, Control G (cap c n) E (f n i)) :
    Safe (X := jet δ) (Y := jet δ)
      (fun k => Matrix.of fun i j =>
        c.pin.jet w (star c).z (order δ k) (f _ j) (Fin.val i)) r := by
  have a : ∀ᶠ E in stages p, ∀ n i j, Control G (cap c n * c.pin.R^n) E
      (fun y => c.pin.jet y (star c).z n (f n j) i) := by
    filter_upwards [cf, fields c] with E cf e n i j
    exact (cf n j).jet g e.1 e.2.1 (star c).norm_z n i
  constructor
  · filter_upwards [a, stages_over gw] with E a e k i j
    exact (a ..).over hw e
  · intro b hb
    obtain ⟨_, ca⟩ := a.exists
    filter_upwards [h.cost] with k hk i j
    exact ((ca _ _ _).bound hw).trans (hk.trans (by gcongr))

lemma Light.readings (h : Light c δ r) {n : ℕ}
    (v : Fin n → Pt V.P) (hv : ∀ i, v i ∈ c.poles)
    (hw : w ∈ c.points) : Safe (readings δ c.pin (star c) v w) r := by
  have e : ∀ j, Safe (entries δ c.pin (star c) v w j) r := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · exact ⟨seg_id_blue, Ink.Bound.id.mono h.nonneg⟩
    · refine h.safe (Set.mem_univ _) (good_point hw) (fun _ _ _ _ => trivial)
        (fun m j => c.pin.center (star c) m j.rev) ?_
      filter_upwards [fields c] with E f m j
      refine (Pin.center_control f.1 f.2 j.rev.isLt).mono (by rfl)
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg c.pin.R_pos.le _))
      exact (le_div_iff₀ (r_pos c)).mpr (by linarith [c.unit])
    · refine h.safe ?_ (good_point hw) (far_guard c (v i))
        (fun m j => c.pin.outer (star c) (v i) m j.rev) ?_
      · exact (far (hv i) hw).trans (dist_comm _ _).le
      · filter_upwards [fields c, stages_over (good_pole (hv i))] with E f vi m j
        exact Pin.outer_control f.1 f.2 c.small vi m _
  constructor
  · filter_upwards [eventually_all.mpr (fun j => (e j).blue)] with E f k i j
    exact f j.1 k i j.2
  · intro d hd
    filter_upwards [eventually_all.mpr (fun j => (e j).bound d hd)] with k f i j
    exact f j.1 i j.2

variable (c δ)

lemma center_self : center δ c.pin (star c) (star c) = .id _ := by
  obtain ⟨_, he, ho⟩ := (fields c).exists
  funext k i j
  rw [Ink.id, Matrix.one_apply]
  change Fin (order δ k) at i j
  change c.pin.jet _ _ _ _ i = _
  rw [Pin.jet_center_source he ho j.rev.isLt i.isLt]
  have : order δ k - 1 - j.rev.val = j.val := by rw [Fin.val_rev]; omega
  simp only [this, Fin.val_inj]

lemma outer_self (hv : v ∈ c.poles) : outer δ c.pin (star c) v (star c) = 0 := by
  obtain ⟨_, he, ho⟩ := (fields c).exists
  funext k i j
  change Fin (order δ k) at i j
  exact Pin.outer_zero he.toBaseField ho c.small (far hv star_mem) i.isLt _

def probe (x w : Pt V.P) : Ink (jet δ) (jet δ) (Cp p) :=
  fun k => Matrix.of fun (i j : Fin (order δ k)) =>
    c.pin.jet x (star c).z (order δ k) (c.pin.pickup (star c) w (order δ k) i) j.rev

lemma probe_center (far : c.r ≤ dist (star c) w) :
    center δ c.pin (star c) w = probe c δ (star c) w := by
  obtain ⟨_, he, ho⟩ := (fields c).exists
  funext k i j
  change Fin (order δ k) at i j
  exact Pin.center_pickup he.toBaseField ho c.small far j.rev.isLt _

lemma probe_outer (far : c.r ≤ dist v w) :
    outer δ c.pin (star c) v w = probe c δ v w := by
  obtain ⟨_, he, ho⟩ := (fields c).exists
  funext k i j
  exact Pin.outer_pickup he.toBaseField ho c.small far ..

variable {c} {l : ℕ} (a : Fin l → c.T)

abbrev peg (i : Fin l) := V.focus (a i)

lemma peg_mem (i : Fin l) : peg a i ∈ c.points := ⟨_, c.terminals (a i).prop, rfl⟩

/-- Mask out the pins close to z. -/
def mask (z : Pt V.P) : Set (Fin l) :=
  {i | c.r ≤ dist z (peg a i)}

lemma mask_all (hv : v ∈ c.poles) : mask a v = Set.univ :=
  Set.eq_univ_of_forall fun i => far hv (peg_mem a i)

abbrev pegs (δ : PosReal) (l : ℕ) := (jet δ).copies l

open Classical in
def column (s : Set (Fin l)) (m : ℕ) (i : Fin l) (j : ℕ) :=
  if i ∈ s then c.pin.pickup (star c) (peg a i) m j
  else fun _ => 0

def choir (s : Set (Fin l)) : V.Concert (pegs δ l) (jet δ) where
  score k := {
    n := order δ k
    c := (star c).z
    col := fun i => column a s (order δ k) i.1 (Fin.val i.2)
    row := fun j => (Fin.rev j).val
    weight := fun _ => 1
    W := 1
    M := cap c (order δ k)
  }

def hall (s : Set (Fin l)) :=
  {z | s ⊆ mask a z}

def band (r : ℝ) (s : Set (Fin l)) :=
  ((choir δ a s).play c.pin (hall a s) r).transpose

lemma band_row (s : Set (Fin l)) (i : Fin l) (hi : i ∈ s) (z : Pt V.P)
    (k : ℕ) (j y : (jet δ).idx k) :
    (band δ a r s).entry z k (i, j) y = probe c δ z (peg a i) k j y := by
  change c.pin.jet _ _ _ (column a s _ i _) _ * 1 = _
  rw [mul_one, column, ite_eq_left hi]
  rfl

variable {δ}

lemma choir_ok (s : Set (Fin l)) (h : Light c δ r) {W : Region p}
    (sub : W ⊆ U) (sep : ∀ z, pt z ∈ W → s ⊆ mask a (V.focus z)) :
    (choir δ a s).OK c.pin (hall a s) r W := by
  refine ⟨h.nonneg, sub.trans c.sub, sep _, ?_, ?_, ?_⟩
  · intro z hz y hd i hi
    exact far_guard c (peg a i) (hz hi) hd
  · filter_upwards [fields c, eventually_all.mpr
        (fun i => stages_over (good_point (peg_mem a i)))] with E e pa k
    refine ⟨(star c).norm_z, e.2.1, fun _ => norm_one.le,
      fun _ => E.one_mem, ?_⟩
    rintro ⟨i, j⟩
    change Control _ (cap c (order δ k)) _ (column a s _ i _)
    unfold column
    split
    · rename_i hi
      exact (Pin.pickup_control e.1 e.2 c.small (pa i) ..).mono
        (fun z hz => hz hi) le_rfl
    · refine Control.const E.zero_mem ?_
      have := r_pos c
      have := c.pin.R_pos
      rw [norm_zero]
      unfold cap
      positivity
  · filter_upwards [h.cost] with k hk
    change _ * 1 ≤ _
    rwa [mul_one]

variable {α : Type} {u : Ground p → α}

lemma star_sep (m : c.Margin u) (i) : c.r ≤ dist (star c) (peg a i) := by
  have f := m _ (a i).prop _ (c.domain c.center.1)
  rw [cn_pt] at f
  rcases f with d | d
  · exact d.self_of_nhds
  · exact (d.self_of_nhds.1 (Set.mem_insert ..)).elim

lemma choose_mask (m : c.Margin u) (op : IsOpen U) (y) (hy : y ∈ U) :
    ∃ W s, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧ (∀ z, pt z ∈ W → s ⊆ mask a (V.focus z)) ∧
      (∀ z, pt z ∈ W → ∀ i, u z ≠ u (a i) → i ∈ s) := by
  let s := {i | ∀ᶠ z in y.cn, i ∈ mask a (V.focus z)}
  have e : ∀ᶠ z in y.cn, ∀ i,
      (i ∈ s → i ∈ mask a (V.focus z)) ∧ (u z ≠ u (a i) → i ∈ s) := by
    rw [eventually_all]
    intro i
    by_cases h : i ∈ s
    · exact Eventually.mono h fun z hz => ⟨fun _ => hz, fun _ => h⟩
    filter_upwards [(m _ (a i).prop _ hy).resolve_left h] with z hz
    exact ⟨fun k => (h k).elim, fun k => (k hz.2).elim⟩
  obtain ⟨V₀, h₀, e⟩ := e
  obtain ⟨W, w, o, i⟩ := mem_nhds_iff.mp (inter_mem h₀ (op.mem_nhds hy))
  exact ⟨W, s, o, i, w.trans Set.inter_subset_right,
    fun z hz j => (@e z (w hz).1 j).1,
    fun z hz j => (@e z (w hz).1 j).2⟩

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
