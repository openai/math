module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grid


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat MeasureTheory

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

namespace Score

variable {f g h : Score L} {u v : Score K}



variable {c : ENNReal}

lemma midpoint_dist
    (fg : f.pair g = c • u.pair v)
    (fh : f.pair h = c • u.pair (u+v)) :
    f.d₂ (h.scale (1/2)) ^ 2 = (1/4) * f.d₂ g ^ 2 := by
  have ref : u.pair (u+v) = (u.pair v).map (fun z => (z.1,z.1+z.2)) :=
    Grid.fst.pair (Grid.fst.add Grid.snd)
  rw [ref, ← Measure.map_smul c (by fun_prop), ← fg] at fh
  rw [d₂_comm, d₂_sq, pair_scale _ _ (by norm_num), ← pair_swap f h, fh, d₂_sq,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  congr 1; funext z
  dsimp; ring


/-- Sum recognition by the three pair laws. -/
public theorem recognize_add (hf : f.L2) (hg : g.L2) (hh : h.L2)
    (fg : f.pair g = c • u.pair v)
    (fh : f.pair h = c • u.pair (u+v))
    (gh : g.pair h = c • v.pair (u+v)) : f + g = h := by
  have gf : g.pair f = c • v.pair u := by
    rw [← pair_swap, fg, Measure.map_smul c (by fun_prop), pair_swap]
  rw [add_comm] at gh
  have curvature := cat hf hg (hh.scale (1/2)) (t := 1/2) (by constructor <;> norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← scale_add,
    midpoint_dist fg fh, midpoint_dist gf gh, g.d₂_comm f] at curvature
  have e := (d₂_eq_zero ((hf.add hg).scale (1/2)) (hh.scale (1/2))).mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith only [curvature]) (sq_nonneg _)))
  ext t
  have := congrArg (fun s => s.level (t*(1/2))) e
  simpa only [level_scale _ (by norm_num : (0:ℝ) < 1/2), mul_div_cancel_right₀ _
    (by norm_num : (1:ℝ)/2 ≠ 0)] using this


public theorem pair_of_tails {r : ℝ} (hr : 0 ≤ r)
    (eq : ∀ x y, size (f.level x ⊓ g.level y) = r * size (u.level x ⊓ v.level y)) :
    f.pair g = ENNReal.ofReal r • u.pair v := by
  have : IsFiniteMeasure (ENNReal.ofReal r • u.pair v) :=
    ⟨by simp; exact ENNReal.mul_lt_top (by simp) (measure_lt_top ..)⟩
  refine ext_real_rect fun x y => ?_
  rw [pair_rect, eq, ← pair_rect]
  simp [measureReal_def, ENNReal.toReal_ofReal hr]

end Score


namespace Recognition
open Score Filter

/-- Single-node test, comparing proposed levels with reference levels. -/
public structure Tests (r : ℝ) (a : ℝ → L) (u : Score K) : Prop where
  nn : 0 ≤ r
  total : size (⊤ : L) = r * size (⊤ : K)
  self x y : size (a x ⊓ a y) = r * size (u.level x ⊓ u.level y)
  bound : u.Bounded

@[expose] public def Pair (r : ℝ) (a : ℝ → L) (u : Score K) (b : ℝ → L) (v : Score K) :=
  ∀ x y, size (a x ⊓ b y) = r * size (u.level x ⊓ v.level y)

namespace Tests
variable {r : ℝ} {a b d : ℝ → L} {u v : Score K} {x y : ℝ}

section
omit [CompleteSpace L] [CompleteSpace K]

lemma single (h : Tests r a u) (x) :
    size (a x) = r * size (u.level x) := by simpa using h.self x x

lemma le (h : Tests r a u) (p : Pair r a u b v) (l : u.level x ≤ v.level y) :
    a x ≤ b y := by
  rw [← inf_eq_left]
  apply eq_of_le_of_size_le inf_le_left
  rw [p, h.single, inf_eq_left.mpr l]

lemma eq (h : Tests r a u) (k : Tests r b v) (p : Pair r a u b v)
    (l : u.level x = v.level y) : a x = b y :=
  eq_of_le_of_size_le (h.le p l.le) (by rw [k.single, h.single, l])

lemma anti (h : Tests r a u) : Antitone a :=
  fun _ _ l => h.le h.self (u.antitone l)


lemma top (h : Tests r a u) (e : u.level x = ⊤) : a x = ⊤ := by
  rw [← size_eq_size_top, h.single, h.total, e]

lemma bot (h : Tests r a u) (e : u.level x = ⊥) : a x = ⊥ := by
  rw [← size_eq_zero, h.single, e, size_bot, mul_zero]

lemma full (h : Tests r a u) : ∃ t, a t = ⊤ := by
  obtain ⟨t, _, l, _⟩ := h.bound
  exact ⟨t,h.top ((const_le_iff _).mp l)⟩

lemma empty (h : Tests r a u) : ∃ t, a t = ⊥ := by
  obtain ⟨_,t,_,l⟩ := h.bound
  specialize l (t+1)
  rw [level_const, _root_.ite_eq_right (not_le.mpr (lt_add_one t))] at l
  exact ⟨_,h.bot (bot_unique l)⟩

end
section
omit [CompleteSpace L]
public lemma valid (h : Tests r a u) : Valid a where
  left t := by
    apply eq_of_le_of_size_le (le_iInf₂ fun b hb => h.anti hb.le)
    rw [h.single]
    apply ge_of_tendsto (((continuous_size.tendsto _).comp (u.tendsto_level_left t)).const_mul r)
    refine mem_of_superset self_mem_nhdsWithin fun x hx => ?_
    exact (size_mono (iInf₂_le x hx)).trans (h.single x).le
  exhaustive := by
    obtain ⟨t, e⟩ := h.full
    exact top_unique (e.ge.trans (le_iSup a t))
  separates := by
    obtain ⟨t, e⟩ := h.empty
    exact bot_unique ((iInf_le a t).trans e.le)


@[expose] public def flag (h : Tests r a u) := ofValid a h.valid

public lemma bounded (h : Tests r a u) : h.flag.Bounded := by
  obtain ⟨s, es⟩ := h.full
  obtain ⟨t, et⟩ := h.empty
  refine ⟨s,t,(const_le_iff _).mpr es,fun z => ?_⟩
  rw [level_const]
  split
  · exact le_top
  · exact (h.anti (lt_of_not_ge ‹_›).le).trans et.le

public lemma const {s} (h : Tests r d (Score.const (L:=K) s)) :
    h.flag = Score.const s := by
  ext z
  rw [level_const]
  split
  · exact h.top (by rw [level_const, _root_.ite_eq_left ‹_›])
  · exact h.bot (by rw [level_const, _root_.ite_eq_right ‹_›])

public lemma shift {s} (h : Tests r d (u.shift s)) (f : Tests r a u)
    (p : Pair r d (u.shift s) a u) : h.flag = f.flag.shift s := by
  ext z
  rw [level_shift]
  exact h.eq f p (level_shift ..)

public lemma scale {s} (h : Tests r d (u.scale s)) (f : Tests r a u)
    (p : Pair r d (u.scale s) a u) : h.flag = f.flag.scale s := by
  rcases lt_or_ge 0 s with l|l
  · ext z
    rw [level_scale _ l]
    exact h.eq f p (level_scale _ l _)
  · rw [scale_of_nonpos f.flag l, zero_eq]
    exact const (d := d) (r := r) (K := K) (by rwa [← zero_eq, ← scale_of_nonpos u l])


end

public lemma inf (h : Tests r d (u ⊓ v)) (f : Tests r a u) (g : Tests r b v)
    (p : Pair r a u b v)
    (l : Pair r d (u ⊓ v) a u) (k : Pair r d (u ⊓ v) b v) :
    h.flag = f.flag ⊓ g.flag := by
  ext z
  change d z = a z ⊓ b z
  apply eq_of_le_of_size_le (le_inf (h.le l inf_le_left) (h.le k inf_le_right))
  rw [p, h.single, level_inf]

public lemma add (h : Tests r d (u + v)) (f : Tests r a u) (g : Tests r b v)
    (p : Pair r a u b v)
    (l : Pair r a u d (u + v)) (k : Pair r b v d (u + v)) :
    h.flag = f.flag + g.flag :=
  (recognize_add f.bounded.l2 g.bounded.l2 h.bounded.l2
    (pair_of_tails (u:=u) (v:=v) h.nn p)
    (pair_of_tails h.nn l) (pair_of_tails h.nn k)).symm

end Tests


variable {ι : Type*} {u : ι → Score K} {r : ℝ} {a : Term ι → ℝ → L}

public theorem read (h : ∀ e, Tests r (a e) (e.eval u))
    (p : ∀ e f, Pair r (a e) (e.eval u) (a f) (f.eval u))
    {f : ι → Score L} (hf : ∀ i, (f i).level = a (.atom i))
    (e : Term ι) : e.eval f = (h e).flag := by
  induction e with
  | atom i => exact level_injective (hf i)
  | const => exact (Tests.const (h _)).symm
  | shift _ _ ih =>
    rw [Term.eval, ih]
    exact (Tests.shift (h _) (h _) (p _ _)).symm
  | scale _ _ ih =>
    rw [Term.eval, ih]
    exact (Tests.scale (h _) (h _) (p _ _)).symm
  | inf _ _ ih jh =>
    rw [Term.eval, ih, jh]
    exact (Tests.inf (h _) (h _) (h _) (p _ _) (p _ _) (p _ _)).symm
  | add _ _ ih jh =>
    rw [Term.eval, ih, jh]
    exact (Tests.add (h _) (h _) (h _) (p _ _) (p _ _) (p _ _)).symm

end Recognition
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
