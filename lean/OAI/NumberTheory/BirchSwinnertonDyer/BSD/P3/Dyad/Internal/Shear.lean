module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Germ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

open RAb.Part

namespace Profile

variable {X : Ban ℝ P} (B C : Profile X)

def gap (t : ℝ) : ℝ≥0∞ := h (B 0) (C t)

theorem gap_anti : Antitone (B.gap C) := fun _ _ le => h_anti_right _ (C.mono le)

theorem h_eq_gap (s t) : h (B s) (C t) = B.gap C (t-s) := by
  have w (a b r) : h (B (a+r)) (C (b+r)) ≤ h (B a) (C b) := by
    rw [← B.scale,← C.scale]
    exact h_image_le ..
  unfold gap
  exact le_antisymm (by simpa using w 0 (t-s) s)
    (by simpa [sub_eq_add_neg] using w s t (-s))

variable {s t c m : ℝ}

/-- Pay for C with a slack in B. -/
theorem shear1 (hm : m ≤ s) :
    h (B s) (C t + B m) + B.gap C (t-m) ≤ B.gap C (t-(s+1)) := by
  have hs : B s + B m ≤ B (s+1) :=
    le_trans (add_le_add le_rfl (B.mono hm)) (B.plus_self s)
  rw [← h_eq_gap, ← h_eq_gap]
  refine le_trans ?_ (h_mono_left hs _)
  simpa only [sub_eq_add_neg,B.symm] using h_shear (B s) (B m) (C t)

/-- Under a C constraint, can pay with no slack. -/
theorem shear2 (ht : t ≤ c) (hm : s ≤ m) :
    h (B s ⊓ C c) (C t) + B.gap C (c+1-m) ≤ B.gap C (t-(m+1)) := by
  have a : B m + (B s ⊓ C c) ≤ B (m+1) :=
    le_trans (add_le_add le_rfl (inf_le_left.trans (B.mono hm))) (B.plus_self m)
  have b : C t - (B s ⊓ C c) ≤ C (c+1) := by
    rw [sub_eq_add_neg]
    exact le_trans (add_le_add (C.mono ht) ((neg_mono inf_le_right).trans (C.symm c).le))
      (C.plus_self c)
  rw [add_comm,← h_eq_gap,← h_eq_gap]
  exact le_trans (add_le_add (h_anti_right _ b) le_rfl)
    ((h_shear ..).trans (h_mono_left a _))

end Profile

variable {X Y Z : Obj G P}

namespace Region

/-- Tight comparison: uniformly decaying gap, nonincreasing
down each row. -/
structure Tracks (R S : Region X) : Prop where
  decay : ∀ ε > 0, ∃ t, ∀ i, (R i).gap (S i) t ≤ ε
  anti : ∀ r, Antitone (fun n => (R ⟨r,n⟩).gap (S ⟨r,n⟩))

variable {R S : Region X} {x : Pre X} {a b c : ℝ}

theorem tracks_const (u : ℕ → ℝ → ℝ≥0∞) (h : ∀ ε > 0, ∃ t, ∀ r, u r t ≤ ε)
    (he : ∀ i, u i.row = (R i).gap (S i)) : R.Tracks S := by
  constructor
  · simp only [← he]; exact fun ε he => (h ε he).imp fun _ k i => k _
  · simp [← he,antitone_const]

private theorem drop (h : R.Tracks S) {f : G.I → ℝ≥0∞} {w : ℝ}
    (hab : a < b)
    (he : ∀ i, f i + (R i).gap (S i) (w*i.T+1) ≤
      (R i).gap (S i) (b*i.T-(a*i.T + 1))) : Grid.Small f := by
  obtain ⟨c,hc,cl⟩ := exists_between (sub_pos.mpr hab)
  refine Grid.small_of_band_drop _ (fun i => (R i).gap_anti _) h.anti h.decay (b := w+1) hc ?_
  filter_upwards [G.big_gap cl 1] with i hi
  exact le_trans (add_le_add le_rfl ((R i).gap_anti _ (by linarith [i.one_le_T])))
    ((he i).trans ((R i).gap_anti _ (by linarith)))

private theorem inclusion1 (h : R.Tracks S) (hab : a < b) (hc : c ≤ a) :
    (R.ball a).body ⊆ (S.ball b + R.ball c).body := by
  refine Pack.body_subset.mpr (drop (w := b-c) h hab fun i => ?_)
  rw [sub_mul]
  exact le_trans (add_le_add le_rfl ((R i).gap_anti _ (le_add_of_nonneg_right zero_le_one)))
    ((R i).shear1 (S i) (mul_le_mul_of_nonneg_right hc i.T_pos.le))

private theorem inclusion2 (h : R.Tracks S) (hab : a < b) (hc : b ≤ c) :
    (R.ball a ⊓ S.ball c).body ⊆ (S.ball b).body := by
  refine Pack.body_subset.mpr (drop (w := c-a) h hab fun i => ?_)
  rw [show (c-a)*i.T+1 = c*i.T+1-a*i.T by ring]
  exact (R i).shear2 (S i) (mul_le_mul_of_nonneg_right hc i.T_pos.le) le_rfl

/-- Every level element is in the corresponding level of S modulo a
tininess error measured in R. -/
theorem Tracks.approx (h : R.Tracks S) (hx : R.Level a x) :
    ∃ y, R.Tiny (x-y) ∧ S.Level a y := by
  obtain ⟨b,hb,hx⟩ := hx
  obtain ⟨c,hc,ca⟩ := exists_between hb
  obtain ⟨k,hk,m⟩ := Pack.diagonal (fun n => inclusion1 h hc (min_le_left b (-n)) hx)
  let s (i : G.I) := min b (-(k i : ℝ))*i.T
  have hs : Micro s := by
    intro d
    filter_upwards [micro_nat hk d] with i hi
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) i.T_pos.le) hi
  change x ∈ (S.ball c + R.pack s).body at m
  rw [Pack.add_body] at m
  obtain ⟨y,hy,z,hz,e⟩ := m
  rw [← e]
  exact ⟨y,by simpa using tiny_micro hs hz, c,ca,hy⟩

theorem Tracks.level (h : R.Tracks S) (hx : R.Level a x) (hb : S.Bdd x) :
    S.Level a x := by
  obtain ⟨b,ba,hx⟩ := hx
  obtain ⟨c,hb⟩ := hb
  obtain ⟨d,bd,da⟩ := exists_between ba
  refine ⟨d,da,inclusion2 h bd (le_max_left d c) ?_⟩
  rw [Pack.inf_body]
  exact ⟨hx, (hb.mono (le_max_right ..)).mem⟩

theorem Tracks.tiny (h : R.Tracks S) (hx : R.Tiny x) (hb : S.Bdd x) : S.Tiny x :=
  fun a => h.level (hx a) hb

/-- With one column per row, levels transfer with no correction. -/
theorem Tracks.level_sparse [G.Sparse] (h : R.Tracks S) (hx : R.Level a x) :
    S.Level a x := by
  obtain ⟨b,hb,hx⟩ := hx
  obtain ⟨c,bc,ca⟩ := exists_between hb
  have incl : (R.ball b).body ⊆ (S.ball c).body := by
    rw [Pack.body_subset,G.small_sparse]
    refine tendsto_order.mpr ⟨fun _ hn => (not_lt_bot hn).elim,fun ε he => ?_⟩
    obtain ⟨δ,hd,de⟩ := exists_between he
    obtain ⟨t,ht⟩ := h.decay δ hd
    filter_upwards [G.eventually_sparse.mp (G.big_gap bc t)] with r hr
    rw [ball_apply,ball_apply,Profile.h_eq_gap]
    exact (Profile.gap_anti _ _ (le_sub_iff_add_le'.mpr hr)).trans_lt ((ht _).trans_lt de)
  exact ⟨c,ca,incl hx⟩

end Region

/-! ## Graphs and exactness -/

namespace Raw

def Tight (p : Raw X Y) : Prop := X.std.Tracks (Y.std.pull p)

theorem Tight.graph {p : Raw X Y} (h : p.Tight) : Graph p p.germ :=
  graph_of p
    (fun _ _ hx => let ⟨_,k,l⟩ := Region.Tracks.approx h hx; ⟨_,k,Region.pull_level.mp l⟩)
    (fun _ t b => Region.pull_tiny.mp (Region.Tracks.tiny h t (Region.pull_bdd.mpr b)))

theorem Tight.direct [G.Sparse] {p : Raw X Y} (h : p.Tight) : Direct p p.germ :=
  Preserves.direct (fun _ _ hx => Region.pull_level.mp (Region.Tracks.level_sparse h hx))

/-- Filling estimate: unit cycles in Y, compared against output
of the first map from the ball. -/
def Fills (p : Raw X Y) (q : Raw Y Z) : Prop :=
  (Y.std ⊓ Region.pull ⊥ q).Tracks (X.std.push p)

variable {p : Raw X Y} {q : Raw Y Z}

/-- A tiny output on a bounded input lifts tiny. -/
theorem Fills.correction (h : Fills p q) (e : p.comp q = 0)
    {x : Pre X} (b : X.std.Bdd x) (t : Y.std.Tiny (p.run x)) :
    ∃ z, X.std.Tiny z ∧ p.run z = p.run x := by
  rw [← Region.push_tiny]
  apply Region.Tracks.tiny h
  · simp [t, ← comp_run, e]
  · obtain ⟨a,hx⟩ := b
    exact ⟨a,Region.push_level.mpr ⟨x,hx,rfl⟩⟩

theorem Fills.cycle_rep (h : Fills p q) (e : p.comp q = 0)
    {f} (hf : Graph p f) {ξ} (eq : f ξ = 0) :
    ∃ x, Rep x ξ ∧ p.run x = 0 := by
  obtain ⟨x,r,s⟩ := hf.lift ξ
  rw [eq] at s
  obtain ⟨z,t,hz⟩ := h.correction e r.bdd s.tiny
  exact ⟨x-z, r.of_sub (by simpa), by rw [map_sub,hz,sub_self]⟩

/-- Cycles in the germ complex fill, at the same level.
Use the next stage filling estimate to first get an exact cycle representative. -/
theorem Fills.lift {W : Obj G P} {r : Raw Z W}
    (h : Fills p q) (k : Fills q r) (e : q.comp r = 0)
    {f g} (hf : Graph p f) (hg : Graph q g)
    {η} (eq : g η = 0) {a} (ha : Level a η) :
    ∃ ξ, Level a ξ ∧ f ξ = η := by
  obtain ⟨y,t,c⟩ := k.cycle_rep e hg eq
  obtain ⟨y',u,v⟩ := Region.Tracks.approx h (a := a) (x := y) (by simp [t.level.mp ha,c])
  obtain ⟨x,b,rfl⟩ := Region.push_level.mp v
  have s := t.of_sub (Region.inf_tiny.mp u).1
  obtain ⟨ξ,p⟩ := b.bdd.rep
  exact ⟨ξ,p.level.mpr b,(hf.rep p s.bdd).unique s⟩

end Raw

/-! ## Strict inclusions -/

namespace Raw

def Strict (j : Raw Z Y) : Prop :=
  ∀ a z, Y.std.Level a (j.run z) ↔ Z.std.Level a z

variable {j : Raw Z Y}

theorem Strict.preserves (hj : j.Strict) : Preserves j.run :=
  fun _ _ => (hj _ _).mpr

theorem Strict.direct (hj : j.Strict) : Direct j j.germ := hj.preserves.direct

theorem Strict.reflects (hj : j.Strict) : Reflects j.germ := by
  intro a ζ h
  obtain ⟨z,t⟩ := exists_rep ζ
  exact t.level.mpr ((hj _ _).mp ((hj.direct t).level.mp h))

theorem Strict.bdd_iff (hj : j.Strict) (z) :
    Y.std.Bdd (j.run z) ↔ Z.std.Bdd z :=
  exists_congr fun _ => hj _ _

theorem Strict.rep_of_image (hj : j.Strict) {z η} (h : Rep (j.run z) η) :
    ∃ ζ, Rep z ζ ∧ j.germ ζ = η := by
  obtain ⟨ζ,t⟩ := ((hj.bdd_iff _).mp h.bdd).rep
  exact ⟨ζ,t,(hj.direct t).unique h⟩

end Raw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
