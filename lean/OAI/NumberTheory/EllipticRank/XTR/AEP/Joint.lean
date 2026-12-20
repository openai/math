module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Nesting

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- Common balanced refinement up to repairs. -/
@[internal] def Share (c d : Block E) (r : ℝˢ) : Prop :=
  ★[B:=aepBatch, q:=pad](Both B q r c d)

private abbrev Triple (E) := Block E ×ᵢ (Recoder E ×ᵢ Recoder E)

@[internal] private def Witness (c d : Block E) (r : ℝˢ) (t : Triple E) : Prop :=
  rate (isnd (ifst t)) ≤ r + 4/pad^2 ∧
  Subblock (pullback c (ifst (isnd t))) (ifst t) ∧
  Subblock (pullback d (isnd (isnd t))) (ifst t) ∧
  moved (ifst (isnd t)) ≤ hexp (-pad) ∧
  moved (isnd (isnd t)) ≤ hexp (-pad)

variable (h : Horn E V)

/-- Use refinement and repair stability to give `Below` from each to refinement. -/
private lemma jointly {c d : Block E} {r : ℝˢ}
    (x : Broad c) (y : Broad d) (b : Broad r)
    (m : topS.Mod r) (s : Share c d r) :
    ∃ u, Below h c u ∧ Below h d u ∧ gain u ≤ mass r := by
  have w : ∃ t, Witness c d r t := by
    standardize with s
    obtain ⟨u,p,g,n,k⟩ := s
    exact ⟨(u,p,g),n,k⟩
  obtain ⟨t,bt,f,a,l,k1,k2⟩ : ∃ t, Broad t ∧ Witness c d r t :=
    ⟨★(Classical.choose w), by brief, ★(Classical.choose_spec w)⟩
  refine ⟨ifst t, below_pull h x (by brief) (by brief) k1 a,
    below_pull h y (by brief) (by brief) k2 l, ?_⟩
  unfold gain; xrtrop +cash

/-- Positives pair nonnegatively (within description bounds):
refine with rate through precision bounded by sum of rates;
compare sum of rays to refinement ray. -/
lemma sun_pair_nonneg {c d : Block E} (x : Broad c) (y : Broad d) :
    0 ≤ (sun h c).pair (sun h d) := by
  -- As in OAI.NumberTheory.RankCircuits Leaf.Pairing pos_joint_bound.
  have s : Share c d (rate (isnd c) + rate (isnd d)) := by
    have k := ready E
    standardize with k; exact k.both c d
  obtain ⟨u,j,k,m⟩ := jointly h x y (by brief) (by trop) s
  have p := (sun h c).pair_superadd (sun h d) (sun h u)
  rw [j.sun_pair, k.sun_pair, sun_self,sun_self] at p
  have m' : gain u ≤ gain c + gain d := by
    apply m.trans
    unfold gain
    xrtrop +cash
  have sq := sq_nonneg ((sun h c + sun h d).d (sun h u))
  rw [(sun h c + sun h d).d_sq,(sun h c).norm_add_sq,
    ← (sun h c).pair_self, ← (sun h d).pair_self, ← (sun h u).pair_self,
    sun_self,sun_self,sun_self] at sq
  linarith only [m',p,sq]

variable {B C : Obj.{0}}

/-- Match of reading by code. -/
@[internal] def Plays (X : Source E ⟶ᵢ B) (c : Block E) : Prop :=
  ★[b:=aepBatch, q:=pad, f:=(inferInstance : HFinite (Source E)),
    n:=(inferInstance : Nonempty (Source E))]
    (letI := f; letI := n; Match b q X c)

variable {X : Source E ⟶ᵢ B} {Y : Source E ⟶ᵢ C} {c d : Block E}

lemma Plays.rate_bounds (cx : Plays X c) :
    rate (isnd c) ≤ hH X ∧ hH X ≤ rate (isnd c) + 4/pad := by
  standardize with cx
  exact ⟨cx.1.1,cx.2⟩

lemma Plays.rate_good (cx : Plays X c) :
    rate (isnd c) =ₐ[topS.v] hH X := by
  trop [cx.rate_bounds]

lemma Plays.gain (cx : Plays X c) : Quartz.gain c = mass (hH X) := by
  unfold Quartz.gain
  xrtrop +cash [cx.rate_good]

/-- Pairing relations for matches of nested readings. -/
lemma plays_below (f : hFactors X Y) (b : WideArrow Y)
    (cx : Plays X c) (dy : Plays Y d) (x : Broad c) (y : Broad d) :
    Below h c d := by
  have s : Share c d (hH Y) := by
    have r := ready E
    standardize with r f cx dy
    exact r.both_any (cx.1.mono f) dy.1
  obtain ⟨u,j,k,m⟩ := jointly h x y (by brief) (by trop) s
  obtain ⟨eq1,eq2⟩ := k.join (by rw [dy.gain]; exact m)
  constructor
  · rw [eq1]; exact j.sun_pair
  · rw [eq2]; exact j.moon_pair
  · rw [eq2]; exact j.cross
