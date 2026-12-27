module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Second
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt.Graded


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits SharedCat Tilt PCut Filter Topology

namespace Split

section
variable {L : LL} (Z : B L) (a : ℝ)

def lo (b : Bool) := if b then (⊥ : L) else Z.val.level a
def hi (b : Bool) := if b then Z.val.level a else (⊤ : L)

variable {Z a} (G : Mesh Z a) (b : Bool)

abbrev Idx := {i // G.side i = b}

lemma sum (f : G.Idx → ℝ) :
    ∑ i : Idx G b, f i.val = ∑ i with G.side i = b, f i := by
  exact (Finset.sum_subtype _ (by simp) f).symm

lemma telescope (f : L → ℝ) :
    ∑ i : Idx G b, (f (G.Q i.val) - f (G.P i.val)) =
      f (hi Z a b) - f (lo Z a b) := by
  rw [sum G b (fun i => f (G.Q i) - f (G.P i))]
  cases b
  · have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => G.side i = true)
      (fun i => f (G.Q i) - f (G.P i))
    unfold Mesh.Q Mesh.P at *
    rw [G.sum_above, G.sum_all] at h
    simp only [Bool.not_eq_true] at h
    simp only [lo, hi, Bool.false_eq_true, ↓reduceIte]
    linarith
  · exact G.sum_above _


lemma tess {H} (r : G.Refinement H) (f : G.Idx → L → ℝ) :
    ∑ j : Idx H b, (f (r.parent j.val) (H.Q j.val) - f (r.parent j.val) (H.P j.val)) =
      ∑ i : Idx G b, (f i.val (G.Q i.val) - f i.val (G.P i.val)) := by
  rw [sum H b (fun j => f (r.parent j) (H.Q j) - f (r.parent j) (H.P j)),
    sum G b (fun i => f i (G.Q i) - f i (G.P i))]
  simpa [Finset.sum_filter, r.side] using
    r.tess (fun i x => if G.side i = b then f i x else 0)

lemma le : lo Z a b ≤ hi Z a b := by
  cases b <;> simp [lo,hi]

lemma sub_lo (j : Idx G b) : lo Z a b ≤ G.P j.val := by
  cases b
  · exact Z.val.antitone (G.below _ j.property)
  · exact bot_le

lemma sub_hi (j : Idx G b) : G.Q j.val ≤ hi Z a b := by
  cases b
  · exact le_top
  · exact Z.val.antitone (G.above _ j.property)
end

variable {P : Blueprint.{0}}

section

variable {C : Type 1} [Category.{1} C] [Abelian C] [Length C] {X : C}
variable (M : Model P ℕ X) (i : Test P)

def rank (p q : Subobject X) := size (i.a.eval ((Piece.grade p q).act M))

/-- Bookkeeping integrating grading pieces of the recomputed kernel. -/
def potential (p q t : Subobject X) :=
  let g := Piece.grade p q
  size (copies i.I t ⊓ (g.pow i.I).up (i.a.eval (g.act M)))

lemma delta (p q : Subobject X) {u v : Subobject X} (uv : u ≤ v) :
    let g := Piece.grade p q
    let k := Piece.grade u v
    potential M i p q v - potential M i p q u =
      size ((k.pow i.I).down ((g.pow i.I).up (i.a.eval (g.act M)))) := by
  dsimp only
  rw [Piece.size_down,Piece.pow_hi,Piece.pow_lo,Piece.hi_grade,Piece.lo_grade uv]
  rfl

lemma delta_eq {p q : Subobject X} (pq : p ≤ q) :
    potential M i p q q - potential M i p q p = rank M i p q := by
  rw [delta _ _ _ _ pq, Piece.down_up]; rfl

lemma delta_le (hi : i.Kernel) {p q u v : Subobject X}
    (pu : p ≤ u) (uv : u ≤ v) (vq : v ≤ q) :
    potential M i p q v - potential M i p q u ≤ rank M i u v := by
  rw [delta _ _ _ _ uv]
  exact size_strictMono.monotone (Piece.further _ _ _
    (by rw [Piece.lo_grade (pu.trans (uv.trans vq)), Piece.lo_grade uv]; exact pu)
    (by rw [Piece.hi_grade,Piece.hi_grade]; exact vq) i.a hi)

variable [Length.Complete C]
variable {Z : B (LL.of (Subobject X))} {a : ℝ} (G : Mesh Z a) (b : Bool)

def total := ∑ j : Idx G b, rank M i (G.P j.val) (G.Q j.val)

lemma initial_le (hi : i.Kernel) :
    rank M i (lo Z a b) (Split.hi Z a b) ≤ total M i G b := by
  rw [← delta_eq M i (le b), ← telescope G b]
  exact Finset.sum_le_sum fun j _ => delta_le M i hi (sub_lo G b j)
    (G.fact j.val).out (sub_hi G b j)

lemma refine_le {H} (r : G.Refinement H) (hi : i.Kernel) :
    total M i G b ≤ total M i H b := by
  unfold total
  simp_rw [← delta_eq M i (G.fact _).out]
  rw [← tess G b r (fun j => potential M i (G.P j) (G.Q j))]
  exact Finset.sum_le_sum fun j _ => delta_le M i hi (r.lo j.val)
    (H.fact j.val).out (r.hi j.val)

lemma monotone (S : Scheme Z a) (hi : i.Kernel) :
    Monotone (fun k => total M i (S.G k) b) :=
  monotone_nat_of_le_succ fun k => refine_le M i _ b (S.step k) hi

end

variable {m : Pack.{1} P ℕ}
variable {Z : B (LL.of (Subobject m.X))} {a : ℝ} {s : Set ℕ} {e : ℕ ↪ ℕ}

/-- Model before taking the limit (one finite grading on one side). -/
structure March (e : ℕ ↪ ℕ) (G : Mesh Z a) (b : Bool) where
  p : Pack.{1} P ℕ
  valid : p.M.Valid
  exchange : p.M.Exchange
  mass : len p.X = size (hi Z a b) - size (lo Z a b)
  count (i : Test P) : size (i.a.eval p.M) = total (m.M.rename e) i G b
  trace (x : Term (ℕ × P.F)) :
    (x.eval p.M.flags).trace = G.w b (m.M.rename e).flags x


variable (h : m.M.Balanced) (d : Disjoint s (Set.range e))
variable (safe : ∀ t, (Family.canonical h).Safe s (Z.val.level t))

include d safe

lemma march (G : Mesh Z a) (b : Bool) : Nonempty (March e G b) := by
  let W (i) := Subobject.grade (G.P i : Subobject m.X) (G.Q i)
  let g (i) : Piece m.X (W i) := Piece.grade _ _
  have l (i) : (g i).lo = G.P i := Piece.lo_grade (G.fact i).out
  have r (i) : (g i).hi = G.Q i := Piece.hi_grade ..
  have good (i) : (g i).Good (Family.canonical h) s e :=
    ⟨h.toValid,d, by rw [l]; exact safe _, by rw [r]; exact safe _⟩

  let N (j : Idx G b) := (g j.val).nextM m.M e
  have v (j : Idx G b) : (N j).Valid := (good j.val).valid
  refine ⟨{
    p := ⟨_,_,Model.sum N⟩
    valid := Model.sum_valid (M:=N) v
    exchange := Model.sum_exchange (M:=N) (fun j => (good j.val).exchange)
    mass := ?_
    count := ?_
    trace := ?_
  }⟩
  · dsimp only
    rw [len_biproduct, ← telescope G b size]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(g j.val).len_eq, r,l]
  · exact fun i => Model.size_eval_sum N i.a
  · intro x
    dsimp only
    rw [Model.sum_trace v, Mesh.w, ← sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    let : Fact ((G.P j.val : Subobject m.X) ≤ G.Q j.val) := G.fact _
    exact (good j.val).trace (l j.val) (r j.val) x

/-- The final model on one side, with kernel bounds at *every* finite stage. -/
theorem limit (S : Scheme Z a)
    (hz : Readable m.M.flags Z.val) (b : Bool) :
    ∃ n, Reached (m.M.rename e) (Piece.grade (lo Z a b) (hi Z a b)) n ∧
      ∀ i : Test P, i.Kernel → ∀ k,
        total (m.M.rename e) i (S.G k) b ≤ size (i.a.eval n.M) := by
  let f (i : SeqIdx) := (march h d safe (S.G i.down) b).some
  have am : Approx tail (fun i => (f i).p) (fun _ => 1) (size (hi Z a b) - size (lo Z a b)) :=
    .of_valid (fun _ => zero_le_one)
      (fun i => (one_mul _).trans (f i).mass)
      (fun i => (f i).valid)
      (fun i => (f i).exchange)

  have bound (i : Test P) (hi : i.Kernel) (k) :
      total (m.M.rename e) i (S.G k) b ≤ size (i.a.eval am.M) := by
    apply ge_of_tendsto (am.eval_lim i.a)
    filter_upwards [tail_lim.eventually (eventually_ge_atTop k)] with j hj
    rw [one_mul, (f j).count i]
    exact monotone _ i b S hi hj
  refine ⟨am.pack, ⟨show am.M.Balanced from ⟨⟨am.valid, ?_⟩,am.exch⟩, ?_,
    fun i hi => (initial_le _ i _ b hi).trans (bound i hi 0)⟩, bound⟩
  · refine S.graded _ h.entropy hz (m.M.rename e).flags
      (fun k => ⟨.atom (e k.1, k.2),rfl⟩)
      (h.hasFlags.rename _).bounded b _
      am.valid.hasFlags.bounded tail_lim (fun x => ?_)
    exact (am.trace_lim x).congr (fun i => (one_mul _).trans ((f i).trace x))
  · rw [(Piece.grade _ _).len_eq, Piece.lo_grade (le b), Piece.hi_grade]
    exact am.mass_lim

theorem slices (ha : ContinuousAt Z.val.level a)
    (hz : Readable m.M.flags Z.val) (b : Bool) :
    Slice (m.M.rename e) (lo Z a b) (hi Z a b) := by
  obtain ⟨n,r,_⟩ := limit h d safe (scheme ha).some hz b
  exact ⟨n,r⟩

end Split


theorem purify {P : Blueprint.{0}} (h : (tables P).Nonempty) : PureModel P := by
  obtain ⟨r⟩ := master h
  apply r.sufficient
  intro e s d x hx a ha
  let Z : B (LL.of (Subobject r.m.X)) :=
    ⟨x.eval r.m.M.flags, x.bounded_eval r.balanced.hasFlags.bounded⟩
  have t := Split.slices r.balanced d (Z:=Z)
    (Family.Safe.term r.balanced.hasFlags x hx) ha ⟨x,rfl⟩
  exact ⟨t true, t false⟩


/-! ## Preserving the squares of the seed -/

variable {P : Blueprint.{0}} (s : Pack.{1} P ℕ)

/-- Add to the prescription every square holding in the seed
(at all placements — by exchangeability even one would suffice). -/
def pin : Blueprint.{0} := { P with
  sq := fun a b i j => ∀ f, Square (s.M.rename (Function.Embedding.toFun f) a)
    (s.M.rename f b) (s.M.rename f i) (s.M.rename f j) }

lemma pin_fraction (l : P.Label ℕ) : (pin s).fraction l = P.fraction l := by
  cases l <;> rfl

lemma pin_nonempty (h : s.M.Balanced) (len_one : len s.X = 1) :
    (tables (pin s)).Nonempty := by
  let t : Pack.{1} (pin s) ℕ := ⟨_, s.X, ⟨s.M⟩⟩
  have pos : 0 < len t.X := lt_of_lt_of_eq zero_lt_one len_one.symm
  obtain ⟨x,r⟩ := exists_represents t.M pos
  exact ⟨x, t, {
    lengths l := by rw [pin_fraction]; exact h.lengths l
    anti := h.anti
    square f _ _ _ _ sq := sq f
    spectator l _ _ a d := by rw [pin_fraction]; exact h.spectator l a d
    free := h.free
    entropy := h.entropy
    exchange := h.exchange }, pos, r⟩

/-- From the (exchangeable) seed to purification. -/
theorem pureModel (b : s.M.Balanced) (l : len s.X = 1) : PureModel P := by
  obtain ⟨t, g, m, e⟩ := purify (pin_nonempty s b l)
  exact ⟨⟨_, t.X, ⟨t.M⟩⟩, {
    lengths l := by rw [← pin_fraction s]; exact g.lengths l
    anti := g.anti
    square f _ _ _ _ sq := g.square f fun p => b.square p sq
    spectator l _ _ a d := by rw [← pin_fraction s]; exact g.spectator l a d
    free := g.free
    entropy := g.entropy
    exchange := g.exchange }, m, e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
