module
public import OAI.NumberTheory.BSD.C04.G.S.Match
public import OAI.NumberTheory.BSD.C04.G.B.Geometry

/-!
# Realizing the native rectangles

Positive axes cut down the rectangle by prefixes in the address coordinates.
Reverse steps use the fallback label, and complementary depths.
The boundary is that part covered by using a low cell end in at least
one of the coordinates. We define it recursively, retaining from each
previous boundary the part seen in the new rectangle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search.Match

open ShaFiniteness HeckeWeil.AR Round RankCircuits RankCircuits.EC

variable {E : Geo} {b : GRW} {C : ℝ} {r : Round b} {g : Game E b C}

def first (a : r.Addr) : r.Req 0 :=
  ((a 0).prior.elim 0 Prod.snd, (a 0).cell)

def tags (a : r.Addr) : TagsPos r := fun i =>
  (a i.succ).prior.map Prod.snd

lemma first_congr {a a' : r.Addr} {k} (e : a.Agree a' (k+1)) : first a = first a' := by
  simp [first, e 0 (by simp)]

section
variable (i : Fin b.g) (p : r.Step i.succ)

def lo := p.prior.elim (b.R - (r.age i.succ).hi p.cell.age)
  (fun _ => (r.age i.succ).lo p.cell.age)
def hi := p.prior.elim (b.R - (r.age i.succ).lo p.cell.age)
  (fun _ => (r.age i.succ).hi p.cell.age)

lemma ends :
    0 ≤ lo i p ∧ lo i p ≤ hi i p ∧ hi i p ≤ b.R ∧
      hi i p - lo i p = (r.age i.succ).len p.cell.age := by
  have ln := r.age_lo_nonneg i.succ p.cell.age
  have hl := ((r.age i.succ).lo_lt_hi p.cell.age).le
  have hr := hi_le_R r i.succ p.cell.age
  unfold hi lo Partition.len
  cases p.prior
  · exact ⟨sub_nonneg.mpr hr, sub_le_sub le_rfl hl, sub_le_self _ ln, by simp⟩
  · exact ⟨ln, hl, hr, rfl⟩
end

variable (m : Match g) (a : g.r.Addr)

def highRay (i : Fin b.g) := m.ray (first a) i (tags a i) (hi i (a i.succ))
def lowRay (i : Fin b.g) := m.ray (first a) i (tags a i) (lo i (a i.succ))

/-- Rectangle and boundary. -/
def stage : ℕ → g.A.L × g.A.L
  | 0 => (⊤, ⊥)
  | 1 => (m.whole (first a), m.fringe (first a))
  | k+2 =>
    let (D, B) := stage (k+1)
    if h : k < b.g then
      let D' := D ⊓ m.highRay a ⟨k,h⟩
      (D', D' ⊓ (B ⊔ (D ⊓ m.lowRay a ⟨k,h⟩)))
    else (⊤, ⊥)

variable {a}

lemma stage_congr {a'} {k} (e : a.Agree a' k) : m.stage a k = m.stage a' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rw [stage, stage, first_congr e]
    | succ k =>
      rw [stage, stage, ih (fun j hj => e j (by omega))]
      dsimp only
      split
      · rename_i h
        simp only [highRay, lowRay, first_congr e, tags,
          e (Fin.succ ⟨k,h⟩) (by simp)]
      · rfl

def native : Native g.r g.A.L where
  D a k := (m.stage a k).1
  B a k := (m.stage a k).2
  piece a := Fin.cases m.whole fun i =>
    m.stockPiece (first a) i (m.stage a i.succ).1
  early a := Fin.cases (fun _ => ⊥) fun i c =>
    (m.stage a i.succ).1 ⊓ m.ray (first a) i none (b.R - (g.r.age i.succ).hi c.age)

variable (a)

lemma D_zero : m.native.D a 0 = ⊤ := rfl
lemma B_zero : m.native.B a 0 = ⊥ := rfl
lemma D_one : m.native.D a 1 = m.whole (first a) := rfl
lemma B_one : m.native.B a 1 = m.fringe (first a) := rfl

lemma D_step (i : Fin b.g) :
    m.native.D a (i.succ.val+1) = m.native.D a i.succ ⊓ m.highRay a i := by
  change (m.stage a (i.val+2)).1 = _
  rw [stage]
  dsimp only
  rw [dite_eq_left i.isLt]
  rfl
lemma B_step (i : Fin b.g) :
    m.native.B a (i.succ.val+1) =
      m.native.D a (i.succ.val+1) ⊓
        (m.native.B a i.succ ⊔ (m.native.D a i.succ ⊓ m.lowRay a i)) := by
  rw [D_step]
  change (m.stage a (i.val+2)).2 = _
  rw [stage]
  dsimp only
  rw [dite_eq_left i.isLt]
  rfl

lemma piece_zero : m.native.piece a 0 = m.whole := rfl
lemma piece_step (i : Fin b.g) :
    m.native.piece a i.succ = m.stockPiece (first a) i (m.native.D a i.succ) := rfl

lemma early_step (i : Fin b.g) (c) :
    m.native.early a i.succ c = m.native.D a i.succ ⊓
      m.ray (first a) i none (b.R - (g.r.age i.succ).hi c.age) := rfl

lemma boundary (k : ℕ) : m.native.B a k ≤ m.native.D a k := by
  match k with
  | 0 => rw [B_zero]; exact bot_le
  | 1 => rw [B_one, D_one]; exact m.stem_le ..
  | k+2 =>
    change (m.stage a (k+2)).2 ≤ (m.stage a (k+2)).1
    rw [stage]
    dsimp only
    split
    · exact inf_le_left
    · exact bot_le

lemma nested (i : Fin b.D) : m.native.D a (i.val+1) ≤ m.native.D a i := by
  cases i using Fin.cases with
  | zero => rw [Fin.val_zero, D_zero]; exact le_top
  | succ i => rw [D_step]; exact inf_le_left

lemma built (i : Fin b.g) {k : ℕ} (hk : k ≤ i.val) :
    m.Built (first a) (tags a) i (m.native.D a (k+1)) ∧
    m.Built (first a) (tags a) i (m.native.B a (k+1)) := by
  induction k with
  | zero => rw [D_one, B_one]; exact ⟨.whole, .fringe⟩
  | succ k ih =>
    let j : Fin b.g := ⟨k, by omega⟩
    have ne : j ≠ i := ne_of_lt (Fin.mk_lt_of_lt_val hk)
    obtain ⟨D, B⟩ := ih (by omega)
    rw [show k+1 = j.succ.val from rfl, B_step, D_step]
    exact ⟨D.inf (.ray j ne _), (D.inf (.ray j ne _)).inf (B.sup (D.inf (.ray j ne _)))⟩

lemma width_zero : m.native.width a 0 = 1 := by
  simp [Native.width, D_zero, B_zero, g.lift.rank_left]

lemma width_step (i : Fin b.D) :
    m.native.width a (i.val+1) = g.r.mass i (a i).cell * m.native.width a i := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.val_zero, width_zero, mul_one, Native.width, D_one, B_one, fringe_width]
    rfl
  | succ i =>
    obtain ⟨D, B⟩ := m.built a i le_rfl
    obtain ⟨ln, lh, hr, e⟩ := ends i (a i.succ)
    rw [Native.width, B_step, ← gap_eq, D_step, mass_succ, ← e]
    exact D.gain B (m.boundary ..) _ ln lh hr

lemma front_len (i : Fin b.D) {s : g.r.Stock i} (hs : s.Valid) :
    len (m.native.front a i s) = len (m.native.B a i) + s.mass * m.native.width a i := by
  cases i using Fin.cases with
  | zero =>
    rw [Native.front, Fin.val_zero, width_zero, B_zero, piece_zero, bot_sup_eq, m.whole_stock hs]
    simp
  | succ i =>
    obtain ⟨D, B⟩ := m.built a i le_rfl
    exact D.front_len B (m.boundary ..) hs

lemma forward (i : Fin b.D) {s l} (p : (a i).prior = some (s,l)) :
    m.native.D a (i.val+1) = m.native.piece a i (l,(a i).cell) := by
  cases i using Fin.cases with
  | zero => rw [Fin.val_zero, D_one, first, p, piece_zero]; rfl
  | succ i => rw [D_step, highRay, hi, tags, p, piece_step]; rfl

lemma forward_boundary (i : Fin b.D) {s l} (p : (a i).prior = some (s,l))
    (v : (a i).Valid) :
    m.native.B a (i.val+1) ≤ m.native.front a i s := by
  simp only [Step.Valid, p] at v
  cases i using Fin.cases with
  | zero =>
    rw [Fin.val_zero, B_one, first, p, Native.front, piece_zero]
    exact (m.fringe_le (l, (a 0).cell) v.2.2).trans le_sup_right
  | succ i =>
    rw [B_step, Native.front, piece_step]
    refine inf_le_of_right_le (sup_le_sup le_rfl ?_)
    rw [lowRay, lo, tags, p, Option.elim_some]
    rcases prior_cell (g.r.age_spec i.succ).first v.2.2 with e | ⟨c,hc,-,e⟩
    · rw [e, ray_zero, inf_bot_eq]; exact bot_le
    · rw [← e]; exact Finset.le_sup (f := m.stockPiece (first a) i _) hc

lemma reverse_boundary (i : Fin b.D) (ne : i ≠ 0) (p : (a i).prior = none) :
    m.native.D a (i.val+1) ⊓ (m.native.B a i ⊔ m.native.early a i (a i).cell) =
      m.native.B a (i.val+1) := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i => rw [B_step, lowRay, lo, tags, p, early_step]; rfl

lemma reverse_before (i : Fin b.D) (c : g.r.Cell i) (ne : i ≠ 0) (p : (a i).prior = none)
    (lt : c.age < (a i).cell.age) :
    m.native.early a i (a i).cell ⊔ m.native.D a (i.val+1) ≤ m.native.early a i c := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    rw [D_step, highRay, hi, tags, p, early_step, early_step]
    exact sup_le
      (inf_le_inf le_rfl (m.ray_mono _ _ _ (sub_le_sub le_rfl
        ((g.r.age i.succ).hi_strictMono lt).le)))
      (inf_le_inf le_rfl (m.ray_mono _ _ _ (sub_le_sub le_rfl
        ((g.r.age i.succ).hi_le_lo.mpr lt))))

variable {a}

lemma cong_D {a'} {k} (e : a.Agree a' k) : m.native.D a k = m.native.D a' k :=
  congrArg Prod.fst (m.stage_congr e)

lemma good : m.native.Good where
  total := g.lift.rank_left
  mass_pos := g.r.mass_pos
  cong_D := m.cong_D
  cong_B e := congrArg Prod.snd (m.stage_congr e)
  cong_piece {a a' i} e := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [piece_step, piece_step, m.cong_D e, first_congr (k := i.val) e]
  cong_early {a a' i} e := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      funext c
      rw [early_step, early_step, m.cong_D e, first_congr (k := i.val) e]
  D_zero := m.D_zero
  B_zero := m.B_zero
  boundary := m.boundary
  nested := m.nested
  width_step := m.width_step
  piece_le a i p := by
    cases i using Fin.cases with
    | zero => rw [Fin.val_zero, D_zero]; exact le_top
    | succ i => rw [piece_step]; exact inf_le_left
  front_len := m.front_len
  forward := m.forward
  forward_boundary := m.forward_boundary
  early_le a i c := by
    cases i using Fin.cases with
    | zero => rw [Fin.val_zero, D_zero]; exact le_top
    | succ i => rw [early_step]; exact inf_le_left
  reverse_boundary := m.reverse_boundary
  reverse_before := m.reverse_before

/-! ## Terminal facts -/

variable (a)

/-- Induction principle: the last rectangle is generated by intersecting
whole with high rays of the steps. -/
lemma terminal_induction (P : g.A.L → Prop)
    (start : P (m.whole (first a)))
    (step : ∀ D, P D → ∀ i, P (D ⊓ m.highRay a i)) :
    P (m.native.D a b.D) := by
  suffices ∀ k ≤ b.g, P (m.native.D a (k+1)) from this _ le_rfl
  intro k le
  induction k with
  | zero => rw [D_one]; exact start
  | succ k ih =>
    let i : Fin b.g := ⟨k, le⟩
    rw [show k+1 = i.succ.val from rfl, D_step]
    exact step _ (ih (by omega)) i

lemma terminal_le_whole : m.native.D a b.D ≤ m.whole (first a) :=
  m.terminal_induction a (· ≤ _) le_rfl (fun _ h _ => inf_le_left.trans h)

lemma terminal_ray (i : Fin b.g) :
    m.native.D a b.D ≤ m.highRay a i ∧
      m.native.D a b.D ⊓ m.lowRay a i ≤ m.native.B a b.D := by
  suffices ∀ k, i.val + 1 ≤ k → k ≤ b.g →
      m.native.D a (k+1) ≤ m.highRay a i ∧
        m.native.D a (k+1) ⊓ m.lowRay a i ≤ m.native.B a (k+1) from this _ i.isLt le_rfl
  intro k le
  induction k, le using Nat.le_induction with
  | base =>
    intro _
    rw [show i.val+1 = i.succ.val from rfl, B_step, D_step]
    exact ⟨inf_le_right, le_inf inf_le_left ((inf_le_inf inf_le_left le_rfl).trans le_sup_right)⟩
  | succ k _ ih =>
    intro hk
    let j : Fin b.g := ⟨k, hk⟩
    obtain ⟨h,l⟩ := ih (by omega)
    rw [show k+1 = j.succ.val from rfl, B_step, D_step]
    exact ⟨inf_le_left.trans h,
      le_inf inf_le_left ((inf_le_inf inf_le_left le_rfl).trans (l.trans le_sup_left))⟩

/-- Target rectangle, allowing some axes still unrestricted. -/
def mask (p : r.Addr) (s : Finset (Fin b.g)) : LowerSet (Age (Fin b.g)) where
  carrier := {x | x.1 < (r.age 0).hi (p 0).cell.age ∧
    ∀ i ∈ s, x.2 i < (r.age i.succ).hi (p i.succ).cell.age}
  lower' := fun _ _ e h => ⟨lt_of_le_of_lt e.1 h.1,
    fun i hi => lt_of_le_of_lt (e.2 i) (h.2 i hi)⟩

variable (t : Tag g.r)

def patch (s : Finset (Fin b.g)) :=
  (m.chart (first a) (m.trial t).P).cut (mask a s)

def targetRay (i : Fin b.g) :=
  (m.chart (first a) (m.trial t).P).cut
    (Age.yPrefix i ((g.r.age i.succ).hi (a i.succ).cell.age))

lemma patch_empty : m.patch a t ∅ = m.whole (first a) := by
  have e : mask a ∅ = Age.uPrefix ((g.r.age 0).hi (first a).2.age) := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
  rw [patch, e, ← m.stem_eq _ (m.trial_ok t), stem_full]

lemma patch_insert (s) (i) :
    m.patch a t (insert i s) = m.patch a t s ⊓ m.targetRay a t i := by
  have e : mask a (insert i s) =
      mask a s ⊓ Age.yPrefix i ((g.r.age i.succ).hi (a i.succ).cell.age) := by
    ext x
    constructor
    · intro h
      exact ⟨⟨h.1, fun j hj => h.2 j (Finset.mem_insert_of_mem hj)⟩, h.2 i (by simp)⟩
    · rintro ⟨h, h'⟩
      refine ⟨h.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h'
      · exact h.2 j hj
  rw [patch, e, DownRep.cut_inf]
  rfl

lemma first_label (ha : a.Valid) (ht : a.Tracks t.1) : (first a).1 = t.1 0 := by
  match p : (a 0).prior with
  | none => have := ha 0; simp [Step.Valid, p] at this
  | some (s,l) => rw [first, p]; exact ht 0 s l p

lemma target_forward (ht : a.Tracks t.1) (i : Fin b.g) {s l}
    (p : (a i.succ).prior = some (s,l)) :
    m.native.D a b.D ≤ m.targetRay a t i := by
  apply (m.terminal_ray a i).1.trans_eq
  rw [highRay, tags, hi, p, ht _ _ _ p]
  exact m.ray_eq _ (m.trial_ok t) rfl _

lemma target_reverse (geom : g.Geometry) (i : Fin b.g)
    (p : (a i.succ).prior = none) (s : Finset (Fin b.g)) :
    SplitAlong (m.lowRay a i) (m.targetRay a t i)
      (m.native.D a b.D ⊓ m.patch a t s) := by
  have hn : m.line i (tags a i) i ≠ (m.trial t).P i := by
    rw [tags, p]
    exact (m.pt_ne i _).symm
  have split : YSplit g (m.box (first a)) g.sel (m.line i (tags a i)) (m.trial t).P i
      (m.lowRay a i) (m.targetRay a t i) :=
    geom.ySplit (m.box_ok _) g.sel_ok (m.line_ok _ _) (m.trial_ok t) hn
      (ends i _).1 (g.r.age_hi_pos ..).le (by rw [lo, p]; simp)
  have full : SplitAlong (m.lowRay a i) (m.targetRay a t i) (m.whole (first a)) := by
    rw [← m.stem_full]
    exact split.uPrefix (fallback_ok g) _
  refine SplitAlong.inf ?_ ?_ split.disjoint
  · refine m.terminal_induction a _ full (fun _ h j => SplitAlong.inf h ?_ split.disjoint)
    exact split.yPrefix (m.line_ok _ _) j (by rintro rfl; exact Or.inl rfl) _
  · induction s using Finset.induction with
    | empty => rw [patch_empty]; exact full
    | insert j s _ ih =>
      rw [patch_insert]
      exact ih.inf (split.yPrefix (m.trial_ok t) j (fun _ => Or.inr rfl) _) split.disjoint

/-- Terminal patch for compatible targets. The actual axes, even at reverse
steps, suffice to cover the rectangle modulo its boundary. -/
lemma terminal (geom : g.Geometry) (ht : a.Tracks t.1) :
    m.native.D a b.D ≤ m.native.B a b.D ⊔ m.patch a t Finset.univ := by
  suffices ∀ s, m.native.D a b.D ≤
      m.native.B a b.D ⊔ (m.native.D a b.D ⊓ m.patch a t s) from
    (this _).trans (sup_le_sup le_rfl inf_le_right)
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [patch_empty, inf_eq_left.mpr (m.terminal_le_whole a)]
    exact le_sup_right
  | insert i s _ ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    rw [patch_insert, ← inf_assoc]
    match p : (a i.succ).prior with
    | some (s', l) =>
      rw [inf_eq_left.mpr (inf_le_left.trans (m.target_forward a t ht i p))]
      exact le_sup_right
    | none =>
      refine (m.target_reverse a t geom i p s).ge.trans (sup_le_sup ?_ le_rfl)
      exact (inf_le_inf inf_le_left le_rfl).trans (m.terminal_ray a i).2

end OAI.NumberTheory.BSD.C04.G.Search.Match
