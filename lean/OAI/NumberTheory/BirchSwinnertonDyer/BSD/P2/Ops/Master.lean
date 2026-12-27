module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Theater
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.OpsCover



@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

abbrev Eqs (ι : Type*) := Finset ι → Finset ι → Prop

def Satisfies {ι M : Type*} [AddCommMonoid M] (e : Eqs ι) (x : ι → M) : Prop :=
  ∀ s t, e s t → ∑ j ∈ s, x j = ∑ j ∈ t, x j

def Eqs.within {ι : Type*} (e : Eqs ι) (u : Finset ι) : Eqs ι :=
  fun s t => e s t ∧ s ⊆ u ∧ t ⊆ u

def Possible {ι M : Type*} [AddCommMonoid M] (p : ℝ → ι → M → Prop)
    (e : Eqs ι) (k : ι) : Prop :=
  ∀ u : Finset ι, k ∈ u → ∀ δ, 0 < δ →
    ∃ x, (∀ j ∈ u, p δ j (x j)) ∧ Satisfies (e.within u) x ∧ x k ≠ 0

lemma possible_of_all {ι M : Type*} [AddCommMonoid M] {p : ℝ → ι → M → Prop} {e k}
    (h : ∀ δ, 0 < δ → ∃ x, (∀ j, p δ j (x j)) ∧ Satisfies e x ∧ x k ≠ 0) :
    Possible p e k :=
  fun _ _ _ hδ =>
    let ⟨x,hx,hx',hk⟩ := h _ hδ
    ⟨x,fun j _ => hx j,fun _ _ he => hx' _ _ he.1,hk⟩


variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}
open _root_.CategoryTheory CategoryTheory SharedCat
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C}

/-- The spaces in which witness possibility is tested (`δ`-padding). -/
def Theater.pad {ι : Type} (t : Theater z I K m)
    (r : ι → Ctx z I K) (δ : ℝ) (j : ι) (x : m.M) : Prop :=
  x ∈ t.space (r j + .box (.ball δ))

structure Company.Witness (c : Company z I K m) : Prop where
  solve : ∀ {ι : Type} [Countable ι] {r : ι → Ctx z I K} {e k},
    Possible (c.pad r) e k →
      ∃ y : ι → c.A, (∀ j, c.Fits (y j) (r j)) ∧ Satisfies e y ∧ c.Pure (y k)

/-- Witness property and distinguished translations in a common maximal algebra. -/
structure Master (z : Ribbon) (I K : Type) [Fintype I] [Fintype K] (m : Medium C)
    extends Company z I K m where
  witness : toCompany.Witness
  tick : (j : Coord I K) → Extent z (slotKind j) → A
  tick_center (j p) : tick j p.center = tick j p
  tick_zero (i) : tick (i,none) 0 = 1
  tick_unit (j p) : IsUnit (tick j p)
  tick_fits (j p) : toCompany.Fits (tick j p) (.only j p.center)


open Medium.Patch

lemma Theater.nonzero_pad (t : Theater z I K m) {s : Ctx z I K} (hs : s.Flat)
    {δ} (hδ : 0 < δ) :
    ∃ x : m.M, x ∈ t.space (s + .box (.ball δ)) ∧ x ≠ 0 := by
  by_contra! hn
  have hz : t.space (s + .box (.ball δ)) = ⊥ :=
    le_bot_iff.mp (le_iff_mem.mpr fun _ hx => (mem_bot _).mpr (hn _ hx))
  have : 0 < (t.space (s + .box (.ball δ))).size := by
    rw [t.size_space, Ctx.vol, Ctx.volOn_pos]
    intro j _
    simp [hs j,Box.ball]
    positivity
  rw [hz,size_bot] at this
  exact lt_irrefl _ this

namespace Company.Witness
variable {c : Company z I K m}

/-- Witnesses with the designated value normalized to an arbitrary
already chosen translation. -/
lemma normalized (h : c.Witness) {ι : Type} [Countable ι] {r : ι → Ctx z I K} {e k}
    (hp : Possible (c.pad r) e k) (hs : (r k).Flat)
    {a} (ha : c.Fits a (r k)) :
    ∃ y : ι → c.A, (∀ j, c.Fits (y j) (r j)) ∧ Satisfies e y ∧ y k = a := by
  obtain ⟨y,hy,he,hk⟩ := h.solve hp
  obtain ⟨u,hu⟩ := hk.unit (hy k) hs

  have hy' : c.Fits u (r k) := hu.symm ▸ hy k
  have shift := (hy'.inv hs).mul ha
  rw [neg_add_cancel] at shift
  refine ⟨fun j => y j * (↑u⁻¹ * a), fun j => ?_, fun _ _ e => ?_, ?_⟩
  · simpa using (hy j).mul shift
  · simp only [← Finset.sum_mul,he _ _ e]
  · simp [← hu]

/-- Existence of translations. -/
lemma translation (h : c.Witness) {s : Ctx z I K} (hs : s.Flat) :
    ∃ a : c.A, c.Fits a s ∧ IsUnit a := by
  have hp : Possible (c.pad (fun _ => s)) (fun _ _ => False) () := by
    refine possible_of_all fun δ hδ => ?_
    obtain ⟨x,hx,h0⟩ := c.nonzero_pad hs hδ
    exact ⟨fun _ => x,fun _ => hx,fun _ _ => False.elim,h0⟩
  obtain ⟨y,hy,_,ht⟩ := h.solve hp
  exact ⟨_, hy (), ht.unit (hy _) hs⟩

lemma split_seq (h : c.Witness) {ν : Type} [Countable ν] {ι : ν → Type}
    [∀ n, Fintype (ι n)] {a} {s : Ctx z I K} (hs : s.Flat) (ha : c.Fits a s)
    (r : ∀ n, ι n → Ctx z I K)
    (hcov : ∀ n D, c.space (s + .box D) ≤ Finset.univ.sup fun j => c.space (r n j + .box D)) :
    ∃ x : ∀ n, ι n → c.A, (∀ n j, c.Fits (x n j) (r n j)) ∧ ∀ n, a = ∑ j, x n j := by
  let f (n) : ι n ↪ Option (Sigma ι) := ⟨fun j => some ⟨n,j⟩, fun _ _ e => by simpa using e⟩
  let g (k : Option (Sigma ι)) := k.elim s fun i => r i.1 i.2
  let e : Eqs (Option (Sigma ι)) := fun u v => u = {none} ∧ ∃ n, v = Finset.univ.map (f n)
  have hp : Possible (c.pad g) e none := by
    refine possible_of_all fun δ hδ => ?_
    obtain ⟨x,hx,hx0⟩ := c.nonzero_pad hs hδ
    choose y hy hyx using fun n => (mem_finset_sup ..).mp (le_iff_mem.mp (hcov n _) hx)
    refine ⟨fun k => k.elim x fun i => y i.1 i.2, ?_, ?_, hx0⟩
    · rintro (_|i)
      · exact hx
      · exact hy i.1 i.2 (Finset.mem_univ _)
    · rintro _ _ ⟨rfl,n,rfl⟩
      rw [Finset.sum_singleton,Finset.sum_map]
      exact (hyx n).symm
  obtain ⟨y,hy,he,hya⟩ := h.normalized hp hs ha
  refine ⟨fun n j => y (f n j),fun n j => hy (f n j),fun n => ?_⟩
  have := he _ _ ⟨rfl,n,rfl⟩
  rw [Finset.sum_singleton,Finset.sum_map,hya] at this
  exact this

end Company.Witness


/-- Pieces of a price interval, after cutting at interior mesh points.
For a point keep just the floor cell. -/
def rangeCuts (N : ℕ) (s : NonemptyInterval ℝ) :=
  (rangeCells N s).filter fun i => s.fst < s.snd → (cell N i).fst < s.snd

lemma cut_exists {N : ℕ} (hN : 0 < N) {s : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ s) :
    ∃ i ∈ rangeCuts N s, x ∈ cell N i := by
  let i := index N x
  by_cases h : s.fst < s.snd → (cell N i).fst < s.snd
  · exact ⟨i,Finset.mem_filter.mpr ⟨index_mem_range hx,h⟩,mem_cell hN x⟩
  push Not at h
  have hx' : x = s.snd := le_antisymm hx.2 (h.2.trans (mem_cell hN x).1)
  have he : (cell N (i - 1)).snd = s.snd := by
    have : (cell N i).fst = s.snd :=
      le_antisymm ((mem_cell hN x).1.trans hx.2) h.2
    simpa using this
  have lt : (cell N (i-1)).fst < s.snd := by
    rw [← he,cell_toProd]
    exact div_lt_div_of_pos_right (lt_add_one _) (Nat.cast_pos.mpr hN)
  exact ⟨i-1,Finset.mem_filter.mpr
    ⟨(mem_rangeCells hN).mpr ⟨h.1.trans_eq he.symm,lt.le⟩,fun _ => lt⟩,
    lt.le.trans_eq hx'.symm, (hx'.trans he.symm).le⟩

namespace Master

variable (s : Master z I K m)

lemma tick_push (j p x) :
    s.board.push (s.tick j p) (s.space x) = s.space (x + .only j p.center) :=
  (s.pure_unit (s.tick_unit j p)).shift_space (s.tick_fits j p)
    (Ctx.flat_only (Extent.width_center _)) x

omit [Fintype I] [Fintype K] in
private lemma le_price {j : Coord I K} (p : Extent z (slotKind j)) :
    Ctx.only j p.center ≤ .box (Box.only j p.price) := by
  intro i
  rcases eq_or_ne i j with rfl|ne
  · simpa [-Ctx.box_only] using p.center_le
  · simp [ne]

lemma tick_bounds (j p) :
    s.board.Bounds (s.tick j p) (Box.only j p.price) :=
  (s.tick_fits j p).bounds (le_price p)

def dial : Dial (I := I) (K := K) z Finset.univ s.A m.Patch where
  toBoard := s.board
  tick := s.tick
  tick_center := s.tick_center
  commute_tick _ _ _ _ := Commute.all ..
  unit_tick _ _ := s.tick_unit ..
  bound_tick _ _ := s.tick_bounds _ _
  push_tick_add _ p q B := by
    rw [s.board_W,s.tick_push,s.tick_push,s.tick_push,Extent.center_add,add_assoc]
    congr 2
    rename_i j _
    funext i
    rcases eq_or_ne i j with rfl|ne
    · simp [add_comm]
    · simp [ne]

lemma dial_board : s.dial.toBoard = s.board := rfl
lemma dial_tick : s.dial.tick = s.tick := rfl


lemma dial_read : s.dial.read = s.space := by
  refine s.dial.read_unique s.space ?_ (fun _ => rfl) (fun _ _ _ h => s.space_bot h.le)
    (fun _ _ => s.tick_push _)
  intro x y h
  exact congrArg _ (funext fun j => h j (Finset.mem_univ _))

lemma dial_meets : s.dial.Meets := by
  intro x y
  rw [dial_read,s.space_inf]

lemma tick_split (j p) (N : ℕ) (hN : 0 < N) :
    ∃ y : ↥(rangeCuts N p.price) → s.A,
      (∀ i, s.board.Bounds (y i) (Box.only j (clipInto p.price (cell N i)))) ∧
      s.tick j p = ∑ i, y i := by
  let L := {n : ℕ // 0 < n}
  let piece (n : L) (i : ↥(rangeCuts n.1 p.price)) : Box (Coord I K) :=
    Box.only j (clipInto p.price (cell n.1 i))
  suffices hcov : ∀ n D, s.space (Ctx.only j p.center + .box D) ≤
      Finset.univ.sup (fun i => s.space (Ctx.box (piece n i) + .box D)) by
    obtain ⟨y,hy,he⟩ := s.witness.split_seq (Ctx.flat_only (Extent.width_center _)) (s.tick_fits j p)
      (ι := fun n : L => ↥(rangeCuts n.1 p.price)) (fun n i => .box (piece n i)) hcov
    exact ⟨y ⟨N,hN⟩, fun i => (hy ⟨N,hN⟩ i).bounds le_rfl, he ⟨N,hN⟩⟩
  intro n D
  refine le_trans (s.mono (add_le_add (le_price p) le_rfl)) ?_
  simp_rw [← Ctx.box_add, ← s.board_W]
  refine s.board.W_cover _ _ fun x hx => ?_
  obtain ⟨a,b,ha,hb,rfl⟩ := pointBox_le_add_iff.mp hx

  have hj : a j ∈ p.price := by simpa using pointBox_le.mp ha j
  obtain ⟨i,hi,hai⟩ := cut_exists n.2 hj
  refine ⟨⟨i,hi⟩,Finset.mem_univ _,add_le_add (pointBox_le.mpr ?_) hb⟩
  intro k
  rcases eq_or_ne k j with rfl|ne
  · simpa [piece] using mem_clipInto hj hai
  · simpa [piece,ne] using pointBox_le.mp ha k

end Master

namespace Company.Witness
variable {c : Company z I K m}

/-- Choose a distinguished system; `Master.tick_split` applies.
All zero translations are chosen identity. Other choices can also
be installed, e.g. to apply the spike theorem with prescribed translations. -/
lemma exists_master (h : c.Witness) :
    ∃ s : Master z I K m, s.toCompany = c ∧ ∀ j, s.tick j 0 = 1 := by
  have trans (s : Ctx z I K) : ∃ a, c.Fits a s.center ∧ IsUnit a ∧ (s = 0 → a = 1) := by
    by_cases hs : s = 0
    · rw [hs,Ctx.center_zero]
      exact ⟨1,fits_one,isUnit_one,fun _ => rfl⟩
    · obtain ⟨a,hf,hu⟩ := h.translation s.flat_center
      exact ⟨a,hf,hu,fun h => (hs h).elim⟩
  choose τ hf hu hz using trans
  have zero (j) : τ (.only j (0:Extent z (slotKind j)).center) = 1 := by
    apply hz
    funext i
    rcases eq_or_ne i j with rfl|ne <;> simp [*]
  let s : Master z I K m :=
    { toCompany := c
      witness := h
      tick j p := τ (.only j p.center)
      tick_center _ _ := by simp
      tick_zero _ := zero _
      tick_unit _ _ := hu _
      tick_fits j p := by
        have hh := hf (.only j p.center)
        rw [(Ctx.flat_only (Extent.width_center _)).center] at hh
        exact hh }
  exact ⟨s,rfl,zero⟩

end Company.Witness

namespace Master
variable (s : Master z I K m)

lemma bounds_rat (q : ℚ) : s.board.Bounds (algebraMap ℚ s.A q) 0 := by
  have hn (n : ℕ) : s.board.Bounds n 0 := by
    induction n with
    | zero => simpa using s.board.bounds_zero 0
    | succ n ih => simpa using ih.add s.board.bounds_one
  have hi (i : ℤ) : s.board.Bounds i 0 := by
    cases i with
    | ofNat n => simpa using hn n
    | negSucc n => simpa using (hn (n+1)).neg
  have hd : IsUnit (q.den : s.A) := by
    have : IsUnit (q.den : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast q.den_ne_zero)
    simpa using this.map (algebraMap ℚ s.A)
  have he : algebraMap ℚ s.A q * q.den = q.num := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ s.A) q.mul_den_eq_num
  intro B
  conv_lhs => rw [← (hn q.den).push_eq hd B]
  rw [← s.board.push_mul,he]
  exact hi _ _

/-- Filtration by box bounds. -/
def f : Filtration (Coord I K) s.A where
  Has := s.board.Bounds
  zero := s.board.bounds_zero
  rat := s.bounds_rat
  add := Board.Bounds.add
  mul := Board.Bounds.mul
  mono := Board.Bounds.mono
  clip := Board.Bounds.clip

open Classical

def point (i : Coord I K) (x : ℝ) : s.Aˣ :=
  (s.tick_unit i (.bar x x)).unit

lemma point_bounds (i x) :
    s.board.Bounds (s.point i x) (pointBox (Pi.single i x)) := by
  have he : pointBox (Pi.single i x) = Box.only i (NonemptyInterval.pure x) := by
    funext j
    rcases eq_or_ne j i with rfl|ne <;> simp [*]
  rw [he]
  simpa [point] using s.tick_bounds i (.bar x x)

/-- Integral translations at scale 1/N, using the chosen ticks
at the coordinate steps. -/
def step (N : ℕ) : Step s.f N where
  z a := ∏ i, (s.point i (1/(N:ℝ)) ^ a i).val
  z_zero := by simp
  z_add a b := by simp [zpow_add, Finset.prod_mul_distrib]
  has_z a := by
    let x (i : Coord I K) := (a i) • (Pi.single i (1/(N:ℝ)) : Coord I K → ℝ)
    have e : pointBox (loc N a) = ∑ i, pointBox (x i) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [x,loc,zsmul_eq_mul,div_eq_mul_inv]
      · intro i _ h
        simp [x,h.symm]
    rw [e]
    exact s.f.prod fun _ _ => (s.point_bounds _ _).zpow _

end Master
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
