module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place.Schedule

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place

set_option maxSynthPendingDepth 3

open Exec Job Set Filter Metric

variable {d : ℕ} {l : Lanes d} {c : Config d}

local notation "P" => PC d
local notation "Chart" => PC d ≃ PC d

/-- Layout sizes in the setup. -/
def Setup.size (s : Setup d) (p : Bool) : ℕ := (s.L p).n

/-- Standing conditions. `r` the data disk radius, `R` the shell bound (neither is
the `s.R` from the setup, a bound on frame jets). `H` the horizontal spacing vector. -/
structure Stage (s : Setup d) (l : Lanes d) (r R : ℝ) (H : P) : Prop where
  dim : 2 ≤ d
  radius : 0 < r
  bound : r ≤ R
  one : 1 ≤ s.R
  disk_le : r ≤ s.R
  lanes : l.Valid
  size (p : Bool) : 0 < s.size p
  width (p : Bool) : s.size p ≤ l.w
  dyad : DyadPoint H
  space : 2 * R < ‖H‖

variable {s : Setup d} {r R : ℝ} {H : PC d} {p : Bool} {b : Basics d} {V : Type}

theorem Stage.disk (hs : Stage s l r R H) :
    Shells R (fun _ : Unit => (closedBall 0 r : Set P)) :=
  disk_shell hs.radius hs.bound

theorem Stage.yard (hs : Stage s l r R H) (k : ℕ) :
    Yard R (line H : Fin k → P) :=
  line_yard hs.dyad hs.space k

/-! ## Basic placements -/

/-- Standard placements and some global bounds at one resolution. -/
structure Standard (c : Config d) (l : Lanes d) (r : ℝ) (H : P) (b : Basics d) : Prop where
  large : 4 ≤ c.N
  room : c.R ≤ c.N ^ 5
  line_bound (p : Bool) (i : Fin (c.size p)) :
    c.R + ‖line H i‖ ≤ c.N ^ 5
  shape (p : Bool) (i : Fin (c.size p)) :
    Shape c (closedBall 0 r) p i (b.chart p i.val)
  /-- One row can be placed, starting from the seeds, in any desired bin. -/
  packet (p : Bool) (bin : l.Bin) :
    ∃ w, Cost c 2 w ∧ ∀ {K : Set P} {f : Chart}, Frame c K f (closedBall 0 r) →
      ∀ i : Fin (c.size p),
        Moves c K (tr f (line H i)) (pos c (entry b p f bin i.val)) w

def basic (L : Layout d) (r : ℝ) (H : P) : Pattern L (Unit × Fin L.n) Unit where
  patch _ := closedBall 0 r
  role i := i.2
  lane _ := ()
  berth := line H
  bay _ := 0
  tag _ := 0

theorem basic_valid (hs : Stage s l r R H) (L : Layout d) :
    (basic L r H).Valid :=
  hs.disk.valid (fun _ => rfl) (hs.yard _) (fun _ => add_zero _)
    (hs.yard _) (fun _ _ _ => Subsingleton.elim ..) (fun _ => DyadPoint.zero)

/-- Assemble basic placements from drawings, using a shift to choose the bin. -/
theorem mk_standard
    (hN : 4 ≤ c.N) (room : c.R ≤ c.N ^ 5)
    (bound : ∀ p, ∀ i : Fin (c.size p), c.R + ‖line H i‖ ≤ c.N ^ 5)
    (draw : ∀ p, ∃ g, Draws c (basic (c.L p) r H) g)
    (shift : ∀ bin, CanShift c (c.N ^ 8 • l.tag bin)) :
    ∃ b, Standard c l r H b := by
  choose g hg using draw
  let b : Basics d :=
    ⟨fun p i => if hi : i < c.size p then (g p).shape ((), ⟨i, hi⟩) else .refl _⟩
  have eqn (p) (i : Fin (c.size p)) : b.chart p i.val = (g p).shape ((), i) :=
    dite_eq_left i.isLt
  refine ⟨b, hN, room, bound, ?_, ?_⟩
  · intro p i
    rw [eqn]
    exact (hg p).isShape ((), i)
  · intro p bin
    obtain ⟨w, hw, move⟩ := shift bin
    refine ⟨_, (hg p).cost.append hw, fun {K} {f} hf i => ?_⟩
    have drawn := (hg p).move ((), i) f hf.small hf.maps
    change Moves _ _ (tr _ (line H i + 0)) (tr _ (c.N ^ 8 • (0 : P))) _ at drawn
    rw [add_zero, smul_zero, tr_zero] at drawn
    unfold entry
    rw [eqn]
    exact drawn.trans (move _ _ fun x hx =>
      ((hg p).shape _ f x (hf.small x hx) (hf.maps hx)).1)

theorem standard (hp : Placement) (hm : Motions) (hs : Stage s l r R H) :
    ∀ᶠ n in atTop, ∃ b, Standard (s.cfg n) l r H b := by
  have bound : ∀ᶠ n in atTop, ∀ p, ∀ i : Fin (s.size p),
      s.R + ‖line H i‖ ≤ (s.cfg n).N ^ 5 :=
    eventually_all.mpr (fun _ => eventually_all.mpr (fun _ => s.room _))
  have draw : ∀ᶠ n in atTop, ∀ p, ∃ g, Draws (s.cfg n) (basic (s.L p) r H) g :=
    eventually_all.mpr (fun p => hp hs.dim s _ (basic_valid hs (s.L p)))
  have shift : ∀ᶠ n in atTop, ∀ bin, CanShift (s.cfg n) ((s.cfg n).N ^ 8 • l.tag bin) :=
    eventually_all.mpr (fun bin => by
      simpa only [zero_add] using hm.shift s _ _ DyadPoint.zero (hs.lanes.dyad bin))
  filter_upwards [resolution_limit.eventually (eventually_ge_atTop 4), s.room s.R,
    bound, draw, shift] with n hn room bd hd hm'
  exact mk_standard hn room bd hd hm'

variable {m : Model d V}

/-- Placement of a single packet as a joint placement; used for the split job. -/
theorem Standard.single (hb : Standard c l r H b)
    {f : V → Chart} (hf : ∀ v, Frame c (m.domain v) (f v) (closedBall 0 r)) (p : Bool) :
    Placed m c 2 (seeded (ρ := Fin (c.size p)) (line H) f) (stack l c b p f) where
  safe v := by
    refine good (p := p) (role := id) (f := f v) ?_ (fun _ => Rows.one 0 ?_)
    · intro i
      rw [stack_single]
      exact (hb.shape p i).suits (hf v) 0
    · intro i
      rw [stack_single]
      rfl
  move := by
    obtain ⟨w, hw, move⟩ := hb.packet p 0
    refine ⟨_, hw, fun v i => ?_⟩
    rw [stack_single]
    exact move (hf v) i

/-! ## Bookends -/

/-- The bookend at the given seeds. Uniform in the version conditions, frames
and number of versions; each schedule uses the same script in all versions as usual. -/
def Bookend (c : Config d) (l : Lanes d) (r : ℝ) (b : Basics d)
    (p : Bool) (rows : ℕ) {count : ℕ} (u : Fin count → P) : Prop :=
  ∀ {V : Type} {m : Model d V} {f : V → Chart},
    (∀ v, Frame c (m.domain v) (f v) (closedBall 0 r)) →
    ∃ x, Placed m c 1 (seeded u f) x ∧ Schedule m c rows (stack l c b p f) x

variable {rows count : ℕ} {u : Fin count → PC d} {y : Fin rows → PC d}

/-- Serial conversion into a joint placement with the same row structure.

Each row gets one exposure. We undo its basic placement, translate by its
(seed-array) row offset, then apply the joint placement. -/
theorem book_schedule (hb : Standard c l r H b)
    (hc : count = rows * c.size p) (hw : rows ≤ l.w)
    (seed : ∀ i, line H (grid hc i).2 + y (grid hc i).1 = u i)
    (shift : ∀ j, CanShift c (y j))
    {f : V → Chart} (hf : ∀ v, Frame c (m.domain v) (f v) (closedBall 0 r))
    {x : V → Fin count → Stone l} (hx : Placed m c 1 (seeded u f) x)
    (bins : ∀ v i, (x v i).bin = initial hw (grid hc i).1) :
    Schedule m c rows (stack l c b p f) x := by
  let z := stack (count := count) l c b p f
  have bin v i : (z v i).bin = initial hw (grid hc i).1 := by
    unfold z
    rw [stack_entry hc hw]
    rfl
  have safe : Safe m c z := by
    intro v
    refine good (p := p) (role := fun i => (grid hc i).2) (f := f v) ?_
      (fun _ => ⟨_, grid hc, initial hw, fun _ => rfl, bin v⟩)
    intro i
    unfold z
    rw [stack_entry hc hw]
    exact (hb.shape _ _).suits (hf v) _
  refine (Schedule.serial safe hx.safe (fun v i => (bin v i).trans (bins v i).symm)
    (initial hw) (fun v i => .inl ⟨_, (bin v i).symm⟩) hb.large 4 (by decide) ?_).mono
    (Nat.card_fin rows).le
  intro j
  obtain ⟨_, cost₁, basicMove⟩ := hb.packet p (initial hw j)
  obtain ⟨_, cost₂, translate⟩ := shift j
  obtain ⟨_, cost₃, joint⟩ := hx.move
  refine ⟨_, (cost₁.rev.append cost₂).append cost₃, fun v i hi => ?_⟩
  rw [bin] at hi
  cases (initial hw).injective hi
  unfold z
  rw [stack_entry hc hw]
  have moved := translate _ _ ((hf v).small_shift (hb.line_bound p (grid hc i).2))
  rw [tr_tr, seed] at moved
  exact ((basicMove (hf v) _).rev.trans moved).trans (joint v i)

theorem bookend (hp : Placement) (hm : Motions) (hs : Stage s l r R H)
    (hc : count = rows * s.size p) (hw : rows ≤ l.w) (hu : Yard R u)
    (dyad : ∀ j, DyadPoint (y j))
    (seed : ∀ i, line H (grid hc i).2 + y (grid hc i).1 = u i) :
    ∀ᶠ n in atTop, ∀ b, Standard (s.cfg n) l r H b →
      Bookend (s.cfg n) l r b p rows u := by
  let A : Pattern (s.L p) (Unit × Fin count) (Fin rows) :=
    { patch := fun _ => closedBall 0 r
      role := fun i => (grid hc i.2).2
      lane := fun i => (grid hc i.2).1
      berth := line H
      bay := y
      tag := fun j => l.tag (initial hw j) }
  have valid : A.Valid :=
    hs.disk.valid (fun _ => rfl) hu (fun i => seed i.2) (hs.yard _)
      (hs.lanes.injective.comp (initial hw).injective) (fun _ => hs.lanes.dyad _)
  have shift : ∀ᶠ n in atTop, ∀ j, CanShift (s.cfg n) (y j) :=
    eventually_all.mpr (fun j => hm.shift_const s (dyad j))
  filter_upwards [hp hs.dim s A valid, shift] with n draw hshift
  obtain ⟨_, hd⟩ := draw
  intro b hb V m f hf
  obtain ⟨x, hx, bins, -⟩ :=
    hd.placed (m := m) p f u (fun _ i => ((), i)) (initial hw) (fun v _ => hf v)
      (fun _ i => seed i) (fun _ => rfl)
      (fun _ _ => ⟨_, grid hc, initial hw, fun _ => rfl, fun _ => rfl⟩)
  exact ⟨x, hx, book_schedule hb hc hw seed hshift hf hx bins⟩

theorem bookend_line (hp : Placement) (hm : Motions) (hs : Stage s l r R H)
    (hc : count = rows * s.size p) (hw : rows ≤ l.w) :
    ∀ᶠ n in atTop, ∀ b, Standard (s.cfg n) l r H b →
      Bookend (s.cfg n) l r b p rows (line H : Fin count → P) :=
  bookend hp hm hs hc hw (hs.yard _)
    (fun _ => (hs.dyad.smul (IsDyad.natCast _)).smul (IsDyad.natCast _))
    (grid_line hc H)

/-! ## Regrouping -/

def Regroup (c : Config d) (l : Lanes d) (r : ℝ) (b : Basics d)
    (W : ℕ) (p q : Bool) : Prop :=
  Schedule (ρ := Fin (c.size p * c.size q)) (V := Unit)
    ⟨fun _ => closedBall 0 r, fun _ => True⟩ c W
    (stack l c b p (fun _ => .refl _)) (stack l c b q (fun _ => .refl _))

theorem regroup (hp : Placement) (hm : Motions) (hs : Stage s l r R H)
    (p q : Bool) {W : ℕ} (hw : s.size q + 1 + s.size p ≤ W) :
    ∀ᶠ n in atTop, ∀ b, Standard (s.cfg n) l r H b →
      Regroup (s.cfg n) l r b W p q := by
  filter_upwards [
    bookend_line hp hm hs (Nat.mul_comm (s.size p) (s.size q)) (hs.width q),
    bookend_line hp hm hs (p := q) rfl (hs.width p)] with n left right
  intro b hb
  let m : Model d Unit := ⟨fun _ => closedBall 0 r, fun _ => True⟩
  have frame (v : Unit) : Frame (s.cfg n) (m.domain v) (.refl _) (closedBall 0 r) :=
    Frame.refl hs.one hs.disk_le (Subset.refl _)
  obtain ⟨x, hx, book₁⟩ := left b hb frame
  obtain ⟨y, hy, book₂⟩ := right b hb frame
  have middle := hx.change hy hb.large (by decide)
  exact ((book₁.trans middle).trans book₂.symm).mono hw

/-! ## Through transfer

Data for through transfer sit in a square array (one copy of the frame per grid
element). Joint seeds use a horizontal spacing vector, plus row offsets parallel
to the sliding axis of the slot. This makes a transfer through one column easy: it
is the same instruction word required through the slot, conjugated by the column's
horizontal offset.

In a **column placement** packets run vertically, and bins are assigned by column
*and version*. We get such joint placements by applying the placement theorem to
all version patches at once, before and after the transfer. Now each column can
transfer in turn (going to the seeds to transfer, then into the new placement);
of course column-version pairs are processed serially, but all use the same
placement words.

To turn this into a transfer on the stack, we also have the joint placement
running horizontally, with the same seeds. This is just a bookend, not sensitive
to versions and connecting to the stack in the usual way.
-/

namespace Through

variable {I J : Type}

/-- Availability of joint placements binning by version and column. -/
def Columns (c : Config d) (D : I → Set P) (bins : (I × J) ↪ l.Bin)
    (col : Fin count → J) (u : Fin count → P) : Prop :=
  ∀ {V : Type} {m : Model d V} {f : V → Chart} (μ : V ↪ I),
    (∀ v, Frame c (m.domain v) (f v) (D (μ v))) →
    ∃ x, Placed m c 1 (seeded u f) x ∧ ∀ v i, (x v i).bin = bins (μ v, col i)

def fixFirst (bins : (I × J) ↪ l.Bin) (i : I) : J ↪ l.Bin where
  toFun j := bins (i, j)
  inj' _ _ h := congrArg Prod.snd (bins.injective h)

theorem columns (hp : Placement) (hs : Stage s l r R H)
    [Finite I] [Finite J] {D : I → Set P} (hD : Shells R D)
    (bins : (I × J) ↪ l.Bin)
    (e : Fin count ≃ Fin (s.size p) × J)
    (a : J → P) {y : Fin (s.size p) → P} (hy : Yard R y) (hu : Yard R u)
    (seed : ∀ i, a (e i).2 + y (e i).1 = u i) :
    ∀ᶠ n in atTop, Columns (s.cfg n) D bins (fun i => (e i).2) u := by
  let A : Pattern (s.L p) (I × Fin count) (I × J) :=
    { patch := fun k => D k.1
      role := fun k => (e k.2).1
      lane := fun k => (k.1, (e k.2).2)
      berth := y
      bay := fun j => a j.2
      tag := fun j => l.tag (bins j) }
  have hseed k : A.seed k = u k.2 := (add_comm ..).trans (seed _)
  have valid : A.Valid :=
    hD.valid (fun _ => rfl) hu hseed hy (hs.lanes.injective.comp bins.injective)
      (fun _ => hs.lanes.dyad _)
  filter_upwards [hp hs.dim s A valid] with n draw
  obtain ⟨_, hd⟩ := draw
  intro V m f μ hf
  obtain ⟨_, hx, bin, -⟩ :=
    hd.placed (m := m) p f u (fun v i => (μ v, i)) bins (fun v _ => hf v)
      (fun _ _ => hseed _) (fun _ => rfl)
      (fun v _ => ⟨J, e.trans (Equiv.prodComm ..), fixFirst bins (μ v),
        fun _ => rfl, fun _ => rfl⟩)
  exact ⟨_, hx, bin⟩

/-- Each column of seeds supports the desired instruction in one (short) call. -/
def Bridge (c : Config d) (v : Version d) (col : Fin count → J) (u : Fin count → P) : Prop :=
  ∀ j : J, ∃ w, Cost c 3 w ∧ ∀ i, col i = j →
    Moves c v.K (tr (.refl _) (u i)) (tr v.G (u i)) w

theorem bridges (hm : Motions) (s : Setup d) (t : Template d) (B : ℕ) [Finite J]
    {col : Fin count → J} {a : J → P} (dyad : ∀ j, DyadPoint (a j))
    (vertical : ∀ i, ∃ q : ℝ, a (col i) + q • t.axis = u i) :
    ∀ᶠ n in atTop, ∀ (S : Slot d), t.Fits n B S → ∀ v ∈ S,
      Frame (s.cfg n) v.K (.refl _) (closedBall 0 r) →
      Frame (s.cfg n) v.K v.G (closedBall 0 r) →
      Bridge (s.cfg n) v col u := by
  choose q hq using vertical
  obtain ⟨M, hM⟩ := (finite_range (fun i => s.R + ‖q i • t.axis‖)).bddAbove
  have shift : ∀ᶠ n in atTop, ∀ j, CanShift (s.cfg n) (a j) :=
    eventually_all.mpr (fun j => hm.shift_const s (dyad j))
  filter_upwards [shift, s.room M, hm.play s B M] with n hshift room play
  intro S fit v hv src tgt j
  obtain ⟨_, h₁, move⟩ := hshift j
  obtain ⟨_, h₂, play'⟩ := play _ (fit.length v hv) (fit.coeffs v hv)
  refine ⟨_, (h₁.rev.append h₂).append h₁, fun i hi => ?_⟩
  have hb : (s.cfg n).R + ‖q i • t.axis‖ ≤ M := hM (mem_range_self i)
  have slide : (tr (.refl _) (q i • t.axis)).trans v.word.equiv = tr v.G (q i • t.axis) :=
    Equiv.ext (fun z => fit.slide v hv z (q i))
  have instr := play' _ _ (src.small_shift hb)
  rw [slide] at instr
  rw [← hq, hi, add_comm, ← tr_tr, ← tr_tr]
  exact ((move _ _ ((src.small_shift hb).mono room)).rev.trans instr).trans
    (move _ _ ((tgt.small_shift hb).mono room))

def model (S : Slot d) : Model d S where
  domain v := v.val.K
  balance _ := True

variable {S : Slot d} {col : Fin count → J}

theorem serial (hc : 4 ≤ c.N) [Finite I] [Finite J]
    (bins : (I × J) ↪ l.Bin) (μ : ↥S ↪ I)
    {x y : ↥S → Fin count → Stone l}
    (hx : Placed (model S) c 1 (seeded u (fun _ => .refl _)) x)
    (hy : Placed (model S) c 1 (seeded u (fun v => v.val.G)) y)
    (bx : ∀ v i, (x v i).bin = bins (μ v, col i))
    (by' : ∀ v i, (y v i).bin = bins (μ v, col i))
    (bridge : ∀ v : S, Bridge c v.val col u) :
    Schedule (model S) c (Nat.card I * Nat.card J) x y := by
  have := Finite.of_injective _ μ.injective
  let key := μ.prodMap (Function.Embedding.refl J)
  let bin := key.trans bins
  rw [← Nat.card_prod]
  refine (Schedule.serial hx.safe hy.safe (fun v i => (bx v i).trans (by' v i).symm) bin
    (fun v i => .inl ⟨(v, col i), (bx v i).symm⟩) hc 5 (by decide) ?_).mono
    (Nat.card_le_card_of_injective _ key.injective)
  rintro ⟨v, j⟩
  obtain ⟨_, h₁, mx⟩ := hx.move
  obtain ⟨_, h₂, instr⟩ := bridge v j
  obtain ⟨_, h₃, my⟩ := hy.move
  refine ⟨_, (h₁.rev.append h₂).append h₃, fun v' i hi => ?_⟩
  have : (v, j) = (v', col i) := bin.injective (hi.symm.trans (bx v' i))
  obtain ⟨rfl, hcol⟩ := Prod.mk.inj this
  exact ((mx v i).rev.trans (instr i hcol.symm)).trans (my v i)

theorem transfer_core (hc : 4 ≤ c.N) (hone : 1 ≤ c.R) (hdisk : r ≤ c.R)
    {t : Template d} [Finite t.Index] [Finite J]
    {bins : (t.Index × J) ↪ l.Bin}
    (book : Bookend c l r b p rows u)
    (left : Columns c t.src bins col u)
    (right : Columns c t.tgt bins col u)
    {n B : ℕ} (fit : t.Fits n B S) (cover : Covers c.k c.R r S)
    (bridge : ∀ v ∈ S, Frame c v.K (.refl _) (closedBall 0 r) →
      Frame c v.K v.G (closedBall 0 r) → Bridge c v col u) :
    Schedule (ρ := Fin count) (model S) c
      (rows + 1 + Nat.card t.Index * Nat.card J + 1 + rows)
      (stack l c b p (fun _ => .refl _)) (stack l c b p (fun v => v.val.G)) := by
  obtain ⟨μ, assign⟩ := fit.assign
  have src (v : S) : Frame c ((model S).domain v) (.refl _) (closedBall 0 r) :=
    Frame.refl hone hdisk (cover.src _ v.prop)
  have tgt (v : S) : Frame c ((model S).domain v) v.val.G (closedBall 0 r) :=
    { exact_map := Exact.word (fun a ha => (fit.coeffs _ v.prop a ha).2.isDyad)
      small := cover.bound _ v.prop
      maps := fun _ hz => cover.tgt _ v.prop (mem_image_of_mem _ hz) }
  obtain ⟨_, hx₁, stackToRow⟩ := book src
  obtain ⟨_, hx₂, bx⟩ := left μ (fun v => (src v).repatch (fun _ hz => (assign v).1 hz))
  obtain ⟨_, hy₂, by'⟩ :=
    right μ (fun v => (tgt v).repatch (fun _ hz => (assign v).2 (mem_image_of_mem _ hz)))
  obtain ⟨_, hy₁, stackToRow'⟩ := book tgt
  have toCol := stackToRow.trans (hx₁.change hx₂ hc (by decide))
  have middle := serial hc bins μ hx₂ hy₂ bx by'
    (fun v => bridge _ v.prop (src v) (tgt v))
  exact ((toCol.trans middle).trans (hy₂.change hy₁ hc (by decide))).trans stackToRow'.symm

def Transfer (c : Config d) (l : Lanes d) (b : Basics d) (W : ℕ) (p : Bool) (S : Slot d) :
    Prop :=
  Schedule (ρ := Fin (c.size p * c.size p)) (model S) c W
    (stack l c b p (fun _ => .refl _)) (stack l c b p (fun v => v.val.G))

theorem transfer (hp : Placement) (hm : Motions) (hs : Stage s l r R H)
    {t : Template d} (ht : t.Valid) (src : Shells R t.src) (tgt : Shells R t.tgt)
    (p : Bool) {W : ℕ} (hw : W ≤ l.w)
    (budget : s.size p + 1 + Nat.card t.Index * s.size p + 1 + s.size p ≤ W)
    (B : ℕ) :
    ∀ᶠ n in atTop, ∀ b, Standard (s.cfg n) l r H b → ∀ S, t.Fits n B S →
      Covers s.k s.R r S → Transfer (s.cfg n) l b W p S := by
  have := ht.finite
  obtain ⟨bins⟩ : Nonempty (t.Index × Fin (s.size p) ↪ l.Bin) := by
    let := Fintype.ofFinite t.Index
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  let e := grid (Eq.refl (s.size p * s.size p))
  obtain ⟨y, hy, vertical, hu⟩ := (hs.yard _).grid ht.axis ht.axis_ne e
  let col i := (e i).2
  let u i := line H (col i) + y (e i).1
  have vert (i) : ∃ q : ℝ, line H (col i) + q • t.axis = u i := by
    obtain ⟨q, hq⟩ := vertical (e i).1
    exact ⟨q, congrArg (_ + ·) hq.symm⟩
  filter_upwards [
    bookend hp hm hs rfl (hs.width p) hu hy.dyad (fun _ => rfl),
    columns hp hs src bins e (line H) hy hu (fun _ => rfl),
    columns hp hs tgt bins e (line H) hy hu (fun _ => rfl),
    bridges hm s t B (r := r) (hs.yard _).dyad vert]
    with n book left right bridge
  intro b hb S fit cover
  exact (transfer_core hb.large hs.one hs.disk_le (book b hb) left right fit cover
    (bridge S fit)).mono (by rw [Nat.card_fin]; exact budget)

end Through

/-! ## Split and reception

Going from the normal stack to a joint placement, for each marked version
we release its last role into a unique bin. The other versions all keep
their packets intact. Then we use another exposure on each release bin,
to undress the role (draw its data in identity coordinates). All reversible.
-/

namespace Split

variable {S : Slot d} {α : Type} {v₀ : α ↪ Version d}

def model (S : Slot d) (v₀ : α ↪ Version d) : Model d S where
  domain v := v.val.K
  balance v := v.val ∉ range v₀

def Released (c : Config d) (l : Lanes d) (b : Basics d) (p : Bool)
    (W : ℕ) (S : Slot d) (v₀ : α ↪ Version d) : Prop :=
  ∃ bins : α ↪ l.Bin, ∃ y : ↥S → Fin (c.size p) → Stone l,
    Schedule (model S v₀) c W (stack l c b p (fun _ => .refl _)) y ∧
    (∀ v i j, (y v i).bin = bins j ↔ v.val = v₀ j ∧ i.val + 1 = c.size p) ∧
    (∀ v i j, (y v i).bin = bins j → (y v i).draw = Equiv.refl _) ∧
    (∀ v i, (y v i).frame = Equiv.refl _)

theorem release (hb : Standard c l r H b) {W : ℕ}
    (budget : 1 + Nat.card α ≤ W) (last : Fin (c.size p))
    (hlast : last.val + 1 = c.size p)
    (hf : ∀ v, Frame c ((model S v₀).domain v) (.refl _) (closedBall 0 r))
    (shift : ∀ bin, CanShift c (- line H last + c.N ^ 8 • l.tag bin))
    {x : ↥S → Fin (c.size p) → Stone l}
    (joint : Placed (model S v₀) c 1 (seeded (line H) (fun _ => .refl _)) x)
    (bins : α ↪ l.Bin)
    (mark : ∀ v i j, (x v i).bin = bins j ↔ v.val = v₀ j ∧ i = last)
    (frame : ∀ v i, (x v i).frame = Equiv.refl _) :
    Released c l b p W S v₀ := by
  classical
  let y v i : Stone l :=
    { x v i with
      draw := if (x v i).bin ∈ range bins then Equiv.refl _ else (x v i).draw }
  have bare v i (hi : (x v i).bin ∈ range bins) : (y v i).draw = Equiv.refl _ := ite_eq_left hi
  have rest v i (hi : (x v i).bin ∉ range bins) : x v i = y v i := by unfold y; rw [ite_eq_right hi]
  refine ⟨bins, y, ?_, ?_, fun v i j hi => bare v i ⟨j, hi.symm⟩, frame⟩
  · have safe : Safe (model S v₀) c y := by
      intro v
      constructor
      · intro i
        have valid := (joint.safe v).valid i
        by_cases hi : (x v i).bin ∈ range bins
        · refine ⟨?_, ?_, valid.exact_frame, valid.frame⟩
          · rw [bare v i hi]; exact Exact.refl
          · rw [bare v i hi]; exact (hf v).small.mono hb.room
        · exact rest v i hi ▸ valid
      · intro hv
        have : x v = y v :=
          funext fun i => rest v i (by
            rintro ⟨j, hi⟩
            exact hv ⟨j, ((mark v i j).mp hi.symm).1.symm⟩)
        rw [← this]
        exact (joint.safe v).balanced hv
    have split := (hb.single hf p).change joint hb.large (by decide)
    obtain ⟨_, cost₁, placed⟩ := joint.move
    have := Finite.of_injective _ bins.injective
    refine (split.trans (Schedule.serial joint.safe safe (fun _ _ => rfl) bins
      (fun v i => or_iff_not_imp_left.mpr (rest v i)) hb.large 2 (by decide) ?_)).mono budget
    intro j
    obtain ⟨_, cost₂, shifted⟩ := shift (bins j)
    refine ⟨_, cost₁.rev.append cost₂, ?_⟩
    intro v i hi
    obtain rfl := ((mark v i j).mp hi).2.symm
    have mv := shifted _ _ ((hf v).small_shift (hb.line_bound p last))
    rw [tr_tr, add_neg_cancel_left] at mv
    refine (placed v last).rev.trans ?_
    rw [pos, bare v last ⟨j, hi.symm⟩, show (y v last).bin = bins j from hi]
    exact mv
  · intro v i
    have : i = last ↔ i.val + 1 = c.size p := by
      exact ⟨fun h => h ▸ hlast, fun h => Fin.ext (Nat.succ.inj (h.trans hlast.symm))⟩
    rw [← this]
    exact mark v i

theorem split (hp : Placement) (hm : Motions) (hs : Stage s l r R H)
    {t : Template d} (ht : t.Valid) (src : Shells R t.src)
    {W : ℕ} (hw : W ≤ l.w) (budget : 1 + Nat.card t.Index ≤ W) (p : Bool) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ b, Standard (s.cfg n) l r H b → ∀ S, t.Fits n B S →
      Covers s.k s.R r S → ∀ {α : Type} (v₀ : α ↪ Version d),
      (∀ j, v₀ j ∈ S) → Released (s.cfg n) l b p W S v₀ := by
  classical
  have := ht.finite
  obtain ⟨last, hlast⟩ : ∃ i : Fin (s.size p), i.val + 1 = s.size p :=
    ⟨⟨_, Nat.sub_lt (hs.size p) Nat.one_pos⟩, Nat.sub_add_cancel (hs.size p)⟩
  obtain ⟨bs⟩ : Nonempty (Option t.Index ↪ l.Bin) := by
    let := Fintype.ofFinite t.Index
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  let A (a : Set t.Index) : Pattern (s.L p) (t.Index × Fin (s.size p)) l.Bin :=
    { patch := fun k => t.src k.1
      role := Prod.snd
      lane := fun k => if k.1 ∈ a ∧ k.2 = last then bs (some k.1) else bs none
      berth := line H
      bay := fun _ => 0
      tag := l.tag }
  have valid a : (A a).Valid :=
    src.valid (fun _ => rfl) (hs.yard _) (fun _ => add_zero _)
      (hs.yard _) hs.lanes.injective hs.lanes.dyad
  have draw : ∀ᶠ n in atTop, ∀ a, ∃ g, Draws (s.cfg n) (A a) g :=
    eventually_all.mpr (fun a => hp hs.dim s _ (valid a))
  filter_upwards [draw,
    eventually_all.mpr fun bin =>
      hm.shift s _ _ ((hs.yard _).dyad last).neg (hs.lanes.dyad bin)] with n draws shift
  intro b hb S fit cover α v₀ hv₀
  obtain ⟨μ, assign⟩ := fit.assign
  let ν := (v₀.codRestrict S hv₀).trans μ
  let send : α ↪ l.Bin := ⟨fun j => bs (some (ν j)), fun _ _ h =>
    ν.injective (Option.some.inj (bs.injective h))⟩
  have eqn (v : S) (j) : μ v = ν j ↔ v.val = v₀ j :=
    μ.injective.eq_iff.trans Subtype.ext_iff
  have mem (v : S) : μ v ∈ range ν ↔ v.val ∈ range v₀ :=
    exists_congr fun j => eq_comm.trans ((eqn v j).trans eq_comm)
  have hw' : 1 + Nat.card α ≤ W :=
    (Nat.add_le_add_left (Nat.card_le_card_of_injective _ ν.injective) 1).trans budget
  obtain ⟨_, hd⟩ := draws (range ν)
  have frame v : Frame (s.cfg n) ((model S v₀).domain v) (.refl _) (closedBall 0 r) :=
    Frame.refl hs.one hs.disk_le (cover.src _ v.prop)
  obtain ⟨x, joint, bins, hf⟩ :=
    hd.placed p (fun _ => .refl _) (line H) (fun v i => (μ v, i)) (.refl _)
      (fun v _ => (frame v).repatch (fun _ hz => (assign v).1 hz))
      (fun _ _ => add_zero _) (fun _ => rfl)
      (fun v hv => Rows.one (bs none) (fun _ => ite_eq_right (fun h => hv ((mem v).mp h.1))))
  refine release hb hw' last hlast frame shift joint send ?_ hf
  intro v i j
  rw [bins, ← eqn]
  change (if μ v ∈ range ν ∧ i = last then bs (some (μ v)) else bs none) =
    bs (some (ν j)) ↔ _
  split
  · next h =>
    rw [bs.injective.eq_iff, Option.some.injEq, and_iff_left h.2]
  · next h =>
    rw [bs.injective.eq_iff]
    exact iff_of_false (by nofun) (fun g => h ⟨⟨j, g.1.symm⟩, g.2⟩)

end Split

/-! ## Assembly -/

theorem shells {V : Type} [Finite V] {D : V → Set P}
    (patch : ∀ v, IsPatch (D v)) (sep : Pairwise (fun v v' => Disjoint (D v) (D v'))) :
    ∀ᶠ R in atTop, Shells R D := by
  have bound : ∀ᶠ R in atTop, ∀ v, ∀ z ∈ D v, ‖z‖ ≤ R := by
    refine eventually_all.mpr fun v => ?_
    obtain ⟨B, hB⟩ := ((patch v).compact.image continuous_norm).bddAbove
    exact (eventually_ge_atTop B).mono fun _ h _ hz => (hB (mem_image_of_mem _ hz)).trans h
  filter_upwards [eventually_gt_atTop 0, bound] with R pos bd
  exact ⟨pos, patch, bd, sep⟩

theorem template_shells {t : Template d} (ht : t.Valid) :
    ∀ᶠ R in atTop, Shells R t.src ∧ Shells R t.tgt := by
  have := ht.finite
  exact (shells ht.src ht.src_disjoint).and (shells ht.tgt ht.tgt_disjoint)

theorem ready (hp : Placement) (hm : Motions) (hs : Stage s l r R H)
    {ι : Type} [Finite ι] {ts : ι → Template d} (ht : ∀ i, (ts i).Valid)
    (patches : ∀ i, Shells R (ts i).src ∧ Shells R (ts i).tgt)
    {W : ℕ} (hw : W ≤ l.w)
    (bud₁ : ∀ p q, s.size q + 1 + s.size p ≤ W)
    (bud₂ : ∀ i p, s.size p + 1 + Nat.card (ts i).Index * s.size p + 1 + s.size p ≤ W)
    (bud₃ : ∀ i, 1 + Nat.card (ts i).Index ≤ W) (B : ℕ) :
    ∀ᶠ n in atTop, ∃ b, Ready (s.cfg n) l W n B r ts b := by
  filter_upwards [
    standard hp hm hs,
    eventually_all.mpr fun p => eventually_all.mpr fun q =>
      regroup hp hm hs p q (bud₁ p q),
    eventually_all.mpr fun i => eventually_all.mpr fun p =>
      Through.transfer hp hm hs (ht i) (patches i).1 (patches i).2 p hw (bud₂ i p) B,
    eventually_all.mpr fun i => eventually_all.mpr fun p =>
      Split.split hp hm hs (ht i) (patches i).1 hw (bud₃ i) p B]
      with n std group transfer split
  obtain ⟨b, hb⟩ := std
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro p i
    have shape := hb.shape p i
    exact ⟨shape.1, fun f x hf hx => shape.2 f x hf (mem_closedBall_zero_iff.mpr hx)⟩
  · intro p q
    obtain ⟨_, short, play⟩ := group p q b hb
    exact ⟨_, short, play ()⟩
  · rintro p S ⟨i, fit⟩ cov
    have go := transfer i p b hb S fit cov
    obtain ⟨_, short', back⟩ := Schedule.symm go
    obtain ⟨_, short, there⟩ := go
    exact ⟨_, _, short, short', fun v hv => ⟨there ⟨v, hv⟩, back ⟨v, hv⟩⟩⟩
  · rintro p S α v₀ ⟨i, fit⟩ cov hv₀
    obtain ⟨bins, y, schedule, mark, draw, frame⟩ := split i p b hb S fit cov v₀ hv₀
    obtain ⟨_, short', back⟩ := schedule.symm
    obtain ⟨_, short, there⟩ := schedule
    refine ⟨bins, _, _, short, short', fun v hv => ?_⟩
    let v' : S := ⟨v, hv⟩
    exact ⟨y v', there v', back v', mark v', draw v', frame v'⟩

theorem horizontal (hd : 2 ≤ d) (R : ℝ) : ∃ H : P, DyadPoint H ∧ 2 * R < ‖H‖ := by
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨_, h, h'⟩ := stretch (DyadPoint.eQ i) (eQ_ne i) (2 * R)
  exact ⟨_, h, h'⟩

/-- Packet jobs follow from simultaneous placement and the primitive motions. -/
public theorem jobs_of (hp : Placement) (hm : Motions) : Jobs := by
  intro d hd L hsize vmax
  let k := max (L false).n (L true).n
  let W := k + 1 + vmax * k + 1 + k
  have hk (p) : (L p).n ≤ k := by
    cases p
    · exact le_max_left ..
    · exact le_max_right ..
  have width (p) : (L p).n ≤ W := (hk p).trans (Nat.le_add_left ..)
  refine ⟨W, width, ?_⟩
  intro k' C D B R₀ r hone hr hdisk ι _ ts ht card l hl hw
  obtain ⟨R, patches, bound⟩ :=
    ((eventually_all.mpr fun i => template_shells (ht i)).and (eventually_ge_atTop r)).exists
  obtain ⟨H, dyad, space⟩ := horizontal hd R
  let s : Setup d := ⟨k', C, D, L, R₀⟩
  have hs : Stage s l r R H :=
    ⟨hd, hr, bound, hone, hdisk, hl, hsize, fun p => (width p).trans hw, dyad, space⟩
  have h (p) : s.size p ≤ k := hk p
  refine ready hp hm hs ht patches hw ?_ ?_ ?_ B
  · intro p q
    have := h p
    have := h q
    omega
  · intro i p
    have := h p
    have := Nat.mul_le_mul (card i) (h p)
    omega
  · intro i
    have hp : 1 ≤ k := (hsize false).trans_le (hk false)
    have := (card i).trans (Nat.le_mul_of_pos_right vmax hp)
    omega

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place
