module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Tube

/-!
# Putting the pads in order
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r) {i : WithBot ι}

/-!
During an active visit to an axis we append probe sites for
padding (one label per seat, through a whole number of blocks)
and all sites for a separate label. A roster specifies labels
(and which menu shapes). We first account for
the pile budget, then describe the standard order for the
separate label.

An actual probe may refer to a padding label or (for one probe)
the separate label. In the latter case we move these special
sites to an early position. Regardless, for a central site in
standard order the pile already appended is all padding plus
all preceding sites on the separate label.
-/

/-! ## Phases -/

lemma Early.union {M : Mesh r} {i : WithBot ι} {U V : Finset (M.Site i)}
    (h : Early U) (k : Early V) : Early (U ∪ V) := by
  intro z z' m f
  rw [mem_union] at m ⊢
  exact m.imp (h · f) (k · f)

lemma early_empty : Early (∅ : Finset (M.Site i)) :=
  fun _ _ m ↦ (notMem_empty _ m).elim

lemma early_product (C : Finset (M.Col i)) (y) : Early (C ×ˢ M.young y) := by
  intro z z' h f
  rw [mem_product,M.mem_young] at h ⊢
  rw [f.1]
  exact ⟨h.1,(M.upper_mono f.2).le.trans h.2⟩

lemma early_probe (i j d) : Early (M.probe s i j d) := M.early_product ..
lemma early_initial (i) : Early (M.initial i) := M.early_product ..
lemma early_fresh (i b y) : Early (M.fresh i b y) := M.early_product ..

def tick (z : M.Site i) : M.Age ×ₗ M.Col i := toLex (z.2,z.1)

lemma tick_injective (i) : Function.Injective (M.tick (i:=i)) := by
  intro z w h
  simp only [tick,toLex.injective.eq_iff,Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

lemma tick_fst {z w : M.Site i} (h : M.tick z < M.tick w) : z.2 ≤ w.2 := by
  rcases Prod.Lex.toLex_lt_toLex.mp h with h|h
  · exact h.le
  exact h.1.le

lemma tick_mono {z w : M.Site i} (h : First z w) : M.tick z < M.tick w :=
  Prod.Lex.left _ _ h.2

def phase (b : r.Bin) (z : M.Site i) : ℕ :=
  if z ∈ M.initial i then 0 else if z ∈ M.central i b then 1 else 2

def stamp (b : r.Bin) (z : M.Site i) : ℕ ×ₗ (M.Age ×ₗ M.Col i) :=
  toLex (M.phase b z,M.tick z)

lemma phase_zero (b) (z : M.Site i) : M.phase b z = 0 ↔ z ∈ M.initial i := by
  unfold phase; split_ifs <;> simp_all

lemma phase_one (b) (z : M.Site i) : M.phase b z = 1 ↔ z ∈ M.central i b := by
  by_cases h : z ∈ M.initial i
  · simp [phase,h,M.mem_central]
  · simp [phase,h]

lemma phase_mono (b) {z w : M.Site i} (h : First z w) : M.phase b z ≤ M.phase b w := by
  by_cases he : z ∈ M.initial i
  · rw [(M.phase_zero b z).mpr he]; exact Nat.zero_le _
  have he' : w ∉ M.initial i := fun hw ↦ he (M.early_initial i hw h)
  simp [phase,M.mem_central,he,he',h.1]

lemma stamp_mono (b) {z w : M.Site i} (h : First z w) : M.stamp b z < M.stamp b w := by
  rw [stamp,stamp,Prod.Lex.toLex_lt_toLex]
  exact (M.phase_mono b h).lt_or_eq.imp_right (fun e ↦ ⟨e,M.tick_mono h⟩)

lemma stamp_injective (b i) : Function.Injective (M.stamp (i:=i) b) :=
  fun _ _ h ↦ M.tick_injective i (congrArg Prod.snd (toLex.injective h))

def earlier (b : r.Bin) (z : M.Site i) : Finset (M.Site i) :=
  {w | M.stamp b w < M.stamp b z}

lemma mem_earlier {b} {z w : M.Site i} :
    w ∈ M.earlier b z ↔ M.stamp b w < M.stamp b z := by simp [earlier]

lemma early_earlier (b) (z : M.Site i) : Early (M.earlier b z) :=
  fun _ _ m f ↦ M.mem_earlier.mpr ((M.stamp_mono b f).trans (M.mem_earlier.mp m))

lemma earlier_initial {z} (h : z ∈ M.initial i) (b b') :
    M.earlier b z = M.earlier b' z := by
  ext w
  simp [M.mem_earlier,stamp,(M.phase_zero b z).mpr h,(M.phase_zero b' z).mpr h,
    Prod.Lex.toLex_lt_toLex,M.phase_zero]

lemma earlier_central {z b} (h : z ∈ M.central i b) :
    M.initial i ⊆ M.earlier b z := by
  intro w hw; rw [M.mem_earlier]
  apply Prod.Lex.left
  rw [(M.phase_zero b w).mpr hw,(M.phase_one b z).mpr h]
  decide

lemma earlier_sub {z b} (h : z ∈ M.central i b) {y} (hy : M.upper z.2 ≤ y) :
    M.earlier b z ⊆ M.initial i ∪ M.fresh i b y := by
  intro w hw
  simp only [M.mem_earlier,stamp,Prod.Lex.toLex_lt_toLex,(M.phase_one _ _).mpr h] at hw
  rw [mem_union]
  rcases hw with l|⟨e,t⟩
  · exact Or.inl ((M.phase_zero _ _).mp (Nat.lt_one_iff.mp l))
  · exact Or.inr (mem_product.mpr
      ⟨(M.mem_central.mp ((M.phase_one _ _).mp e)).1,M.mem_young.mpr
        ((M.upper_mono.monotone (M.tick_fst t)).trans hy)⟩)

/-! ## Rosters -/

@[ext]
structure Roster (_M : Mesh r) (s : Stage r) (i : WithBot ι) where
  names : Option (Chair r) ↪ Label r i
  pick : r.Bin → Entry r
  fitsTime (j) : (pick j).time ≤ s.turn i

namespace Roster

variable {M s} (R : M.Roster s i)

def win := R.names none
def pad (p) := R.names (some p)

lemma win_ne (p) : R.win ≠ R.pad p := R.names.injective.ne (by simp)
lemma pad_injective : Function.Injective R.pad :=
  fun _ _ h ↦ Option.some.inj (R.names.injective h)

/-- Tile of sites belonging to a block probe. -/
def probe (p : Chair r) := M.probe s i (R.pick p.1) p.2

/-- A block's padding pile. -/
def block (j : r.Bin) : M.Pile i :=
  univ.biUnion (fun t ↦ tag (R.pad ⟨j,t⟩) (R.probe ⟨j,t⟩))

/-- All padding in specified blocks. -/
def pads (F : Finset r.Bin) : M.Pile i :=
  F.biUnion R.block

lemma mem_block {j l z} :
    (l,z) ∈ R.block j ↔ ∃ t, l = R.pad ⟨j,t⟩ ∧ z ∈ R.probe ⟨j,t⟩ := by
  simp [block,mem_tag]

lemma mem_pads {F l z} :
    (l,z) ∈ R.pads F ↔ ∃ p : Chair r,
      p.1 ∈ F ∧ l = R.pad p ∧ z ∈ R.probe p := by
  rw [pads,mem_biUnion]
  constructor
  · rintro ⟨j,h,m⟩; obtain ⟨t,m⟩ := R.mem_block.mp m; exact ⟨⟨j,t⟩,h,m⟩
  · rintro ⟨⟨j,t⟩,h,m⟩; exact ⟨j,h,R.mem_block.mpr ⟨t,m⟩⟩

lemma win_notMem (F z) : (R.win,z) ∉ R.pads F := by
  intro h; obtain ⟨p,_,e,_⟩ := R.mem_pads.mp h; exact R.win_ne p e

lemma disjoint_win (F T) : Disjoint (R.pads F) (tag R.win T) := by
  rw [disjoint_left]; rintro ⟨l,z⟩ h m
  obtain ⟨rfl,_⟩ := mem_tag.mp m; exact R.win_notMem F z h

lemma pads_mono : Monotone R.pads := fun _ _ h ↦ biUnion_subset_biUnion_of_subset_left _ h

lemma down (F) : (R.pads F).Down :=
  Pile.down_biUnion (fun _ _ ↦ Pile.down_biUnion (fun _ _ ↦
    Pile.down_tag _ (M.early_probe ..)))

lemma blocks_disjoint {j k} (ne : j ≠ k) : Disjoint (R.block j) (R.block k) := by
  rw [disjoint_left]; rintro ⟨l,z⟩ h m
  obtain ⟨t,rfl,_⟩ := R.mem_block.mp h
  obtain ⟨t',e,_⟩ := R.mem_block.mp m
  exact ne (congrArg (fun p : Chair r ↦ p.1) (R.pad_injective e))

lemma block_mass (j : r.Bin) :
    (R.block j).mass s = ∑ t : Fin (seats r), (R.pick j).p i t.val := by
  rw [block,Pile.mass_biUnion]
  · simp [Pile.mass_tag,probe,M.area_probe s (R.fitsTime j)]
  · intro t _ t' _ ne
    exact tag_ne (R.pad_injective.ne (fun e ↦ ne (by cases e; rfl)))

lemma mass (F) :
    (R.pads F).mass s = ∑ j ∈ F, ∑ t : Fin (seats r), (R.pick j).p i t.val := by
  rw [pads,Pile.mass_biUnion]
  · simp [R.block_mass]
  · exact fun _ _ _ _ ↦ R.blocks_disjoint

/-- Pads plus some sites of winning label. -/
def plus (F : Finset r.Bin) (U : Finset (M.Site i)) : M.Pile i := R.pads F ∪ tag R.win U

lemma plus_mono {F G U T} (h : F ⊆ G) (k : U ⊆ T) : R.plus F U ⊆ R.plus G T :=
  union_subset_union (R.pads_mono h) (tag_subset _ k)

lemma pads_sub (F U) : R.pads F ⊆ R.plus F U := subset_union_left

lemma win_mem {F U z} : (R.win,z) ∈ R.plus F U ↔ z ∈ U := by
  simp [plus,R.win_notMem,mem_tag]

lemma plus_mass (F U) :
    (R.plus F U).mass s = (R.pads F).mass s + M.area s i * U.card := by
  rw [plus,Pile.mass_union s (R.disjoint_win ..),Pile.mass_tag]

lemma fits (F U) : (R.plus F U).mass s ≤ 1 := by
  refine (Pile.mass_mono s (R.plus_mono (subset_univ F) (subset_univ U))).trans ?_
  rw [R.plus_mass,card_univ,M.area_mul,R.mass]
  exact M.budget ..

lemma plus_ok (F) {U} (h : Early U) : (R.plus F U).OK s :=
  ⟨(R.down F).union (Pile.down_tag _ h),R.fits F U⟩

lemma pads_ok (F) : (R.pads F).OK s :=
  (R.plus_ok F M.early_empty).sub (R.pads_sub ..) (R.down F)

/-! ## Late visits -/

/-- Standard key with some winning sites `U` moved earlier. -/
def late (F : Finset r.Bin) (b : r.Bin) (U : Finset (M.Site i)) (z : M.Site i) : M.Key i :=
  ⟨R.win, R.plus F (U ∪ M.earlier b z)⟩

variable (F : Finset r.Bin) (b : r.Bin)

lemma late_ok {U z} (h : Early U) (hz : z ∉ U) : (R.late F b U z).OK s z where
  down := (R.plus_ok F (h.union (M.early_earlier b z))).down
  first _ f := R.win_mem.mpr (mem_union_right _ (M.mem_earlier.mpr (M.stamp_mono b f)))
  new m := (M.mem_earlier.mp ((mem_union.mp (R.win_mem.mp m)).resolve_left hz)).false
  fits := le_trans (Pile.mass_mono s (Key.through_sub
    (R.plus_mono Subset.rfl (subset_univ _)) (R.win_mem.mpr (mem_univ _))))
    (R.fits ..)

lemma late_before (U) {z w} (h : M.stamp b z < M.stamp b w) :
    (R.late F b U z).through z ⊆ (R.late F b U w).before :=
  Key.through_sub
    (R.plus_mono Subset.rfl (union_subset_union Subset.rfl
      (fun _ m ↦ M.mem_earlier.mpr ((M.mem_earlier.mp m).trans h))))
    (R.win_mem.mpr (mem_union_right _ (M.mem_earlier.mpr h)))

lemma late_apart (U) {z w} (ne : z ≠ w) :
    Cmd.Apart (some (R.late F b U z)) (some (R.late F b U w)) z w :=
  (lt_or_gt_of_ne ((M.stamp_injective b i).ne ne)).imp
    (R.late_before F b U) (R.late_before F b U)

/-- Standard key for canonical visits. -/
def key := R.late F b ∅

lemma key_ok (z) : (R.key F b z).OK s z := R.late_ok F b M.early_empty (notMem_empty _)

lemma key_apart {z w} (ne : z ≠ w) :
    Cmd.Apart (some (R.key F b z)) (some (R.key F b w)) z w :=
  R.late_apart F b ∅ ne

lemma key_eq (z) : R.key F b z = ⟨R.win, R.plus F (M.earlier b z)⟩ := by
  simp only [key,late,empty_union]

lemma late_central {U} (h : U ⊆ M.initial i) {z} (c : z ∈ M.central i b) :
    R.late F b U z = R.key F b z := by
  rw [R.key_eq,late,union_eq_right.mpr (h.trans (M.earlier_central c))]

lemma key_start (z) : R.pads F ⊆ (R.key F b z).before := R.pads_sub ..

lemma key_finish {z y} (c : z ∈ M.central i b) (h : M.upper z.2 ≤ y) :
    (R.key F b z).through z ⊆ R.plus F (M.initial i ∪ M.fresh i b y) := by
  rw [R.key_eq]
  exact Key.through_sub (R.plus_mono Subset.rfl (M.earlier_sub c h))
    (R.win_mem.mpr (mem_union_right _
      (mem_product.mpr ⟨(M.mem_central.mp c).1,M.mem_young.mpr h⟩)))

end Roster
end Mesh
end BSD.H.Restrict.Geo

/-!
# Early scheduling
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-!
Primary probes are placed first, through the winning seat.
Most of these are padding. The only possible exception:
if the play is winning, the probe there uses the winning label.
In that case we still include padding at this seat (after all
the primary probes). We fill padding through the end of the
winning block.

The primary probes and all sites of the winning label give
the keys needed to enter on this axis. The other padding is only
used in defining piles.
-/

namespace Game
variable {k : ℕ} {g : Game k}

def ticket (w : g.Candidate) : g.Ticket := ⟨w.1,some w.2⟩

lemma Seat.fst_mono {p q : g.Seat} (h : p ≤ q) : p.1 ≤ q.1 := by
  cases h
  · exact le_of_lt ‹_›
  exact le_rfl

namespace Slip
variable (x : g.Slip)

def seat := x.won.1
def block := x.seat.1

def playTicket (p : g.Seat) : g.Ticket := ⟨p,x.play p⟩
def pad (p : g.Seat) : g.Ticket := ⟨p, if x.active p then none else x.play p⟩

lemma play_injective : Function.Injective x.playTicket :=
  fun _ _ e ↦ congrArg Sigma.fst e

lemma active_iff (p) : x.active p ↔ x.playTicket p = ticket x.won := by
  rcases x with ⟨⟨w,b⟩,f⟩
  simp only [active,ticket,playTicket]
  cases f p with
  | none => exact iff_of_false (by simp) (by rintro h; cases h)
  | some a =>
    simp only [Option.map_some]
    constructor <;> intro h <;> cases h <;> rfl

lemma seat_of_active {p} (h : x.active p) : p = x.seat :=
  congrArg Sigma.fst ((x.active_iff p).mp h)

lemma pad_eq {p} (h : ¬ x.active p) : x.pad p = x.playTicket p := by
  rw [pad,_root_.ite_eq_right h]; rfl

lemma pad_ne (p) : x.pad p ≠ ticket x.won := by
  by_cases h : x.active p
  · rw [pad,_root_.ite_eq_left h,ticket]
    intro e; cases e
  · rwa [x.pad_eq h, Ne, ← x.active_iff]

def names : Option g.Seat ↪ g.Ticket where
  toFun o := o.elim (ticket x.won) x.pad
  inj' := by
    rintro (_|p) (_|q) e
    · rfl
    · exact (x.pad_ne q e.symm).elim
    · exact (x.pad_ne p e).elim
    · exact congrArg some (congrArg Sigma.fst e)

end Slip
end Game

namespace Mesh
variable [LinearOrder ι] [Fintype ι]

@[ext]
structure Match (M : Mesh r) (s : Stage r) (P : M.Scheme s) (i : WithBot ι) where
  seat : (M.game s P i).Ticket ↪ Label r i
  pick : r.Bin → Entry r
  earlyTime (j) : (pick j).time < s.turn i
  slip : (M.game s P i).Slip

namespace Match
variable {M : Mesh r} {s : Stage r} {P : M.Scheme s} {i : WithBot ι} (x : M.Match s P i)

def roster : M.Roster s i :=
  ⟨x.slip.names.trans x.seat,x.pick, fun j ↦ (x.earlyTime j).le⟩

def play (p) := x.seat (x.slip.playTicket p)
def blocks := Iic x.slip.block

lemma play_injective : Function.Injective x.play := x.seat.injective.comp x.slip.play_injective

lemma active (p) : x.slip.active p ↔ x.play p = x.roster.win :=
  (x.slip.active_iff p).trans x.seat.injective.eq_iff.symm

lemma pad {p} (h : ¬ x.slip.active p) : x.play p = x.roster.pad p :=
  congrArg x.seat (x.slip.pad_eq h).symm

/-- Probe sites at a seat. -/
def sites (p : (M.game s P i).Seat) := x.roster.probe p

/-- Sites of the winning label which are among the primary probes. -/
def special : Finset (M.Site i) :=
  if x.slip.active x.slip.seat then x.sites x.slip.seat else ∅

lemma early (p) : Early (x.sites p) := M.early_probe ..

lemma early_special : Early x.special := by
  unfold special; split
  · exact x.early _
  · exact M.early_empty

lemma special_initial : x.special ⊆ M.initial i := by
  unfold special; split
  · exact M.probe_initial s (x.earlyTime _) _
  · exact empty_subset _

lemma special_active {z} (h : z ∈ x.special) :
    x.slip.active x.slip.seat ∧ z ∈ x.sites x.slip.seat := by
  unfold special at h; split at h
  · exact ⟨‹_›,h⟩
  · exact (notMem_empty _ h).elim

lemma special_of_active {p} (h : x.slip.active p) : x.special = x.sites p := by
  obtain rfl := x.slip.seat_of_active h; rw [special,_root_.ite_eq_left h]

lemma probe_mem {p} (hp : p ≤ x.slip.seat) {z} (hz : z ∈ x.sites p) :
    (x.play p,z) ∈ x.roster.plus x.blocks x.special := by
  by_cases h : x.slip.active p
  · rwa [(x.active p).mp h,x.roster.win_mem,x.special_of_active h]
  · exact x.roster.pads_sub _ _ (x.roster.mem_pads.mpr
      ⟨p,mem_Iic.mpr (Game.Seat.fst_mono hp),x.pad h,hz⟩)

/-- Timestamp in list of primary probes. -/
def time (p : (M.game s P i).Seat) (z : M.Site i) := toLex (p,M.tick z)

def probe (p : (M.game s P i).Seat) (z : M.Site i) : M.Key i where
  label := x.play p
  before := univ.filter fun a ↦ ∃ q, a.1 = x.play q ∧ a.2 ∈ x.sites q ∧ time q a.2 < time p z

lemma before {p z l w} :
    (l,w) ∈ (x.probe p z).before ↔
      ∃ q, l = x.play q ∧ w ∈ x.sites q ∧ time q w < time p z := by
  simp only [probe,mem_filter,mem_univ,true_and]

lemma time_le {p q : (M.game s P i).Seat} {z w} (h : time p z < time q w) : p ≤ q := by
  rcases Prod.Lex.toLex_lt_toLex.mp h with h|h
  · exact h.le
  exact h.1.le

lemma probe_sub {p} (hp : p ≤ x.slip.seat) {z} (hz : z ∈ x.sites p) :
    (x.probe p z).through z ⊆ x.roster.plus x.blocks x.special := by
  refine Key.through_sub ?_ (x.probe_mem hp hz)
  rintro ⟨l,w⟩ m
  obtain ⟨q,rfl,h,lt⟩ := x.before.mp m
  exact x.probe_mem ((time_le lt).trans hp) h

lemma probe_ok {p} (hp : p ≤ x.slip.seat) {z} (hz : z ∈ x.sites p) :
    (x.probe p z).OK s z where
  down := by
    intro l w w' m f
    obtain ⟨q,rfl,h,lt⟩ := x.before.mp m
    exact x.before.mpr ⟨q,rfl,x.early q h f,
      lt_trans (Prod.Lex.right q (M.tick_mono f)) lt⟩
  first _ f := x.before.mpr ⟨p,rfl,x.early p hz f,Prod.Lex.right p (M.tick_mono f)⟩
  new := by
    intro m
    obtain ⟨q,e,_,lt⟩ := x.before.mp m
    obtain rfl : p = q := x.play_injective e
    exact lt.false
  fits := (Pile.mass_mono s (x.probe_sub hp hz)).trans (x.roster.fits ..)

lemma probe_before {p q z w} (hz : z ∈ x.sites p) (h : time p z < time q w) :
    (x.probe p z).through z ⊆ (x.probe q w).before := by
  refine Key.through_sub ?_ (x.before.mpr ⟨p,rfl,hz,h⟩)
  rintro ⟨l,u⟩ m
  obtain ⟨t,e,h',lt⟩ := x.before.mp m
  exact x.before.mpr ⟨t,e,h',lt.trans h⟩

lemma probe_eq {y : M.Match s P i} (p z)
    (hd : x.pick = y.pick) (he : x.seat = y.seat)
    (h : ∀ q ≤ p, x.slip.play q = y.slip.play q) :
    x.probe p z = y.probe p z := by
  have sites (q) : x.sites q = y.sites q := by
    change M.probe s i (x.pick q.1) q.2 = M.probe s i (y.pick q.1) q.2
    rw [hd]
  have play (q) (le : q ≤ p) : x.play q = y.play q := by
    simp only [play,Game.Slip.playTicket,h q le,he]
  suffices (x.probe p z).before = (y.probe p z).before from
    congrArg₂ Key.mk (play p le_rfl) this
  ext ⟨l,w⟩
  rw [x.before,y.before]
  exact exists_congr fun q ↦ by
    by_cases l : time q w < time p z
    · rw [sites,play q (time_le l)]
    · simp [l]

variable (b : r.Bin)

def late := x.roster.late x.blocks b x.special

def target (z : M.Site i) : M.Key i :=
  if z ∈ x.special then x.probe x.slip.seat z else x.late b z

lemma target_label (z) : (x.target b z).label = x.roster.win := by
  rw [target]
  split
  · rename_i h; exact (x.active _).mp (x.special_active h).1
  · rfl

lemma target_central {z} (h : z ∈ M.central i b) :
    x.target b z = x.roster.key x.blocks b z := by
  rw [target,_root_.ite_eq_right (fun m ↦ (M.mem_central.mp h).2 (x.special_initial m)),late]
  exact x.roster.late_central _ _ x.special_initial h

lemma target_initial (b') {z} (h : z ∈ M.initial i) :
    x.target b z = x.target b' z := by
  rw [target,target]
  split
  · rfl
  simp only [late,Roster.late,M.earlier_initial h b b']

lemma probe_target {p z} (hz : z ∈ x.sites p) :
    x.probe p z = x.target b z ↔ x.slip.active p := by
  constructor
  · intro e; rw [x.active,← x.target_label b z,← e]; rfl
  · intro a
    obtain rfl := x.slip.seat_of_active a
    rw [target,_root_.ite_eq_left (by rwa [x.special_of_active a])]

lemma probe_late {p} (hp : p ≤ x.slip.seat) {z} (hz : z ∈ x.sites p) (w) :
    (x.probe p z).through z ⊆ (x.late b w).before :=
  (x.probe_sub hp hz).trans (x.roster.plus_mono Subset.rfl subset_union_left)

def Used (z : M.Site i) (c : M.Cmd i) : Prop :=
  (∃ p ≤ x.slip.seat, z ∈ x.sites p ∧ c = some (x.probe p z)) ∨
  z ∉ x.special ∧ c = some (x.late b z)

lemma used_target (z) : x.Used b z (some (x.target b z)) := by
  rw [target]
  split
  · rename_i h; exact Or.inl ⟨_,le_rfl,(x.special_active h).2,rfl⟩
  · exact Or.inr ⟨‹_›,rfl⟩

variable {x b}

lemma Used.ok {z c} (h : x.Used b z c) : c.OK s z := by
  rcases h with ⟨p,hp,hz,rfl⟩ | ⟨hz,rfl⟩
  · exact x.probe_ok hp hz
  · exact x.roster.late_ok _ _ x.early_special hz

lemma Used.apart {z c w d} (h : x.Used b z c) (k : x.Used b w d)
    (ne : ¬(z = w ∧ c = d)) : Cmd.Apart c d z w := by
  rcases h with ⟨p,hp,hz,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases k with ⟨q,hq,hw,rfl⟩ | ⟨_,rfl⟩
  · rcases lt_trichotomy (time p z) (time q w) with l | e | g
    · exact Or.inl (x.probe_before hz l)
    · obtain ⟨rfl,E⟩ := Prod.mk.inj (toLex.injective e)
      obtain rfl := M.tick_injective i E
      exact (ne ⟨rfl,rfl⟩).elim
    · exact Or.inr (x.probe_before hw g)
  · exact Or.inl (x.probe_late b hp hz w)
  · exact Or.inr (x.probe_late b hq hw z)
  · exact x.roster.late_apart _ _ _ (by rintro rfl; exact ne ⟨rfl,rfl⟩)

end Match
end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
