module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Advance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Path

/-! # Language for compiling relay paths with certificates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open P3.Stars

section
variable {P : Config} {a b c : Test P}
variable {S S' : Set Window} {l l' N N' k k' : ℕ} {d D d' D' : ℝ}

namespace GoodWord

variable {w : Word (Step P) a b}

lemma weaken (h : GoodWord S l N k d D w)
    (ss : S ⊆ S') (hl : l ≤ l') (hn : N ≤ N') (hk : k ≤ k') (hd : d' ≤ d) (hD : D ≤ D') :
    GoodWord S' l' N' k' d' D' w where
  windows := h.windows.imp (fun _ ht _ hi => ss (ht _ hi))
  length := h.length.trans hl
  vertices := h.vertices.imp (fun _ ht => ht.trans (Finset.range_mono hn))
  simple := h.simple
  stable := h.stable
  slow := h.slow.trans hk
  lo := hd.trans h.lo
  hi := h.hi.trans hD

lemma nil (wa : a.Windows S) (va : a.face ⊆ Finset.range N) :
    GoodWord S 0 N 0 0 0 (.nil (E := Step P) (a := a)) :=
  ⟨wa,le_rfl,va,trivial,trivial,le_rfl,le_rfl,le_rfl⟩

lemma append (h : GoodWord S l N k d D w)
    {e : Step P b c}
    (wc : c.Windows S) (vc : c.face ⊆ Finset.range N)
    (hs : e.Simple) (hδ : -0.1 ≤ e.lo ∧ e.hi ≤ e.lo + 0.1)
    (hk : k + e.slow ≤ k') (hd : d' ≤ d + e.lo) (hD : D + e.hi ≤ D') :
    GoodWord S (l+1) N k' d' D' (w.snoc e) where
  windows := ⟨h.windows,wc⟩
  length := Nat.succ_le_succ h.length
  vertices := ⟨h.vertices,vc⟩
  simple := ⟨h.simple,hs⟩
  stable := ⟨h.stable,hδ⟩
  slow := (Nat.add_le_add_right h.slow _).trans hk
  lo := hd.trans (add_le_add h.lo le_rfl)
  hi := (add_le_add h.hi le_rfl).trans hD

lemma still (h : GoodWord S l N k d D w)
    {e : Step P b c}
    (wc : c.Windows S) (vc : c.face ⊆ Finset.range N)
    (hs : e.Simple) (eq : b.center = c.center) :
    GoodWord S (l+1) N k d D (w.snoc e) := by
  apply h.append wc vc hs <;>
    norm_num [e.lo_eq_zero eq, e.hi_eq_zero eq, Step.slow, eq]

lemma cut (h : GoodWord S l N k d D w) {s : Set (ℕ → ℝ)}
    (hs : RectSector b.face s) :
    GoodWord S (l+1) N k d D (w.snoc (.cut _ hs.isSector)) :=
  h.still h.windows.dst h.vertices.dst hs rfl

end GoodWord

lemma GoodExpr.weaken {p : Expr (Step P) a b} (h : GoodExpr S l N k d D p)
    (ss : S ⊆ S') (hl : l ≤ l') (hn : N ≤ N') (hk : k ≤ k') (hd : d' ≤ d) (hD : D ≤ D') :
    GoodExpr S' l' N' k' d' D' p where
  all := h.all.imp fun _ g => g.weaken ss hl hn hk hd hD
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hl)

end

namespace Impl
open SharedCat
open Relay hiding Step

variable {P : Config} {K k : ℕ}

/-- Windows allowed through tier K. -/
def stock (P : Config) (K : ℕ) : Set Window :=
  insert P.F (⋃ k ∈ Set.Iic K,
    insert (P.window k) (insert (P.full k) (insert (P.near k)
      (Set.range fun b : Bin P => b.spoke k))))

lemma stock_finite (P : Config) (K : ℕ) : (stock P K).Finite :=
  Set.Finite.insert _ ((Set.finite_Iic K).biUnion fun _ _ =>
    (((Set.finite_range _).insert _).insert _).insert _)

lemma stock_mono (P : Config) : Monotone (stock P) := by
  intro k l h
  exact Set.insert_subset_insert
    (Set.biUnion_subset_biUnion_left (Set.Iic_subset_Iic.mpr h))

section
variable {I : Face} {x : I}

private lemma stock_all (P : Config) (h : k ≤ K) :
    P.window k ∈ stock P K ∧ P.full k ∈ stock P K ∧ P.near k ∈ stock P K ∧
    ∀ b : Bin P, b.spoke k ∈ stock P K := by
  refine ⟨?_,?_,?_,fun b => ?_⟩ <;>
    refine Or.inr (Set.mem_biUnion h ?_) <;> simp

lemma stock_end (h : k ≤ K) : (P.endpoint k I x).Windows (stock P K) :=
  fun _ _ => (stock_all P h).1

lemma stock_here (h : k ≤ K) : (here P k I x).Windows (stock P K) :=
  fun _ _ => (stock_all P h).2.1

lemma stock_clip (h : k ≤ K) {y : ℕ} {b : Bin P} :
    (clip k I x y b).Windows (stock P K) := by
  intro i _
  rw [clip_wind]
  split
  · exact (stock_all P h).2.2.2 b
  · exact (stock_all P h).1

lemma stock_shape (h : k ≤ K) {r : ℕ} :
    (shape P k I x r).Windows (stock P K) := by
  intro i _
  rw [shape_wind]
  split
  · exact (stock_all P h).2.2.1
  · exact (stock_all P h).2.1

lemma stock_setF {a : Test P} (wa : a.Windows (stock P K)) {j : ℕ} :
    (a.setF j).Windows (stock P K) := by
  intro i hi
  rw [Test.setF_wind]
  split
  · exact Or.inl rfl
  · exact wa i hi

end


/-- Defeq Config.range (Rope.Alignment). -/
def lim (P : Config) : Scale where
  lo := P.lo
  hi := P.T - 20
  horizon := P.T
  pos := lt_of_lt_of_le (by norm_num) P.min_le
  lo_le_hi := P.le_max
  hi_le := sub_le_self _ (by norm_num)

abbrev roomRoot (c : Room) : c.I := ⟨c.r,c.mem⟩

abbrev port (P : Config) (i : ℕ) (c : Room) : Test P :=
  P.endpoint i _ (roomRoot c)

abbrev zone (P : Config) (c : Room) := c.region (lim P)

lemma offset {c : Room} {t : Times} (ht : t ∈ zone P c) (x) (hx : x ∈ c.I) :
    t x - t c.r ∈ Set.Icc 0 P.T :=
  ⟨sub_nonneg.mpr (ht.1.2 x hx).le, ht.2 x hx c.r c.mem⟩

lemma rect_zone (P : Config) (c : Room) : RectSector c.I (zone P c) := by
  apply RectSector.inter

  · simp only [chamber, c.mem, true_and, _root_.Set.ofPred_forall]
    refine .biInter fun i hi => ?_
    rcases le_or_gt c.r i with h|h
    · simpa only [earlier_iff_le h, sub_nonpos] using RectSector.le c.mem hi 0
    · simpa only [earlier_iff_lt h, sub_neg] using RectSector.lt c.mem hi 0
  · simp only [spanCut, _root_.Set.ofPred_forall]
    exact .biInter fun i hi => .biInter fun j hj => .le hi hj _


/-- Implementation of a relay step (the output needs an extra zone cut). -/
inductive Instr {c d : Room} {a b : Test P} : Relay.Step c d → Step P a b → Prop
  | leaf {j ad eq} {f : a ≤ b} (hc : a.center = b.center) :
      Instr (.leaf j ad eq) (.arr f)
  | switch {ad} {f : a ≤ b} (hc : a.center = b.center) :
      Instr (.switch ad) (.arr f)
  | direct {j ad eq} {h : b.Direct a j} (hc : b.center = d.r) :
      Instr (.drop j ad eq) (.direct j h)
  | branch {j ad eq l} {h : b.Branch a j d.r l} :
      Instr (.drop j ad eq) (.branch j d.r l h)

variable {i : ℕ} {m c d : Room} {a b : Test P}

lemma Instr.good {e : Relay.Step c d} {z : Step P a b} (h : Instr e z) :
    z.Simple ∧ a.center = b.center := by
  cases h with
  | leaf hc | switch hc => exact ⟨trivial, hc⟩
  | @direct _ _ _ h | @branch _ _ _ _ h => exact ⟨trivial,h.center⟩


abbrev Cmd (i : ℕ) (m : Room) (a : Test P) :=
  Word (Step P) (port P i m) a

/-- Certificate that a word simulates a relay path through shrinks,
clips, branches, etc. Means

  eval at input port ≫ word  =  path ≫ eval at a.

We generate the assertion as an inductive predicate so we can separate
compilation and estimates from verification (the latter in any universe).
The subset index records that evaluation is defined. -/
inductive Sim (i : ℕ) {m : Room} :
    {c : Room} → Path m c → {a : Test P} → (c.I ⊆ a.face) → Cmd i m a → Prop
  | nil :
      Sim i .nil (Finset.Subset.rfl : m.I ⊆ (port P i m).face)
        (.single (.cut _ (rect_zone P m).isSector))
  | cut {c : Room} {p : Path m c} {a : Test P} {sb w} {s}
      (sim : Sim i p (a := a) sb w)
      (hs : IsSector c.I s) :
      Sim i (p.snoc (.cut _ hs)) sb (w.snoc (.cut _ (hs.mono sb)))
  | arr {c : Room} {p : Path m c} {a b : Test P} {sb w}
      (sim : Sim i p sb w)
      (f : a ≤ b) :
      Sim i p (sb.trans f.1) (w.snoc (.arr f))
  | inv {c : Room} {p : Path m c} {a b : Test P} {sb w} {s} {hs : IsSector c.I s}
      (sim : Sim i (p.snoc (.cut _ hs)) sb w)
      (h : b.Clip a s) :
      Sim i (p.snoc (.cut _ hs)) (sb.trans h.face.ge) (w.snoc (.inv _ h))
  | step {c d : Room} {p : Path m c} {e : Relay.Step c d}
      {a b : Test P} {sb w} {z : Step P a b}
      (sim : Sim i p sb w)
      (hz : Instr e z) (sb' : d.I ⊆ b.face) :
      Sim i (p.snoc e) sb' ((w.snoc z).snoc (.cut _ ((rect_zone P d).isSector.mono sb')))


/-- Assertion used to compile paths. -/
def Built (i K N : ℕ) (p : Path m c) (a : Test P) (l k : ℕ) (lo hi : ℝ) : Prop :=
  ∃ sb, ∃ w : Cmd i m a, Sim i p sb w ∧ GoodWord (stock P K) l N k lo hi w

namespace Built

variable {N l l' k' : ℕ} {p : Path m c} {lo hi lo' hi' : ℝ}

lemma mono (H : Built i K N p a l k lo hi)
    (hl : l ≤ l') (hk : k ≤ k') (hd : lo' ≤ lo) (hu : hi ≤ hi') :
    Built i K N p a l' k' lo' hi' := by
  obtain ⟨sb,w,sim,g⟩ := H
  exact ⟨sb,w,sim,g.weaken Set.Subset.rfl hl le_rfl hk hd hu⟩

lemma pad (H : Built i K N p a l k lo hi) (hl : l ≤ l') :
    Built i K N p a l' k lo hi := H.mono hl le_rfl le_rfl le_rfl

lemma nil (hk : i ≤ K) (hm : m.I ⊆ Finset.range N) :
    Built i K N (.nil (a := m)) (port P i m) 1 0 0 0 :=
  ⟨_,_,.nil,(GoodWord.nil (stock_end hk) hm).cut (rect_zone P m)⟩

lemma cut (H : Built i K N p a l k lo hi) {s} (hs : RectSector c.I s) :
    Built i K N (p.snoc (.cut _ hs.isSector)) a (l+1) k lo hi := by
  obtain ⟨sb,w,sim,g⟩ := H
  exact ⟨_,_,sim.cut _,g.cut (hs.mono sb)⟩

lemma step (H : Built i K N p a l k lo hi)
    {e : Relay.Step c d} {z : Step P a b}
    (hz : Instr e z) (face : b.face = d.I)
    (wb : b.Windows (stock P K)) (vd : d.I ⊆ Finset.range N) :
    Built i K N (p.snoc e) b (l+2) k lo hi := by
  obtain ⟨sb,w,sim,g⟩ := H
  refine ⟨_,_,sim.step hz face.ge,
    (g.still wb (face.le.trans vd) hz.good.1 hz.good.2).cut ?_⟩
  exact (rect_zone P d).mono face.ge

lemma inv {s} {hs : IsSector c.I s}
    (H : Built i K N (p.snoc (.cut _ hs)) a l k lo hi)
    (h : b.Clip a s) (hr : RectSector c.I s) (wb : b.Windows (stock P K)) :
    Built i K N (p.snoc (.cut _ hs)) b (l+1) k lo hi := by
  obtain ⟨sb,w,sim,g⟩ := H
  exact ⟨_,_,sim.inv h,g.still wb (h.sub.trans g.vertices.dst)
    (hr.mono sb) h.center.symm⟩

lemma shrink (H : Built i K N p a l k lo hi)
    (h : a.Shrink b) (wb : b.Windows (stock P K)) :
    Built i K N p b (l+1) k lo hi := by
  obtain ⟨sb,w,sim,g⟩ := H
  exact ⟨_,_,sim.arr h.le,
    g.still wb (h.face.ge.trans g.vertices.dst) trivial h.center⟩

private lemma spoke {B : Bin P}
    (hne : a.center ≠ b.center) (e : Step P a b)
    {l' : ℕ} (eqn : b.wind a.center = B.spoke l') {z : ℝ} (hz : z ∈ B.cell) :
    z - 2 * mesh P ≤ e.lo ∧ e.hi ≤ z + 2 * mesh P := by
  have mem (d : ℝ) : d ∈ e.advances ↔ 0 < B.spoke l' d := by
    rw [e.advances_of_ne hne, eqn, Function.mem_support]
    exact (B.spoke l').nonneg d |>.lt_iff_ne' |>.symm
  have h : e.advances.Nonempty := ⟨z,(mem _).mpr (B.spoke_pos_cell l' hz)⟩
  exact ⟨le_csInf h (fun d hd => (B.spoke_bounds l' hz ((mem d).mp hd)).1),
         csSup_le h (fun d hd => (B.spoke_bounds l' hz ((mem d).mp hd)).2)⟩

private lemma gain_slow {z : ℝ} (e : Step P a b) (hl : z - 2*mesh P ≤ e.lo)
    (hs : k+1 ≤ k' ∨ (4.5 ≤ z ∧ k ≤ k')) : k + e.slow ≤ k' := by
  rcases hs with h|⟨hz,h⟩
  · unfold Step.slow; split <;> omega
  · have : 4 ≤ e.lo := by linarith [mesh_le P]
    simpa [Step.slow,this] using h

lemma change {x : c.I} {g g' : ℕ}
    (H : Built i K N p (here P g c.I x) l k lo hi)
    {B : Bin P} (hne : x.val ≠ c.r) {z : ℝ} (hz : z ∈ B.cell)
    (tier : g'+1 ≤ g ∨ (4.5 ≤ z ∧ g' ≤ g + gain z))
    (hg : g' ≤ K)
    (hs : k+1 ≤ k' ∨ (4.5 ≤ z ∧ k ≤ k')) :
    Built i K N p (clip g' c.I (roomRoot c) x B) (l+1) k'
      (lo + (z - 2 * mesh P)) (hi + (z + 2 * mesh P)) := by
  obtain ⟨sb,w,sim,G⟩ := H
  have recenter' := recenter (x := x) (r := roomRoot c) hne hz tier
  obtain ⟨ll,uu⟩ := spoke (e := .arr recenter') (l' := g') hne
    ((clip_wind ..).trans (_root_.ite_eq_left rfl)) hz
  refine ⟨_,_,sim.arr recenter',G.append (stock_clip hg) G.vertices.dst trivial ?_
    (gain_slow _ ll hs) (add_le_add le_rfl ll) (add_le_add le_rfl uu)⟩
  have hz0 := B.start_mem.1.trans hz.1
  constructor <;> linarith [mesh_le P]

end Built
end Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
