import OAI.Geometry.ExoticSphere.HorizontalDescent.Tiles
import OAI.Geometry.ExoticSphere.SlotAction.VertexOperations

/-!
Monotone row maps and slot involutions induce maps of colored contexts for tiles.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace HorizontalDescent.TileDiagram
open Incidence Manifold.TorusGluing _root_.CategoryTheory SlotAction

inductive Cell (x : Tile)
  | site (i : Seam) (h : i ∈ x.vertices)
  | row (s : Slot) (n : ℕ) (h : n < x.width s)

set_option genInjectivity false

instance (x : Tile) : Finite (Cell x) :=
  Finite.of_surjective
    (Sum.elim (fun i : x.vertices => Cell.site i.val i.property)
      (fun p : Σ s, Fin (x.width s) => Cell.row p.1 p.2 p.2.isLt))
    (fun
      | .site i h => ⟨.inl ⟨i,h⟩, rfl⟩
      | .row s n h => ⟨.inr ⟨s,n,h⟩, rfl⟩)

structure SlotTurns where
  turn : Slot → TorusMatrix
  square (s : Slot) : turn s * turn s = 1

def SlotTurns.identity : SlotTurns := ⟨fun _ => 1, fun _ => TorusMatrix.left_one _⟩

def SlotTurns.mirror : SlotTurns := ⟨SlotAction.mirror, mirror_square⟩

def SlotTurns.atVertex (i : Seam) : SlotTurns := ⟨bridge i, bridge_square i⟩

/-- Vertex set allowed by scale and coordinates. -/
def SlotTurns.allows (χ : SlotTurns) (σ : Bool) (v : Set Seam) : Set Seam :=
  {i | i ∈ v ∧ (σ = false → ∀ s, Incident i s → χ.turn s = bridge i s)}

variable {x y z : Tile} {σ : Bool} {v : Set Seam} {χ ψ φ : SlotTurns}
variable {s : Slot} {i : Seam} {a n : ℕ}

def Cell.color (σ : Bool) (h : x.vertices ⊆ v) : Cell x → VertexColor σ v
  | site i e => .vertex i (h e)
  | row .. => .band

abbrev Tile.indexedColors (x : Tile) (σ : Bool) (h : x.vertices ⊆ v) : Inputs (VertexColor σ v) :=
  ⟨Cell x, Cell.color σ h⟩

abbrev Admissible (χ : SlotTurns) (σ : Bool) (v : Set Seam) (x : Tile) :=
  x.vertices ⊆ χ.allows σ v

lemma Admissible.vertices_sub (h : Admissible χ σ v x) : x.vertices ⊆ v :=
  fun _ e => (h e).1

lemma Admissible.sub (h : Admissible χ σ v x) (k : y.vertices ⊆ x.vertices) : Admissible χ σ v y :=
  k.trans h

theorem admissible_signed (χ x) : Admissible χ true Set.univ x :=
  fun _ _ => ⟨trivial, fun e => by cases e⟩

namespace Tile
variable {b c : ℕ}

/-- Letters of a row on a segment, read low-to-high. -/
def rowWord (x : Tile) (χ : SlotTurns) (s : Slot) (a : ℕ) : ℕ → Word (Cell x)
  | 0 => []
  | b+1 => rowWord x χ s a b ++
      if h : a ≤ b ∧ b < x.width s then [(.row s b h.2, χ.turn s)] else []

lemma mem_rowWord {j : Cell x} {u : TorusMatrix} :
    (j, u) ∈ x.rowWord χ s a b ↔
      ∃ n, ∃ h : n < x.width s, a ≤ n ∧ n < b ∧ j = .row s n h ∧ u = χ.turn s := by
  induction b with
  | zero => simp [rowWord]
  | succ b ih =>
    rw [rowWord, List.mem_append, ih]
    constructor
    · rintro (⟨n,h,ha,hb,e⟩|k)
      · exact ⟨n, h, ha, Nat.lt_succ_of_lt hb, e⟩
      · split at k
        · next f =>
          exact ⟨b, f.2, f.1, lt_add_one _, Prod.mk.inj (List.mem_singleton.mp k)⟩
        · cases k
    · rintro ⟨n, h, ha, hb, rfl, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h'|rfl
      · exact .inl ⟨n, h, ha, h', rfl, rfl⟩
      · right; rw [dite_eq_left ⟨ha, h⟩]; exact List.mem_singleton.mpr rfl

lemma mem_tint_rowWord {j : Cell x} {u g : TorusMatrix} :
    (j, u) ∈ twist g (x.rowWord χ s a b) ↔
      ∃ n, ∃ h : n < x.width s, a ≤ n ∧ n < b ∧ j = .row s n h ∧ u = g * χ.turn s := by
  simp only [mem_twist, mem_rowWord]
  constructor
  · rintro ⟨_, ⟨n, h, k, o, e, rfl⟩, rfl⟩; exact ⟨n, h, k, o, e, rfl⟩
  · rintro ⟨n, h, k, o, e, rfl⟩; exact ⟨_, ⟨n, h, k, o, e, rfl⟩, rfl⟩

lemma rowWord_linear : LinearWord (x.rowWord χ s a b) := by
  induction b with
  | zero => simp [LinearWord,rowWord]
  | succ b ih =>
    rw [rowWord]
    split
    · refine linear_append _ _ ih (by simp [LinearWord]) ?_
      intro j t t' hj k
      obtain ⟨_, _, _, hb, rfl, _⟩ := mem_rowWord.mp hj
      cases (Prod.mk.inj (List.mem_singleton.mp k)).1
      exact lt_irrefl _ hb
    · simpa

lemma rowWord_self : x.rowWord χ s a a = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  rintro ⟨_, _⟩ h
  obtain ⟨_, _, _, _, _⟩ := mem_rowWord.mp h
  omega

lemma rowWord_succ (h : a ≤ b) (k : b < x.width s) :
    x.rowWord χ s a (b+1) = x.rowWord χ s a b ++ [(.row s b k, χ.turn s)] := by
  rw [rowWord, dite_eq_left ⟨h, k⟩]

lemma rowWord_unit (h : a < x.width s) :
    x.rowWord χ s a (a+1) = [(.row s a h, χ.turn s)] := by
  rw [rowWord_succ le_rfl h, rowWord_self, List.nil_append]

lemma rowWord_add (p : a ≤ b) (q : b ≤ c) (h : c ≤ x.width s) :
    x.rowWord χ s a c = x.rowWord χ s a b ++ x.rowWord χ s b c := by
  induction c, q using Nat.le_induction with
  | base => rw [rowWord_self,List.append_nil]
  | succ c q ih =>
    rw [rowWord_succ (p.trans q) h, rowWord_succ q h, ih (by omega), List.append_assoc]

open Classical in
def root (x : Tile) (i : Seam) : Option (Cell x) :=
  if h : i ∈ x.vertices then some (.site i h) else none

end Tile

namespace TileMap

variable (f : TileMap x y)

def leg (χ : SlotTurns) (i : Seam) (s : Slot) : Word (Cell x) :=
  if lo s = i then x.rowWord χ s 0 (f.rowMap s 0)
  else if hi s = i then twist (mirror s)
    (x.rowWord χ s (f.rowMap s (y.width s)) (x.width s))
  else []

lemma leg_low :
    f.leg χ (lo s) s = x.rowWord χ s 0 (f.rowMap s 0) :=
  ite_eq_left rfl

lemma leg_high :
    f.leg χ (hi s) s = twist (mirror s)
      (x.rowWord χ s (f.rowMap s (y.width s)) (x.width s)) := by
  rw [leg, ite_eq_right (lo_lt s).ne, ite_eq_left rfl]

lemma leg_linear : LinearWord (f.leg χ i s) := by
  unfold leg
  split
  · exact Tile.rowWord_linear
  split
  · exact (linear_twist ..).mpr Tile.rowWord_linear
  · simp [LinearWord]

def MapsToEndpoint (i : Seam) (s : Slot) (n : ℕ) : Prop :=
  (lo s = i ∧ n < f.rowMap s 0) ∨
  (hi s = i ∧ f.rowMap s (y.width s) ≤ n)

lemma MapsToEndpoint.inc {f : TileMap x y} (h : f.MapsToEndpoint i s n) :
    Incident i s := h.imp And.left And.left

lemma mem_leg {j : Cell x} {u : TorusMatrix} :
    (j, u) ∈ f.leg χ i s ↔
      ∃ n, ∃ h : n < x.width s, f.MapsToEndpoint i s n ∧
        j = .row s n h ∧ u = bridge i s * χ.turn s := by
  unfold leg MapsToEndpoint
  split
  · next e =>
    subst i
    simp [Tile.mem_rowWord, (lo_lt s).ne.symm]
  split
  · next e =>
    subst i
    rw [Tile.mem_tint_rowWord]

    simp +contextual [(lo_lt s).ne]
  · simp [*]

structure CompatibleTurns (σ : Bool) (v : Set Seam) (y : Tile) (χ ψ : SlotTurns) : Prop where
  fit : Admissible ψ σ v y
  sign : σ = false → χ = ψ

namespace CompatibleTurns

variable (b : CompatibleTurns σ v y χ ψ)
include b

include f in
lemma src : Admissible χ σ v x :=
  fun i h => ⟨b.fit.vertices_sub (f.vertices_mono h), fun e => by
    rw [b.sign e]
    exact (b.fit (f.vertices_mono h)).2 e⟩

omit b in
lemma same (h : Admissible χ σ v y) : CompatibleTurns σ v y χ χ := ⟨h, fun _ => rfl⟩

omit b in
lemma signed (x : Tile) (χ ψ : SlotTurns) : CompatibleTurns true Set.univ x χ ψ :=
  ⟨admissible_signed ψ x, fun e => by cases e⟩

lemma seq (c : CompatibleTurns σ v z ψ φ) : CompatibleTurns σ v z χ φ :=
  ⟨c.fit, fun e => (b.sign e).trans (c.sign e)⟩

end CompatibleTurns

def rowWord (χ ψ : SlotTurns) (s : Slot) (n : ℕ) : Word (Cell x) :=
  twist (ψ.turn s) (x.rowWord χ s (f.rowMap s n) (f.rowMap s (n+1)))

variable (b : CompatibleTurns σ v y χ ψ)

def siteTerm (i : Seam) (h : i ∈ y.vertices) :
    VertexOperation (Cell.color σ (b.src f).vertices_sub) (.vertex i (b.fit.vertices_sub h)) where
  vertexInput := x.root i
  bandWord := f.leg χ i
  core := by
    unfold Tile.root
    split
    · intro j e
      cases Option.some.inj e
      exact ⟨rfl, by simp⟩
    · simp
  band := by
    intro s j _ k
    obtain ⟨n, _, m, rfl, rfl⟩ := (f.mem_leg).mp k
    refine ⟨rfl, m.inc, fun e => ?_⟩
    rw [b.sign e, ← (b.fit h).2 e _ m.inc, ψ.square]
  nodup _ := f.leg_linear
  unique k k' := by
    obtain ⟨_, _, _, rfl, _⟩ := (f.mem_leg).mp k
    obtain ⟨_, _, _, e, _⟩ := (f.mem_leg).mp k'
    cases e
    rfl

def rowTerm (s : Slot) (n : ℕ) :
    VertexOperation (Cell.color σ (b.src f).vertices_sub) .band where
  vertexInput := none
  bandWord r := if r = 0 then f.rowWord χ ψ s n else []
  core := by simp
  band := by
    intro r j _
    split
    · next h =>
      intro k
      obtain ⟨_, _, _, _, rfl, rfl⟩ := Tile.mem_tint_rowWord.mp k
      exact ⟨rfl, h, fun e => by rw [b.sign e, ψ.square]⟩
    · simp
  nodup _ := by
    split
    · exact (linear_twist ..).mpr Tile.rowWord_linear
    · simp [LinearWord]
  unique := by
    intro _ _ _ _ _
    split <;> split <;> simp [*]

variable {i' : Seam} {s' : Slot} {n' : ℕ}

lemma used_site_site {h : i ∈ y.vertices} {k : i' ∈ x.vertices} :
    Cell.site i' k ∈ (f.siteTerm b i h).used ↔ i = i' := by
  constructor
  · rintro (p|⟨s,_,p⟩)
    · unfold siteTerm at p
      change x.root i = _ at p
      unfold Tile.root at p
      split at p
      · cases Option.some.inj p; rfl
      · cases p
    · obtain ⟨_, _, _, p, _⟩ := f.mem_leg.mp p; cases p
  · rintro rfl
    left; exact dite_eq_left k

lemma used_site_row {h : i ∈ y.vertices} {k : n < x.width s} :
    Cell.row s n k ∈ (f.siteTerm b i h).used ↔ f.MapsToEndpoint i s n := by
  constructor
  · rintro (p|⟨_,_,p⟩)
    · change x.root i = _ at p
      unfold Tile.root at p
      split at p <;> cases p
    · obtain ⟨_, _, m, p, _⟩ := f.mem_leg.mp p
      cases p
      exact m
  · intro m
    exact .inr ⟨s, _, f.mem_leg.mpr ⟨n, k, m, rfl, rfl⟩⟩

lemma used_row {j : Cell x} :
    j ∈ (f.rowTerm b s n).used ↔
      ∃ a, ∃ h : a < x.width s, f.rowMap s n ≤ a ∧ a < f.rowMap s (n+1) ∧
        j = .row s a h := by
  constructor
  · rintro (p|⟨_,_,p⟩)
    · cases p

    · dsimp only [rowTerm] at p
      split at p
      · obtain ⟨a, h, k, l, e, _⟩ := Tile.mem_tint_rowWord.mp p
        exact ⟨a, h, k, l, e⟩
      · cases p
  · rintro ⟨a, h, k, l, rfl⟩
    right
    exact ⟨0, _, Tile.mem_tint_rowWord.mpr ⟨a, h, k, l, rfl, rfl⟩⟩

def term : (j : Cell y) → VertexOperation (Cell.color σ (b.src f).vertices_sub)
    (Cell.color σ b.fit.vertices_sub j)
  | .site i h => f.siteTerm b i h
  | .row s n _ => f.rowTerm b s n

lemma used_site (i : Seam) (k : i ∈ x.vertices) (j : Cell y) :
    Cell.site i k ∈ (f.term b j).used ↔ j = .site i (f.vertices_mono k) := by
  cases j with
  | site i h => rw [Cell.site.injEq]; exact f.used_site_site b (h := h)
  | row s n h =>
    change Cell.site i k ∈ (f.rowTerm b s n).used ↔ _
    simp [used_row]

lemma row_row {k : a < x.width s} :
    Cell.row s a k ∈ (f.rowTerm b s' n).used ↔
      s = s' ∧ f.rowMap s n ≤ a ∧ a < f.rowMap s (n+1) := by
  rw [used_row]
  constructor
  · rintro ⟨_, _, q, t, e⟩; cases e; exact ⟨rfl, q, t⟩
  · rintro ⟨rfl, q, t⟩; exact ⟨_, k, q, t, rfl⟩

lemma existsUnique_target (j : Cell x) : ∃! w : Cell y, j ∈ (f.term b w).used := by
  cases j with
  | site i h =>
      exact ⟨_, (f.used_site b i h _).mpr rfl, fun _ => (f.used_site b i h _).mp⟩
  | row s n hn =>
    have r := f.admissible s
    by_cases low : n < f.rowMap s 0
    · have hl : lo s ∈ y.vertices := by
        by_contra h
        rw [r.start h] at low
        omega
      refine ⟨.site (lo s) hl, (f.used_site_row b (h := hl)).mpr (.inl ⟨rfl, low⟩), ?_⟩
      rintro (⟨i,k⟩|⟨_,a,_⟩) w
      · rcases (f.used_site_row b (h := k)).mp w with ⟨rfl,_⟩|⟨_,e⟩
        · rfl
        · exact (low.not_ge ((r.mono (Nat.zero_le _)).trans e)).elim
      · exact (low.not_ge ((r.mono (Nat.zero_le a)).trans
          (((f.row_row b).mp w).2.1))).elim

    by_cases high : f.rowMap s (y.width s) ≤ n
    · have hh : hi s ∈ y.vertices := by
        by_contra h
        rw [r.finish h] at high
        omega
      refine ⟨.site (hi s) hh, (f.used_site_row b (h := hh)).mpr (.inr ⟨rfl, high⟩), ?_⟩
      rintro (⟨i,k⟩|⟨_,a,e⟩) w
      · rcases (f.used_site_row b (h := k)).mp w with ⟨_,e⟩|⟨rfl,_⟩
        · exact (low e).elim
        · rfl
      · obtain ⟨rfl, _, l⟩ := (f.row_row b).mp w
        exact (l.not_ge ((r.mono e).trans high)).elim

    have ex (m : ℕ) (e : n < f.rowMap s m) :
        ∃ a, a < m ∧ f.rowMap s a ≤ n ∧ n < f.rowMap s (a+1) := by
      induction m with
      | zero => contradiction
      | succ m ih =>
        by_cases k : n < f.rowMap s m
        · obtain ⟨a, u, v, w⟩ := ih k
          exact ⟨a, Nat.lt_succ_of_lt u, v, w⟩
        · exact ⟨m, Nat.lt_succ_self _, le_of_not_gt k, e⟩
    obtain ⟨a, ha, k, l⟩ := ex _ (lt_of_not_ge high)
    refine ⟨.row s a ha, (f.row_row b).mpr ⟨rfl, k, l⟩, ?_⟩
    rintro (⟨i,h⟩|⟨_,a',_⟩) w
    · rcases (f.used_site_row b (h := h)).mp w with ⟨_,e⟩|⟨_,e⟩ <;> contradiction

    · obtain ⟨rfl, h, t⟩ := (f.row_row b).mp w
      rcases lt_trichotomy a a' with e|rfl|e
      · exact (l.not_ge ((r.mono e).trans h)).elim
      · rfl
      · exact (t.not_ge ((r.mono e).trans k)).elim

def contextMap :
    x.indexedColors σ (b.src f).vertices_sub ⟶ y.indexedColors σ b.fit.vertices_sub where
  term := f.term b
  disjointInputs := fun {_ _ _} h k => (f.existsUnique_target b _).unique h k

lemma total : Inputs.Total (f.contextMap b) :=
  fun j => (f.existsUnique_target b j).exists

lemma root_site (i : Seam) (h) :
    ((f.contextMap b).term (.site i h)).vertexInput = x.root i := rfl

lemma inputs_site (i : Seam) (h) :
    ((f.contextMap b).term (.site i h)).bandWord = f.leg χ i := rfl

lemma root_row (s n h) :
    ((f.contextMap b).term (.row s n h)).vertexInput = none := rfl

lemma inputs_row (s n h r) :
    ((f.contextMap b).term (.row s n h)).bandWord r = if r = 0 then f.rowWord χ ψ s n else [] := rfl

set_option backward.isDefEq.respectTransparency false

/-- Column substitutes any row segment by the pulled segment. -/
lemma substitute_rowWord {a c : ℕ} (p : a ≤ c) (q : c ≤ y.width s) :
    relabel (y.rowWord ψ s a c) (fun j => ((f.contextMap b).term j).bandWord 0) =
      x.rowWord χ s (f.rowMap s a) (f.rowMap s c) := by
  induction c, p using Nat.le_induction with
  | base => rw [Tile.rowWord_self,Tile.rowWord_self,relabel_nil]
  | succ c p ih =>
    have r := f.admissible s
    rw [Tile.rowWord_succ p q, relabel_append, ih (Nat.le_of_lt q),
      relabel_cons, inputs_row, ite_eq_left rfl, relabel_nil, List.append_nil,
      rowWord, ← twist_mul, ψ.square, twist_one]
    exact (Tile.rowWord_add (r.mono p) (r.mono (Nat.le_succ c)) (r.le _)).symm

lemma leg_vac (h : i ∉ y.vertices) : f.leg χ i s = [] := by
  unfold leg
  split
  · next e =>
    subst i
    rw [(f.admissible s).start h, Tile.rowWord_self]
  split
  · next e =>
    subst i
    rw [(f.admissible s).finish h, Tile.rowWord_self, twist_nil]
  · rfl

lemma leg_seq (g : TileMap y z) :
    f.leg χ i s ++ relabel (g.leg ψ i s)
        (fun j => ((f.contextMap b).term j).bandWord 0) =
      (f.seq g).leg χ i s := by
  by_cases low : lo s = i
  · subst i
    rw [leg_low, leg_low, leg_low, substitute_rowWord _ _ (Nat.zero_le _) ((g.admissible s).le _)]
    exact (Tile.rowWord_add (Nat.zero_le _) ((f.admissible s).mono (Nat.zero_le _))
      ((f.admissible s).le _)).symm

  by_cases high : hi s = i
  · subst i
    rw [leg_high, leg_high, leg_high, relabel_twist, substitute_rowWord _ _
        ((g.admissible s).le _) le_rfl]
    conv =>
      rhs
      dsimp only [TileMap.seq, Function.comp_apply]
      rw [Tile.rowWord_add ((f.admissible s).mono ((g.admissible s).le (z.width s)))
          ((f.admissible s).le _) le_rfl,
        twist_append, ite_eq_left (rev_mirror s)]
  simp [leg, low, high]

lemma contextMap_seq (g : TileMap y z) (c : CompatibleTurns σ v z ψ φ) :
    f.contextMap b ≫ g.contextMap c = (f.seq g).contextMap (b.seq c) := by
  apply Inputs.hom_ext
  intro j
  rw [Inputs.term_comp, VertexOperation.sub_eq']
  cases j with
  | site i h =>
    apply VertexOperation.ext
    · rw [VertexOperation.vertexInput_sub, root_site, root_site]
      unfold Tile.root
      split
      · exact f.root_site b i _
      · next k =>
        rw [dite_eq_right (fun u => k (f.vertices_mono u))]
        rfl
    · funext s
      rw [VertexOperation.bandWord_sub, root_site, inputs_site, inputs_site, ←f.leg_seq b g]
      congr 1
      unfold Tile.root
      split
      · rfl
      · next k => exact (f.leg_vac k).symm
  | row s n h =>
    apply VertexOperation.ext
    · rw [VertexOperation.vertexInput_sub, root_row, root_row]; rfl
    · funext r
      rw [VertexOperation.bandWord_sub, root_row, inputs_row, inputs_row]
      split
      · rw [rowWord, relabel_twist,
          f.substitute_rowWord b ((g.admissible s).mono (Nat.le_succ n)) ((g.admissible s).le _)]
        rfl
      · rfl

/-- For endpoint-preserving row motion. -/
lemma site_var (whole : ∀ s, f.rowMap s 0 = 0 ∧ f.rowMap s (y.width s) = x.width s)
    (i : Seam) (h : i ∈ x.vertices) :
    ((f.contextMap b).term (.site i (f.vertices_mono h))) =
      LinearGrammar.var (x.indexedColors σ (b.src f).vertices_sub) (.site i h) := by
  apply VertexOperation.ext
  · rw [root_site, Tile.root, dite_eq_left h, VertexOperation.var_eq',
        VertexOperation.vertexInput_var, ite_eq_right]
    intro e; cases e
  · funext s
    rw [inputs_site, VertexOperation.var_eq', VertexOperation.bandWord_var, ite_eq_right]
    · simp only [leg, (whole s).1, (whole s).2, Tile.rowWord_self, twist_nil, ite_self]
    · rintro ⟨e, _⟩; cases e

lemma row_var (b : CompatibleTurns σ v y χ χ)
    {n a} {s : Slot} (h : n < x.width s) (k : a < y.width s)
    (e : f.rowMap s a = n) (e' : f.rowMap s (a+1) = n+1) :
    ((f.contextMap b).term (.row s a k)) =
      LinearGrammar.var (x.indexedColors σ (b.src f).vertices_sub) (.row s n h) := by
  apply VertexOperation.ext
  · rw [root_row, VertexOperation.var_eq', VertexOperation.vertexInput_var, ite_eq_left]
    rfl
  · funext r
    rw [inputs_row, VertexOperation.var_eq', VertexOperation.bandWord_var]
    simp only [and_iff_right (by rfl : (x.indexedColors σ (b.src f).vertices_sub).color (.row s n h) = .band)]
    split
    · rw [rowWord, e, e', Tile.rowWord_unit h, twist_singleton, χ.square]
    · rfl

lemma contextMap_id (h : Admissible χ σ v x) :
    (TileMap.id x).contextMap (.same h) = 𝟙 _ := by
  apply Inputs.hom_ext
  intro j
  rw [Inputs.term_id]
  cases j with
  | site i h =>
    exact site_var _ _ (fun _ => ⟨min_eq_right (Nat.zero_le _), min_self _⟩) i h
  | row s n h => exact row_var _ _ h h (min_eq_right h.le) (min_eq_right h)

end TileMap

end HorizontalDescent.TileDiagram

end

end OAI.Geometry.ExoticSphere
