module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Fusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Jitter

/-!
# Building auxiliary tables

Fit to the arena of one top-level bin combination.
Inductively add one new arity for the auxiliary tables.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

variable {P : Type}

def echo : Loom := fun _ _ _ _ z => z

namespace Tile

def stitch (k : ℕ) (f g : Table P) : Table P :=
  branch (fun m => if Multiset.card m < k then f else g)

lemma back {k} {s : Finset ℕ} (l : s.card < k) (f g : Table P) (p) :
    (stitch k f g).rows s p = f.rows s p := by
  rw [stitch,branch_rows,card_bag,ite_eq_left l]

lemma here {k} {s : Finset ℕ} (l : s.card = k) (f g : Table P) (p) :
    (stitch k f g).rows s p = g.rows s p := by
  rw [stitch,branch_rows,card_bag,ite_eq_right (by omega)]

end Tile

namespace Layout

/-- Data at step n of the main induction. -/
structure Stage (L : Layout P) (n d : ℕ) (F : Table P) : Prop where
  empty (p ε) : F.rows ∅ p ε = echo
  edge {s : Finset ℕ} : s.card ≤ n → ∀ p, F.Even s p
  solid {s : Finset ℕ} : s.card ≤ n → ∀ p ε, Solid s (F.rows s p ε)
  display {s : Finset ℕ} : s.card ≤ n → ∀ p ε, Perform L.μ s d (F.rows s p ε)
  sharp {s : Finset ℕ} : s.card ≤ n → ∀ p {c : Pixel} {a e x z},
    Row c.v s a e x z → Sharp s (F.rows s p) (L.w n) (L.cut ∘ p) a c x z

namespace Arena

variable {L : Layout P} {n : ℕ} (a : L.Arena n) (F : Table P)

abbrev PairT (P : Type) := Bool → Table (Pin P)

def duet (R : PairT P) (s : Finset ℕ) (p : ℕ → Pin P) : Duo :=
  fun σ => (R σ).rows s p

structure Split (k e : ℕ) (R : PairT P) : Prop where
  edge {s p} : a.Active s p → s.card < k → ∀ σ, (R σ).Even s p
  sum {s p} : a.Active s p → s.card < k → both (duet R s p) = F.rows s (Prod.fst ∘ p)
  cert {s p} : a.Active s p → s.card < k →
    (a.jaw p).Cert s (duet R s p) (B L.N k) e

/-- Response uses zero anchors. -/
def response (R : PairT P) : PairT P :=
  fun σ => (R σ).grow (a.pivot σ) 0

def point (k) :=
  if a.focus k < 0 then a.focus k - L.μ/2 else a.focus k + L.μ/2

def old : Table (Pin P) :=
  F.pull (fun x => (x.1.1,x.2))

lemma old_rows (s p) : (old F).rows s p = F.rows s (Prod.fst ∘ p) := by
  funext ε
  rw [old,Tile.rows,Tile.pull_see]
  rfl

def fuse (G : PairT P) : PairT P :=
  fun σ => Tile.branch fun k =>
    G σ + ⟨fun D n w m z =>
      (old F - (G true + G false)).raw D n w m
        (fin D (aisle a.side) (a.point k) (!σ) z)⟩

lemma fused (G s p) : duet (a.fuse F G) s p =
    Jaw.fusion (duet G s p) (F.rows s (Prod.fst ∘ p)) (a.jaw p).aisle
      (a.point (bag s p)) := by
  funext σ
  rw [duet,fuse,Tile.branch_rows,← old_rows]
  rfl

variable {a F} {s : Finset ℕ} {p : ℕ → Pin P} {R : PairT P} {k e d : ℕ}

lemma less {i} (hi : i ∈ s) : (s.erase i).card < s.card :=
  Finset.card_lt_card (Finset.erase_ssubset hi)

namespace Split

variable (h : a.Split F k e R) (act : a.Active s p) (len : s.card = k)
include h act len

lemma launch : (a.jaw p).Launch s (duet (a.response R) s p)
    (fun i => duet R (s.erase i) p) (B L.N k) e where
  fine := a.fine act
  edge σ := Tile.grow_edge _ _ _ (fun t l =>
    h.edge (a.sub act l.1) ((Finset.card_lt_card l).trans_eq len) σ)
  anchor σ := by
    rw [duet,response,a.pivot_eq,Tile.grow_base]
    rfl
  child i hi := h.cert (a.sub act (Finset.erase_subset ..)) ((less hi).trans_eq len)

lemma child_sum : ∀ i ∈ s, both (duet R (s.erase i) p) = F.rows (s.erase i) (Prod.fst ∘ p) :=
  fun _ hi => h.sum (a.sub act (Finset.erase_subset ..)) ((less hi).trans_eq len)

lemma dock (kn : k ≤ n) (old : L.Stage n d F) (de : d ≤ e) :
    (a.jaw p).Dock s (duet (a.response R) s p)
      (fun i => duet R (s.erase i) p) (B L.N k) e
      (F.rows s (Prod.fst ∘ p)) (a.point (bag s p)) where
  toLaunch := h.launch act len
  near := by
    rw [point,focus_eq,abs_le]
    change -L.μ ≤ _ ∧ _ ≤ L.μ
    split <;> constructor <;> linarith [L.μ_pos]
  far := by
    change L.μ / 2 ≤ _
    rw [point,le_abs]
    split
    · right; linarith
    left; linarith
  edge_o := (old.edge (len.le.trans kn) _).change
    (fun i hi => (h.child_sum act len i hi).symm)
  solid_o := old.solid (len.le.trans kn) _
  display_o ε := (Display.via (old.display (len.le.trans kn) _ ε)
    (fun _ _ _ _ hand hx => Bin.high (s := a.side) hx L.μ_pos.le hand)
    (fun _ _ _ => id)).mono de
  sharp_o row := (old.sharp (len.le.trans kn) _ row).change
    (fun i _ => L.pay_in n k (a.wiggle p i))
  off ha := L.perturbed_off (a.size act) (a.lit act) a.room (kn.trans a.room.le)
    ha (fun i => (abs_le.mp (a.wiggle p i)).2)

end Split

lemma Split.extend (h : a.Split F k e R) (kn : k ≤ n) (old : L.Stage n d F) (de : d ≤ e) :
    ∃ T, a.Split F (k+1) (e+L.N+5) T := by
  let G := a.response R
  let T := fun σ => Tile.stitch k (R σ) (a.fuse F G σ)
  have back {s : Finset ℕ} (lt : s.card < k) (p) : duet T s p = duet R s p :=
    funext fun _ => Tile.back lt ..
  have here {s : Finset ℕ} (len : s.card = k) (p) := calc
    duet T s p = duet (a.fuse F G) s p := funext fun _ => Tile.here len ..
    _ = _ := a.fused F G s p
  refine ⟨T,?_,?_,?_⟩
  · intro s p act lt σ
    have l := Nat.lt_succ_iff.mp lt
    suffices Edge s (duet T s p σ) (fun i => duet R (s.erase i) p σ) from
      this.change (fun i hi => congrFun (back ((less hi).trans_le l) p).symm σ)
    rcases l.eq_or_lt with len|less
    · rw [here len]
      exact (h.dock act len kn old de).edge_fusion σ
    rw [back less]
    exact h.edge act less σ
  · intro s p act lt
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with len|less
    · rw [here len]; exact (h.dock act len kn old de).both_fusion
    rw [back less]; exact h.sum act less
  · intro s p act lt
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with len|less
    · rw [here len]
      exact (h.dock act len kn old de).certificate (a.size act) (B_nn ..)
    rw [back less]
    exact (h.cert act less).mono (B_mono _ (by omega)) (by omega)

variable (a)

theorem split_through (old : L.Stage n d F) (k) (kn : k ≤ n+1) :
    ∃ R, a.Split F k (d+k*(L.N+5)) R := by
  induction k with
  | zero =>
    refine ⟨0,?_,?_,?_⟩ <;> intro s p act lt <;> omega
  | succ k ih =>
    obtain ⟨R,h⟩ := ih (by omega)
    rw [Nat.succ_mul,← add_assoc,← add_assoc]
    exact h.extend (by omega) old (by omega)

end Arena

variable {L : Layout P} {n d : ℕ} {F : Table P}

def localDepth (N n d : ℕ) := d + (n+1)*(N+5) + 1 + (n+1) + 1

structure Spot (L : Layout P) (n d : ℕ) (F : Table P) (side : Bool) (low : ℕ)
    (s : Finset ℕ) (p : ℕ → Pin P) (g : Loom) : Prop where
  solid : Solid s g
  display : Display L.μ s (fun i D => Bin L.μ D (aisle side) true (p i).2)
    (fun D => Bin L.μ D (aisle side) false low) (localDepth L.N n d) g
  taut {c : Pixel} {f e x z} :
    Row c.v s f e x z →
    (∀ i ∈ s, Bin L.μ c.D (aisle side) true (p i).2 (x i)) →
    Bin L.μ c.D (aisle side) false low z →
    Taut s plus g (fun i => F.rows (s.erase i) (Prod.fst ∘ p) plus)
      (L.w (n+1)) (L.cut ∘ Prod.fst ∘ p) f c x z

namespace Arena

theorem top_tile (a : L.Arena n) (old : L.Stage n d F) :
    ∃ T : Tile (Pin P), ∀ s p, bag s p = a.top →
      L.Spot n d F a.side a.low s p (T.see s p) := by
  obtain ⟨R,h⟩ := a.split_through old (n+1) le_rfl
  let G := a.response R
  refine ⟨(G true + G false).entry (fun _ => true), ?_⟩
  intro s p top
  have len : s.card = n+1 := by rw [← card_bag s p,top,a.arity]
  have l := h.launch top.le len
  rw [Tile.entry_see]
  change L.Spot _ _ _ _ _ _ _ (both (duet G s p) plus)
  constructor
  · exact (l.solid true plus).add (l.solid false plus)
  · have := Display.add (l.display true plus) (l.display false plus)
    rw [len] at this
    exact this.via (fun _ _ _ _ _ => id) (by intros; trivial)
  · intro c f e x z row bins bz
    have on (σ) : Shift c (a.jaw p).aisle σ ((a.jaw p).focus s) (-(a.jaw p).μ) z := by
      rw [a.top_focus top]
      exact Shift.bin L.μ_pos.le bz row.right row.tail row.cap σ
    have sharp := (l.active row bins (on true)).add (l.active row bins (on false))
    exact (sharp.change (fun i _ => L.pay_out n a.room (a.wiggle p i))).taut
      (l.both_edge.change (h.child_sum top.le len)) plus

end Arena

theorem spot_tile (room : n < L.N) (old : L.Stage n d F) (side low) :
    ∃ T : Tile (Pin P), ∀ s p, s.card = n+1 → L.light (bag s (Prod.fst ∘ p)) →
      L.Spot n d F side low s p (T.see s p) := by
  have key (m : Multiset (Pin P)) (len : Multiset.card m = n+1)
      (lit : L.light (m.map Prod.fst)) :
      ∃ T : Tile (Pin P), ∀ s p, bag s p = m → L.Spot n d F side low s p (T.see s p) := by
    obtain ⟨a,rfl,rfl,rfl⟩ := arena side low len room lit
    exact a.top_tile old
  have : Nonempty (Tile (Pin P)) := ⟨0⟩
  choose! T h using key
  refine ⟨Tile.select T, fun s p len lit => ?_⟩
  rw [Tile.select_see]
  exact h _ (by rwa [card_bag]) (by rw [map_bag]; exact lit) s p rfl

end Layout

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
