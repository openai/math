module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Auxiliary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Ground
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Restore

/-!
# Uniform table theorem

The induction on arity. Supply one pivot (all plus signs)
for the new arity; in heavy configurations this is just zero,
otherwise obtained by restoring the local binned results.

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

def Tile.top (F : Table P) := F.entry (fun _ => true)

lemma Tile.top_see (F : Table P) (s p) : F.top.see s p = F.rows s p plus :=
  Tile.entry_see ..

namespace Layout

def globalDepth (N n d) := localDepth N n d + (n+1)+1+2

lemma global_ge (N n d) : d ≤ globalDepth N n d := by
  unfold globalDepth localDepth; omega

structure Key (L : Layout P) (n d : ℕ) (F : Table P)
    (s : Finset ℕ) (p : ℕ → P) (g : Loom) : Prop where
  solid : Solid s g
  display : Perform L.μ s (globalDepth L.N n d) g
  taut {c : Pixel} {f e x z} :
    Row c.v s f e x z →
    Taut s plus g (fun i => F.rows (s.erase i) p plus)
      (L.w (n+1)) (L.cut ∘ p) f c x z

variable {L : Layout P} {n d : ℕ} {F : Table P}
    {s : Finset ℕ} {p : ℕ → P} (room : n < L.N) (old : L.Stage n d F)

namespace Stage

include old

lemma base_solid (len : s.card = n+1) (p) :
    Solid s ((Ground.base L.cut F.top).see s p) := by
  apply Ground.solid
  intro u lt
  rw [Tile.top_see]
  exact old.solid (by have := Finset.card_lt_card lt; omega) _ _

lemma base_taut {c : Pixel} {f e x z}
    (row : Row c.v s f e x z) (len : s.card = n+1) (p) :
    Taut s plus ((Ground.base L.cut F.top).see s p)
      (fun i => F.rows (s.erase i) p plus) (L.w (n+1)) (L.cut ∘ p) f c x z := by
  simp only [← Tile.top_see]
  refine Ground.taut _ _ (L.w_nn _) (fun _ _ => L.cut_pos _) ?_ row
  intro u lt
  have lu : u.card ≤ n := by have := Finset.card_lt_card lt; omega
  simp only [Tile.top_see]
  exact ⟨old.solid lu p plus, fun _ _ r =>
    ((old.sharp lu p r).mono (L.w_mono n.le_succ)).taut (old.edge lu p) plus⟩

include room

lemma heavy (len : s.card = n+1) (h : ¬ L.light (bag s p)) : L.Key n d F s p 0 := by
  refine ⟨.zero,Display.zero,?_⟩
  intro c f e x z row
  apply (old.base_taut row len p).of_agree
  intro _
  obtain ⟨i,hi,d⟩ := L.downside (len.trans_le room) h
    ((le_add_of_nonneg_right row.tail).trans row.total.le) room
  rw [old.base_taut row len p hi d,ite_eq_right (by simp [plus])]
  rfl

lemma lit (len : s.card = n+1) (h : L.light (bag s p))
    (f : Bool → ℕ → Tile (Pin P))
    (loc : ∀ b l j, L.Spot n d F b l s (pair p j) ((f b l).see s (pair p j))) :
    L.Key n d F s p ((Restore.restore L.μ f (Ground.base L.cut F.top)).see s p) := by
  let ground := Ground.base L.cut F.top
  let K : Seats.Regime :=
    { μ := L.μ
      nn := L.μ_pos.le
      s := s
      base := ground.see s p
      solid := old.base_solid len p
      hole := fun v => Off s (L.w (n+1)) (L.cut ∘ p) v.1
      escape := by
        intro a c x row tight seat use
        have := L.inside (len.trans_le room) h room tight
        cases seat with
        | some i => exact this.1 i use
        | none => unfold Seats.read; linarith [this.2,row.total] }
  have cells (b l j) : Restore.Localized K b l j (localDepth L.N n d)
      ((f b l).see K.s (pair p j)) :=
    ⟨(loc b l j).solid, (loc b l j).display, fun row hole bx bz =>
      ((loc b l j).taut row bx bz).agree (old.base_taut row len p) hole⟩
  have g := Restore.restore_global f (ground := ground) rfl cells
  have ks : K.s.card = n+1 := len
  rw [ks] at g
  exact ⟨g.solid, g.display, fun row => (old.base_taut row len p).of_agree (g.agrees row)⟩

lemma key :
    ∃ G : Tile P, ∀ s p, s.card = n+1 → L.Key n d F s p (G.see s p) := by
  classical
  choose f hf using spot_tile room old
  refine ⟨Tile.select (fun m => if L.light m then
    Restore.restore L.μ f (Ground.base L.cut F.top) else 0), ?_⟩
  intro s p len
  rw [Tile.select_see]
  split
  · next h => exact old.lit room len h f (fun b l j => hf b l s (pair p j) len h)
  · exact old.heavy room len ‹_›

lemma succ :
    ∃ T, L.Stage (n+1) (globalDepth L.N n d + 1 + (n+1)) T := by
  obtain ⟨G,key⟩ := old.key room
  let T := Tile.capstone (n+1) F (fun _ => true) G
  have even (s p) : T.Even s p := Tile.fill_even ..
  have back {s : Finset ℕ} (l : s.card ≤ n) (p) : T.rows s p = F.rows s p := by
    refine Tile.unique_rows _ _ (fun _ _ => even ..)
      (fun u le => old.edge ((Finset.card_le_card le).trans l) p)
      (ε := (fun _ => true) ∘ p) ?_
    intro u le
    unfold T
    rw [Tile.capstone,Tile.fill_base,Tile.select_see,card_bag,
      ite_eq_right (by have := Finset.card_le_card le; omega), Tile.entry_see]
  have pivot {s : Finset ℕ} (l : s.card ≤ n+1) (p) : L.Key n d F s p (T.rows s p plus) := by
    rcases Nat.eq_or_lt_of_le l with len|less
    · unfold T
      rw [Tile.capstone,show plus = (fun _ => true) ∘ p from rfl,Tile.fill_base,
        Tile.select_see,card_bag,ite_eq_left len]
      exact key s p len
    have l' := Nat.le_of_lt_succ less
    rw [back l']
    exact ⟨old.solid l' p plus, (old.display l' p plus).mono (global_ge ..),
      fun row => ((old.sharp l' p row).mono (L.w_mono n.le_succ)).taut (old.edge l' p) plus⟩
  have lt {s : Finset ℕ} (l : s.card ≤ n+1) {i} (hi : i ∈ s) : (s.erase i).card ≤ n :=
    Nat.le_of_lt_succ ((Arena.less hi).trans_le l)
  have edge {s : Finset ℕ} (l : s.card ≤ n+1) (p) :
      Edge s (T.rows s p) (fun i => F.rows (s.erase i) p) :=
    (even s p).change (fun _ hi => back (lt l hi) p)
  refine ⟨T,?_,fun _ => even _,?_,?_,?_⟩
  · intro p ε
    rw [back (by simp)]
    exact old.empty p ε
  · intro s l p
    exact (edge l p).solid (pivot l p).solid (fun _ hi => old.solid (lt l hi) p)
  · intro s l p ε
    exact ((edge l p).display (pivot l p).display
      (fun _ hi η => (old.display (lt l hi) p η).mono (global_ge ..)) ε).mono (by omega)
  · intro s l p c _ _ _ _ row
    exact (edge l p).sharp
      (fun _ hi => (old.sharp (lt l hi) p (row.erase hi)).mono (L.w_mono n.le_succ))
      ((pivot l p).taut row)

end Stage

variable (L)

/-- Abstract depth bound for the table. -/
def depth (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => globalDepth N n (depth N n) + 1 + (n+1)

/-- Uniform table existence. -/
theorem stage (n : ℕ) (room : n ≤ L.N) : ∃ F, L.Stage n (depth L.N n) F := by
  induction n with
  | succ n ih =>
    obtain ⟨F,h⟩ := ih (by omega)
    exact h.succ room
  | zero =>
    let T : Table P := ⟨fun _ _ _ _ z => z⟩
    refine ⟨T,fun _ _ => rfl,?_,?_,?_,?_⟩
    · intro s hs p
      exact ⟨fun _ => rfl,by simp [show s = ∅ by simpa using hs]⟩
    · intro s hs p ε D k
      constructor
      intro _ _ _ _ C x a z b _ hz
      rw [show s = ∅ by simpa using hs, Finset.sum_empty, zero_add]
      exact hz
    · intro s hs p ε _ _ _ hall x z _ hz
      exact hall.ops.wire hz.wire
    · intro s hs p _ _ _ _ _ _ i hi
      simp [show s = ∅ by simpa using hs] at hi

end Layout

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
