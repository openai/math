module

public import OAI.NumberTheory.Langlands.BlochKato.Square.PairSweep
import OAI.NumberTheory.Langlands.BlochKato.Square.Discard
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Sweep count from exact pair tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

namespace Nearly

variable {B : Bouquet} {u v : Width} {P : B.Crown → B.Crown → Prop}

theorem swap {x y} (h : Nearly u v P x y) :
    Nearly v u (fun t s => P s t) y x := by
  intro ε hε
  obtain ⟨s,t,hs,ht,hp,a,b⟩ := h _ hε
  exact ⟨_,_,ht,hs,hp,b,a⟩

variable (merge : ∀ ⦃x y s t⦄, P x y → P s t → P (x ⊔ s) (y ⊓ t))
include merge

theorem sup {x z y} (h : Nearly u v P x y) (k : Nearly u v P z y) :
    Nearly u v P (x ⊔ z) y := by
  intro ε hε
  obtain ⟨s,t,hs,ht,hp,a,b⟩ := h _ (half_pos hε)
  obtain ⟨r,o,hr,ho,hq,c,d⟩ := k _ (half_pos hε)
  refine ⟨_,_,sup_le_sup hs hr, inf_le_left.trans ht,merge hp hq, ?_, ?_⟩
  · rw [Pi.sup_apply, Pi.sup_apply]
    exact lt_of_le_of_lt ((le_add_of_nonneg_right (gap_nonneg ..)).trans
      (gap_sup_add_gap_inf ..)) (by linarith)
  · rw [Pi.inf_apply]
    nth_rw 1 [← inf_idem (y v)]
    exact lt_of_le_of_lt ((le_add_of_nonneg_left (gap_nonneg ..)).trans
      (gap_sup_add_gap_inf ..)) (by linarith)

theorem iSup_left {ι : Sort*} [Nonempty ι] {x : ι → B.Crown} {y}
    (h : ∀ i, Nearly u v P (x i) y) :
    Nearly u v P (⨆ i, x i) y := by
  let X := ⨆ i, x i
  let S := {s | s ≤ X ∧ Nearly u v P s y}
  let f (i) : S := ⟨_, le_iSup x i, h i⟩
  have : Nonempty S := ‹Nonempty ι›.map f
  have hd : Directed (· ≤ ·) (fun s : S => s.val) :=
    fun s t => ⟨⟨_, sup_le s.property.1 t.property.1,
      sup merge s.property.2 t.property.2⟩, le_sup_left, le_sup_right⟩
  have hd' : Discard X (fun s => Nearly u v P s y) := by
    refine Discard.of_directed hd (iSup_le fun i => le_iSup (fun s : S => s.val) (f i)) ?_
    intro s
    rw [inf_of_le_right s.property.1]
    exact s.property.2
  intro ε hε
  obtain ⟨z,hz,k,a⟩ := hd' u _ (half_pos hε)
  obtain ⟨s,t,hs,ht,hp,b,c⟩ := k _ (half_pos hε)
  exact ⟨_,_,hs.trans hz,ht,hp,
    (gap_triangle (X u) (z u) _).trans_lt (by linarith),
    c.trans (half_lt_self hε)⟩

end Nearly

namespace PairSweep

variable {C : Canopy} (T : PairSweep C) {u v : Width} {z x y : C.Crown}

def near (u v z) := Nearly u v (T.pass u v z)

theorem near_mask (h : T.near u v z x y) (U V : Set Width) (Z : C.Crown)
    (le : u ∈ U → v ∈ V → z (u+v) ≤ Z (u+v)) :
    T.near u v Z (mask U x) (mask V y) := by
  intro ε hε
  obtain ⟨s,t,hs,ht,hp,a,b⟩ := h _ hε
  refine ⟨mask U s, mask V t, mask_mono (by rfl) hs, mask_mono (by rfl) ht,
    T.mask_pass hp U V Z le, ?_, ?_⟩
  · unfold mask; split
    · exact a
    · simpa using hε
  · unfold mask; split
    · exact b
    · simpa using hε

theorem near_move (h : T.near u v z x y) (p q) (Z : C.Crown)
    (le : C.shift (p+q) z ≤ Z) :
    T.near (u+C.wt p) (v+C.wt q) Z (C.shift p x) (C.shift q y) := by
  intro ε hε
  obtain ⟨s,t,hs,ht,hp,a,b⟩ := h _ hε
  exact ⟨_,_,C.mono _ hs, C.mono _ ht, T.move hp p q Z le,
    by rwa [C.gap_shift], by rwa [C.gap_shift]⟩

theorem near_join {ι : Type} [Nonempty ι] {s t : ι → C.Crown}
    (h : ∀ i j, T.near u v z (s i) (t j)) :
    T.near u v z (⨆ i, s i) (⨆ j, t j) := by
  apply Nearly.iSup_left (fun _ _ _ _ hx hy => (T.merge hx hy).1)
  intro i
  change Nearly u v (fun x y => T.pass u v z x y) _ _
  exact Nearly.swap (P := fun y x => T.pass u v z x y)
    (Nearly.iSup_left (fun _ _ _ _ hx hy => (T.merge hx hy).2)
      (fun j => Nearly.swap (h i j)))

variable {D : DivSys}

theorem near_gen (O : Orchard C D) (i : Bool) {s t : ℝ}
    (hs : Sweeps T x y) (hz : O.R.Natural z) (hl : x ⊓ y ≤ z) :
    T.near u v (O.spread i z t) (O.spread i x s) (O.spread i y (t-s)) := by
  let Z := O.spread i z t
  have hn : O.R.Natural Z := O.A.natural_gen O.rich (room_below i t) hz
  have h₁ a b : T.near a b Z (mask (below i s) x) (mask (below i (t-s)) y) := by
    refine T.near_mask (hs a b) _ _ _ (fun ha hb => (hl _).trans (O.A.gen_full ?_ z))
    change a i + b i < t
    linarith [show a i < s from ha, show b i < t-s from hb]
  have : Nonempty {p : D.pr // 0 ≤ p} := ⟨0,le_rfl⟩
  conv =>
    arg 5; rw [Orchard.spread, Palette.gen, iSup_subtype']
  conv =>
    arg 6; rw [Orchard.spread, Palette.gen, iSup_subtype']
  apply T.near_join
  intro p q
  rw [← sub_add_cancel u (C.wt (O.A.ink p)), ← sub_add_cancel v (C.wt (O.A.ink q))]
  exact T.near_move (h₁ _ _) _ _ _ (hn.shift_le _)

open Filter Topology

private theorem lim_len {B : Bouquet} (p) (x : B.Crown) (s : ℕ → B.Crown)
    {ε : ℕ → ℝ} (h : Tendsto ε atTop (𝓝 0))
    (le : ∀ n, s n ≤ x)
    (error : ∀ n, gap (x (fun _ => p)) (s n (fun _ => p)) < ε n) :
    Tendsto (fun n => diagonalLen p (s n)) atTop (𝓝 (diagonalLen p x)) := by
  have k := (tendsto_const_nhds (x := diagonalLen p x)).sub h
  rw [sub_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le k tendsto_const_nhds
    (fun n => ?_) (fun n => rk_mono (le n _))
  exact (sub_le_comm.mp ((sub_le_sub_left (rk_mono inf_le_right) _).trans (error n).le))

theorem near_count {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (x y : ℕ → C.Crown) (hx : Monotone x)
    (h : ∀ k, T.near (fun _ => p) (fun _ => q) z (x (k+1)) (y k)) :
    ∑ k ∈ Finset.range n,
      (diagonalLen p (x (k+1)) - diagonalLen p (x k)) * diagonalLen q (y k) ≤
      diagonalLen (p+q) z * q ^ 2 := by
  obtain ⟨ε,_,pos,hε⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose s t hs ht pass e d using fun j k => h k _ (pos j)
  have term k :=
    ((lim_len p (x (k+1)) (fun j => s j k) hε
      (fun j => hs j k) (fun j => e j k)).sub_const (diagonalLen p (x k))).mul
      (lim_len q (y k) (fun j => t j k) hε (fun j => ht j k) (fun j => d j k))
  exact le_of_tendsto (tendsto_finsetSum (Finset.range n) (fun k _ => term k))
    (.of_forall fun j => T.count hp hq n z x _ _ hx (hs j) (pass j))

end PairSweep

open ArithmeticIntersections.Packet

theorem Orchard.count_of_sweeps {C : Canopy} {D : DivSys} (O : Orchard C D)
    [MulAction Sym C.Crown]
    (h : ∀ x y, O.R.Natural x → O.R.Natural y → Apart x y → ∃ T, Sweeps T x y) :
    O.Count := by
  intro i x y z hx hy hz hl ha p q hp hq n t u hu
  obtain ⟨T,hs⟩ := h x y hx hy ha
  refine T.near_count hp hq n
    (fun k => O.spread i x (u k)) (fun k => O.spread i y (t-u (k+1))) ?_
    (fun k => T.near_gen O i hs hz hl)
  intro j k h
  apply O.A.gen_mono
  exact fun w hw => (show w i < _ from hw).trans_le (hu h)

end OAI.NumberTheory.Langlands.BlochKato.Square
