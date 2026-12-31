module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Patch
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Panel.Round
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Coupler
import OAI.NumberTheory.Langlands.Grid.Expr
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Port.TensorLaws

/-!
# Match late rows via linked rounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Linking rounds -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Spin Mosaic Grid Port

namespace Panel

variable {S : WireSys W} (b : Panel S)

namespace Round

variable {b} {X Y : W} {r : Word → ℝ} {a : ℝ}

structure Linked (d : Dance r a) (l m : b.Round X Y) : Prop where
  test : l.t = m.t
  vertical : l.v = m.v
  schedule (i n) : l.s n = m.s (d.step i n)
  exchange (i : d.I) (s : Finset ℕ) :
    ∃ f : IsoA X X, ∀ n ∈ s, (l.u.p n).trans (.ofIso f) = m.u.p (d.step i n)

variable {d : Dance r a} {l m : b.Round X Y} (h : Linked d l m)
include h

lemma Linked.tails {f : IsoA X X} {i : d.I} {n : ℕ}
    (g : (l.u.p n).trans (.ofIso f) = m.u.p (d.step i n)) (k : ℕ) :
    S.ten.port (.ofIso (f.tensor (.refl Y))) (l.tail (n,k)) =
      m.tail (d.step i n,k) := by
  rw [ofIso_tensor]
  change seat S _ (.refl _) (seat S (l.u.p n) (l.v.p k) (b.P (l.s n) l.t)) = _
  rw [seat_seat, g, trans_refl, h.vertical, h.test, h.schedule i]

lemma Linked.fronts {f : IsoA X X} {i : d.I} {n : ℕ}
    (g : (l.u.p n).trans (.ofIso f) = m.u.p (d.step i n)) :
    row S (.ofIso (f.tensor (.refl Y))) (l.front n) = m.front (d.step i n) := by
  rw [front, row_row, pl, trans_assoc, ofIso_tensor, inl_trans_tensor,
    ← trans_assoc, g, h.schedule i, h.test]

open scoped CardWarp

variable [S.Complete]

lemma Linked.pair (i : d.I) :
    ∃ e : IsoA (X ⊗ₒ Y) (X ⊗ₒ Y),
      S.map e.hom ((d.piece i).eval l.tail) = (d.piece i).eval m.tail ∧
      row S (.ofIso e) ((hit (d.piece i) (d.step i)).eval l.full) ≤ m.front 0 := by
  obtain ⟨f, g⟩ := h.exchange i
    (insert (d.step i 0) ((d.piece i).inks.image Prod.fst))
  refine ⟨f.tensor (.refl Y), ?_, ?_⟩
  · rw [← S.ten.port_ofIso, port_eval, ← d.keep i m.tail]
    apply Expr.eval_congr_inks
    intro z hz
    exact h.tails (g z.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))) z.2
  · rw [full_hit]
    refine (row_mono S _ inf_le_right).trans ?_
    rw [h.fronts (g _ (Finset.mem_insert_self ..)), d.square i 0]

lemma Linked.seam (hz : Stitches S) (mx : S.mass X = 1) (my : S.mass Y = 1) :
    Seam S (price d l m) (b.P (l.s 0) l.t) (b.P (m.s 0) m.t) := by
  suffices Seam S (price d l m) (l.front 0) (m.front 0) from this.of_row
  rw [price, wins, eval_gather, eval_gather, eval_gather]
  refine patch hz (by rw [S.mass_tensor, mx, my, one_mul]) b.massC
    (fun i => (d.piece i).eval l.tail)
    (fun i => (d.piece i).eval m.tail)
    (fun i => (hit (d.piece i) (d.step i)).eval l.full)
    (l.front 0) (m.front 0) (fun i => ?_) (fun i => ?_) h.pair
  · rw [full_hit]; exact inf_le_left.trans inf_le_left
  · rw [full_hit]; exact inf_le_left.trans inf_le_right

end Round

end Panel

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

/-! ## Matching late rows -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Spin Mosaic Grid Port

namespace Panel

variable {S : WireSys W} (b : Panel S)

open scoped CardWarp

variable {b} {X Y : W} {r : Word → ℝ} {a : ℝ}

def beat (u : Rack b.R X) (v : Rack b.C Y)
    (c : ℕ → Bool) (x y t : ℕ) : b.Round X Y where
  s n := if c n then x else y
  t := t
  u := u
  v := v

lemma duet (u : Rack b.R X) (v : Rack b.C Y)
    (d : Dance r a) (x y t : ℕ) :
    Round.Linked d (beat (u.post (.inl X X)) v d.left x y t)
      (beat (u.post (.inr X X)) v d.right x y t) where
  test := rfl
  vertical := rfl
  schedule i n := by simp only [beat, d.move]
  exchange i s := by
    obtain ⟨f, h, _⟩ := sleeve_transfer u (u.select (d.step i) (d.square i).injective) s
    exact ⟨f, h⟩

variable {I : Type} {F : Filter I} {x y t : I → ℕ}
variable (xx : Tendsto x F atTop) (yy : Tendsto y F atTop) (tt : Tendsto t F atTop)
include xx yy tt

lemma late (u : Rack b.R X) (v : Rack b.C Y)
    (mx : S.mass X = 1) (my : S.mass Y = 1) (c : ℕ → Bool) :
    Round.Late F (fun k => beat u v c (x k) (y k) (t k)) where
  mx := mx
  my := my
  schedules n := by
    filter_upwards [xx.eventually (eventually_ge_atTop n),
      yy.eventually (eventually_ge_atTop n), tt.eventually (eventually_ge_atTop n)] with k p q r
    refine ⟨fun i => ?_, r⟩
    unfold beat
    dsimp
    split <;> assumption

variable [S.Complete]

theorem match_rows (h : Arrives r b.ins) (pk : Packs S.mass)
    (hz : Stitches S) (rh : Rhythm r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in F, Seam S ε (b.P (x k) (t k)) (b.P (y k) (t k)) := by
  obtain ⟨d⟩ := rh (ε / 20) (by linarith)
  obtain ⟨X, mx, ⟨u⟩⟩ := pk (fun _ => b.R) (fun _ => b.massR)
  obtain ⟨Y, my, ⟨v⟩⟩ := pk (fun _ => b.C) (fun _ => b.massC)
  have m : S.mass (X ⊗ₒ X) = 1 := by rw [S.mass_tensor, mx, one_mul]
  apply (Round.cheap h d
    (late xx yy tt (u.post (.inl X X)) v m my d.left)
    (late xx yy tt (u.post (.inr X X)) v m my d.right)).mono
  intro k cost
  have g := (duet u v d (x k) (y k) (t k)).seam hz m my
  have z := g.weaken (cost.trans (show 20 * (ε / 20) ≤ ε by linarith))
  simpa [beat, d.red, d.blue] using z

end Panel

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
