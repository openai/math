module

public import OAI.NumberTheory.Langlands.AG.ECy.Clip
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.TetherComp
public import OAI.NumberTheory.Langlands.AG.Cup.Shift
import OAI.NumberTheory.Langlands.AG.ClipTether
import OAI.NumberTheory.Langlands.AG.Cup.Joint

/-!
# Pitching a cup intersection along a possibly non-cartesian square
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace Cup

open GD

variable {k : Type} [Field k]
variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable [ChartDimAPI k] [ECyAPI k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [CarrierAPI k] [API k]
variable {O O' X X' : Space k} {G : GD O} {G' : GD O'} {H : GD X} {H' : GD X'}
variable {d d' n n' : ℤ} {μ : Degree G d} {ν : Degree G' d'}
variable {f : X ⟶ O} {f' : X' ⟶ O'} {p : O' ⟶ O} {u : X' ⟶ X}
variable {α : Tether p} {c : ℝ}

lemma Shift.pitch (h : Shift μ ν α c) (hμ : μ.Valid) (hν : ν.Valid)
    (P : Map G' G p) (F : Map H G f) (F' : Map H' G' f') (U : Map H' H u)
    (hf : Cart F) (hf' : Cart F')
    (e : f' ≫ p = u ≫ f) (a : F'.arr ≫ P.arr = U.arr ≫ F.arr)
    {ls : List H.lineR} (t : Ticket G d n H f ls)
    (hx' : Charted X') (dx' : DimLE X' n') (hn : n - n' = d - d')
    {z : ECy X n} {z' : ECy X' n'}
    (hg : PQPProper (pb.lift f' u e))
    (hz : ECy.push (pb.lift f' u e) z' = α.app (pb.isPullback ..) n' z) :
    ν.cup.app H' f' (ls.map (linePull U)) z' = c * μ.cup.app H f ls z := by
  have s := pb.isPullback p f
  have st : Stage G' (joint P F) (pb.fst ..) :=
    ⟨hν.charted.pullback t.charted hμ.charted s, t.proper.base s.flip, _, joint_cart P F hf⟩
  have d := h.dim s t.charted t.dim hn
  let V := joint_snd P F
  let J := joint_lift P F F' U e a
  have hc : Cart J := Cart.of_trans (by exact hf') (joint_cart P F hf)
  have ht : ∀ x ∈ ls.map (linePull V), x ∈ port (joint P F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact port_pull (t.port y hy) V
  rw [← h.cup hμ hν s t st V hn, ← hz,
    hν.laws.push st d hx' dx' hg J hc ht]
  have hl : (ls.map (linePull V)).map (linePull J) = ls.map (linePull U) := by
    simp only [List.map_map, Function.comp_def, ← linePull_trans]
    rfl
  rw [hl]
  rfl

lemma Shift.pitch_clip (h : Shift μ ν α c) (hμ : μ.Valid) (hν : ν.Valid)
    (P : Map G' G p) (F : Map H G f) (F' : Map H' G' f') (U : Map H' H u)
    (hf : Cart F) (hf' : Cart F')
    (e : f' ≫ p = u ≫ f) (a : F'.arr ≫ P.arr = U.arr ≫ F.arr)
    {ls : List H.lineR} (t : Ticket G d n H f ls)
    (hx' : Charted X') (dx' : DimLE X' n') (hn : n - n' = d - d')
    {z : ECy X n} {z' : ECy X' n'}
    (hg : PQPProper (pb.lift f' u e))
    (hz : ECy.push (pb.lift f' u e) z' = α.app (pb.isPullback ..) n' z)
    (room : Tether.Room p (d - d'))
    (s : Set X.Pt) (s' : Set X'.Pt)
    (hs : ∀ x, HasDim x n' → HasDim (ptMap u x) n → (ptMap u x ∈ s ↔ x ∈ s')) :
    ν.cup.app H' f' (ls.map (linePull U)) (ECy.clip s' z') =
      c * μ.cup.app H f ls (ECy.clip s z) := by
  apply h.pitch hμ hν P F F' U hf hf' e a t hx' dx' hn hg
  have b := pb.isPullback p f
  have r := room.base b
  rw [← h.valid.clip_app room b t.charted t.dim hn s, ← hz,
    ECy.clip_push' (r.source t.charted) hx' hg (r.source_dim t.charted t.dim hn) dx' _ s']
  intro x hx hd
  have top := r.top t.charted t.dim hn hd
  rw [Set.mem_preimage, ← ptMap_comp]
  rw [← ptMap_comp] at top
  exact hs x hx top

end Cup
end OAI.NumberTheory.Langlands.AG
