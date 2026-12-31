module

public import OAI.NumberTheory.Langlands.LimitBasic

/-! # BT limits from closed tile transfers -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

open BT Topology
open Filter hiding map_top map_sup map_inf

variable {I : Type} {X : I → Type} {Y : Type}
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    [Lattice Y] [Ranked Y] [BT Y]
    (U : UFrame I) (o : ∀ i, X i) (c : I → ℝ) (p : Y)

structure TileTransfer where
  rel : (∀ i, X i) → Y → Prop
  nonneg : ∀ᶠ i in U.f, 0 ≤ c i
  total (x) (a b) : (∀ i, x i ∈ Set.Icc (shift (o i) a) (shift (o i) b)) → ∃ y, rel x y
  origin : rel o p
  move {x y} : rel x y → ∀ a, rel (fun i => shift (x i) a) (shift y a)
  sup {x y z t} : rel x y → rel z t → rel (x ⊔ z) (y ⊔ t)
  inf {x y z t} : rel x y → rel z t → rel (x ⊓ z) (y ⊓ t)
  rank {x y} : rel x y → Tendsto (fun i => c i * rk (x i)) U.f (𝓝 (rk y))

namespace TileTransfer

variable {U o c p} (F : TileTransfer U o c p)
    {x z : ∀ i, X i} {y t : Y}

theorem le (hx : F.rel x y) (hz : F.rel z t) (h : x ≤ z) : y ≤ t := by
  have hd := F.rank (F.sup hx hz)
  rw [sup_eq_right.mpr h] at hd
  exact le_sup_left.trans (eq_of_le_of_rk_ge le_sup_right
    (tendsto_nhds_unique hd (F.rank hz)).le).symm.le

theorem unique (hx : F.rel x y) (hz : F.rel x t) : y = t :=
  le_antisymm (F.le hx hz le_rfl) (F.le hz hx le_rfl)

theorem tile (w : PosReal) (u : ∀ i, BTWin (o i) w) :
    ∃ v : BTWin p w, F.rel (fun i => (u i).val.val) v.val.val := by
  obtain ⟨y,h⟩ := F.total (fun i => (u i).val.val) 0 w
    (fun i => ⟨by rw [shift_zero]; exact (u i).val.lower, (u i).val.upper⟩)
  exact ⟨⟨y,F.le F.origin h (fun i => (u i).val.lower),
    F.le h (F.move F.origin w) (fun i => (u i).val.upper)⟩, h⟩

def win (w : PosReal) : RankLimit U (fun i => BTWin (o i) w) c (BTWin p w) where
  toFun u := (F.tile w u).choose
  map_sup' u v := BTWin.ext <| F.unique (F.tile w _).choose_spec
    (F.sup (F.tile w u).choose_spec (F.tile w v).choose_spec)
  map_inf' u v := BTWin.ext <| F.unique (F.tile w _).choose_spec
    (F.inf (F.tile w u).choose_spec (F.tile w v).choose_spec)
  map_top' := BTWin.ext <| F.unique (F.tile w _).choose_spec (F.move F.origin w)
  map_bot' := BTWin.ext <| F.unique (F.tile w _).choose_spec F.origin
  nonneg := F.nonneg
  tendsto_rk' u := by
    simp only [Weight.rk_def, RankIcc.rk_eq]
    refine (((F.rank (F.tile w u).choose_spec).sub (F.rank F.origin)).const_mul _).congr ?_
    intro i
    ring

theorem rel_win (w) (u : ∀ i, BTWin (o i) w) :
    F.rel (fun i => (u i).val.val) (F.win w u).val.val := (F.tile w u).choose_spec

def endgame : BTLimit U o c p where
  win := F.win
  layer_win {w a v} _ u :=
    BTWin.ext <| F.unique
      (F.sup (F.inf (F.move (F.rel_win w u) (-a)) (F.move F.origin v)) F.origin)
      (F.rel_win v (fun i => BTWin.layer a v (u i)))

theorem rel_end {a b : ℝ}
    (h : ∀ i, x i ∈ Set.Icc (shift (o i) a) (shift (o i) b)) :
    F.rel x (F.endgame.lim x) := by
  let f : Frame := ⟨a, ⟨max (b-a) 1, lt_of_lt_of_le one_pos (le_max_right ..)⟩⟩
  have hi : b ≤ f.hi := by
    change b ≤ a + max (b-a) 1
    linarith [le_max_left (b-a) 1]
  have hx i : f.Has (o i) (x i) := ⟨(h i).1, (h i).2.trans (shift_mono_right _ hi)⟩
  rw [F.endgame.reads_lim x f (.of_forall hx)]
  let v i := f.view (o i) (x i)
  have hy : F.rel (fun i => f.make (v i)) (f.make (F.endgame.win f.w v)) :=
    F.move (F.rel_win f.w v) _
  rw [show (fun i => f.make (v i)) = x from funext fun i => (hx i).make_view] at hy
  exact hy

end TileTransfer
end OAI.Geometry.Langlands
