module

public import OAI.NumberTheory.EllipticRank.Geo.Shine
public import OAI.NumberTheory.EllipticRank.Geo.Scenes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable (σ : Design p) (b : Batch p)

theorem baseX_bound (l j i) : |f.baseX σ l j i - f.s.level l| ≤ 1 := by
  rw [baseX,add_sub_cancel_left]
  have cx : |f.r.cx σ j.1.1 j.2 i| ≤ 1/2 := (le_add_of_nonneg_right (by rises)).trans
    (f.r.cx_bound ..)
  rises [cx]

theorem sparkCenter_near (l u i) : |f.sparkCenter l u i - f.r.t*f.s.level l| ≤ 1 :=
  ((le_add_of_nonneg_right (by rises)).trans (f.spark_bound l u i)).trans (by rises)

@[fun_prop] theorem normX_cont (l) : Continuous (f.normX l) := by unfold normX; fun_prop
@[fun_prop] theorem normY_cont (l) : Continuous (f.normY l) := by unfold normY; fun_prop
@[fun_prop] theorem normZ_cont (l) : Continuous (f.normZ l) := by unfold normZ; fun_prop

theorem valid : (f.lamp σ b).Valid (f.beam σ b) where
  z_lo := f.s.level_ge _
  z_hi := by change f.s.level b.1.1 ≤ _; rises
  t_lo := by change _ ≤ f.r.t; rises
  t_hi := by change f.r.t ≤ _; rises
  tag_bdd := f.s.paint_bound
  shift_bdd i := by
    change |f.i.stripe i| ≤ _
    unfold Hue.stripe; split <;> rises
  shift_step := by change |f.i.stripe f.i.tag| = 1; simp
  shift_zero := f.i.stripe_zero
  w_lo _ := by change _ ≤ f.sw b.1.1; rises unfold [sw]
  w_hi _ := by change f.sw b.1.1 ≤ _; rises unfold [sw]
  c_near := f.baseX_bound σ _
  b_near := f.sparkCenter_near _
  cols u := by
    change _ ≤ _ * (Nat.card (Fin f.r.C) : ℝ)
    rw [Nat.card_fin]
    exact f.tile_load σ b u
  rows := by
    change (1 - p.e.s^2) * (Nat.card (Fin f.r.C) : ℝ) * (1+f.r.t)^8 ≤ Nat.card (Fin f.r.R)
    rw [Nat.card_fin,Nat.card_fin,mul_assoc]
    exact (mul_le_of_le_one_left (by rises) (sub_le_self _ (by rises))).trans f.r.palette_le
  room := f.room σ b
  inside_x := by intros; exact fun _ h => f.tiles_west h
  inside_z := by intros; exact fun _ h => f.tiles_east h
  inside_y := by rintro r i u y ⟨d,rfl⟩; exact ⟨_,rfl⟩
  full _ hx := f.west_tiles hx
  interchange_x := fun _ _ _ _ _ _ h g => f.interchange_x h g
  interchange_y := fun _ _ _ _ _ _ _ h g => f.interchange_y h g
  interchange_z := fun _ _ _ _ _ _ h g => f.interchange_z h g
  match_edge := fun _ _ _ _ _ _ h g => f.match_tile h g
  cover_x := f.cover_x σ b
  cover_y := f.cover_y σ b
  cover_z := f.cover_z σ b
  fx_cont := by intro; dsimp only [lamp]; fun_prop
  fy_cont := by intro; dsimp only [lamp]; fun_prop
  fz_cont := by intro; dsimp only [lamp]; fun_prop
  score_eq := f.score_add σ b
  select := fun h => f.select h

/-- Activatable test piece assembled across batches. -/
def parade : Parade p where
  X := f.testX σ
  Z := f.testZ σ
  balanced := f.balanced σ
  star := Piece.union (f.beam σ)
  packed := Piece.Packed.union (fun b => Piece.packed (f.beam_good σ b) _ (f.valid σ b))
    (f.beam_split σ)
  xs x := by
    constructor
    · intro h
      obtain ⟨_,o,w⟩ := Set.mem_iUnion.mp h
      exact ⟨o.false,w⟩
    · rintro ⟨e,w⟩
      rcases x with _ | ⟨k,x⟩
      · contradiction
      exact Set.mem_iUnion.mpr ⟨k,rfl,w⟩
  zs _ h := by
    obtain ⟨_,o,w⟩ := Set.mem_iUnion.mp h
    exact ⟨o.false,w⟩
  dark y h := by
    obtain ⟨_,v,e⟩ := Set.mem_iUnion.mp h
    cases e

end Step
end OAI.NumberTheory.EllipticRank.Geo
