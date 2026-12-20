module

public import OAI.NumberTheory.EllipticRank.Housing.Frame
public import OAI.NumberTheory.EllipticRank.Housing.Panel

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Panel

variable {e : Env} {S : Stock e.d}

def tagH (A : Panel e S) (H : ℝ) (i : Tag) : ℝ := if i = 0 then H else A.tag i

namespace Valid
variable {P : Piece S} {A : Panel e S} (ha : A.Valid P) (v : e.Valid)
include ha v

theorem t_pos : 0 < A.t := v.s_pos.trans_le ha.t_lo
theorem z_pos : 0 < A.z := v.z_pos.trans_le ha.z_lo
theorem w_pos (i) : 0 < A.w i := by housing v [ha.w_lo i]

theorem payload_pos : 0 < A.payload :=
  div_pos (Finset.prod_pos (fun i _ => ha.w_pos v i)) (pow_pos (ha.z_pos v) _)

theorem gx (j) : Frame.Good e (A.rx j) A.z where
  z_lo := by housing v [ha.z_lo]
  z_hi := by housing v [ha.z_hi]
  c i := (ha.c_near j i).trans (by housing v)
  lo i := le_trans (by housing v) (ha.w_lo i)
  hi i := (ha.w_hi i).trans (by housing v)

theorem gy (u) : Frame.Good e (A.ry u) (A.t * A.z) where
  z_lo := by housing v [ha.z_lo,ha.t_lo]
  z_hi := by housing v [ha.z_lo,ha.z_hi,ha.t_lo,ha.t_hi]
  c i := (ha.b_near u i).trans (by housing v)
  lo i := by dsimp [ry]; housing v [ha.w_lo i,ha.t_lo]
  hi i := by dsimp [ry]; housing v [ha.w_hi i,ha.t_lo,ha.t_hi]

theorem gz (j) : Frame.Good e (A.rz j) (A.z + A.t * A.z) where
  z_lo := by
    rw [← one_add_mul]
    housing v [ha.z_lo,ha.t_lo]
  z_hi := by housing v [ha.z_lo,ha.z_hi,ha.t_lo,ha.t_hi]
  c i := by
    dsimp [rz]
    rw [add_sub_add_comm]
    housing v [ha.c_near j i,ha.b_near (A.tile j) i]
  lo i := by dsimp [rz]; housing v [ha.w_lo i,ha.t_lo]
  hi i := by dsimp [rz]; housing v [ha.w_hi i,ha.t_lo,ha.t_hi]

theorem x_nonempty (i j) : (A.X i j).Nonempty := by
  obtain ⟨x,h,_⟩ := ha.cover_x i j _ ((ha.gx v j).center v)
  exact ⟨x,h⟩

theorem y_nonempty (r i u) : (A.Y r i u).Nonempty := by
  obtain ⟨y,h,_⟩ := ha.cover_y r i u _ ((ha.gy v u).center v)
  exact ⟨y,h⟩

theorem z_nonempty (r j) : (A.Z r j).Nonempty := by
  obtain ⟨z,h,_⟩ := ha.cover_z r j _ ((ha.gz v j).center v)
  exact ⟨z,h⟩

variable {p : Momentum e.d} {j : A.J} {u : A.T} {H : ℝ}

theorem tagH_bdd (hh : |H| ≤ 1) (i) : |A.tagH H i| ≤ 1 / e.s^3 := by
  unfold tagH
  split <;> housing v [hh,ha.tag_bdd i]

theorem shift_coarse (i) : |A.shift i| ≤ 1 / e.s^3 := by housing v [ha.shift_bdd i]

theorem wide_x (hf : Fits e S) (hh : |H| ≤ 1)
    (hp : Frame.Wide e p (A.rx j) (A.tagH H)) (i) :
    ∃ x ∈ A.X i j, p ∈ (cellSector e ((S.place x).withH H)).cone := by
  obtain ⟨x,hx,ht,hm⟩ := ha.cover_x i j _ (hp.normal_core v (ha.gx v j) hp.height)
  exact ⟨x,hx,hp.cell v (hf.good v hh x) (by ext; simp [tagH,ht]) hm⟩

theorem wide_z (hf : Fits e S) (hh : |H| ≤ 1)
    (hp : Frame.Wide e p (A.rz j) (A.tagH H + A.shift)) (r) :
    ∃ z ∈ A.Z r j, p ∈ (cellSector e ((S.place z).withH H)).cone := by
  obtain ⟨z,hz,ht,hm⟩ := ha.cover_z r j _ (hp.normal_core v (ha.gz v j) hp.height)
  refine ⟨z,hz,hp.cell v (hf.good v hh z) ?_ hm⟩
  ext i
  by_cases h : i = 0 <;> simp [h,tagH,ht,ha.shift_zero]

/-- Convert panel coverage to actual sector coverage (fuel). -/
theorem thin (hf : Fits e S) (hp : Frame.Thin e p (A.ry u) A.shift) (r i) :
    ∃ y ∈ A.Y r i u, p ∈ (brickSector e (S.brick y)).cone := by
  obtain ⟨y,hy,ac,ht,hm⟩ := ha.cover_y r i u _
    (hp.normal_core v (ha.gy v u) ((hp.pin _ ha.shift_step).trans (by housing v)))
  refine ⟨y,hy,hp.brick v (hf.bricks y) ht ?_⟩
  simpa only [Brick.travel,ac,ht]

end Valid
end Panel
end OAI.NumberTheory.EllipticRank.Housing
