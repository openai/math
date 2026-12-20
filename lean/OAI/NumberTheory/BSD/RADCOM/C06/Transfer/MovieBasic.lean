module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Origin
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MoviePlay

/-!
# Packet and PP movie naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Movie
variable {C : Sheet} {d : Deck C W P} {S T : C.Ob}
  {A : HMat ℕ} {p : Wall ℤ} {v : QRow ℕ}

variable (x : Movie d E) {s : Finset ℕ}

abbrev window (S) (s) := (x.frame S).window s

local notation "D" => WallDom.rat

theorem window_nat (hA : (D s).Valid A) (hp : (D s).Step p) :
    Natural (d.pad (offset s A)) (d.pad (offset s (A + p.wt)))
      (fun S => (x.window S s).d p A) := by
  rw [offset_add]
  exact x.wall_nat (allowed_of_step hp) (offset_width hA)

theorem projections_nat (hA : (D s).Valid A) (hv : PacketRow s v) (B w g b) :
    Natural (d.slot (offset s A) B w) (d.slot (offset s A) B w)
      (fun S => x.projections S s A B w v g b) :=
  x.view_nat (offset_width hA) ⟨_,hv⟩ B w g b

theorem typed (S s) : (x.window S s).Typed s where
  wall := ⟨fun hA hp => (x.window_nat hA hp).on S⟩
  le hA hv B w g b := by
    have p := (x.projections_nat hA hv B w g b).on S
    exact (Arr.im_le_full _).trans (congrArg Ob.full p.tgt).le

theorem projections_hom {f} (on : f :ₒ S ⟶ T) (s) :
    (x.projections S s).Hom (x.window S s) s (x.projections T s) (x.window T s)
      (fun A => (d.pad (offset s A)).arr f) where
  wall := {
    on _ := Map.arr_on _ on
    comm hA hp := ((x.window_nat hA hp).square_on on) }
  comm hA hv B w g b := (x.projections_nat hA hv B w g b).square_on on

theorem rough [C.Length] (ranks : d.Ranks) (S s) :
    Rough (x.window S s) (x.projections S s) s S.rk where
  nonneg := S.rk_nonneg
  wall := (x.typed _ _).wall
  typed := ⟨fun hA hv B w g b => (x.projections_nat hA hv B w g b).on S,
    fun _ _ _ _ _ _ => rfl⟩
  rk hA := ranks _ _ hA

theorem play_valid (M : Meter W) (S) : ((x.frame S).play M).Valid :=
  fun _ _ e => (x.play_nat M e).on S

theorem play_hom (M : Meter W) {f} (on : f :ₒ S ⟶ T) :
    ((x.frame S).play M).Hom ((x.frame T).play M) (fun y => (d.output M y).arr f) where
  on _ := Map.arr_on _ on
  nat _ _ e := ((x.play_nat M e).square_on on).symm

end Movie
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
