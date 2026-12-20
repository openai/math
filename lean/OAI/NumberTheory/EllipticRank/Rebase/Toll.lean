module
public import OAI.NumberTheory.EllipticRank.Rebase.Knot
public import OAI.NumberTheory.EllipticRank.Rebase.MM

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : C.Obj}
variable (f : Z ⟶ₕ Z) (x : X ⟶ₕ Z) (y : Y ⟶ₕ Z)

theorem codim_ker (x : X ⟶ₕ Z) (U : X.Sub) :
    U.zone.dim - (U ⊓ x.ker).zone.dim = (x.image U).dim := by
  have h := x.dim_inf_ker_add_image U
  unfold Obj.Sub.dim at *
  linarith

def toll : X ×ₕ Y ⟶ₕ Z := (-f.comp x).copair y

theorem toll_ker : (toll f x y).ker = (x.prod y).preimage f.graph := by
  ext; simp [toll]
  rw [add_comm,← sub_eq_add_neg,sub_eq_zero,eq_comm]

theorem toll_image (U : X.Sub) (V : Y.Sub) :
    (toll f x y).image (U.prod V) = f.image (x.image U) ⊔ y.image V := by
  rw [← Hom.image_comp]
  ext
  rw [Hom.mem_image,Obj.Sub.mem_sup]
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨u,v⟩ := Obj.Sub.mem_prod.mp m
    exact ⟨_,(f.comp x).mem_image_of_mem (U.neg_mem u),_,y.mem_image_of_mem v,by simp [toll]⟩
  · rintro ⟨a,m,b,n,rfl⟩
    obtain ⟨u,um,rfl⟩ := Hom.mem_image.mp m
    obtain ⟨v,vm,rfl⟩ := Hom.mem_image.mp n
    exact ⟨Obj.El.pair (-u) v, by simp [um,vm], by simp [toll]⟩

end

namespace Plates

section
variable {plain : Bool} (z : Plates plain)

/-- Cold measurement of a branch relation `ev(v) - A ev(u)`. -/
def row (s x y A) := toll (z.br s A) (z.ev s x) (z.ev s y)

theorem row_ker (s x y A) : (z.row s x y A).ker.zone = z.MM s x y A := by
  rw [row,toll_ker]
  rfl

end

variable (z : Plates true) [Rooted z]

def air : Air z := (Rooted.has_air (z := z)).choose
theorem breeze : AirPage z.air := (Rooted.has_air (z := z)).choose_spec

/-- Double-bar analogue. -/
def row₂ (s p x y A) := toll (z.air.fly₂ s p (z.atPrime p A)) (z.ey₂ s p x) (z.ey₂ s p y)

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs

theorem row {x y A} (hx : z.Width x) (hy : z.Wide y) (ha : z.CheapB A) :
    (z.row s x y A).image ((z.restrict U x).prod (z.restrict U y)) = z.restrict U s.mu := by
  rw [Plates.row,toll_image,u.ev_eq hs hy.width (by trop)]
  exact sup_eq_right.mpr ((Hom.image_mono _ (u.ev hs hx)).trans (u.br hs ha))

include hp

/-- On bindings, row kernel reduces perfectly on double bar.
Double-bar slot binding stable under the cheap global branch action
(assuming canonical flight). -/
theorem row_sync {x y A} (hx : z.Wide x) (hy : z.Wide y) (ha : z.CheapB A)
    (f : z.FliesB s p .canon .canon A) :
    let T := (z.restrict U x).prod (z.restrict U y)
    let T₂ := (z.bind₂ U p x).prod (z.bind₂ U p y)
    z.red₂ p (T ⊓ (z.row s x y A).ker).zone = (T₂ ⊓ (z.row₂ s p x y A).ker).zone ∧
      (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  intro T T₂
  let D := (T ⊓ (z.row s x y A).ker).zone
  let R := z.row₂ s p x y A
  have e : z.red₂ p T.zone = T₂.zone := by
    change z.Q.red p ((z.restrict U x).zone.prod (z.restrict U y).zone) =
      (z.onDouble p (z.restrict U x)).zone.prod (z.onDouble p (z.restrict U y)).zone
    rw [z.Q.red_prod,z.zone_onDouble,z.zone_onDouble]
  have i : z.red₂ p D ≤ (T₂ ⊓ R.ker).zone := by
    have k : z.red₂ p D ≤ T₂.zone := e ▸ z.Q.red_mono p inf_le_left
    refine le_inf k ?_
    have j := Hom.image_le.mp (z.breeze.emit₂_MM hs hp hx hy ha f)
    rw [← toll_ker] at j
    have l : z.red₂ p D ≤ z.red₂ p (z.MM s x y A) := by
      rw [← z.row_ker]
      exact z.Q.red_mono p inf_le_right
    intro _ a h
    rw [← Sub.view_mem (h := T₂.hi (k h))]
    exact j (Obj.mem_hull.mpr ⟨_,l h,_,rfl⟩)
  have im : R.image T₂ =
      (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p) ⊔ z.knot₂ U s p := by
    unfold R T₂ Plates.row₂
    rw [toll_image,u.ey₂_eq hs hp hx,u.ey₂_eq hs hp hy]
  have j : z.knot₂ U s p ≤ R.image T₂ := im ▸ le_sup_right
  have d₂ := codim_ker R T₂
  have d : T₂.zone.dim - (z.red₂ p D).dim = (z.knot₂ U s p).dim := by
    rw [← e,Chassis.red₂, Chassis.red₂, z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,← mul_sub]
    unfold D T
    rw [codim_ker,u.row hs hx.width hy ha,u.dim_restrict hs.mu,(u.free_knot₂ hs hp).dim]
  refine ⟨Zone.eq_of_le_of_dim_ge i ?_, ?_⟩
  · linarith [Sub.dim_mono j]
  apply sup_eq_right.mp
  rw [← im]
  exact (Sub.eq_of_le_of_dim_ge j (by linarith [Zone.dim_mono i])).symm

theorem fly₂_branch {A} (ha : z.CheapB A) (f : z.FliesB s p .canon .canon A) :
    (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p) ≤ z.knot₂ U s p :=
  (u.row_sync hs hp z.wide_floor z.wide_floor ha f).2

end Sync
end OAI.NumberTheory.RankCircuits.Square
