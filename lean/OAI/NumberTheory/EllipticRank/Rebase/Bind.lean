module
public import OAI.NumberTheory.EllipticRank.Rebase.Contract
public import OAI.NumberTheory.EllipticRank.Rebase.Mount
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

theorem image_identity {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj} (U : X.Sub) :
    (Hom.id X).image U = U := by
  ext; simp [Hom.mem_image]

namespace Sheets
variable {plain : Bool} (z : Sheets plain)

theorem restrict_mono {U V} (h : U ≤ V) (x) :
    z.restrict U x ≤ z.restrict V x := by
  rw [← Obj.Sub.zone_le]
  exact sup_le_sup (inf_le_inf h le_rfl) le_rfl

theorem mass_mono {U V} (h : U ≤ V) : z.mass U ≤ z.mass V :=
  Obj.Sub.dim_mono (z.restrict_mono h 1)

theorem mass_nonneg (U) : 0 ≤ z.mass U := Obj.Sub.dim_nonneg _

theorem zone_restrict_of {U} (h : z.den ≤ U) (x) :
    (z.restrict U x).zone = U ⊓ z.v x :=
  sup_eq_left.mpr (le_inf h (z.V x).le)

theorem zone_restrict (z : Sheets true) (U x) :
    (z.restrict U x).zone = U ⊓ z.v x :=
  z.zone_restrict_of bot_le x
end Sheets

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable {plain : Bool} (z : Plates plain)

@[legal] theorem legal_onDouble : Legal (@onDouble plain z) := by unfold onDouble; legal

-- as zone_double in Low.PassSlot
theorem zone_onDouble {x} (p) (U : (z.V x).Sub) :
    (z.onDouble p U).zone = z.red₂ p U.zone := by
  change _ ⊓ z.red₂ p (z.v x) ⊔ z.den₂ p = _
  rw [inf_eq_left.mpr (z.Q.red_mono p U.hi), ← z.red_den,
    sup_eq_left.mpr (z.Q.red_mono p U.lo)]

theorem onDouble_mono {x} (p) {U V : (z.V x).Sub} (h : U ≤ V) :
    z.onDouble p U ≤ z.onDouble p V := by
  rw [← Sub.zone_le,z.zone_onDouble,z.zone_onDouble]
  exact z.Q.red_mono _ (Sub.zone_le.mpr h)

theorem free_onDouble {p x} (hp : z.Has p) (U : (z.V x).Sub) :
    (z.onDouble p U).Free (2*z.B) U.dim := by
  rw [← Sub.free_obj]
  let D : (z.onDouble p U).zone.obj.Sub := ⟨z.den₂ p, bot_le, (z.onDouble p U).lo⟩
  have d : D.obj.Free (2*z.B) z.den.dim := by
    change (z.den₂ p).obj.Free _ _
    rw [← z.red_den]
    exact z.free_red₂ hp _
  have u : (z.onDouble p U).zone.obj.Free (2*z.B) U.zone.dim := by
    rw [z.zone_onDouble]
    exact z.free_red₂ hp _
  exact (Sub.free_obj.mp d).quo u

theorem onMiddle_mono {x} (p) {U V : (z.V x).Sub} (h : U ≤ V) :
    z.onMiddle p U ≤ z.onMiddle p V :=
  drip_mono (z.slice x p) (z.onDouble_mono p h)

theorem wrap_slice (x p) : Wrap (z.slice x p) z.B := wrap_crop z.B_pos.le _

theorem free_onMiddle {p x} (hp : z.Has p) (U : (z.V x).Sub) :
    (z.onMiddle p U).Free z.B U.dim :=
  (z.wrap_slice x p).free_drip (z.free_V₂_dim hp _) (z.free_onDouble hp _)

variable [SectionPage z]

theorem onDouble_vy {x y A} (h : z.Pass x y A) {p} (hp : z.Has p)
    {U V} (e : (z.vx x y A).image U ≤ V) :
    (z.vy₂ p x y A).image (z.onDouble p U) ≤ z.onDouble p V := by
  obtain ⟨i,xi⟩ := z.vx_desc h
  obtain ⟨j,yj⟩ := z.vy₂_desc hp h
  rw [← Sub.zone_le, xi, i.zone_image] at e
  rw [← Sub.zone_le, yj, j.zone_image]
  refine sup_le ?_ (z.onDouble p V).lo
  rw [z.zone_onDouble,z.zone_onDouble]
  exact z.Q.red_carries _ _ _ _ (le_sup_left.trans e)

theorem mount_slice {p} (hp : z.Has p) {x y A} (h : z.Pass x y A) :
    Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p) :=
  z.slice_vy hp h

end Plates

namespace Plates
variable (z : Plates true)

/-- Binding on double-bar sections: reduced cold cut. -/
def bind₂ (U : z.C.Zone z.w) (p) (x) := z.onDouble p (z.restrict U x)
/-- Binding in middle window. -/
def bind (U : z.C.Zone z.w) (p) (x) := z.onMiddle p (z.restrict U x)

@[legal] theorem legal_bind₂ : Legal z.bind₂ := by unfold bind₂; legal
@[legal] theorem legal_bind : Legal z.bind := by unfold bind; legal

theorem drip_bind₂ (U p x) : drip (z.slice x p) (z.bind₂ U p x) = z.bind U p x := rfl

theorem bind₂_mono {U V} (h : U ≤ V) (p x) :
    z.bind₂ U p x ≤ z.bind₂ V p x :=
  z.onDouble_mono p (z.restrict_mono h x)
theorem bind_mono {U V} (h : U ≤ V) (p x) :
    z.bind U p x ≤ z.bind V p x :=
  z.onMiddle_mono p (z.restrict_mono h x)

end Plates

namespace Sync
variable {z : Plates true} {U} (u : Sync z U)
include u
variable {p : HPrime} {x y : ℝˢ}

theorem free_bind₂ (hp : z.Has p) (hx : z.Width x) :
    (z.bind₂ U p x).Free (2*z.B) (z.mass U * z.G.res x) := by
  rw [← u.dim_restrict hx]
  exact z.free_onDouble hp _

theorem free_bind (hp : z.Has p) (hx : z.Width x) :
    (z.bind U p x).Free z.B (z.mass U * z.G.res x) := by
  rw [← u.dim_restrict hx]
  exact z.free_onMiddle hp _

variable [Rooted z]

theorem vx {A} (h : z.Pass x y A) :
    (z.vx x y A).image (z.restrict U x) ≤ z.restrict U y := by
  rw [Hom.image_le]
  intro _ a ha
  obtain ⟨b,hb,_,rfl⟩ := Obj.mem_hull.mp ha
  rw [Hom.mem_preimage,z.vx_view h]
  exact Obj.mem_hull.mpr ⟨_,u.track A (Zone.act_mem_image _ hb),_,rfl⟩

theorem vy₂ (hp : z.Has p) {A} (h : z.Pass x y A) :
    (z.vy₂ p x y A).image (z.bind₂ U p x) ≤ z.bind₂ U p y :=
  z.onDouble_vy h hp (u.vx h)

theorem vy (hp : z.Has p) {A} (h : z.Pass x y A) :
    (z.vy p x y A).image (z.bind U p x) ≤ z.bind U p y :=
  (z.mount_slice hp h).drip_le (u.vy₂ hp h)

theorem ev_eq {s} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.sharp.v] x) :
    (z.ev s x).image (z.restrict U x) = z.restrict U s.mu := by
  apply le_antisymm (u.ev hs hx)
  have i := (z.ev s x).image_mono (u.vx (hs.mu.pass hx h))
  rwa [← Hom.image_comp, z.ev_large hs hx h, image_identity] at i

end Sync

end OAI.NumberTheory.RankCircuits.Square
