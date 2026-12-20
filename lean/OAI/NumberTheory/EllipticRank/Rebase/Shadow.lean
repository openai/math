module
public import OAI.NumberTheory.EllipticRank.Rebase.MM

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Two ey₂-output through a reduced mask. -/
def shadow (s p x y A) :=
  ((z.ey₂ s p x).prod (z.ey₂ s p y)).image
    ((z.V₂ x p ×ₕ z.V₂ y p).hull (z.red₂ p (z.MM s x y A)))

variable [ColdPage z] [SectionPage z]
variable {s} (hs : z.Live s)
variable {x x' y y' P} (i : z.Pass x x' 1) (j : z.Pass y y' P)
variable {A} (ha : z.CheapB A)
include hs i j ha

theorem MM_push :
    (z.MM s x y A).image ((z.track 1).prod (z.track P)) ≤
      z.MM s x' y' (z.vert P * A) := by
  intro _ _ h
  obtain ⟨a,k,rfl⟩ := Zone.mem_image.mp h
  obtain ⟨u,v,e⟩ := z.mem_MM.mp k
  rw [act_prod,z.mem_MM]
  simp only [Pin.fst_pair, Pin.snd_pair]
  refine ⟨(z.vx_descent i).num u,(z.vx_descent j).num v,?_⟩
  rw [← z.vx_view i u,← z.vx_view j v,← Hom.comp_apply (z.ev s x'),← Hom.comp_apply (z.ev s y'),
    z.ev_vx hs i,z.ev_vx hs j,z.ver_one hs,Hom.id_comp,
    z.br_mul hs ((z.cheapB_vert _).mpr j.cheap) ha,Hom.comp_apply,e]
  exact (Hom.comp_apply ..).symm

variable [TrayPage z]

theorem shadow_push {p} (hp : z.Has p) {o} {u v : (z.Y₂ s p).El o}
    (h : u.pair v ∈ₕ z.shadow s p x y A) :
    (z.ver₂ s p 1 u).pair (z.ver₂ s p P v) ∈ₕ z.shadow s p x' y' (z.vert P * A) := by
  obtain ⟨w,k,e⟩ := Hom.mem_image.mp h
  obtain ⟨a,m,g,rfl⟩ := mem_hull.mp k
  rw [Hom.prod_apply,El.view_fst,El.view_snd, El.pair_inj] at e
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨l,r⟩ := Zone.mem_prod.mp g
  rw [← Hom.comp_apply,← Hom.comp_apply,
    ← z.ey₂_vy₂ hs hp i,← z.ey₂_vy₂ hs hp j,
    Hom.comp_apply,Hom.comp_apply,z.vy₂_view hp i l,z.vy₂_view hp j r]
  refine Hom.mem_image.mpr ⟨El.pair
    ((z.V₂ x' p).view _ ((z.vy₂_descent hp i).num l))
    ((z.V₂ y' p).view _ ((z.vy₂_descent hp j).num r)),?_,by simp⟩
  rw [El.pair_view]
  refine mem_hull.mpr ⟨_,?_,_,rfl⟩
  rw [← act_prod]
  exact z.Q.red_carries p _ _ _ (z.MM_push hs i j ha) (Zone.mem_image.mpr ⟨_,m,rfl⟩)

end Plates

end OAI.NumberTheory.RankCircuits.Square
