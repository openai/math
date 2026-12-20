module
public import OAI.NumberTheory.EllipticRank.Rebase.Radial
public import OAI.NumberTheory.EllipticRank.Rebase.Knot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

variable {G : Scale} {κ : Sig G} {C : HX G κ}

/-- Radial restriction family with a coherent subfamily. -/
structure Reed (s : Slot) {X : Slot → C.Obj}
    (r : ∀ t, X s ⟶ₕ X t) (p : ∀ t, RadialView (X t))
    (u : ∀ t, (X t).Sub) (m : G.R) : Prop where
  mod : s.Mod G
  radial {t} : t.Carve s → (p t).On t.a t.b
  comm {t} : t.Carve s → ∀ x, (r t).comp (p s x) = (p t x).comp (r t)
  surj {t} : t.Carve s → (r t).Surjective
  rank {t} : t.Carve s → ((p s).slice t.a t.b).rank = (X t).dim
  preserves {t} : t.Carve s → (r t).image (u s) ≤ u t
  dim {t} : t.Carve s → (u t).dim = m * G.res t.mu

namespace Reed
variable {s : Slot} {X : Slot → C.Obj}
    {r : ∀ t, X s ⟶ₕ X t} {p : ∀ t, RadialView (X t)}
    {u : ∀ t, (X t).Sub} {m : G.R}
    (h : Reed s r p u m)
include h

theorem base : (p s).On s.a s.b := h.radial (.refl _)

-- Kernel argument as Rectangle.ResSlice.
theorem ker {t : Slot} (ht : t.Carve s) : (r t).ker = ((p s).slice t.a t.b).ker := by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · intro _ x i
    rw [Hom.mem_ker] at i ⊢
    have a := Hom.congr (h.comm ht t.a) x
    have b := Hom.congr (h.comm ht t.b) x
    rw [(h.radial ht).left,Hom.comp_apply,Hom.comp_apply,Hom.zero_apply] at a
    rw [(h.radial ht).right,Hom.comp_apply,Hom.comp_apply,Hom.id_apply] at b
    simpa [RadialView.slice,a,b] using congrArg (fun x => r t x) i
  · have e : ((p s).slice t.a t.b).range.dim = (r t).range.dim :=
      (h.rank ht).trans (h.surj ht).rank.symm
    linarith [(r t).dim_ker_add_range, ((p s).slice t.a t.b).dim_ker_add_range]

theorem dim_image {t : Slot} (ht : t.Carve s) :
    ((r t).image (u s)).dim = (((p s).slice t.a t.b).image (u s)).dim := by
  have d := (r t).dim_inf_ker_add_image (u s)
  rw [h.ker ht] at d
  exact add_left_cancel (d.trans (((p s).slice t.a t.b).dim_inf_ker_add_image (u s)).symm)

theorem bound {x y} (c : s.Cell x y) :
    (((p s).slice x y).image (u s)).dim ≤ m * G.res (s.muOn x y) := by
  rcases c.2.1.eq_or_lt with rfl|l
  · rw [s.muOn_self,Scale.res_zero,mul_zero,RadialView.slice,sub_self]
    apply le_trans _ (show (⊥ : (X s).Sub).dim ≤ 0 by rw [Sub.dim_bot])
    apply Sub.dim_mono
    rw [Hom.image_le]; intro _ z _; simp
  have i := Slot.Carve.trim s x y
  have b := Sub.dim_mono (h.preserves i)
  rwa [h.dim_image i,h.dim i,(c.trim l).1,(c.trim l).2,c.trim_mu l] at b

theorem plus (x y z) :
    G.res (s.muOn x y) + G.res (s.muOn y z) = G.res (s.muOn x z) := by
  have := h.mod
  rw [← Scale.res_add (by trop) (by trop),s.muOn_add]

theorem tight {x y} (c : s.Cell x y) :
    (((p s).slice x y).image (u s)).dim = m * G.res (s.muOn x y) := by
  let a := (p s).slice s.a x
  let b := (p s).slice x y
  let d := (p s).slice y s.b
  have e : a+b+d = Hom.id _ := by
    unfold a b d RadialView.slice
    rw [h.base.left,h.base.right]
    abel
  have i := dim_image_add_le (a+b) d (u s)
  rw [e,image_identity, h.dim (.refl _), ← s.muOn_full,
    ← h.plus s.a y s.b, ← h.plus s.a x y] at i
  linarith [dim_image_add_le a b (u s), h.bound c,
    h.bound ⟨le_rfl,c.1,c.2.1.trans c.2.2⟩, h.bound ⟨c.1.trans c.2.1,c.2.2,le_rfl⟩]

theorem stable (x) : (p s x).image (u s) ≤ u s := by
  rcases le_total x s.a with i|i
  · rw [h.base.of_le i,Hom.image_le]; intro _ z _; simp
  rcases le_total s.b x with j|j
  · rw [h.base.of_ge j,image_identity]
  have w := h.tight ⟨le_rfl,i,j⟩
  rw [h.base.slice_left] at w
  rw [← Sub.leak_eq_zero,(h.base.proj x).leak, ← h.base.right,← RadialView.slice,
    w,h.tight ⟨i,j,le_rfl⟩,h.dim (.refl _)]
  have k := h.plus s.a x s.b
  rw [s.muOn_full] at k
  rw [← k]
  ring

theorem image {t : Slot} (ht : t.Carve s) :
    (r t).image (u s) = u t := by
  apply Sub.eq_of_le_of_dim_ge (h.preserves ht)
  rw [h.dim_image ht,h.tight ht.cell,h.dim ht,ht.muOn]

theorem split_inj {l t} (d : s.SplitCell l t) :
    ((r l).pair (r t)).Injective := by
  rw [Hom.injective_iff]
  intro x e
  have u : r l x = 0 := by simpa using congrArg El.fst e
  have v : r t x = 0 := by simpa using congrArg El.snd e
  rw [← Hom.mem_ker,h.ker d.left,d.1,d.2.1,h.base.slice_left, Hom.mem_ker] at u
  rw [← Hom.mem_ker,h.ker d.right,d.2.2.1,RadialView.slice,h.base.right] at v
  simpa [u] using v

theorem split {l t} (d : s.SplitCell l t) :
    ((r l).pair (r t)).image (u s) = (u l).prod (u t) := by
  apply Sub.eq_of_le_of_dim_ge
  · rw [Hom.image_le]; intro _ x i
    rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
    simpa using And.intro
      (h.preserves d.left ((r l).mem_image_of_mem i))
      (h.preserves d.right ((r t).mem_image_of_mem i))
  · rw [(h.split_inj d).dim_image,Sub.dim_prod,h.dim d.left,h.dim d.right,h.dim (.refl _),
      ← d.mu,Scale.res_add (by trop [d.left.mod h.mod]) (by trop [d.right.mod h.mod]),mul_add]

end Reed

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s} (hs : z.Live s)
include u hs

theorem res {t} (ht : t ≤ s) :
    (z.res s t).image (z.restrict U s.mu) = z.restrict U t.mu := by
  rw [← u.ev_eq hs z.wide_floor.width (by trop), ← Hom.image_comp,
    z.res_ev hs ht z.wide_floor.width]
  have i := hs.mono ht
  exact u.ev_eq i z.wide_floor.width (by trop)

theorem cold :
    Reed s (z.res s) z.rad (fun t => z.restrict U t.mu) (z.mass U) where
  mod := by trop
  radial ht := z.rad_on (hs.mono ht.le)
  comm ht := z.res_rad hs ht.le
  surj ht := z.res_surj hs ht.le
  rank ht := by
    rw [z.rad_rank_mass hs ht.cell,ht.muOn]
    exact (z.dim_V_mass (hs.mono ht.le).mu).symm
  preserves ht := (u.res hs ht.le).le
  dim ht := u.dim_restrict (hs.mono ht.le).mu

variable {p} (hp : z.Has p)
include hp

theorem hot {m} (hm : z.Valid m) :
    Reed s (fun t => z.resY s t p m) (fun t => z.radY t p m)
      (fun t => z.knot U t p m) (z.B * z.mass U) where
  mod := by trop
  radial ht := z.radY_on (hs.mono ht.le) hp hm
  comm ht := z.resY_radY hs ht.le hp hm
  surj ht := z.resY_surj_thick hs ht.le hp hm ht.t
  rank ht := by
    rw [Hom.rank,z.radY_rank_mass hs hp hm ht.cell,ht.muOn,
      (z.free_Y_mass (hs.mono ht.le) hp hm).dim]
  preserves ht := u.resY hs hp ht.le hm
  dim ht := by rw [(u.free_knot (hs.mono ht.le) hp _).dim,mul_assoc]

theorem res_canon {t} (ht : t ≤ s) :
    (z.resY s t p .canon).image (z.knot U s p .canon) = z.knot U t p .canon := by
  have i := hs.mono ht
  rw [← u.ey_eq hs hp z.wide_floor.width (by trop), ← Hom.image_comp,
    z.resY_ey hs ht hp z.wide_floor.width,u.ey_eq i hp z.wide_floor.width (by trop)]

end Sync

end OAI.NumberTheory.RankCircuits.Square
