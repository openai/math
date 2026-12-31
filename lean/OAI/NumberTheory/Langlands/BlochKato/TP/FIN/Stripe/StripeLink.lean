module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stripe.StripeLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MV

/-! Band isomorphisms from cochain excision. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped DC

namespace Stripe

variable {R : Type} [Ring R] {X Y Z : Stripe R}

structure Complete (X Y : Stripe R) (b : X.high ⟶d Y.high) : Prop where
  reflects {i x} : X.strip.p i x = x → (X.parallel Y b).f x = 0 → x = 0
  covers {i y} : Y.strip.p i y = y → ∃ x, (X.parallel Y b).f x = y

lemma Complete.bijective {b} (h : X.Complete Y b) : Bijective (X.pass Y b) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    exact Subtype.ext (h.reflects z.2.1 (congrArg Subtype.val hz))
  · intro y
    let f := X.parallel Y b
    obtain ⟨x,hx⟩ := h.covers y.2.1
    let z := X.strip.p 0 x
    have pz : X.strip.p 0 z = z := by dsimp [z]; rw [DC.pp,ite_eq_left rfl]
    have e : f.f z = y.val := (f.p_f 0 x).symm.trans (by rw [show f.f x = _ from hx]; exact y.2.1)
    refine ⟨⟨z,pz,?_⟩, Subtype.ext e⟩
    refine h.reflects (i:=1) ?_ ?_
    · have l := X.strip.dp 0 z
      rw [pz] at l
      exact l.symm
    · change f.f _ = _
      rw [← f.d_f,e]
      exact y.2.2

namespace Maps
variable {a : X.low ⟶d Y.low} {b : X.high ⟶d Y.high}


lemma parallel_injective (m : X.Maps Y a b)
    (mv : DC.MV X.i a b Y.i) : Injective (X.parallel Y b).f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := X.proj_surjective x
  rw [m.parallel_proj] at hx
  obtain ⟨w,hw⟩ := Y.i.range.proj_zero.mp hx
  obtain ⟨u,hu,_⟩ := mv.glue hw.symm
  exact X.i.range.proj_zero.mpr ⟨_,hu⟩

lemma of_mv (m : X.Maps Y a b) (mv : DC.MV X.i a b Y.i) : X.Complete Y b := by
  refine ⟨fun _ hx => m.parallel_injective mv (hx.trans (map_zero _).symm),?_⟩
  intro _ y _
  obtain ⟨z,rfl⟩ := Y.proj_surjective y
  obtain ⟨u,w,rfl⟩ := mv.split z
  exact ⟨X.proj.f u, by
    have hz : Y.proj.f (Y.i.f w)=0 := Y.i.range.proj_zero.mpr ⟨w,rfl⟩
    rw [m.parallel_proj,map_add,hz,add_zero]⟩


lemma of_short (m : X.Maps Y a b) (hx : X.Sound) (hy : Y.Sound)
    {W : DC R} (g : Y.high ⟶d W) (sx : DC.Short X.i (g.comp b)) (sy : DC.Short Y.i g) :
    X.Complete Y b := by
  constructor
  · intro i x px h
    obtain ⟨z,pz,rfl⟩ := (X.short hx).surj px
    rw [m.parallel_proj] at h
    obtain ⟨u,pu,e⟩ := (Y.short hy).lift (b.homog pz) h
    have gz : (g.comp b).f z = 0 := by
      change g.f _ = _
      rw [← e]
      exact sy.zero pu
    obtain ⟨v,pv,rfl⟩ := sx.lift pz gz
    exact (X.short hx).zero pv
  · intro i y py
    obtain ⟨z,pz,rfl⟩ := (Y.short hy).surj py
    obtain ⟨x,px,e⟩ := sx.surj (g.homog pz)
    change g.f (b.f x)=_ at e
    have p : Y.high.p i (b.f x - z) = b.f x - z := by rw [map_sub,b.homog px,pz]
    obtain ⟨u,pu,hu⟩ := sy.lift p (by rw [map_sub,e,sub_self])
    refine ⟨X.proj.f x,?_⟩
    rw [m.parallel_proj,← sub_eq_zero,← map_sub,← hu]
    exact (Y.short hy).zero pu

end Maps
end Stripe

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
