module

public import OAI.Geometry.PlaneColoring.Band.Payoff.NodeTests

/-!
# Payoff: edge tests
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Payoff
open Pipes Book SIMD
open Cover

lemma EdgeGoal.symm {x y : Tips} (h : EdgeGoal x y) : EdgeGoal y x := by
  rcases h with ⟨a,b,c,d,e⟩|⟨a,b,c,d,e,f⟩|h|h
  · exact .inl ⟨b,a,d,c, by rwa [BitVec.and_comm]⟩
  · exact .inr (.inl ⟨b,a,d,c, by rwa [BitVec.and_comm], by rwa [BitVec.and_comm]⟩)
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

variable {H : Cover} {s : Score H}

structure Display (v : View s) (x : ℂ) (p : Palette) (a : Ang) (f : Tips) : Prop where
  wide : v.pal f.wide = p
  nar : v.pal f.nar = Tag.other H x p
  pal : v.pal f.pal = H.M x
  tips : f.tips ↔ Tag.Tip s x p a
  warm : f.warm ↔ ∃ b, s.heat x a b

section
variable {v : View s} {x y : ℂ} {p q : Palette} {a : Ang} {f g : Tips}
    (h : Display v x p a f) (k : Display v y q (a+3) g)
include h k

lemma Display.crystal (c : shaft f g) : Tag.C s x y p q a := by
  obtain ⟨b,b',e₁,e₂,e₃,u,w⟩ := c
  refine ⟨mt h.tips.mpr b,mt k.tips.mpr b',?_,?_,?_,h.warm.mp u,mt k.warm.mpr w⟩
  · rw [← h.nar,e₁,k.wide]
  · rw [← h.pal,← v.pal_not,e₂,k.nar]
  · rw [← h.wide,e₃,v.pal_not,k.pal]

lemma Display.read (e : EdgeGoal f g) :
    Tag.N s x y p q a ∨ Tag.W s x y p q a ∨
    Tag.C s x y p q a ∨ Tag.C s y x q p (a+3) := by
  rcases e with ⟨b,b',r,r',c⟩ | ⟨b,b',r,r',c,d⟩ | c | c
  · left; refine ⟨h.tips.mp b,k.tips.mp b',?_,?_,?_⟩
    · rw [← h.nar, ← k.pal, v.pal_subset]; exact r
    · rw [← k.nar, ← h.pal, v.pal_subset]; exact r'
    · rw [← h.nar, ← k.nar, ← v.pal_and,v.pal_card,c]; rfl
  · right; left; refine ⟨mt h.tips.mpr b, mt k.tips.mpr b',?_,?_,?_,?_⟩
    · rw [← h.wide, ← k.pal, v.pal_subset]; exact r
    · rw [← k.wide, ← h.pal, v.pal_subset]; exact r'
    · rw [← h.wide, ← k.wide, ← v.pal_and,v.pal_card,c]; rfl
    · rw [← h.pal, ← k.pal, ← v.pal_and,v.pal_card,d]; rfl
  · exact .inr (.inr (.inl (h.crystal k c)))
  · exact .inr (.inr (.inr (k.crystal (by rwa [add_three_add_three]) c)))
end

variable [Sound] [Census s]

lemma display_end (e : Edge s) (r : Bool) (u : View s)
    (hx : (e.v r).x = u.x) (hu : u.ty = 0) (b : Bias) :
    Display (e.v false) u.x (u.pal b.wide) (e.angle r)
      (endOf b e.sp r ((e.v r).delta u)) := by
  let g := (e.v r).delta u
  have pipe : g.q (e.sp.pivot r) = u.pipe (e.angle r) := by
    rw [← e.pipe]; exact (e.v r).pipe_delta u hx _
  have pal (m : Mask) :
      (e.v false).pal (((e.sp.g r).comp g.inv).color m) = u.pal m := by
    have eq : (e.sp.g r).comp g.inv = u.delta (e.v false) := by
      apply Sound.frame_inj (Sound.valid_comp ..) (View.valid_delta ..)
      have hf : (e.v false).f.frame = (e.sp.g r).frame * (e.v r).f.frame :=
        (congrArg GI.frame (e.f_eq r)).trans (Sound.frame_comp ..)
      simp [g,View.frame_delta,hf,mul_assoc]
    rw [eq]; exact u.pal_delta _ _
  have act : s.active u.x (e.angle r) :=
    hx ▸ ((e.v r).pipe_on _).mp (e.on _)
  change Display _ _ _ _ (endOf _ _ _ g)
  unfold endOf
  rw [pipe]
  exact ⟨pal _,(pal _).trans (vnarrow hu _),(pal _).trans (vpal hu),
    vtip hu _,vheat act⟩

lemma edgeThrough (v : View s) (a : Ang) (ha : s.active v.x a) :
    ∃ (e : Edge s) (r : Bool), (e.v r).x = v.x ∧ e.angle r = a := by
  obtain ⟨r,g,hg,h⟩ := Sound.pivot_exists ((v.pipe_on a).mpr ha)
  rw [v.pipe_ty] at hg
  obtain ⟨e, -, hv, ea⟩ := Edge.through (Sound.valid_sp _) r (v.turn g hg) a
    (((v.pipe_turn g hg a).trans h))
  exact ⟨e,r,by rw [hv,View.x_turn],ea⟩

variable {d : Tree} [d.Good] {p : PreferredFrames d s} {t : Biases}
  {A : Atlas} {w : RayId → Wants} [A.Correct] [A.Good s]

lemma edgeTag (hn : ¬FailNode p t) (hl : ¬FailLink p t A w)
    (x y : ℂ) (a : Ang) (ey : y = x + dir a) (ha : s.active x a)
    (cx : H.Crown x) (cy : H.Crown y) :
    Tag.N s x y (tagging p t x) (tagging p t y) a ∨
    Tag.W s x y (tagging p t x) (tagging p t y) a ∨
    Tag.C s x y (tagging p t x) (tagging p t y) a ∨
    Tag.C s y x (tagging p t y) (tagging p t x) (a+3) := by
  obtain ⟨v,hv⟩ := has_view (s := s) cx
  obtain ⟨e,r,hx,rfl⟩ := edgeThrough v a (by rwa [hv])
  rw [← hx] at hv
  subst x
  rw [← e.x_not] at ey
  subst y

  have hv (j : Bool) : (e.v j).ty = 0 := by
    apply ty_zero hn
    cases j <;> cases r <;> assumption
  let i j := p.ctx (e.v j)
  let u j := p.view (e.v j)
  let g j := (e.v j).delta (u j)
  let endp j := endOf (bias t (i j)) e.sp j (g j)
  have hu j : (e.v j).x = (u j).x := (p.view_x _).symm
  have st j : (g j).stab 0 := by
    rw [←hv j]
    exact (e.v j).stab_delta _ (hu j)
  have ty j : d.ty (i j) = 0 := (p.ty _).trans (hv j)
  have sp j : e.sp.ty j = 0 := by rw [← e.ty,hv]
  have live j := (((nodeGoal hn (p.fits_ctx _) (p.leaf _) false).2 (ty j))).1
  have pipe j : p.node.Sym (i j) ((g j).q (e.sp.pivot j)) := by
    rw [← e.pipe,(e.v j).pipe_delta _ (hu j)]
    exact sym (p.fits_ctx _) _
  have link : Linked A p w e
      ⟨e.sp,⟨i false,g false⟩,⟨i true,g true⟩,.any⟩ :=
    ⟨rfl,fun j => by cases j <;> exact ⟨_,hu _,p.fits_ctx _,rfl⟩,meets_any ..⟩
  have ok : EdgeGoal (endp false) (endp true) :=
    by_contra fun h => hl ⟨_,_,_,_,_,
      _,_,live _,live _,
      e.valid,sp false,sp true,st _,st _,h,pipe _,pipe _,link.has⟩
  have showAt (j : Bool) :
      Display (e.v false) (e.v j).x (tagging p t (e.v j).x) (e.angle j) (endp j) := by
    rw [tagging_eq, choice, hu j]
    exact display_end e j _ (hu j) ((p.view_ty _).trans (hv j)) _
  have right := showAt (!r)
  rw [e.angle_not] at right
  apply (showAt r).read right
  cases r
  · exact ok
  · exact ok.symm

theorem exists_valid_tag [H.Good] [H.HasParity]
    (hn : ¬FailNode p t)
    (hp : ¬FailPipe p t)
    (hs : ¬FailSpacing p t)
    (hl : ¬FailLink p t A w) :
    Tag.ExistsValid H :=
  ⟨s, tagging p t, card_four hn, localTag hn hp hs, edgeTag hn hl⟩

end OAI.Geometry.PlaneColoring.Band.Payoff
