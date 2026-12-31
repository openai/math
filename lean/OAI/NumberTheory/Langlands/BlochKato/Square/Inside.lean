module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Internal supports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

open scoped Pointwise

variable {X Y Z : Type*} [MulAction Sym X] [MulAction Sym Y] [MulAction Sym Z]
  {x : X} {y : Y} {z : Z} {s t : Set Wire}

theorem lane_local (e : WireEmbedding) (hs : Local s) : Local (e ⁻¹' s) := by
  let f (w : e ⁻¹' s) : s := ⟨e w,w.prop⟩
  have i : Function.Injective f := fun _ _ h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  exact (Cardinal.mk_le_of_injective i).trans hs

theorem lane_support (hx : Supported x) :
    ∃ s t, Local s ∧ Local t ∧ Supports (pkt '' s ∪ user '' t) x := by
  obtain ⟨u,hu,hx⟩ := hx
  refine ⟨_,_,lane_local pkt hu, lane_local user hu, hx.mono ?_⟩
  intro w hw
  rcases lanes.cover w with ⟨v,rfl⟩|⟨v,rfl⟩
  · exact .inl ⟨v,hw,rfl⟩
  · exact .inr ⟨v,hw,rfl⟩

/-- If all permutations preserving smaller lane supports fix x, those supports suffice. -/
theorem crop_support (hx : Supported x) (hs : Local s) (ht : Local t)
    (hp : ∀ g : Sym, (∀ w ∈ s, g • w = w) → pkt.mapSym g • x = x)
    (hu : ∀ g : Sym, (∀ w ∈ t, g • w = w) → user.mapSym g • x = x) :
    Supports (pkt '' s ∪ user '' t) x := by
  obtain ⟨a,b,ha,hb,k⟩ := lane_support hx
  obtain ⟨g,dg,fg⟩ := ha.relocate_fix (ha.sdiff s) hs
    (Set.disjoint_left.mpr fun _ r => r.2.2)
  obtain ⟨h,dh,fh⟩ := hb.relocate_fix (hb.sdiff t) ht
    (Set.disjoint_left.mpr fun _ r => r.2.2)
  have m := k.smul (pkt.mapSym g * user.mapSym h)
  have e : (pkt.mapSym g * user.mapSym h) • x = x := by rw [mul_smul, hu h fh, hp g fg]
  rw [e] at m
  have l := (ha.image pkt).union (hb.image user)
  refine (k.inter m l (l.smul _)).mono ?_
  rintro _ ⟨mem,_,(⟨w,r,rfl⟩|⟨w,r,rfl⟩),rfl⟩
  · simp only [mul_smul,user_perm_pkt,WireEmbedding.mapSym_smul_apply] at mem ⊢
    rcases mem with ⟨v,j,k⟩ | ⟨v,j,k⟩
    · refine .inl ⟨_,?_,k⟩
      obtain rfl := pkt.injective k
      by_contra n; exact Set.disjoint_left.mp dg ⟨w,r,rfl⟩ ⟨j,n⟩
    · exact (pkt_user _ _ k.symm).elim
  · simp only [mul_smul,WireEmbedding.mapSym_smul_apply,pkt_perm_user] at mem ⊢
    rcases mem with ⟨v,j,k⟩ | ⟨v,j,k⟩
    · exact (pkt_user _ _ k).elim
    · refine .inr ⟨_,?_,k⟩
      obtain rfl := user.injective k
      by_contra n; exact Set.disjoint_left.mp dh ⟨w,r,rfl⟩ ⟨j,n⟩

/-- Internal: supported on the packet lane. -/
def Inside (x : X) : Prop :=
  ∃ s, Local s ∧ Supports (pkt '' s) x

namespace Inside

theorem supported (h : Inside x) : Supported x :=
  let ⟨_,hs,hx⟩ := h; hx.supported (hs.image pkt)

theorem imp (h : Inside x) (f : ∀ g : Sym, g • x = x → g • y = y) : Inside y :=
  let ⟨s,hs,hx⟩ := h; ⟨s,hs,hx.imp f⟩

theorem map (h : Inside x) (f : X → Y) (hf : ∀ g : Sym, f (g • x) = g • f x) :
    Inside (f x) :=
  h.imp fun g e => by rw [← hf,e]

theorem fst (h : Inside (x,y)) : Inside x := h.map Prod.fst fun _ => rfl
theorem snd (h : Inside (x,y)) : Inside y := h.map Prod.snd fun _ => rfl

theorem fixed (h : ∀ g : Sym, g • x = x) : Inside x := ⟨_,.empty,.of_fixed h⟩

theorem prod (h : Inside x) (k : Inside y) : Inside (x,y) :=
  let ⟨_,hs,hx⟩ := h; let ⟨_,ht,hy⟩ := k
  ⟨_,hs.union ht, (hx.mono (Set.image_mono Set.subset_union_left)).prod
    (hy.mono (Set.image_mono Set.subset_union_right))⟩

theorem act (hx : Supported x) : Inside (pkt.act x) :=
  let ⟨s,hs,k⟩ := hx; ⟨s,hs,pkt.supports_act hs k⟩

theorem exists_act (h : Inside x) : ∃ y, Supported y ∧ pkt.act y = x :=
  let ⟨_,hs,k⟩ := h; let ⟨y,a,b⟩ := pkt.exists_act hs k
  ⟨y,a.supported hs,b⟩

theorem smul (hx : Inside x) (g : Sym) : Inside (pkt.mapSym g • x) := by
  obtain ⟨_,hy,rfl⟩ := hx.exists_act
  rw [← pkt.act_smul g hy]
  exact act (hy.smul g)

theorem user_fixed (hx : Inside x) (g : Sym) : user.mapSym g • x = x :=
  let ⟨_,_,k⟩ := hx; k _ (by rintro _ ⟨w,_,rfl⟩; simp)

theorem apart_user (hx : Inside x) (hy : Supported y) : Apart x (user.act y) := by
  obtain ⟨_,hs,hx⟩ := hx
  obtain ⟨_,ht,hy⟩ := hy
  refine ⟨_,_,hs.image pkt,ht.image user,hx,user.supports_act ht hy,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩; exact pkt_user _ _ e.symm

/-- If z is supported on internal parameters and arbitrary external parameters,
every internal x apart from those internal parameters is apart from z too. -/
theorem apart_of (hx : Inside x) (hxy : Apart x y) (hz : Supported z)
    (f : ∀ g : Sym, pkt.mapSym g • y = y → pkt.mapSym g • z = z) :
    Apart x z := by
  obtain ⟨a,b,ha,hb,hx₁,hy,d⟩ := hxy
  obtain ⟨_,hs,hx⟩ := hx
  obtain ⟨_,t,_,ht,hzt⟩ := lane_support hz
  have hm := lane_local pkt hb
  have k : Supports (pkt '' (pkt ⁻¹' b) ∪ user '' t) z := by
    refine crop_support hz hm ht (fun g hg => f g (hy _ ?_)) (fun g hg => hzt _ ?_)
    · intro w hw
      rcases lanes.cover w with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · change _ • pkt v = _; rw [WireEmbedding.mapSym_smul_apply, hg v hw]
      · exact pkt_perm_user g v
    · rintro _ (⟨w,_,rfl⟩ | ⟨w,r,rfl⟩)
      · exact user_perm_pkt g w
      · simp [hg w r]
  refine ⟨_,_,ha.inter_left _,(hm.image pkt).union (ht.image user),
    hx₁.inter hx ha (hs.image pkt), k, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨r,⟨v,_,rfl⟩⟩ (⟨w,h,e⟩ | ⟨_,_,e⟩)
  · exact Set.disjoint_left.mp d (show pkt w ∈ a from e.symm ▸ r) h
  · exact pkt_user _ _ e.symm

/-- Move another parameter inside fixing an internal one. -/
theorem move (hx : Inside x) (hy : Supported y) :
    ∃ g : Sym, g • x = x ∧ Inside (g • y) := by
  obtain ⟨a,ha,rfl⟩ := hx.exists_act
  obtain ⟨h,eh⟩ := pkt.exists_act_eq ha
  obtain ⟨g,eg,m⟩ := pkt.exists_act_eq_pair ha (hy.smul h⁻¹)
  refine ⟨g*h⁻¹, ?_, ?_⟩
  · conv_lhs => rw [eh,mul_smul,inv_smul_smul]
    exact eg.symm
  · rw [mul_smul,← m]
    exact act (hy.smul h⁻¹)

/-- Move internally fixing an existing parameter and ensuring freshness. -/
theorem relocate (hy : Inside y) (h : Apart x z) :
    ∃ g : Sym, pkt.mapSym g • x = x ∧ Apart (pkt.mapSym g • y) z := by
  obtain ⟨a,b,ha,hb,hx,hz,d⟩ := h
  obtain ⟨s,hs,hy⟩ := hy
  obtain ⟨g,dg,fg⟩ := hs.relocate_fix (lane_local pkt hb) (lane_local pkt ha)
    (Set.disjoint_left.mpr fun _ r ka => Set.disjoint_right.mp d r.2 ka)
  refine ⟨g,hx _ ?_,_,_,(hs.image pkt).smul _,hb,hy.smul _,hz,Set.disjoint_left.mpr ?_⟩
  · intro w hw
    rcases lanes.cover w with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · change _ • pkt v = _; rw [WireEmbedding.mapSym_smul_apply, fg v hw]
    · exact pkt_perm_user g v
  · rintro _ ⟨_,⟨w,r,rfl⟩,rfl⟩
    dsimp only; rw [WireEmbedding.mapSym_smul_apply]
    exact Set.disjoint_left.mp dg ⟨w,r,rfl⟩

theorem move_apart (hx : Inside x) (hy : Supported y) (h : Apart x z) :
    ∃ g : Sym, g • x = x ∧ Inside (g • y) ∧ Apart (g • y) z := by
  obtain ⟨g,e,k⟩ := hx.move hy
  obtain ⟨f,e',ha⟩ := k.relocate h
  exact ⟨pkt.mapSym f * g, by rw [mul_smul,e,e'], by rw [mul_smul]; exact k.smul f,
    by rw [mul_smul]; exact ha⟩

theorem place (hy : Supported y) (hz : Supported z) :
    ∃ g : Sym, Inside (g • y) ∧ Apart (g • y) z := by
  have f : ∀ g : Sym, g • (∅ : Set Wire) = ∅ := by simp
  obtain ⟨g,_,k⟩ := (fixed f).move_apart hy (hz.apart (.of_fixed f)).symm
  exact ⟨g,k⟩

end Inside

end OAI.NumberTheory.Langlands.BlochKato.Square
