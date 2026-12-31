module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding.WireAct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fresh
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Split wire supply
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

open scoped Pointwise

variable {X Y Z : Type*} [MulAction Sym X] [MulAction Sym Y] [MulAction Sym Z]
  {x : X} {y : Y} {z : Z} {s t : Set Wire}

structure Lanes where
  packet : WireEmbedding
  user : WireEmbedding
  cover : ∀ w, w ∈ Set.range packet ∨ w ∈ Set.range user
  separate : ∀ w v, packet w ≠ user v

theorem lanes_nonempty : Nonempty Lanes := by
  obtain ⟨f⟩ : Nonempty (Copy ⊕ Copy ≃ Copy) := by
    apply Cardinal.eq.mp
    rw [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_eq_self (Cardinal.infinite_iff.mp copy_infinite)
  let p : WireEmbedding := ⟨fun _ => ⟨f ∘ Sum.inl, f.injective.comp Sum.inl_injective⟩⟩
  let u : WireEmbedding := ⟨fun _ => ⟨f ∘ Sum.inr, f.injective.comp Sum.inr_injective⟩⟩
  refine ⟨p,u,?_,?_⟩
  · rintro ⟨t,i⟩
    obtain ⟨j|j,rfl⟩ := f.surjective i
    · exact .inl ⟨⟨t,j⟩, rfl⟩
    · exact .inr ⟨⟨t,j⟩, rfl⟩
  · intro w v h
    exact Sum.inl_ne_inr (f.injective (congrArg Wire.copy h))

def lanes : Lanes := Classical.choice lanes_nonempty
abbrev pkt := lanes.packet
abbrev user := lanes.user

@[simp] theorem pkt_user (w v) : pkt w ≠ user v := lanes.separate w v
@[simp] theorem pkt_perm_user (g : Sym) (w) : pkt.mapSym g • user w = user w :=
  pkt.mapSym_smul_of_notMem g _ (by rintro ⟨_,h⟩; exact pkt_user _ _ h)
@[simp] theorem user_perm_pkt (g : Sym) (w) : user.mapSym g • pkt w = pkt w :=
  user.mapSym_smul_of_notMem g _ (by rintro ⟨_,h⟩; exact pkt_user _ _ h.symm)

theorem lanes_comm (g h : Sym) :
    Commute (pkt.mapSym g) (user.mapSym h) := by
  have hw (w : Wire) : pkt.mapSym g • user.mapSym h • w = user.mapSym h • pkt.mapSym g • w := by
    rcases lanes.cover w with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · change _ • _ • pkt w = _ • _ • pkt w; simp
    · change _ • _ • user w = _ • _ • user w; simp
  exact funext fun t => Equiv.ext fun k => congrArg Wire.copy (hw ⟨t,k⟩)

/-- A permutation agreeing with a given injection on some local support. -/
def Sent (e : WireEmbedding) (g : Sym) (x : X) : Prop :=
  ∃ s, Local s ∧ Supports s x ∧ ∀ w ∈ s, g • w = e w

namespace Sent

variable {g : Sym} {e : WireEmbedding}

theorem mono (h : Sent e g x) (f : ∀ t, Local t → Supports t x → Supports t y) :
    Sent e g y :=
  let ⟨s,hs,hx,w⟩ := h; ⟨s,hs,f s hs hx,w⟩

theorem imp (h : Sent e g x) (f : ∀ k : Sym, k • x = x → k • y = y) :
    Sent e g y :=
  h.mono fun _ _ hx => hx.imp f

theorem fixed (h : ∀ k : Sym, k • x = x) : Sent e g x :=
  ⟨_,.empty, .of_fixed h, by simp⟩

theorem fst (h : Sent e g (x,y)) : Sent e g x :=
  h.imp fun _ hk => congrArg Prod.fst hk

theorem snd (h : Sent e g (x,y)) : Sent e g y :=
  h.imp fun _ hk => congrArg Prod.snd hk

theorem prod (h : Sent e g x) (k : Sent e g y) : Sent e g (x,y) := by
  obtain ⟨s,hs,hx,w⟩ := h
  obtain ⟨t,ht,hy,v⟩ := k
  exact ⟨_, hs.union ht, (hx.mono Set.subset_union_left).prod (hy.mono Set.subset_union_right),
    fun a r => r.elim (w a) (v a)⟩

theorem act (h : Sent e g x) : e.act x = g • x :=
  let ⟨_,hs,hx,w⟩ := h; e.act_eq hs hx w

theorem apart (h : Sent pkt g x) (k : Sent user g y) : Apart x y := by
  obtain ⟨_,hs,hx,w⟩ := h; obtain ⟨_,ht,hy,v⟩ := k
  exact ⟨_,_,hs,ht,hx,hy, Set.disjoint_left.mpr fun a r t =>
    pkt_user _ _ ((w a r).symm.trans (v a t))⟩

def perm (h g : Sym) := pkt.mapSym h * user.mapSym h * g * h⁻¹

theorem smul_pkt (k : Sent pkt g x) (h : Sym) : Sent pkt (perm h g) (h • x) := by
  obtain ⟨_,hs,hx,w⟩ := k
  refine ⟨_,hs.smul h,hx.smul h,?_⟩
  rintro _ ⟨v,r,rfl⟩; simp [perm,mul_smul,w v r]

theorem smul_user (k : Sent user g x) (h : Sym) : Sent user (perm h g) (h • x) := by
  obtain ⟨_,hs,hx,w⟩ := k
  refine ⟨_,hs.smul h,hx.smul h,?_⟩
  rintro _ ⟨v,r,rfl⟩; simp [perm,mul_smul,w v r]

end Sent

theorem sent_exists (h : Apart x y) : ∃ g, Sent pkt g x ∧ Sent user g y := by
  classical
  obtain ⟨s,t,hs,ht,hx,hy,d⟩ := h
  let f := fun w => if w ∈ s then pkt w else user w
  have hi : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    split_ifs at h
    · exact pkt.injective h
    · exact (pkt_user _ _ h).elim
    · exact (pkt_user _ _ h.symm).elim
    · exact user.injective h
  obtain ⟨g,hg⟩ := (hs.union ht).extendOn f hi.injOn
    (by intro a _; unfold f; split <;> rfl)
  exact ⟨g, ⟨s,hs,hx,fun a r => (hg a (.inl r)).trans (ite_eq_left r)⟩,
    ⟨t,ht,hy, fun b p => (hg b (.inr p)).trans (ite_eq_right (Set.disjoint_right.mp d p))⟩⟩

theorem Sent.common {e : WireEmbedding} {g h : Sym} (m : Sent e g x) (n : Sent e h x) :
    ∃ s, Local s ∧ Supports s x ∧ (∀ w ∈ s, g • w = e w) ∧ (∀ w ∈ s, h • w = e w) := by
  obtain ⟨s,hs,hx,m⟩ := m
  obtain ⟨t,ht,hx',n⟩ := n
  exact ⟨_,hs.inter_left t,hx.inter hx' hs ht, fun w r => m w r.1, fun w r => n w r.2⟩

end OAI.NumberTheory.Langlands.BlochKato.Square
