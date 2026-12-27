module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View

/-! # Adding clopen place masks

On each View we have all actions on the primary window. The place
masks commute with the local operations; global marker centers can
be read locally on each clopen of a finite cover. Thus our actions
satisfy the laws and stamp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Topology TopologicalSpace P2
open scoped RankMetric
attribute [local instance] PhasePlace.compactSpace

namespace View
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] (X : View p C)

def c := X.has_companion.some

def player := X.c.primary

lemma performs : X.W.Performs X.n X.player := X.c.performs

lemma resonates (u) : X.player.Resonates (X.W.key u) X.W.D :=
  (X.performs.sharp u).resonates X.performs.vanishes X.W.D_nonneg

def screen : WindowActions p (End X.W.V) where
  marker := X.marker
  place := X.place
  time := X.player.time
  t := X.player.scalar

lemma place_bot : X.place ⊥ = 0 := by rw [← compl_top,X.place_compl,X.place_top,sub_self]

lemma place_comm (s t) : Commute (X.place s) (X.place t) := by
  rw [Commute,SemiconjBy,← X.place_inf, inf_comm,X.place_inf]

lemma detect (P : (End X.W.V) → Prop)
    (hz : P 0) (ha : ∀ ⦃a b⦄, P a → P b → P (a+b))
    (h : ∀ w : PhasePlace p, ∃ s : Clopens _, w ∈ s ∧ ∀ t ≤ s, P (X.place t)) : P 1 := by
  suffices ∃ s : Clopens (PhasePlace p), univ ⊆ (s : Set (PhasePlace p)) ∧ ∀ t ≤ s, P (X.place t) by
    obtain ⟨s,hs,h⟩ := this
    rw [← X.place_top]; exact h _ hs
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact ⟨⊥,empty_subset _,fun t ht => by rw [bot_unique ht,X.place_bot]; exact hz⟩
  · rintro _ _ h ⟨s,hs,e⟩; exact ⟨s,h.trans hs,e⟩
  · rintro _ _ ⟨s,hs,e⟩ ⟨s',hs',e'⟩
    refine ⟨s ⊔ s',union_subset_union hs hs',fun t ht => ?_⟩
    have he := ha (e (t ⊓ s) inf_le_right) (e' (t ⊓ sᶜ) (fun w hw =>
      (show w ∈ s ∨ w ∈ s' from ht hw.1).resolve_left hw.2))
    simpa only [X.place_inf,X.place_compl,←mul_add,add_sub_cancel,mul_one] using he
  · intro w _
    obtain ⟨s,hs,e⟩ := h w
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (s.isOpen.mem_nhds hs),s,subset_rfl,e⟩



lemma region (a : Qbar) (w : PhasePlace p) :
    ∃ s : Clopens _, w ∈ s ∧ ∀ w' ∈ s, w'.read a = w.read a := by
  have h := PhasePlace.isLocallyConstant_read (p := p) a
  exact ⟨⟨_, isOpen_compl_iff.mp (h {w.read a}ᶜ), h {w.read a}⟩,rfl,fun _ => id⟩


lemma key_place (s u) : (X.W.key u).Central (X.place s) :=
  (X.W.key u).central_of (X.place_ops s u)

lemma actor_place (a s) : Commute (X.player.eval a) (X.place s) := by
  have h : X.player.Duet X.player (X.place s).coeHom X.W.D := by
    intro b
    obtain ⟨u,hu⟩ := (eventually_wide b).exists
    exact ⟨_,_,_,hu,X.resonates u,X.resonates u,(X.key_place s u).matches⟩
  exact (links_comm.mp (h.links X.c.killed X.c.killed a)).symm

variable {u : Ori} {a : Qbar} {I : NonemptyInterval ℝ}

lemma left (ha : PRepl p u a I) (s) (b) (h : ∀ w ∈ s, w.read a = b) :
    X.place s * X.marker.repl u a I =
      X.place s * (X.W.key u).rewrite b I := X.repl ha s b h

lemma core {b} (hp : ∀ s, Commute b (X.place s))
    (hd : ∀ u, (X.W.key u).Central b) (u a I) :
    Commute b (X.marker.repl u a I) := by
  have hg : X.marker.PGuarded p := X.guard
  refine hg.repl_induction u (Commute b) (Commute.zero_right _) (fun c J hc => ?_) a I
  rw [← one_mul (X.marker.repl ..)]
  refine X.detect (fun e => Commute b (e * X.marker.repl u c J))
    (by simp) (fun _ _ hf hg => by rw [add_mul]; exact hf.add_right hg)
    (fun w => ?_)
  obtain ⟨s,hs,e⟩ := region c w
  exact ⟨s,hs,fun t ht => by
    rw [X.left hc t _ (fun w hw => e w (ht hw))]
    exact (hp _).mul_right (hd u _ ((X.W.key u).rewrite_mem _ _))⟩


lemma place_marker (s u a I) : Commute (X.place s) (X.marker.repl u a I) :=
  X.core (X.place_comm _) (X.key_place _) ..


lemma right (ha : PRepl p u a I) (s) (b) (h : ∀ w ∈ s, w.read a = b) :
    X.marker.repl u a I * X.place s =
      (X.W.key u).rewrite b I * X.place s := by
  rw [← (X.place_marker ..).eq,X.left ha s b h]
  exact (X.key_place s u _ ((X.W.key u).rewrite_mem _ _)).eq


lemma shift (hi : I ≤ u.span) :
    X.marker.repl u 1 I = (X.W.key u).shift I := by
  simpa only [X.place_top,one_mul] using! X.left (.one hi) ⊤ 1 (fun w _ => map_one _)

lemma low (u d) :
    X.marker.tay u 0 d = (X.W.key u).low d := by
  simpa only [X.place_top,one_mul] using! X.left (.tay u d pint_zero) ⊤ 0 (fun w _ => map_zero _)

lemma proj (u I) :
    X.marker.proj u I = (X.W.key u).P I := by
  rw [Console.P_eq,X.laws.proj_eq,X.low,X.low]


lemma core_screen {b} (hd : ∀ u, (X.W.key u).Central b)
    (hp : ∀ s, Commute b (X.place s))
    (ht : ∀ B, Commute b (X.player.time B)) (hc : ∀ a, Commute b (X.player.scalar a))
    (i) : Commute b (X.screen.eval i) := by
  cases i with
  | repl => exact X.core hp hd ..
  | proj u I => rw [WindowActions.eval,screen,X.proj]; exact (hd u).P I
  | place s => exact hp s
  | time B => exact ht B
  | t a => exact hc a


lemma screen_laws : X.screen.Laws where
  marker := X.laws
  place_top := X.place_top
  place_inf := X.place_inf
  place_compl := X.place_compl
  time_range := X.player.range
  place_comm s := X.core_screen (X.key_place s) (X.place_comm _)
    (fun B => (X.actor_place (.inl B) s).symm) (fun a => (X.actor_place (.inr a) s).symm)
  time_comm B := X.core_screen (fun u => (X.performs.sharp u).time B)
    (X.actor_place (.inl B)) (X.player.time.commute B) (X.player.comm B)
  t_comm a := X.core_screen (fun u => (X.performs.sharp u).scalar a)
    (X.actor_place (.inr a)) (fun _ => (X.player.comm ..).symm)
    (fun _ => (Commute.all ..).map X.player.scalar)


private lemma insert {R : Type*} [Ring R] {a b p e f g h : R}
    (hab : p * a = p * b) (ha : Commute p a)
    (he : Commute p e) (hf : Commute p f) (hg : Commute p g) (hh : Commute p h)
    (hz : b * (e * (f * (g * h))) = 0) :
    a * e * f * (g * (h * p)) = 0 := by
  rw [← mul_assoc g,← mul_assoc,← (((ha.mul_right he).mul_right hf).mul_right
        (hg.mul_right hh)).eq]
  simp only [mul_assoc]
  rw [← mul_assoc,hab,mul_assoc,hz,mul_zero]


lemma stamp : X.screen.Stamp X.n X.W.D where
  killed := X.c.killed
  depth := X.performs.vanishes
  jump {u I J a s j B r b z} ha hb hz hi hj h := by
    have step := (X.performs.sharp u).on_factor (b := b) (X.performs.sharp u.flip).toCentered
      X.performs.vanishes X.c.killed hz hi hj h
    have hs := X.key_place s u
    have ht (x) : Commute (X.screen.place s) (X.screen.t x) :=
      (X.actor_place (.inr x) s).symm
    have he : Commute (X.screen.place s) (X.screen.time B) :=
      (X.actor_place (.inl B) s).symm
    constructor
    · simp only [screen]
      rw [X.shift hj,X.proj]
      apply insert (X.left (.tay _ _ ha) s _ hb) (X.place_marker ..)
        ((hs.shift _).sub_right (ht _)) (hs.P _) (ht _) he
      refine act_ext (fun f => ?_)
      rw [zero_act,mul_act,mul_act,sub_act,mul_act]
      exact (step f).1
    · simp only [screen]
      rw [X.shift hj,X.proj]
      apply insert (X.left (.tay _ _ ha) s _ hb) (X.place_marker ..)
        (((ht _).mul_right (hs.shift _)).sub_right (Commute.one_right _))
        (hs.P _) (ht _) he
      refine act_ext (fun f => ?_)
      rw [zero_act,mul_act,mul_act,sub_act,mul_act,one_act,mul_act]
      exact (step f).2


lemma served (H : WindowHub p) (h : H.Rep X.screen) : X.Served H X.screen :=
  ⟨h, rfl, rfl, X.stamp, X.player, rfl, rfl, X.performs⟩

end View
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
