module

public import OAI.NumberTheory.EllipticRank.IPC.Cargo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma buy_perm (R : D.Ready) (π : E.Perm) (h : π.root D.y = D.y) (s)
    (x z : E.Seat (D.raw s)) (e : π.root x.root = z.root) :
    (D.buy s x).sig ∘ π.act = (D.buy s z).sig := by
  rw [← x.perm_of_root π z e]
  cases s <;> exact (R.issue_perm π h _ x).symm

lemma Ticket.Fresh.fixed {q : D.Ticket} (R : D.Ready) (f : q.Fresh)
    (π : E.Perm) (h : π.root D.y = D.y) (e : π.root q.loc = q.loc) :
    q.sig ∘ π.act = q.sig := by
  obtain ⟨s,x,rfl⟩ := f; exact buy_perm R π h s x x e

namespace Stage

variable {S T : D.Stage} {π ρ : E.Perm} {s : P.W.Slot} {x y : D.Tag s}

lemma Safe.on (g : S.Safe) {z : D.Ticket} (m : z ∈ S.box) : On S.τ.roots z.sig :=
  Live.on (.le (S.in_foot m)) g.good.based

structure Motion (S : D.Stage) (π : E.Perm) : Prop where
  y : π.root D.y = D.y
  τ : S.τ.perm π = S.τ

structure Switch (S : D.Stage) (x z₂ : D.Tag s) (π : E.Perm) : Prop extends S.Motion π where
  fst : x.sig ∘ π.act = z₂.sig
  snd : z₂.sig ∘ π.act = x.sig
  fixed : ∀ z ∈ S.box, z ≠ x.ticket → z ≠ z₂.ticket → z.sig ∘ π.act = z.sig

lemma Symmetric.get (h : S.Symmetric) (a : x.ticket ∈ S.box) (b : y.ticket ∈ S.box) :
    ∃ π, S.Switch x y π := by
  obtain ⟨π,f,t,i,j,k⟩ := h s x y a b
  exact ⟨π,⟨f,t⟩,i,j,k⟩

lemma symmetric_of (h : ∀ (s) (x y : D.Tag s), x.ticket ∈ S.box → y.ticket ∈ S.box →
    ∃ π, S.Switch x y π) : S.Symmetric := by
  intro s x y a b
  obtain ⟨π,m⟩ := h s x y a b
  exact ⟨π,m.y,m.τ,m.fst,m.snd,m.fixed⟩

lemma Motion.sym (h : S.Motion π) : D.y.sym ∘ π.act = D.y.sym :=
  (On.root (Set.mem_singleton D.y)).fixed (by simpa using h.y)

lemma Motion.roots (h : S.Motion π) : π.push S.τ.roots = S.τ.roots :=
  congrArg Trace.roots h.τ

lemma Motion.in_roots (h : S.Motion π) {r} (m : r ∈ S.τ.roots) : π.root r ∈ S.τ.roots :=
  h.roots ▸ π.mem_push.mpr m

lemma Motion.one : S.Motion 1 := ⟨rfl,S.τ.perm_one⟩

lemma Motion.mul (h : S.Motion π) (j : S.Motion ρ) : S.Motion (π * ρ) :=
  ⟨by rw [Perm.root_mul,j.y,h.y], by rw [perm_mul,j.τ,h.τ]⟩

lemma Safe.motion_congr (g : S.Safe) (h : S.Motion π) (e : Set.EqOn ρ.root π.root S.τ.roots) :
    S.Motion ρ :=
  ⟨(e g.y).trans h.y,(g.good.supported.congr _ _ e).trans h.τ⟩

lemma Motion.restrict (h : S.Motion π) {r : Finset E.Root} (d : Disjoint S.τ.roots r) :
    ∃ ρ : E.Perm, Set.EqOn ρ.root π.root S.τ.roots ∧ Set.EqOn ρ.root id r := by
  obtain ⟨ρ,p,q⟩ := Perm.exists_map_avoiding r (Subtype.val (p := (· ∈ S.τ.roots)))
    (π.root ∘ Subtype.val) Subtype.val_injective (π.root.injective.comp Subtype.val_injective)
    (fun i => Finset.disjoint_left.mp d i.2)
    (fun i => Finset.disjoint_left.mp d (h.in_roots i.2)) (fun _ => rfl)
  exact ⟨ρ,fun _ m => p ⟨_,m⟩,q⟩

lemma Switch.refl : S.Switch x x 1 :=
  ⟨.one, by simp, by simp, fun _ _ _ _ => by simp⟩

lemma Safe.switch_congr (g : S.Safe) (a : x.ticket ∈ S.box) (b : y.ticket ∈ S.box)
    (h : S.Switch x y π) (e : Set.EqOn ρ.root π.root S.τ.roots) :
    S.Switch x y ρ :=
  ⟨g.motion_congr h.toMotion e,
   ((g.on a).congr e).trans h.fst,((g.on b).congr e).trans h.snd,
   fun _ m i j => ((g.on m).congr e).trans (h.fixed _ m i j)⟩

lemma Symmetric.avoiding (h : S.Symmetric) (g : S.Safe) (a : x.ticket ∈ S.box)
    (b : y.ticket ∈ S.box) {r : Finset E.Root} (d : Disjoint S.τ.roots r) :
    ∃ π : E.Perm, S.Switch x y π ∧ Set.EqOn π.root id r := by
  obtain ⟨π,p⟩ := h.get a b
  obtain ⟨ρ,i,j⟩ := p.toMotion.restrict d
  exact ⟨ρ,g.switch_congr a b p i,j⟩

variable {c : D.Box}

lemma Motion.plus (h : S.Motion π) (e : π.push (sites c) = sites c) :
    (S.plus c).Motion π :=
  ⟨h.y,by rw [τ_plus,perm_enlarge,h.τ,e]⟩

lemma Switch.plus (R : D.Ready) (h : S.Switch x y π)
    (k : Supply S.τ.roots c) (e : Set.EqOn π.root id (sites c)) :
    (S.plus c).Switch x y π :=
  ⟨h.toMotion.plus (π.push_fixed e),h.fst,h.snd,fun _ m i j =>
    (Finset.mem_union.mp m).elim (fun l => h.fixed _ l i j)
      (fun r => (k.fresh _ r).fixed R π h.y (e (site r)))⟩

lemma Safe.switch_fresh (R : D.Ready) (g : S.Safe) (k : Supply S.τ.roots c)
    (a : x.ticket ∈ c) (b : y.ticket ∈ c) : ∃ π, (S.plus c).Switch x y π := by
  obtain ⟨u,e⟩ := not_owned_iff.mp (show ¬ owned s from (k.fresh _ a).free)
  subst s
  obtain ⟨v,rfl⟩ := (k.fresh _ a).origin
  obtain ⟨w,rfl⟩ := (k.fresh _ b).origin
  let p : c := ⟨_,a⟩
  let q : c := ⟨_,b⟩
  let r (i : c) := i.val.loc
  have inj : Function.Injective r := fun i j h => Subtype.ext (k.inj i.2 j.2 h)
  have m (i : c) : r i ∉ S.τ.roots := Finset.disjoint_right.mp k.dis (site i.2)
  have col (i : c) : (r i).color = (r (Equiv.swap p q i)).color := by
    by_cases e : i = p
    · rw [e,Equiv.swap_apply_left]; rfl
    by_cases f : i = q
    · rw [f,Equiv.swap_apply_right]; rfl
    rw [Equiv.swap_apply_of_ne_of_ne e f]
  obtain ⟨σ,h,j⟩ := Perm.exists_map_avoiding S.τ.roots r
    (fun i => r (Equiv.swap p q i)) inj (inj.comp (Equiv.swap p q).injective) m (fun _ => m _) col
  have t : S.Motion σ := g.motion_congr .one j

  refine ⟨σ,t.plus ?_,buy_perm R _ t.y _ _ _ ?_,buy_perm R _ t.y _ _ _ ?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro z₁ hz₁
      obtain ⟨z₂,hz₂,rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hz₂
      change σ.root (r ⟨z,hz⟩) ∈ _
      rw [h]
      exact site (Equiv.swap p q ⟨z,hz⟩).property
    · simp [Perm.push]
  · have e := h p; rw [Equiv.swap_apply_left] at e; exact e
  · have e := h q; rw [Equiv.swap_apply_right] at e; exact e
  · intro z mz np nq
    rcases Finset.mem_union.mp mz with l|l
    · exact (g.on l).fixed j
    apply (k.fresh _ l).fixed R σ t.y
    have e := h ⟨z,l⟩
    rw [Equiv.swap_apply_of_ne_of_ne] at e
    · exact e
    · exact fun s => np (congrArg Subtype.val s)
    · exact fun s => nq (congrArg Subtype.val s)

lemma pairs_split {a b : D.Box} (sep : ∀ p ∈ a, ∀ q ∈ b, p.slot ≠ q.slot)
    (mx : x.ticket ∈ a ∪ b) (my : y.ticket ∈ a ∪ b) :
    (x.ticket ∈ a ∧ y.ticket ∈ a) ∨ (x.ticket ∈ b ∧ y.ticket ∈ b) := by
  rcases Finset.mem_union.mp mx with u|u <;> rcases Finset.mem_union.mp my with v|v
  · exact .inl ⟨u,v⟩
  · exact (sep _ u _ v rfl).elim
  · exact (sep _ v _ u rfl).elim
  · exact .inr ⟨u,v⟩

lemma State.opens (R : D.Ready) (g : S.State) (o : S.Opens T) : T.Sound := by
  obtain ⟨c,h,rfl⟩ := o
  have sep : ∀ p ∈ S.box, ∀ q ∈ c, p.slot ≠ q.slot :=
    fun _ a _ b e => (h.fresh _ b).free (e ▸ g.stored _ a)
  refine { g.toSafe.plus R h with
    symm := ?_, linear := ?_, absorb := ?_
    ink := add_nonneg g.ink (Nat.cast_nonneg _)
    earned := g.earned, leak := ?_ }
  · apply symmetric_of
    intro _ _ _ a b
    rcases pairs_split sep a b with ⟨u,v⟩|⟨u,v⟩
    · obtain ⟨σ,i,j⟩ := g.symm.avoiding g.toSafe u v h.dis
      exact ⟨_,i.plus R h j⟩
    · exact g.toSafe.switch_fresh R h u v

  · intro _ m
    rcases Finset.mem_union.mp m with a|a
    · exact (g.linear _ a).opens R g.toSafe (S.opens h) a
    · exact g.toSafe.linear_fresh R h a
  · intro _ f _ _ a b ne
    rcases pairs_split sep a b with ⟨u,v⟩|⟨u,v⟩
    · exact (g.absorb f u v ne).opens R g.toSafe (S.opens h) u v
    · exact g.toSafe.absorb_fresh R h u v ne
  · refine (g.toSafe.stress_plus R h).trans ?_
    change _ ≤ _ + (S.ink + c.card) * _
    rw [add_mul, ← add_assoc]
    exact add_le_add g.leak le_rfl

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
