module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Unwind
public import OAI.NumberTheory.Langlands.BlochKato.Square.Shadow
public import OAI.NumberTheory.Langlands.BlochKato.Square.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb

/-!
# Relating leaves at nominal extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Mark _root_.Filter Topology

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width}
variable {B : Surface G}
variable {S' : Space} {A' : Slots G ι S'} [Setup A']
variable {x : Fronds A} {y : Fronds A'}

structure Link (A : Slots G ι S) (A' : Slots G ι S') where
  e : S.NomEmb S'
  eqn : A.map e.toHom = A'

namespace Link

variable (l : Link A A')

abbrev f (a : Cut S) := a.map l.e.toHom

theorem f_box (P : Post G ι) : (P.box A).map l.e.toHom = P.box A' := by
  rw [Post.map_box,l.eqn]

def Rel (x : Fronds A) (y : Fronds A') :=
  ∀ {P : Post G ι} (i : Inside P), l.f (ev x i) = ev y i

theorem top : l.Rel ⊤ ⊤ := fun {P} _ => by
  rw [ev_top,ev_top]; exact congrArg Ivl.lo (l.f_box P)

theorem bot : l.Rel ⊥ ⊥ := fun {P} _ => by
  rw [ev_bot,ev_bot]; exact congrArg Ivl.hi (l.f_box P)

theorem rel_gap {x' y'} (h : l.Rel x y) (k : l.Rel x' y') (w) :
    gap (y w) (y' w) = gap (x w) (x' w) := by
  obtain ⟨P,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  rw [← gap_ev _ _ i, ← h i, ← k i,f,f,l.e.gap_map,gap_ev]

variable {κ : Type}

theorem inf {x : κ → Fronds A} {y : κ → Fronds A'} (h : ∀ i, l.Rel (x i) (y i)) :
    l.Rel (⨅ i, x i) (⨅ i, y i) := by
  classical
  intro P p
  refine tendsto_nhds_unique ((l.e.cut_isometry.continuous.tendsto _).comp (ev_limit_inf x p))
    ((ev_limit_inf y p).congr (fun s => Eq.symm ?_))
  change l.f (ev (s.inf x) p) = _
  induction s using Finset.induction with
  | empty => exact l.top p
  | insert i _ _ k =>
    rw [Finset.inf_insert,Finset.inf_insert,ev_inf,ev_inf,← h i p,← k]; exact Cut.map_sup ..

theorem sup {x : κ → Fronds A} {y : κ → Fronds A'} (h : ∀ i, l.Rel (x i) (y i)) :
    l.Rel (⨆ i, x i) (⨆ i, y i) := by
  classical
  intro P p
  refine tendsto_nhds_unique ((l.e.cut_isometry.continuous.tendsto _).comp (ev_limit_sup x p))
    ((ev_limit_sup y p).congr (fun s => Eq.symm ?_))
  change l.f (ev (s.sup x) p) = _
  induction s using Finset.induction with
  | empty => exact l.bot p
  | insert i _ _ k =>
    rw [Finset.sup_insert,Finset.sup_insert,ev_sup,ev_sup,← h i p,← k]; exact Cut.map_inf ..


theorem smul (g : Sym) (h : l.Rel x y) : l.Rel (g • x) (g • y) := fun p => by
  rw [ev_smul,ev_smul, ← h p]; exact l.e.cut_map_smul ..

theorem click_rel (α : Actuator S) (c : Circuit) (h : l.Rel x y) :
    l.Rel (tap α c x) (tap (α.map l.e) c y) := fun p => by
  rw [ev_tap,ev_tap, ← h p]; exact pulse_map ..

theorem wash_rel (u : Pigment S) :
    l.Rel (wash A u) (wash A' (OrderDual.toDual (l.e (OrderDual.ofDual u)))) := by
  let v : Pigment S' := OrderDual.toDual (l.e (OrderDual.ofDual u))
  have t : token v = l.f (token u) := by
    have k : pebble v = l.f (pebble u) := (Cut.map_place ..).symm
    rw [token,k]
    exact user.act_map (pebble u).supported _ (fun _ => l.e.cut_map_smul ..)
  intro P p
  change l.f _ = ev (wash A' v) p
  rw [ev_wash,ev_wash,tint_spec (token_has u),tint_spec (token_has v),t,f,Cut.map_sup,Cut.map_tensor,
    ← l.f_box]
  rfl

theorem mask_rel (s) (h : l.Rel x y) :
    l.Rel (mask (B:=bouquet A) s x) (mask (B:=bouquet A') s y) := by
  intro P p
  rw [ev,ev,mask,mask]
  split
  · exact h p
  · exact l.bot p

private theorem op_of_epi (hc : Admit c) (ha : Epic A P Q a) (hw : Q.w = P.w - load c)
    (hk : a.ker = P.compound c) : CutOp c P Q a := by
  obtain ⟨b,u⟩ := hc.op hw
  have k : b.ker ≤ a.ker := by rw [u.ker,hk]
  have t := u.toEpic.twin_factor bs ha k u.often.infinite rfl
  simpa only [u.toEpic.epic.seq_factor ha.rel k] using u.then_twin t rfl

variable {d : Compound A'}

theorem shear_rel (hc : Admit c) (hd : Admit d) (w : load c = load d)
    (h : l.Rel (shadow c) (shadow d)) :
    l.Rel (shear hc x) (shear hd y) ↔ l.Rel x y := by
  have map {P Q : Post G ι} {a} (i : Inside P) (s : CutOp c P Q a) : CutOp d P Q (l.f a) := by
    apply op_of_epi hd
    · simpa only [l.eqn] using s.toEpic.map l.e.toHom
    · rw [s.width,w]
    · rw [f,← Cut.map_ker,s.ker]; exact h i
  have inMap {a} (k : Inside a) : Inside (l.f a) := k.map _ (fun _ => l.e.cut_map_smul ..)
  constructor
  · intro r Q j
    obtain ⟨_,_,i,s,k⟩ := hc.into j
    have t := map i s
    rw [← s.epic.image_rev_image (ev_has x j), ← t.epic.image_rev_image (ev_has y j),
      ← s.ev_shear hc k x i j, ← t.ev_shear hd (inMap k) y i j, ← r i]
    exact Cut.map_image ..
  · intro r P i
    obtain ⟨_,_,j,s,k⟩ := hc.out i
    have t := map i s
    rw [s.ev_shear hc k x i j,t.ev_shear hd (inMap k) y i j, ← r j,f,Cut.map_image,Cut.map_rev]

theorem ticket_rel (F) :
    l.Rel (shear (.tickets F) x) (shear (.tickets F) y) ↔ l.Rel x y := by
  refine l.shear_rel _ _ (by rw [load_tickets,load_tickets]) (fun {P} i => ?_)
  rw [ev_shadow,ev_shadow,Post.compound_tickets dataOk,Post.compound_tickets dataOk]
  exact congrArg Ivl.lo (l.f_box (P.cut F))

end Link
end OAI.NumberTheory.Langlands.BlochKato.Square
