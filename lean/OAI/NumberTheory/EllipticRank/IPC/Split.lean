module

public import OAI.NumberTheory.EllipticRank.IPC.Mist
public import OAI.NumberTheory.EllipticRank.IPC.Wire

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

section
variable {g : Grid} {J : Type} [Finite J] {α : J → Shape g}

abbrev cell (x : E.Ω → (Shape.pi α).Label) (i : J) : E.Ω → (α i).Label :=
  fun w r => x w r i

lemma live_cell {x : E.Ω → (Shape.pi α).Label} (i : J) {τ : E.Trace} {G}
    (l : τ.Live G x) : τ.Live G (cell x i) := Live.map l (fun v r => v r i)

end

variable {J : Type} [Fintype J] {I K : J → Shape P.g}

lemma Ready.typed_cell (R : D.Ready) {x} (h : D.machine.Typed (.pi I) x) (i : J) :
    D.machine.Typed (I i) (cell x i) := R.works.typed_map h (β := I i) (LinearMap.proj i)

lemma Ready.T_cell (R : D.Ready) (f) {x} (h : D.machine.Typed (.pi I) x) (i : J) :
    Mist (D.machine.T f (I i) (cell x i)) (cell (D.machine.T f _ x) i) :=
  R.T_map f h (β := I i) (LinearMap.proj i)

namespace Stage

variable {S : D.Stage}

lemma Safe.wire_pi (R : D.Ready) (g : S.Safe)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ S.τ.roots)
    {x y : E.Ω → (Shape.pi I).Label}
    (ty : D.machine.Typed _ x) (lx : S.τ.Live S.foot x) (ly : S.τ.Live S.foot y) :
    S.wireAt f x y ≤ ∑ i, S.wireAt f (cell x i) (cell y i) := by
  let v := y - D.machine.T f (Shape.pi I) x
  let z (w : E.Ω) (i) := cell v i w
  have G := g.burn m
  have live := burn_live R (f := f) ty ly lx
  have L : (S.Fueled f).Live (S.burner f) z := Live.pi (fun i => live_cell i live)
  have cost : (S.Fueled f).H (S.burner f) v ≤ (S.Fueled f).H (S.burner f) z :=
    G.H_mono L (fun _ _ e => funext fun r => funext fun i => congrFun (congrFun e i) r)
  refine cost.trans ((G.H_pi (f := z) (fun i => live_cell i live)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  exact ((Mist.refl (cell y i)).sub (R.T_cell f ty i).symm).H G
    (live_cell i live) (burn_live R (R.typed_cell ty i) (live_cell i ly) (live_cell i lx)) |>.le

end Stage

namespace Draw

lemma cell_pi (b : ∀ j, Bundle P.W (I j))
    (x : D.Draw (.pi fun j => (b j).slots)) (j) :
    cell (x.beam (.pi b)) j = (x.nth j).beam (b j) := by
  symm; apply beam_eq
  intro w r i
  exact x.beam_coord (.pi b) ⟨j,i⟩ w r

lemma fuse (b : ∀ j, Bundle P.W ((K j).prod (I j)))
    (x : D.Draw (.pi fun j => (b j).slots)) (j) :
    zip (cell (left (x.beam (.fuse b))) j) (cell (right (x.beam (.fuse b))) j) =
      (x.nth j).beam (b j) := by
  symm; apply beam_eq
  intro w r i
  exact x.beam_coord (.fuse b) ⟨j,i⟩ w r

lemma right_fuse (b : ∀ j, Bundle P.W ((K j).prod (I j)))
    (x : D.Draw (.pi fun j => (b j).slots)) (j) :
    cell (right (x.beam (.fuse b))) j = right ((x.nth j).beam (b j)) :=
  congrArg right (x.fuse b j)

end Draw

namespace Stage

variable {S : D.Stage}

lemma State.wire_pi (R : D.Ready) (g : S.State)
    (b : ∀ j, Bundle P.W ((K j).prod (I j))) (i : ∀ j, Bundle P.W (I j))
    (h : S.wallet.Has ((Bundle.fuse b).slots.prod (Bundle.pi i).slots)) :
    S.wallet.wire (.fuse b) (.pi i) ≤ ∑ j, S.wallet.wire (b j) (i j) := by
  obtain ⟨T,p,t,m⟩ := g.draw R h
  obtain ⟨x,y,d,rfl⟩ := Draw.unpair
    (l := .pi (fun j => (b j).slots)) (m := .pi (fun j => (i j).slots)) p
  rw [Draw.pair_box, Finset.union_subset_iff] at m
  have safe := t.sound.toSafe
  rw [t.wire_two (.fuse b) (.pi i) x y m.1 m.2 d T.fuel_fresh]
  refine (safe.wire_pi R T.fuel_fresh
    (typed_right R (x.typed_beam (.fuse b) R safe m.1)) (live_right (x.live_beam (.fuse b) m.1))
    (y.live_beam (.pi i) m.2)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Draw.right_fuse, Draw.cell_pi]
  exact (t.wire_two (b j) (i j) (x.nth j) (y.nth j) ((x.nth_sub _).trans m.1)
    ((y.nth_sub _).trans m.2) (d.mono (x.nth_sub _) (y.nth_sub _)) T.fuel_fresh).ge

lemma State.wire_nil (R : D.Ready) (g : S.State)
    {K : Shape P.g} (b : Bundle P.W (K.prod (.empty _))) (h : S.wallet.Has b.slots) :
    S.wallet.wire b (.nil _) ≤ 0 := by
  obtain ⟨T,x,t,m⟩ := g.draw R h
  let y : D.Draw (Bundle.nil P.W).slots := ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩
  have e : y.box = ∅ := Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))
  rw [t.wire_two b (.nil _) x y m (by simp [e]) (by simp [e]) T.fuel_fresh]
  exact ((t.sound.toSafe.burn T.fuel_fresh).H_zero
    (fun _ _ => funext fun _ => funext fun i => Empty.elim i)).le

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
