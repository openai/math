module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Key.Opens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Coupling
public import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Bare graphs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

section Graph

open bip
variable {K N C : Ac.{0}} [Abel C]
    (F : AF N C) (G : AF K N) {X Y : K}
    (f : Mor (F (G X)) (F (G Y)))

theorem bip_push_graph :
    (F.map (G.bipIso X Y).hom).push ((G.seq F).graphSb f) = F.graphSb f := by
  have h : (G.seq F).graphSb f =
      (F.map (G.bipIso X Y).hom).pull (F.graphSb f) := by
    ext
    rw [AF.mem_graphSb,Mor.mem_pull,AF.mem_graphSb,
      ← Mor.seq_apply (F.map (G.bipIso X Y).hom),
      ← Mor.seq_apply (F.map (G.bipIso X Y).hom), ← F.map_seq, ← F.map_seq,
      G.bipIso_hom_fst,G.bipIso_hom_snd]
    rfl
  rw [h]
  exact (F.iso _).hom_epic.push_pull _

variable [Tensor N] (T : TensorPP F.pp.toRawPP) (Z : N)

theorem rcyl_graph :
    T.cylSb Z ((G.seq F).graphSb f) =
      (G.seq ((tRight Z).seq F)).graphSb (T.active.wr f Z) :=
  (T.cylWireHom Z).wireSb_graph_seq _ _

theorem lcyl_graph :
    T.lcyl Z ((G.seq F).graphSb f) =
      (G.seq ((tLeft Z).seq F)).graphSb (T.active.wl Z f) := by
  let a : AT (G.seq ((tRight Z).seq F)) (G.seq ((tLeft Z).seq F)) :=
    { app := fun W => F.map (tBraid (G W) Z).hom
      natural := fun u => by
        change F.map (G.map u ▷ₐ Z) ≫ₐ _ = _ ≫ₐ F.map (Z ◁ₐ G.map u)
        rw [← F.map_seq, ← F.map_seq]
        exact congrArg F.map (tBraid_nat ..) }
  change (a.app _).push (T.cylSb Z _) = _
  rw [rcyl_graph]
  exact a.graphSb_eq _ _ (F.iso _).hom_epic (T.active.wr_braid ..).symm

end Graph

namespace Key
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {G : Stock K S} {P : WireSys K} {X Y Z : K}
    (g : Console M P G)

private def quiet : Coupling G.F G.F where
  Rel p _ := ∃ a, p = g.amp.base a
  bot _ := ⟨⊥,g.amp.base.app_bot.symm⟩
  top _ := ⟨⊤,g.amp.base.app_top.symm⟩
  inf := by
    rintro _ _ _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨_,(g.amp.base.app_inf p q).symm⟩
  sup := by
    rintro _ _ _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨_,(g.amp.base.app_sup p q).symm⟩
  map := by
    rintro _ _ u _ _ ⟨p,rfl⟩
    exact ⟨_,(g.amp.base.app_map u p).symm⟩
  pre := by
    rintro _ _ u _ _ ⟨p,rfl⟩
    exact ⟨_,(g.amp.base.app_pre u p).symm⟩

theorem passive_wire (f : Mor X Y) : Passive g (G.F.map f) :=
  (quiet g).wire f

theorem quiet_base (p : P.pred X) : G.ctrl.Supports ⊥ (g.amp.base p) := by
  rw [← g.amp.hide_lcyl B.empty, ← B.loc_empty]
  exact g.dances.support _ _

variable {g} {f : G.arr X Y}

theorem Passive.seq (h : Passive g f) {u : G.arr Y Z} (hu : Passive g u) :
    Passive g (f ≫ₐ u) :=
  (quiet g).seq (g := f) (v := u) h hu

theorem Passive.add (h : Passive g f) {u : G.arr X Y} (hu : Passive g u) :
    Passive g (f + u) :=
  (quiet g).add (g := f) (v := u) h hu

def lCut (Z : K) (p : P.pred (bip X Y)) : P.pred (bip (Z ⊗ₒ X) (Z ⊗ₒ Y)) :=
  P.map ((tLeft Z).bipIso X Y).hom (P.ten.lcyl Z p)

theorem graph_left (Z : K) {p : P.pred (bip X Y)} (h : G.F.graphSb f = g.amp.base p) :
    G.F.graphSb (G.A.wl Z f) = g.amp.base (lCut Z p) := by
  rw [← bip_push_graph G.F (tLeft Z),lCut,g.amp.base.app_map,
    g.amp.base.compat.lcyl, ← h]
  have hh : G.sys.ten.lcyl Z (G.F.graphSb f) =
      ((tLeft Z).seq G.F).graphSb (G.A.wl Z f) :=
    lcyl_graph G.F (AF.id K) f G.sys.ten Z
  rw [hh]
  rfl

theorem Passive.left (Z : K) (h : Passive g f) : Passive g (G.A.wl Z f) := by
  obtain ⟨_,hp⟩ := h
  exact ⟨_,graph_left Z hp⟩

theorem Passive.supports (h : Passive g f) : G.stored.Supports ⊥ f := by
  obtain ⟨p,hp⟩ := h
  rw [← G.ctrl.supports_graph_iff,hp]
  exact quiet_base _ p
end Key

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
