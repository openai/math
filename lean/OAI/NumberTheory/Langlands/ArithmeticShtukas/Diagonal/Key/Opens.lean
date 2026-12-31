module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Console

import OAI.NumberTheory.Langlands.GraphSquare

import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Liberation of child arrows by horizontal keys
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Key

open CategoryTheory.Langlands

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {G H : Stock K S} {P Q : WireSys K} {X Y : K}

/-- Swap equation. -/
@[expose] def Gate (g : Console M P G) (t : Tie G H) (i : B.Chart)
    (s : IsoA (H.F (M.bat i)) (H.F (M.bat i))) : Prop :=
  ∀ {X} (p : P.pred (M.bat i ⊗ₒ X)),
    (G.A.wr (t.inc.map s.hom) X).push
      (G.sys.ten.lcyl (M.bat i) (g.amp.close i p)) = g.amp.base p

@[expose] def start (t : Tie G H) (l : Key H) (f : G.arr X Y) :
    G.arr (l.E ⊗ₒ X) (l.E ⊗ₒ Y) :=
  t.inc.map (l.ascend X).inv ≫ₐ f ≫ₐ t.inc.map (l.ascend Y).hom

@[expose] def Passive (g : Console M P G) (f : G.arr X Y) : Prop :=
  ∃ p : P.pred (bip X Y), G.F.graphSb f = g.amp.base p

private def up (t : Tie G H) (e : IsoA (H.F X) (H.F Y)) :
    IsoA (G.F X) (G.F Y) where
  hom := t.inc.map e.hom
  inv := t.inc.map e.inv
  hom_inv := by rw [← t.inc.map_seq,e.hom_inv, ← H.F.map_aid,t.inc.map_map,G.F.map_aid]
  inv_hom := by rw [← t.inc.map_seq,e.inv_hom, ← H.F.map_aid,t.inc.map_map,G.F.map_aid]

theorem ascend_natural (l : Key H) (f : Mor X Y) :
    (l.ascend X).hom ≫ₐ H.F.map (l.E ◁ₐ f) = H.F.map f ≫ₐ (l.ascend Y).hom := by
  change (H.F.map (tLUnit _).inv ≫ₐ H.A.wr l.e.hom X) ≫ₐ _ =
    _ ≫ₐ H.F.map (tLUnit _).inv ≫ₐ H.A.wr l.e.hom Y
  rw [Mor.seq_assoc, H.A.wr_natural, ← Mor.seq_assoc, ← H.F.map_seq,
    ← tLUnit_inv_nat, H.F.map_seq, Mor.seq_assoc]

private theorem graph (t : Tie G H) (l : Key H) (f : G.arr X Y) :
    G.F.graphSb (start t l f) =
      (G.F.map ((tLeft l.E).bipIso X Y).hom).push
        ((t.inc.map (l.ascend (bip X Y)).hom).push (G.F.graphSb f)) := by
  let a (Z) := up t (l.ascend Z)
  let b := (a (bip X Y)).trans (G.F.iso ((tLeft l.E).bipIso X Y))
  have hb {Z} (p : Mor (bip (l.E ⊗ₒ X) (l.E ⊗ₒ Y)) (l.E ⊗ₒ Z)) (q : Mor (bip X Y) Z)
      (h : ((tLeft l.E).bipIso X Y).hom ≫ₐ p = l.E ◁ₐ q) :
      b.hom ≫ₐ G.F.map p = G.F.map q ≫ₐ (a Z).hom := by
    change (t.inc.map _ ≫ₐ G.F.map _) ≫ₐ _ = _ ≫ₐ t.inc.map _
    rw [Mor.seq_assoc, ← G.F.map_seq, h, ← t.inc.map_map, ← t.inc.map_seq,
      ascend_natural, t.inc.map_seq, t.inc.map_map]
  have e : (a X).hom ≫ₐ start t l f = f ≫ₐ (a Y).hom := by
    change _ ≫ₐ (a X).inv ≫ₐ _ = _
    rw [← Mor.seq_assoc,(a X).hom_inv,Mor.aid_seq]; rfl
  have eq :
      b.hom ≫ₐ ((G.F.map bip.fst ≫ₐ start t l f) - G.F.map bip.snd) =
        ((G.F.map bip.fst ≫ₐ f) - G.F.map bip.snd) ≫ₐ (a Y).hom := by
    rw [Mor.seq_sub, Mor.sub_seq, ← Mor.seq_assoc,
      hb bip.fst bip.fst (AF.bipIso_hom_fst ..),
      hb bip.snd bip.snd (AF.bipIso_hom_snd ..), Mor.seq_assoc,e,Mor.seq_assoc]
  rw [AF.graphSb_as_ker,AF.graphSb_as_ker, ← Mor.seq_push,
    ← (a Y).hom_monic.ker_seq ((G.F.map bip.fst ≫ₐ f) - G.F.map bip.snd),
    ← eq, Mor.ker_seq]
  exact (b.hom_epic.push_pull _).symm

private lemma fresh {E} (e : IsoA (G.F (tUnit K)) (G.F E)) {p : Sb (G.F X)}
    {r : S.Region} (hp : G.ctrl.Supports r p) (he : G.stored.Supports rᶜ e.hom) :
    (G.F.map (tLUnit _).inv ≫ₐ G.A.wr e.hom X).push p =
      G.sys.ten.lcyl E p := by
  have hb (Z) : (G.F.map (tBraid Z X).hom).push (G.sys.ten.lcyl Z p) =
      G.port.cyl Z p :=
    G.sys.ten.braid_lcyl Z p
  have u : (G.F.map (tBraid (tUnit K) X).hom).push
      ((G.F.map (tLUnit _).inv).push p) = G.port.cyl (tUnit K) p := by
    have hinj : (G.F.map (tRUnit X).hom).Monic :=
      (G.F.iso (tRUnit X)).hom_monic
    apply hinj.push_injective
    rw [← Mor.seq_push, ← Mor.seq_push, ← G.F.map_seq,
      ← G.F.map_seq, tBraid_tRUnit,(tLUnit X).inv_hom,G.F.map_aid,Mor.aid_push]
    exact (G.sys.ten.cyl_unit p).symm
  have hinj : (G.F.map (tBraid E X).hom).Monic :=
    (G.F.iso (tBraid E X)).hom_monic
  apply hinj.push_injective
  rw [hb, Mor.seq_push, ← Mor.seq_push (G.A.wr e.hom X), G.A.wr_braid, Mor.seq_push,
      u]
  apply le_antisymm (G.ctrl.apart hp he disjoint_compl_right)
  have h := G.ctrl.apart hp he.inv disjoint_compl_right
  have h' := (G.A.wl X e.hom).push_mono h
  rw [← Mor.seq_push, ← G.A.wl_seq,e.inv_hom,G.A.wl_aid,Mor.aid_push] at h'
  exact h'

variable {t : Tie G H} {g : Console M P G}

theorem supports_inc (ht : t.Laws) {f : H.arr X Y} {r}
    (hf : H.stored.Supports r f) : G.stored.Supports r (t.inc.map f) := by
  rw [← H.ctrl.supports_graph_iff] at hf
  rw [← G.ctrl.supports_graph_iff, ← t.inc.graph]
  intro m n h
  change (G.ctrl.run m).wireSb _ = (G.ctrl.run n).wireSb _
  rw [← ht.move_inc, ← ht.move_inc]
  exact congrArg t.inc.sb (hf h)

private theorem keyed_at [H.Sound]
    (ht : t.Laws) {i : B.Chart} {s} (hs : Gate g t i s) :
    ∃ l : Key H, ∀ {X Y} (f : G.arr X Y) (a),
      g.amp.close i a = G.F.graphSb f → Passive g (start t l f) := by
  have hr : H.rank (M.bat i) = 1 :=
    (t.inc.asSpec.rank_eq _).trans ((G.port.mass_eq _).symm.trans <|
      (g.amp.base.mass_eq _).symm.trans (g.amp.small i))
  obtain ⟨d⟩ : Nonempty (IsoA (H.F (tUnit K)) (H.F (M.bat i))) :=
    Stock.Sound.rich (by rw [H.len_eq,H.len_eq,hr]; exact H.port.rank_unit)
  obtain ⟨m,hm⟩ : S.Bank (B.loc i)ᶜ := by
    simpa using (Store.bank_top (S := S)).sdiff (B.tiny i)
  let e := H.stored.moveIso m d
  have he : G.stored.Supports (B.loc i)ᶜ (up t e).hom :=
    supports_inc ht ((H.stored.supports_move m d.hom).mono hm)
  let l : Key H := ⟨_, e.trans s⟩
  refine ⟨l, ?_⟩
  have asc (X : K) : t.inc.map (l.ascend X).hom =
      (G.F.map (tLUnit X).inv ≫ₐ G.A.wr (up t e).hom X) ≫ₐ G.A.wr (t.inc.map s.hom) X := by
    change t.inc.map (H.F.map (tLUnit X).inv ≫ₐ H.A.wr (e.hom ≫ₐ s.hom) X) = _
    rw [t.inc.map_seq,t.inc.map_map,t.inc.map_wr,t.inc.map_seq,G.A.wr_seq,Mor.seq_assoc]
    rfl
  intro X Y f a ha
  refine ⟨P.map ((tLeft l.E).bipIso X Y).hom a,?_⟩
  rw [graph, ← ha,asc, Mor.seq_push, fresh (up t e) (g.dances.support i a) he, hs a]
  exact (g.amp.base.app_map _ a).symm

theorem opening [H.Sound] (ht : t.Laws)
    (gate : ∀ i, ∃ s, Gate g t i s) :
    ∃ U : Filter (Key H), U.NeBot ∧
    ∀ {X Y} (f : G.arr X Y), ∀ᶠ l in U, Passive g (start t l f) := by
  choose s hs using gate
  choose l hl using fun i => keyed_at ht (hs i)
  refine ⟨B.tails.map l,inferInstance, ?_⟩
  intro X Y f
  exact eventually_map.mpr <| (g.full.eventually_close (G.F.graphSb f)).mono
    fun i ⟨a,ha⟩ => hl i f a ha

end Key

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
