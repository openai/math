module

import OAI.NumberTheory.Langlands.Wires.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Vat

/-!
# Mounting an integral denominator: a through placement read by a tape map
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac _root_.Topology
open Filter

open Stage

namespace Vat

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
  {B : ChartBook S} {σ : SpoolData K}
  {M : PackOn B K} {s : Stage σ S}
  {P Q : WireSys K} {O : Orchestra σ G H}
  {X Y : K}

section
variable {C : Ac.{0}} [Abel C] (F : AF K C) (u : Mor Y X)

omit [Tensor K] in
private theorem token_range (p : Sb (F Y)) (f : Mor (F X) (F Y))
    (hf : F.graphSb f = (F.map (bip.lift u (aid _))).push p) :
    f ≫ₐ F.map u = aid _ ∧ f.range = p := by
  have e (x : El (F X)) : F.map u (f x) = x ∧ f x ∈ p := by
    have h : F.pair x (f x) ∈ F.graphSb f := F.pair_mem_graphSb.mpr rfl
    rw [hf] at h
    obtain ⟨y,hy,h⟩ := h
    rw [F.map_lift_apply,F.map_aid,Mor.aid_apply,F.pair_inj] at h
    rw [← h.2]
    exact ⟨h.1,hy⟩
  refine ⟨Mor.ext fun x => by rw [Mor.seq_apply,Mor.aid_apply]; exact (e x).1,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (e x).2
  · intro y hy
    have h : F.map (bip.lift u (aid _)) y ∈ F.graphSb f := hf.symm ▸ ⟨y,hy,rfl⟩
    rw [F.map_lift_apply,F.map_aid,Mor.aid_apply,F.pair_mem_graphSb] at h
    exact ⟨_,h⟩

omit [Tensor K] in
private theorem token_of (f : Mor (F X) (F Y)) (hf : f ≫ₐ F.map u = aid _) :
    F.graphSb f = (F.map (bip.lift u (aid _))).push f.range := by
  have e (x) : F.map (bip.lift u (aid _)) (f x) = F.pair x (f x) := by
    rw [F.map_lift_apply,F.map_aid,Mor.aid_apply,← Mor.seq_apply,hf,Mor.aid_apply]
  apply le_antisymm
  · intro y hy
    refine ⟨_,⟨F.map bip.fst y,rfl⟩,?_⟩
    exact (e (F.map bip.fst y)).trans (by rw [F.mem_graphSb.mp hy,F.pair_eta])
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rw [e,F.pair_mem_graphSb]

end


omit [Tensor K] in
private theorem realize {C : Ac.{0}} [Abel C] [Measured C] (F : AF K C)
    (u : Mor Y X) (p : Sb (F Y))
    (hp : (F.map u).push p = ⊤)
    (h : len C p.obj = len C (F X)) :
    ∃ f : Mor (F X) (F Y), F.graphSb f = (F.map (bip.lift u (aid _))).push p := by
  have r : (len C).rk (p.incl ≫ₐ F.map u) = len C (F X) := by
    change (len C).sb (p.incl ≫ₐ F.map u).range = _
    rw [Mor.range_seq,Sb.range_incl,hp,Length.sb_top]
  obtain ⟨i,hi,hj⟩ := (len_faithful C).isIso_iff.mpr ⟨r.trans h.symm,r⟩
  have e : i.Epic := (Mor.isIso_iff.mp (show i.IsIso from ⟨_,hj,hi⟩)).2
  refine ⟨i ≫ₐ p.incl,?_⟩
  rw [token_of F u (i ≫ₐ p.incl) (hf := by rw [Mor.seq_assoc,hj]),e.range_seq,Sb.range_incl]

private theorem realize_stock [G.Sound] (g : Console M P G) (u : Mor Y X) (p : P.pred Y)
    (hp : P.map u p = ⊤) (hr : rk p = P.mass X) :
    ∃ f : G.arr X Y, G.F.graphSb f = g.amp.base (P.map (bip.lift u (aid _)) p) := by
  rw [g.amp.base.app_map]
  refine realize G.F u (g.amp.base p) ?_ ?_
  · have hh := g.amp.base.app_map u p
    rw [hp,g.amp.base.app_top] at hh
    exact hh.symm
  · have e : len G.C (Sb.obj (g.amp.base p)) / G.port.W = G.rank X :=
      (g.amp.base.rk_app p).trans (hr.trans ((g.amp.base.mass_eq X).trans (G.port.mass_eq X)))
    rw [Stock.Sound.unit, div_one] at e
    exact e.trans (G.len_eq X).symm

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  (v : Vat M s P Q O)

-- Through placement behind a cut. Also a horizontal version at residue.
structure Mount (u : Mor Y X) (p : P.pred Y) (a : O.Arrow X Y) : Prop where
  split : v.p.fixed a ≫ₐ s.D.W.wire.map (s.root.map u) = aid _
  range {t} (ht : 0 < t) : (s.D.W.coeff (v.p.fixed a) t).range = (v.shade ht).sp p
  quiet : s.D.R.stored.Supports ⊥ (v.p.fixed a)


private theorem marked (u : Mor Y X) (p : P.pred Y) (a : O.Arrow X Y)
    (ha : G.F.graphSb (O.ink a) = v.g.amp.base (P.map (bip.lift u (aid _)) p)) :
    v.Mount u p a := by
  have k {t} (ht : 0 < t) := token_range (s.root.toAF.seq (s.D.W.eval t)) u
    ((v.shade ht).sp p) (s.D.W.coeff (v.p.fixed a) t) (by
      refine (v.sings.graph a t).trans ?_
      rw [ha]
      refine (v.drop_eq ht _).trans ?_
      exact (v.shade ht).sp_map_of_split _ bip.snd (by rw [bip.lift_snd]) p)
  refine ⟨?_,fun ht => (k ht).2,?_⟩
  · apply s.D.W.coeff_ext_cofinal
    intro d
    refine ⟨max d 1,le_max_left ..,?_⟩
    rw [Wires.coeff_seq,Wires.coeff_wire,Wires.coeff_aid]
    exact (k (lt_max_of_lt_right one_pos)).1
  · have hs : G.stored.Supports ⊥ (O.ink a) :=
      Key.Passive.supports (g := v.g) ⟨_,ha⟩
    intro m n _
    obtain ⟨m,rfl⟩ := s.U.cls_surjective m
    obtain ⟨n,rfl⟩ := s.U.cls_surjective n
    unfold Score.fixed
    rw [← v.p.move, ← v.p.move]
    congr 1
    funext i
    change O.stored.move (m i) a = O.stored.move (n i) a
    apply v.laws.inj
    rw [v.laws.move,v.laws.move]
    apply hs
    intro r hr
    rw [le_bot_iff.mp hr,S.act_bot,S.act_bot]

variable [G.Sound] [H.Sound]

theorem mounts (u : Mor Y X) (p : P.pred Y)
    (hs : rk p = P.mass X) (hr : Q.map u (v.res.sp p) = ⊤) :
    (∃ a, v.Mount u p a) ∧
    (∃ a, v.Mount u (v.inc (v.res.sp p)) a ∧
      ∃ f : H.arr X Y, v.k.floor.fixed f = v.p.fixed a) := by
  have r : P.map u p = ⊤ := by
    apply eq_of_le_of_rk_ge le_top
    rw [← v.res.rk_sp,← v.res.rk_sp (P.map u p), v.res.sp_top]
    exact rk_mono (hr ▸ v.res.le_sp_map u p)
  have rs : rk (v.res.sp p) = Q.mass X := by rw [v.res.rk_sp, hs, v.inc.mass_eq X]
  obtain ⟨f,hf⟩ := realize_stock v.g u p r hs
  obtain ⟨g,hg⟩ := realize_stock v.h u (v.res.sp p) hr rs
  constructor
  · have hi : v.ζ.Integral f := by
      refine ⟨g,?_⟩
      rw [hf,hg,v.res_base]
      exact congrArg _ (v.res.sp_map_of_split _ bip.snd (by rw [bip.lift_snd]) p)
    obtain ⟨a,rfl⟩ := v.laws.wide f hi
    exact ⟨a,marked v u p a hf⟩
  · refine ⟨O.ho g,marked v u _ _ ?_,g,v.covered.fixed (s.root X) (s.root Y) (fun _ => g)⟩
    rw [v.laws.horizontal, ← Porthole.Emb.graph,hg]
    exact (v.inc_base _).trans (congrArg _ (v.inc.app_map _ _))

end Vat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
