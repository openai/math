module

import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement
public import OAI.NumberTheory.Langlands.RawPP.Closed.RankClosure
public import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom
import OAI.NumberTheory.Langlands.RawPP.Hom.DenseExtension

/-!
# Cones for a word kit

Axioms for the union of words and its closure. Any complete cone receives
extension from any dense cone, uniquely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit

/-- Embedding of placed words in a common space. -/
structure Placed (K : WordKit) (S : RankPP Mat) where
  put {X : Word} : X.Placement → (K.sys X).Emb S
  put_cyl {X Y : Word} (f : X.Ar Y) (e : Y.Placement) {a} (p : (K.sys X).pred a) :
    put e (K.cyl f p) = put (e.pull f) p

namespace Placed

variable {K : WordKit} {S T : RankPP Mat} (P : K.Placed S) {X Y : Word} {a b : Mat}

def IsWord (p : S.pred a) : Prop :=
  ∃ (X : Word) (e : X.Placement) (q : (K.sys X).pred a), P.put e q = p

theorem amalg {p : S.pred a} {q : S.pred b} (hp : P.IsWord p) (hq : P.IsWord q) :
    ∃ (X : Word) (e : X.Placement) (p' : (K.sys X).pred a) (q' : (K.sys X).pred b),
      P.put e p' = p ∧ P.put e q' = q := by
  obtain ⟨X,e,p',rfl⟩ := hp
  obtain ⟨Y,d,q',rfl⟩ := hq
  obtain ⟨Z,c,f,g,rfl,rfl⟩ := e.amalg d
  exact ⟨_,c,_,_,P.put_cyl ..,P.put_cyl ..⟩

def range : S.Closed where
  mem := P.IsWord
  top := ⟨_, Wire.place default, _, (P.put _).app_top⟩
  bot := ⟨_, Wire.place default, _, (P.put _).app_bot⟩
  sup hp hq := by
    obtain ⟨X,e,p,q,rfl,rfl⟩ := P.amalg hp hq
    exact ⟨_, e, _, (P.put e).app_sup ..⟩
  inf hp hq := by
    obtain ⟨X,e,p,q,rfl,rfl⟩ := P.amalg hp hq
    exact ⟨_, e, _, (P.put e).app_inf ..⟩
  map f _ hp := by
    obtain ⟨X,e,p,rfl⟩ := hp
    exact ⟨_, e, _, (P.put e).app_map ..⟩
  pre f _ hp := by
    obtain ⟨X,e,p,rfl⟩ := hp
    exact ⟨_, e, _, (P.put e).app_pre ..⟩

def restr (U : S.Closed) (hU : ∀ {a} {p : S.pred a}, P.IsWord p → U.mem p) :
    K.Placed U.rankPP where
  put e := (P.put e).lift U (fun p => hU ⟨_,e,p,rfl⟩)
  put_cyl f e _ p := U.emb.injective (P.put_cyl f e p)

def core : K.Placed P.range.rankPP :=
  P.restr _ (fun h => h)

theorem core_isWord (p : P.range.rankPP.pred a) : P.core.IsWord p := by
  obtain ⟨X,e,q,h⟩ := p.property
  exact ⟨_,e,q,P.range.emb.injective h⟩

def IsDense : Prop :=
  ∀ a, Dense {p : S.pred a | P.IsWord p}

theorem isDense_iff : P.IsDense ↔ ∀ {a} (p : S.pred a),
    ∀ ε > 0, ∃ (X : Word) (e : X.Placement) (q : (K.sys X).pred a),
      dist p (P.put e q) < ε := by
  constructor
  · intro h a p ε hε
    obtain ⟨_,⟨X,e,q,rfl⟩,hq⟩ := Metric.mem_closure_iff.mp (h a p) ε hε
    exact ⟨X,e,q,hq⟩
  intro h a p
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨X,e,q,hq⟩ := h p ε hε
  exact ⟨_,⟨X,e,q,rfl⟩,hq⟩

abbrev span : RankPP Mat := P.range.rankClosure.rankPP

instance [S.Complete] : P.span.Complete := P.range.rankClosure_complete

abbrev incl : P.span.Emb S := P.range.rankClosure.emb

def close : K.Placed P.span :=
  P.restr _ (fun h => (P.range.mem_rankClosure _).mpr (subset_closure h))

theorem close_isDense : P.close.IsDense := by
  apply P.close.isDense_iff.mpr
  intro a p ε hε
  obtain ⟨_,⟨X,e,q,rfl⟩,hq⟩ :=
    Metric.mem_closure_iff.mp ((P.range.mem_rankClosure _).mp p.property) ε hε
  exact ⟨X,e,q, by rw [← P.incl.dist_app]; exact hq⟩

variable (Q : K.Placed T)

theorem eq_imp (e : X.Placement) (d : Y.Placement)
    (p : (K.sys X).pred a) (q : (K.sys Y).pred a)
    (h : P.put e p = P.put d q) : Q.put e p = Q.put d q := by
  obtain ⟨Z,c,f,g,rfl,rfl⟩ := e.amalg d
  rw [← P.put_cyl, ← P.put_cyl] at h
  rw [← Q.put_cyl, ← Q.put_cyl, (P.put c).injective h]

def Extends (g : S.Emb T) : Prop :=
  ∀ {X : Word} (e : X.Placement) {a} (p : (K.sys X).pred a), g (P.put e p) = Q.put e p

private theorem exists_extend_all (h : ∀ {a} (p : S.pred a), P.IsWord p) :
    ∃ g, P.Extends Q g := by
  have hs {a} (p : S.pred a) : ∃ q : T.pred a,
      ∀ {X : Word} (e : X.Placement) (r : (K.sys X).pred a),
        p = P.put e r → q = Q.put e r := by
    obtain ⟨_,d,s,rfl⟩ := h p
    exact ⟨Q.put d s, fun e => P.eq_imp Q d e s⟩
  choose g hg using @hs
  have A {X : Word} (e : X.Placement) {a : Mat} (p : (K.sys X).pred a) :
      @g a (P.put e p) = Q.put e p := by exact hg _ e p rfl
  let d := Wire.place default
  exact ⟨{
    app := g
    app_top := by intro _; rw [← (P.put d).app_top, A, (Q.put d).app_top]
    app_bot := by intro _; rw [← (P.put d).app_bot, A, (Q.put d).app_bot]
    app_sup := fun p q => by
      obtain ⟨_,e,_,_,rfl,rfl⟩ := P.amalg (h p) (h q)
      rw [← (P.put e).app_sup, A, A, A, (Q.put e).app_sup]
    app_inf := fun p q => by
      obtain ⟨_,e,_,_,rfl,rfl⟩ := P.amalg (h p) (h q)
      rw [← (P.put e).app_inf, A, A, A, (Q.put e).app_inf]
    app_map := fun _ p => by
      obtain ⟨_,e,_,rfl⟩ := h p
      rw [← (P.put e).app_map, A, A, (Q.put e).app_map]
    app_pre := fun _ p => by
      obtain ⟨_,e,_,rfl⟩ := h p
      rw [← (P.put e).app_pre, A, A, (Q.put e).app_pre]
    len_app := fun p => by
      obtain ⟨_,e,_,rfl⟩ := h p
      rw [A, (Q.put e).len_app, (P.put e).len_app] }, A⟩

variable {P}

theorem IsDense.exists_extend [T.Complete] (h : P.IsDense) :
    ∃ g, P.Extends Q g := by
  obtain ⟨g,hg⟩ := P.core.exists_extend_all Q P.core_isWord
  obtain ⟨f,hf,hfg⟩ := RawPP.Hom.extend_dense (i := P.range.rankIncl) (f := g.toHom)
    (fun {_} p => P.range.emb.len_app p)
    (fun a => by rw [DenseRange, P.range.range_rankIncl]; exact h a)
    zero_le_one (fun p => by simp)
  exact ⟨⟨f,fun p => by rw [hf, one_mul]⟩, fun {_} e {_} p =>
    (hfg (P.core.put e p)).trans (hg e p)⟩

theorem IsDense.ext (h : P.IsDense) (f g : S.Emb T)
    (he : ∀ {X : Word} (e : X.Placement) {a} (p : (K.sys X).pred a),
      f (P.put e p) = g (P.put e p)) : f = g := by
  ext a p
  change p ∈ {x | f x = g x}
  refine (isClosed_eq ?_ ?_).closure_subset_iff.mpr ?_ (h a p)
  · exact (Isometry.of_dist_eq f.dist_app).continuous
  · exact (Isometry.of_dist_eq g.dist_app).continuous
  · rintro _ ⟨X,e,q,rfl⟩; exact he e q

end Placed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
