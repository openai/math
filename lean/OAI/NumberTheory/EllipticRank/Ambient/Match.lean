module

public import OAI.NumberTheory.EllipticRank.Ambient.Snapshot
public import OAI.NumberTheory.EllipticRank.Geo.Goal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA
open Housing

def StageData.like (a b : StageData) : Prop :=
  a.k = b.k ∧ ★[x := a.kit, y := b.kit](HEq x y) ∧
  a.K0 = b.K0 ∧ a.n = b.n ∧ a.bar = b.bar ∧ a.L = b.L ∧ a.primes = b.primes ∧ a.q = b.q

theorem StageData.match_of_like {a b} (h : StageData.like a b) : a = b := by
  rcases a with ⟨k,x,K0,n,bar,L,p,q⟩
  rcases b with ⟨l,y,K0',n',bar',L',p',q'⟩
  simp only [like] at h
  rcases h with ⟨rfl,h,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have : x = y := by standardize with h; exact eq_of_heq h
  subst y; rfl

theorem Soundstage.match_of_stage {a b : Soundstage}
    (h : a.toStageData = b.toStageData) : a = b := by
  cases a; cases b; congr

theorem veto_match {l} {a b : ★(Env)} {u : ★(Stock a.d)} {v : ★(Stock b.d)}
    (h : Geo.Veto l a u) (e : a = b) (s : ★(HEq u v)) : Geo.Veto l b v := by
  subst b
  have : u = v := by standardize with s; exact eq_of_heq s
  subst v; exact @h

end OAI.NumberTheory.EllipticRank.Casting
