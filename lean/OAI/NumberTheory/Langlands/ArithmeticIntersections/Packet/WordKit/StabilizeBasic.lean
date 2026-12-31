module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement
public import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom

/-! # Extension, lower bounds and equivariance for stabilized systems -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit

open scoped ENNReal

variable (K : WordKit) {X Y Z : Word} {a : Mat}

def cylEmb (f : X.Ar Y) : (K.sys X).Emb (K.sys Y) where
  toHom := K.cyl f
  len_app := K.len_cyl f

@[simp]
theorem dist_cyl (f : X.Ar Y) (p q : (K.sys X).pred a) :
    dist (K.cyl f p) (K.cyl f q) = dist p q :=
  (K.cylEmb f).dist_app p q

@[simp]
theorem cyl_le_cyl (f : X.Ar Y) (p q : (K.sys X).pred a) :
    K.cyl f p ≤ K.cyl f q ↔ p ≤ q :=
  (K.cylEmb f).app_le_app

namespace Stabilization

variable {K} (T : K.Stabilization)

def putEmb (e : X.Placement) : (K.sys X).Emb T.space where
  toHom := T.put e
  len_app := T.len_put e

@[simp]
theorem dist_put (e : X.Placement) (p q : (K.sys X).pred a) :
    dist (T.put e p) (T.put e q) = dist p q :=
  (T.putEmb e).dist_app p q

@[simp]
theorem put_le_put (e : X.Placement) (p q : (K.sys X).pred a) :
    T.put e p ≤ T.put e q ↔ p ≤ q :=
  (T.putEmb e).app_le_app

theorem supports_put (e : X.Placement) (p : (K.sys X).pred a) :
    Supports e.range (T.put e p) :=
  e.supports.map (fun d => T.put d p) fun g => (T.smul_put g e p).symm

theorem dense_extend (e : X.Placement) (p : T.space.pred a) (ε) (hε : 0 < ε) :
    ∃ (Y : Word) (d : Y.Placement) (f : X.Ar Y) (q : (K.sys Y).pred a),
      d.pull f = e ∧ dist p (T.put d q) < ε := by
  obtain ⟨Z,c,q,h⟩ := T.dense p ε hε
  obtain ⟨Y,d,f,g,hf,rfl⟩ := e.amalg c
  exact ⟨Y,d,f,K.cyl g q,hf,by rwa [T.put_cyl]⟩

theorem recover_extend (h : K.Height) (e : X.Placement) (p : T.space.pred a)
    (ε) (hε : 0 < ε) (b) (hb : T.gauge h p < b) :
    ∃ (Y : Word) (d : Y.Placement) (f : X.Ar Y) (q : (K.sys Y).pred a),
      d.pull f = e ∧ dist p (T.put d q) < ε ∧ h Y q < b := by
  obtain ⟨Z,c,q,hd,hq⟩ := T.recover h p ε hε b hb
  obtain ⟨Y,d,f,g,hf,rfl⟩ := e.amalg c
  exact ⟨Y,d,f,K.cyl g q,hf,by rwa [T.put_cyl], (h.cyl_le g q).trans_lt hq⟩

theorem lower (h : K.Height) (e : X.Placement) (p : (K.sys X).pred a) (b : ℝ≥0∞)
    (hlo : ∀ c < b, ∃ ε > 0, ∀ {Y : Word} (f : X.Ar Y) (q : (K.sys Y).pred a),
      dist (K.cyl f p) q < ε → c ≤ h Y q) :
    b ≤ T.gauge h (T.put e p) := by
  by_contra! H
  obtain ⟨c,hc,hb⟩ := exists_between H
  obtain ⟨ε,hε,he⟩ := hlo c hb
  obtain ⟨Y,d,f,q,rfl,hd,hq⟩ := T.recover_extend h e _ ε hε c hc
  rw [← T.put_cyl, T.dist_put] at hd
  exact hq.not_ge (he f q hd)

end Stabilization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
