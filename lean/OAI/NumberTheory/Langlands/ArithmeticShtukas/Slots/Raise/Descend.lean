module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauss

/-!
# Descent to polynomials

Zero criterion via Gauss upper and length faithfulness. Descend
word semantics, giving slot actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c a b : ℝ} {w : Wave D I}
variable {X Y Z : B.N} {n : ℕ}

lemma act_zero (hw : High w c) (ha : 0 < a) (f : G.Expr n X Y)
    (h : ∀ z, f.eval z = 0) :
    k.act c w a f = 0 := by
  apply (E).W.coeff_ext
  intro d
  rw [(E).W.coeff_zero, ← (len_faithful _).rk_eq_zero, ← Wires.crk]
  have e : G.pod.gauss c d f.eval = 0 :=
    tendsto_nhds_unique (k.law.lim f.at_eval.poly hw.pos d)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun z => by simp only [h, crk_zero]))
  apply le_antisymm _ ((E).W.crk_nonneg ..)
  simpa only [e, mul_zero] using k.upper hw ha f d

open Pod.Gens

private lemma act_congr_same (hw : High w c) (ha : 0 < a)
    (f g : G.Expr n X Y) (e : f.eval = g.eval) :
    k.act c w a f = k.act c w a g := by
  let h := g.seq (.const (-aid _))
  apply add_right_cancel (b := k.act c w a h)
  rw [← k.act_add hw ha, ← k.act_add hw ha, k.act_zero hw ha, k.act_zero hw ha] <;>
    intro z <;> simp [Expr.eval, e, h]

lemma act_congr (hw : High w c) (ha : 0 < a) {m}
    (f : G.Expr n X Y) (g : G.Expr m X Y) (e : f.eval = g.eval) :
    k.act c w a f = k.act c w a g := by
  rw [← k.act_lift hw ha (le_max_left n m) f, ← k.act_lift hw ha (le_max_right n m) g]
  exact k.act_congr_same hw ha _ _ (funext fun z => by rw [Expr.eval_lift, Expr.eval_lift, e])

def read (c : ℝ) (w : Wave D I) (a : ℝ) (f : D.Pt → B.W.Mat X Y) :=
  Classical.epsilon fun z =>
    ∀ (n) (g : G.Expr n X Y), f = g.eval → z = k.act c w a g

lemma reads (hw : High w c) (ha : 0 < a)
    (f : G.Expr n X Y) {g : D.Pt → B.W.Mat X Y} (e : g = f.eval) :
    k.read c w a g = k.act c w a f := by
  subst g
  have z : ∃ z, ∀ (m) (g : G.Expr m X Y), f.eval = g.eval → z = k.act c w a g :=
    ⟨k.act c w a f, fun _ g => k.act_congr hw ha f g⟩
  exact Classical.epsilon_spec z n f rfl

def slots : Slots B D U where
  T := S.T
  patch := S.patch
  eval c w a := k.read c w a
  cut := k.cut
  ins := k.ins
  proj := k.proj

omit [Serre.Available] [Brew] [B.Central] in
private lemma two {X' Y' : B.N} {f : D.Pt → B.W.Mat X Y} {g : D.Pt → B.W.Mat X' Y'}
    (hf : G.pod.Poly f) (hg : G.pod.Poly g) :
    ∃ n, G.pod.At n f ∧ G.pod.At n g := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨_, hn.mono (le_max_left n m), hm.mono (le_max_right n m)⟩

lemma acts (hw : High w c) (ha : 0 < a) :
    k.slots.Acts G.pod c w a where
  eval_const f := by
    dsimp only [slots]
    rw [k.reads hw ha (.const (n:=0) f) (funext fun _ => by rw [Expr.eval]),
      k.act_const hw ha]
  eval_seq hf hg := by
    obtain ⟨_,⟨f,rfl⟩,g,rfl⟩ := two hf hg
    dsimp only [slots]
    rw [k.reads hw ha (f.seq g) (funext fun _ => by rw [Expr.eval]),
      k.reads hw ha f rfl, k.reads hw ha g rfl, k.act_seq hw ha]
  eval_add hf hg := by
    obtain ⟨_,⟨f,rfl⟩,g,rfl⟩ := two hf hg
    dsimp only [slots]
    rw [k.reads hw ha (f.add g) (funext fun _ => by rw [Expr.eval]),
      k.reads hw ha f rfl, k.reads hw ha g rfl, k.act_add hw ha]
    rfl
  eval_wr hf Z := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads hw ha (f.wr Z) (funext fun _ => by rw [Expr.eval]),
      k.reads hw ha f rfl, k.act_wr hw ha]
    exact bind_fwd ..
  eval_move hf m := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads hw ha (f.move m) (funext fun _ => by rw [Expr.eval_move]),
      k.reads hw ha f rfl, k.act_move hw ha]

lemma action : k.slots.Action G.pod where
  acts hw _ ha := k.acts (high hw) ha
  cut_eval hw _ _ hb ha _ _ _ hf := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hw) hb f rfl, k.reads (high hw) (hb.trans_le ha) f rfl]
    exact k.cut_act (high hw) hb ha f
  ins_eval hw _ _ hb ha _ _ _ hf := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hw) hb f rfl, k.reads (high hw) (hb.trans ha) f rfl]
    exact k.ins_act (high hw) hb ha f
  cross_eval hw hv e _ _ hb ha _ cap _ _ _ hf := by
    obtain ⟨_,f,rfl⟩ := hf
    dsimp only [slots]
    rw [k.reads (high hv) hb f rfl, k.reads (high hw) (hb.trans_le ha) f rfl]
    exact k.cross_act (high hw) (high hv) e hb ha cap f

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
