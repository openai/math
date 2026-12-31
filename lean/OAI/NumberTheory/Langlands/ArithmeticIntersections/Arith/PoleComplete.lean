module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PoleTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelProof
import OAI.NumberTheory.Langlands.UFrame.Diagonal

/-!
# Completeness of forms on arithmetic limits
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}

namespace Pole

open Filter

private theorem relMor {C : Ac} [Abel C] {X Y : C} {r : RelA X Y} {s : RelA Y X}
    (l : r ≫ᵣ s = .refl _) (k : s ≫ᵣ r = .refl _) : ∃ f : Mor X Y, f.asRel = r := by
  apply r.exists_mor
  · apply top_unique
    rw [← RelA.dom_refl, ← l,RelA.dom_seq]
    rintro x ⟨y,_,hy⟩
    exact ⟨y,hy⟩
  · apply bot_unique
    simpa only [← RelA.mulVal_seq,k,RelA.mulVal_refl] using r.mulVal_le_push s.mulVal

private theorem relIso {C : Ac} [Abel C] {X Y : C} {r : RelA X Y} {s : RelA Y X}
    (l : r ≫ᵣ s = .refl _) (k : s ≫ᵣ r = .refl _) :
    ∃ e : IsoA X Y, e.hom.asRel = r ∧ e.inv.asRel = s := by
  obtain ⟨f,rfl⟩ := relMor l k
  obtain ⟨g,rfl⟩ := relMor k l
  refine ⟨⟨f,g,Mor.graph_injective ?_,Mor.graph_injective ?_⟩,rfl,rfl⟩
  · rw [← RelA.sb_asRel,RelA.seq_asRel,l,← RelA.aid_asRel,RelA.sb_asRel]

  · rw [← RelA.sb_asRel,RelA.seq_asRel,k,← RelA.aid_asRel,RelA.sb_asRel]

variable {T L : Arith} {s : Map T L} {l : ALim U R s} {P : T.G}
    (X : ℕ → Form P) (ε : ℕ → ℝ)

/-- A fast Cauchy sequence of forms, together with bridge presentations and
representatives of the identity graph with small relation-pole. -/
structure Data (l : ALim U R s) (X : ℕ → Form P) (ε : ℕ → ℝ) where
  pos (n) : 0 < ε n
  tends : Tendsto ε atTop (𝓝 0)
  fast (n m) : n ≤ m → edist (X n) (X m) < ENNReal.ofReal (ε n)
  A : ℕ → ∀ i, (R i).Bundle
  b (n) : Bridge l.pass (A n) (X n).rep
  t (n m i) : RelA (A n i).gen (A m i).gen
  rel (n m) : (b n).Rel (b m) (t n m) (.refl _)
  pole (n m) : n ≤ m → ∀ᶠ i in U.f,
    (A n i).PoleLE (A m i) (t n m i) (2 * ε n) ∧
    (A m i).PoleLE (A n i) (t m n i) (2 * ε n)
  w : ℕ → ℝ
  tail (n) : (X n).rep.escape (w n) < ε n

theorem exists_data (l : ALim U R s) (hp : ∀ n, 0 < ε n)
    (ht : Tendsto ε atTop (𝓝 0))
    (fast : ∀ n m, n ≤ m → edist (X n) (X m) < ENNReal.ofReal (ε n)) :
    Nonempty (Data l X ε) := by

  have := l.coherent
  choose A h using fun n => l.exists_bridge (X n).rep
  let b n := (h n).some
  choose t rel g using fun n m => (b n).exists_graph (b m) (aid P)
  simp only [Form.form_rep] at g
  choose w hw using fun n => ((X n).rep.tendsto_escape.eventually
    (gt_mem_nhds (hp n))).exists
  refine ⟨⟨hp,ht,fast,A,b,t,?_,?_,w,hw⟩⟩
  · intro n m; rw [← RelA.aid_asRel]; exact rel n m
  · exact fun n m hm => (g n m _ (hp n) ((Form.pole_aid_le_edist ..).trans
      (fast n m hm).le)).and (g m n _ (hp n) ((Form.pole_aid_le_edist ..).trans
        ((edist_comm ..).trans_lt (fast n m hm)).le))

variable {X ε} (d : Data l X ε)

def gap {T : Arith} {X Y : T.G} (r s : RelA X Y) : ℝ := dist r.sb s.sb

/-- The conditions imposed on a late term m, pointwise at i. -/
structure Late (n k m : ℕ) (i : I) : Prop where
  rank : (d.A m i).rank ≤ T.rank P + 1
  tail : (d.A m i).escape (d.w n) ≤ 4 * ε n
  cost : (d.A n i).PoleLE (d.A m i) (d.t n m i) (2 * ε n) ∧
    (d.A m i).PoleLE (d.A n i) (d.t m n i) (2 * ε n)
  out : gap (d.t n 0 i ≫ᵣ d.t 0 m i) (d.t n m i) < ε k
  back : gap (d.t m 0 i ≫ᵣ d.t 0 n i) (d.t m n i) < ε k

  left : gap (d.t 0 m i ≫ᵣ d.t m 0 i) (.refl _) < ε k
  right : gap (d.t m 0 i ≫ᵣ d.t 0 m i) (.refl _) < ε k

attribute [local instance] RelRules.proof

theorem seq (n m k) :
    (d.b n).Rel (d.b k) (fun i => d.t n m i ≫ᵣ d.t m k i) (.refl _) := by
  simpa only [RelA.seq_refl] using (d.rel n m).seq (d.rel m k)

theorem evt (n k m : ℕ) (h : n ≤ m) : ∀ᶠ i in U.f, Late d n k m i := by
  have := l.coherent
  have near (a b : ℕ) {r s}
      (hr : (d.b a).Rel (d.b b) r (.refl _))
      (hs : (d.b a).Rel (d.b b) s (.refl _)) :
      ∀ᶠ i in U.f, gap (r i) (s i) < ε k :=
    ((hr.cut.dist_iff _).mp hs.cut).eventually (gt_mem_nhds (d.pos k))
  have f : (X m).rep.escape (d.w n) < 4 * ε n := by
    refine (Form.escape_le_of_edist ((edist_comm ..).trans_lt (d.fast n m h)) _).trans_lt ?_
    linarith [d.tail n]
  filter_upwards [
    (d.b m).tendsto_rank.eventually_le_const (lt_add_one _),
    ((d.b m).tendsto_escape' tendsto_const_nhds).eventually_le_const f,
    d.pole n m h,
    near _ _ (seq d n 0 m) (d.rel n m), near _ _ (seq d m 0 n) (d.rel m n),
    near _ _ (seq d 0 m 0) (d.b 0).Rel_refl, near _ _ (seq d m 0 m) (d.b m).Rel_refl

  ] with i a b c e f g h using ⟨a,b,c,e,f,g,h⟩

include d
theorem near {A C : ∀ i, (R i).Bundle} {B D : T.Bundle} {a : Bridge l.pass A B}
    {c : Bridge l.pass C D} {r z} (h : a.Rel c r z)
    {s : ∀ i, RelA (A i).gen (C i).gen}
    (hs : ∀ k, ∀ᶠ i in U.f, gap (r i) (s i) < ε k) :
    a.Rel c s z := by
  refine ⟨h.cut.congr_dist (tendsto_order.mpr ⟨?_,?_⟩)⟩
  · exact fun x hx => .of_forall fun i => hx.trans_le dist_nonneg
  · intro x hx
    obtain ⟨k,hk⟩ := (d.tends.eventually_le_const hx).exists
    exact (hs k).mono fun i hi => hi.trans_le hk

theorem converges [U.CI] : ∃ Y, Tendsto X atTop (𝓝 Y) := by
  obtain ⟨m,h⟩ := U.diagonal_countable (atTop (α := ℕ)) (fun nk : ℕ × ℕ => Late d nk.1 nk.2)
    (fun nk => (eventually_ge_atTop nk.1).mono fun _ => evt d nk.1 nk.2 _)
  let A i := d.A (m i) i
  have := l.coherent_src
  have ui : UI U A := by
    refine UI.of_escape ⟨_,(h (0,0)).mono fun _ hi => hi.rank⟩ fun δ hδ => ?_
    have q := d.tends.const_mul 4
    rw [mul_zero] at q
    obtain ⟨n,hn⟩ := (q.eventually_le_const hδ).exists
    exact ⟨_,(h (n,0)).mono fun _ hi => hi.tail.trans hn⟩
  let B := l.pass.lim ui
  let b : Bridge l.pass A B := l.pass.bridge ui

  let f n i := d.t n (m i) i
  let g n i := d.t (m i) n i
  have hf n : ∀ᶠ i in U.f, (d.A n i).PoleLE (A i) (f n i) (2 * ε n) :=
    (h (n,0)).mono fun _ hi => hi.cost.1
  have hg n : ∀ᶠ i in U.f, (A i).PoleLE (d.A n i) (g n i) (2 * ε n) :=
    (h (n,0)).mono fun _ hi => hi.cost.2
  obtain ⟨r,hr⟩ := (d.b 0).exists_rel_poleLE b (hf 0)
  obtain ⟨s,hs⟩ := b.exists_rel_poleLE (d.b 0) (hg 0)
  have rl : r ≫ᵣ s = .refl _ :=
    (near d (hr.seq hs) (fun k => (h (0,k)).mono fun _ hi => hi.left)).unique (d.b 0).Rel_refl
  have sl : s ≫ᵣ r = .refl _ :=
    (near d (hs.seq hr) (fun k => (h (0,k)).mono fun _ hi => hi.right)).unique b.Rel_refl
  obtain ⟨e,rfl,rfl⟩ := relIso rl sl
  let Y : Form P := B.form.reframe e.symm
  have de n : edist (X n) Y ≤ ENNReal.ofReal (2 * ε n) + ENNReal.ofReal (2 * ε n) := by
    apply B.edist_reframe_le (X n) e (mul_nonneg (by norm_num) (d.pos n).le)
    · apply (d.b n).rel_poleLE b (hf n)
      have t := (d.rel n 0).seq hr
      rw [RelA.refl_seq] at t
      exact near d t fun k => (h (n,k)).mono fun _ hi => hi.out

    · apply b.rel_poleLE (d.b n) (hg n)
      have t := hs.seq (d.rel 0 n)
      rw [RelA.seq_refl] at t
      exact near d t fun k => (h (n,k)).mono fun _ hi => hi.back
  have q := ENNReal.tendsto_ofReal (d.tends.const_mul 2)
  have t := q.add q
  rw [mul_zero,ENNReal.ofReal_zero,zero_add] at t
  refine ⟨Y,EMetric.tendsto_nhds.mpr fun δ hd => ?_⟩
  filter_upwards [t.eventually (gt_mem_nhds hd)] with n hn
  exact (de n).trans_lt hn

end Pole

public theorem ALim.formComplete {T L : Arith} {s : Map T L} (l : ALim U R s) [U.CI] :
    FormComplete T := by
  constructor
  intro P
  obtain ⟨ε,_,hp,ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 from one_pos)
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => ENNReal.ofReal (ε n))
    (fun n => ENNReal.ofReal_pos.mpr (hp n).1) fun X h => ?_
  obtain ⟨d⟩ := Pole.exists_data X ε l (fun n => (hp n).1) ht
    (fun n m hm => h n n m le_rfl hm)
  exact Pole.converges d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
