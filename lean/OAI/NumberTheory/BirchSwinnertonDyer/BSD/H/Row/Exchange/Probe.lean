module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Tester

/-!
# One-sided rank probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open Plane

/-- Rank test with right deck lying near the segment. -/
structure Probe (m : Hub J K) (e : Axis) (d : ℝ) (A : Shape J) extends Tester m A where
  hd : 0 < d
  near : m.Near (segment ℝ 0 (pos e d)) deck
  plain : m.Plain deck

namespace Probe

variable {e : Axis} {d : ℝ} (r : Probe m e d A)

theorem edge (F : Col m B) : m.Edge 0 (pos e d) F.deck r.deck d := by
  simpa [abs_of_pos r.hd] using Hub.edge_of_near
    (F.near.mono (Set.singleton_subset_iff.mpr (left_mem_segment ℝ 0 (pos e d)))) r.near

@[instance_reducible] def double : Probe m e d (A+A) where
  toTester := r.toTester.double (pos e d)
  hd := r.hd
  near := r.near.double (right_mem_segment ..)
  plain := Hub.plain_double r.plain _

theorem exists_eval : ∃ f : Plane m A → ℝ≥0∞, ∀ {B} (F : Col m B) x,
    f (span F x) = m.w d r.normer F.deck r.deck (x.tr ◆ r.mat) := by
  apply exists_lift
  intro B C F G x y h
  obtain ⟨g,hg,rfl⟩ := span_le.mp h
  rw [tr_mm,mm_assoc]
  exact hg.tr.raw.left r.hd ..

def eval : Plane m A → ℝ≥0∞ := r.exists_eval.choose


theorem eval_span (F : Col m B) (x) :
    r.eval (span F x) = m.w d r.normer F.deck r.deck (x.tr ◆ r.mat) :=
  r.exists_eval.choose_spec ..

theorem double_span (F : Col m B) (x) :
    2 * r.double.eval (span F x) = m.w d r.normer F.deck (r.deck.double (pos e d))
      (x.tr ◆ bidi r.mat r.mat) := by
  have k : r.double.normer = (fun _ => d * Real.log 2) + r.normer := by
    ext j; simp [double,Tester.double,tariff,abs_of_pos r.hd]
  have f : fire d (↑(d * Real.log 2)) = 2 := by
    rw [fire_coe,mul_div_cancel_left₀ _ r.hd.ne',Real.exp_log (by norm_num)]
    norm_num
  rw [eval_span,k,Market.w, ← f, ← weight_add_const]
  exact weight_add_real (fun _ => d * Real.log 2)

theorem mono : Monotone r.eval := by
  intro p q
  induction p; induction q
  intro h
  obtain ⟨g,hg,rfl⟩ := span_le.mp h
  rw [eval_span,eval_span,tr_mm,mm_assoc]
  exact hg.tr.raw.left r.hd ..

@[simp] theorem bot : r.eval ⊥ = 0 := by
  rw [← span_zero (m.here 0),eval_span]; simp

theorem eval_shift (v) (p : Plane m A) :
    r.eval (shift v p) = fire d (↑v) * r.eval p := by
  induction p
  rw [shift_span,eval_span,eval_span,tr_smul,smul_mm,m.w_cash]

theorem double_sum (p q : Plane m A) :
    2 * r.double.eval (p.sum q) = r.eval p + r.eval q := by
  induction p; induction q
  rw [sum_span,double_span,eval_span,eval_span,tr_bidi,bidi_mm]
  exact (r.double.edge _).bidi r.hd (Col.stack _ _).raw (r.deck.double_stack _) ..

theorem double_left (p : Plane m A) :
    2 * r.double.eval (act (inl A A K) p) = r.eval p := by
  simpa [Plane.sum] using r.double_sum p ⊥


theorem triangle {p : Plane m (A+A)} {q : Plane m A}
    (h : act (inr A A K) q ≤ p) :
    r.eval (act (fst A A K) p) + r.eval q ≤ 2 * r.double.eval p := by
  refine le_trans ?_ (congrArg (fun p => 2 * r.double.eval p) (show p ⊔ act (inr A A K) q = p from
    sup_eq_left.mpr h)).le
  induction p; induction q
  rename_i B F x C G y
  have e : (cols x (inr A A K ◆ y)).tr ◆ bidi r.mat r.mat =
      block ((fst A A K ◆ x).tr ◆ r.mat)
        ((snd A A K ◆ x).tr ◆ r.mat) 0 (y.tr ◆ r.mat) := by
    rw [tr_cols,tr_mm]
    apply ext_rows <;> apply ext_cols <;> simp
  rw [act_span,act_span,sup_span,double_span,e,eval_span,eval_span]
  exact (r.double.edge _).block r.hd (F.stack G).raw (r.deck.double_stack _) ..

private theorem shear (p : Plane m (A+A)) :
    2 * r.double.eval (act (block 1 1 0 1) p) ≤ 2 * r.double.eval p := by
  induction p
  rw [act_span,double_span,double_span,tr_mm,tr_block,mm_assoc]
  have e : (block 1 0 1 1 : Mat (A+A) (A+A) K) ◆ bidi r.mat r.mat =
      bidi r.mat r.mat ◆ block 1 0 1 1 := by simp [bidi,block_mm]
  rw [tr_one,tr_zero,e,← mm_assoc]
  exact (Hub.free_shear r.plain _).right r.hd ..


private theorem mix {p q u : Plane m A} (hp : u ≤ p) (hq : u ≤ q) (t : Mat A A K) :
    act (inr A A K) (act t u) ≤ act (inl A A K) p ⊔ act (rows 1 t) q := by
  rw [act_act,show inr A A K ◆ t = -inl A A K + rows 1 t by apply ext_rows <;> simp]
  exact (act_add _ _ _).trans (by rw [act_neg]; exact sup_le_sup (act_mono _ hp) (act_mono _ hq))

theorem mix_le {p q u : Plane m A} (hp : u ≤ p) (hq : u ≤ q) (t : Mat A A K) :
    r.eval (p ⊔ q) + r.eval (act t u) ≤
      2 * r.double.eval (act (inl A A K) p ⊔ act (rows 1 t) q) := by
  simpa using r.triangle (mix hp hq t)

theorem submod {p q u : Plane m A} (hp : u ≤ p) (hq : u ≤ q) :
    r.eval (p ⊔ q) + r.eval u ≤ r.eval p + r.eval q := by
  rw [← r.double_sum p q]
  refine le_trans ?_ (r.shear _)
  have h := r.mix_le hp hq 1
  rw [act_one] at h
  rw [Plane.sum,act_sup,act_act,act_act,block_inl,block_inr,rows_eq,mm_one,mm_zero,add_zero]
  exact h

theorem sup (p q : Plane m A) : r.eval (p ⊔ q) ≤ r.eval p + r.eval q := by
  simpa using r.submod (p:=p) (q:=q) bot_le bot_le

@[instance_reducible] def ten (s : Probe m e d B) : Probe m e d (A*B) where
  toTester := r.toTester.ten s.toTester
  hd := r.hd
  near := r.near.prod s.near
  plain := r.plain.prod s.plain

theorem eval_ten (s : Probe m e d B) {p q} (hp : r.eval p ≠ ∞) (hq : s.eval q ≠ ∞) :
    (r.ten s).eval (p.ten q) = r.eval p * s.eval q := by
  induction p; induction q
  rw [eval_span] at hp hq
  rw [ten_span,eval_span,eval_span,eval_span,tr_kron]
  simp only [ten,Tester.ten,kron_mm]
  exact Market.w_kron hp hq

private theorem eval_bill (F : Col m B) (x) :
    r.eval (span F x) = r.bill d 0 F.deck x.tr := by
  rw [Tester.bill,zero_add,eval_span]

variable {r}
theorem via {s : Probe m e d B} {f}
    (h : r.toTester.EqualVia s.toTester f) (p : Plane m A) :
    s.eval (act f p) = r.eval p := by
  induction p
  rw [act_span,eval_bill,eval_bill,tr_mm,h]

theorem climb {c : ℝ} {s : Probe m e c A}
    (h : s.toTester.Climb r.toTester) (p) :
    r.eval p ^ (d/c) ≤ s.eval p := by
  induction p
  rw [eval_bill,Tester.bill,m.w_rpow _ _ r.hd s.hd,eval_bill]
  exact h s.hd ..

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
