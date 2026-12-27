module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factor

/-!
## Valuation and branching at sound places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
open Real

variable {P : Pencil}

def HighRoot (v : AbsPlace) (s : P.USec) (h : ℝ) :=
  s ≠ 0 → h ≤ P.root v s

def GaussLB (v : AbsPlace) (s : P.USec) (x : P.Point) (l h : ℝ) :=
  s ≠ 0 → h ≤ P.gauss v s x l

variable {v : AbsPlace} {x : P.Point} {l h : ℝ} {s : P.USec}

lemma highRoot_iff :
    HighRoot v s h ↔ ∀ m, v.abs (s.uni m) ≤ Real.exp (-h) := by
  by_cases hs : s = 0
  · simp [hs,HighRoot]
    exact (Real.exp_pos _).le
  simp [HighRoot,hs,P.le_root_iff v hs]

lemma HighRoot.high {u : ℝ} (hl : 0 ≤ l) (hr : HighRoot v s h)
    (hz : s ≠ 0 → u ≤ s.zeros x) : GaussLB v s x l (h + u * l) := by
  intro hn
  have h := P.le_gauss v s x x hl
  rw [P.cap_self] at h
  exact (add_le_add (hr hn) (mul_le_mul_of_nonneg_right (hz hn) hl)).trans h

lemma GaussLB.mono (hs : GaussLB v s x l h) {h'} (hle : h' ≤ h) : GaussLB v s x l h' :=
  fun hn => hle.trans (hs hn)

def nearCount (v : AbsPlace) (s : P.USec) (x : P.Point) : ℕ :=
  s.zeros.sum fun y i => if P.chord v x y < 1 then i else 0

variable {n : ℕ}

namespace Sound

open PowerSeries Iris Reduce

lemma endpoint (g : P.Sound v) : P.Endpoint v := by
  intro n s p x
  let d := g.disk x
  obtain ⟨u,U,e⟩ := d.factor g p
  rw [← d.constant,e,map_mul,map_mul,U.zero,mul_one,Disk.factors,Finsupp.prod,map_prod,
    map_prod,rootProd,Finsupp.prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [map_pow,map_pow,g.metric.chord_comm]
  congr 1
  rcases (P.chord_le_one v x y).eq_or_lt with h | h
  · rw [Disk.line,_root_.ite_eq_right (not_lt.mpr h.ge),map_one,map_one,h]
  · simpa [Disk.line,h] using d.abs_loc h

/-- Outgoing count. -/
def count (v : AbsPlace) (x : P.Point) (l : ℝ) (D : P.Point →₀ ℕ) : ℕ :=
  D.sum fun y j => if P.chord v x y < exp (-l) then j else 0

private lemma cap_exp (y : P.Point) :
    max (P.chord v x y) (exp (-l)) = exp (-P.cap v x y l) := by
  by_cases h : x = y
  · simp [cap,h,(exp_pos _).le]
  rw [cap,chord,_root_.ite_eq_right h,_root_.ite_eq_right h,neg_inf,exp_monotone.map_max,max_comm]

private lemma best_line (d : P.Disk v x) (hl : 0 ≤ l) (y : P.Point) :
    Best v l (d.line y) (P.cap v x y l)
      (if P.chord v x y < exp (-l) then 1 else 0) := by
  have cap := cap_exp (l:=l) (v:=v) (x:=x) y
  rcases (P.chord_le_one v x y).eq_or_lt with h | h
  · have le : exp (-l) ≤ 1 := by simpa
    rw [h,max_eq_left le,eq_comm,exp_eq_one_iff,neg_eq_zero] at cap
    rw [Disk.line,_root_.ite_eq_right (not_lt.mpr h.ge),cap,h,_root_.ite_eq_right le.not_gt]
    exact Air.one.best hl
  · rw [Disk.line,_root_.ite_eq_left h,← d.abs_loc h]
    exact best_linear (by rwa [d.abs_loc h])

private lemma best_factors (g : P.Sound v) (d : P.Disk v x) (hl : 0 ≤ l) (D : P.Point →₀ ℕ) :
    Best v l (d.factors D) (D.sum fun y n => n * P.cap v x y l) (count v x l D) := by
  induction D using divisor_induction with
  | zero =>
    rw [Disk.factors_zero,Finsupp.sum_zero_index,count,Finsupp.sum_zero_index]
    exact Air.one.best hl
  | step y D ih =>
    have z : count v x l (pt y+D) =
        (if P.chord v x y < exp (-l) then 1 else 0) + count v x l D := by
      rw [count,Finsupp.sum_add_index' (by simp) (by intros; split <;> simp),
        pt,Finsupp.sum_single_index (by simp)]
      rfl
    rw [Disk.factors_add,Disk.factors_pt,z,Finsupp.sum_add_index'
      (by simp) (by simp [add_mul]),pt,Finsupp.sum_single_index (by simp),Nat.cast_one,one_mul]
    exact (best_line d hl y).mul g.nonarch ih

private lemma best_primitive (g : P.Sound v) (d : P.Disk v x) (hl : 0 ≤ l)
    (p : P.Primitive v n s) :
    Best v l (d.expansion n s) (P.gauss v s x l) (count v x l s.zeros) := by
  obtain ⟨u,U,e⟩ := d.factor g p
  rw [gauss,p.root_eq,zero_add,e]
  simpa using (g.best_factors d hl s.zeros).mul g.nonarch (U.best hl)

lemma best (g : P.Sound v) (d : P.Disk v x) (hl : 0 ≤ l) (hs : P.At n s) (ne : s ≠ 0) :
    Best v l (d.expansion n s) (P.gauss v s x l) (count v x l s.zeros) := by
  obtain ⟨_,t,p,_,na,e⟩ := factor_primitive v hs ne
  rw [e,map_smul,P.gauss_smul v p.pure p.ne na,p.pure.zeros_smul p.ne na]
  exact (g.best_primitive d hl p).smul na

lemma value (g : P.Sound v) (d : P.Disk v x) (hs : P.At n s) (hl : 0 ≤ l) :
    GaussLB v s x l h ↔
      ∀ i, v.abs (PowerSeries.coeff i (d.expansion n s)) ≤ exp (i*l-h) := by
  constructor
  · intro lb i
    by_cases e : s = 0
    · simpa [e] using (exp_pos _).le
    exact ((g.best d hl hs e).bound i).trans (exp_le_exp.mpr (sub_le_sub_left (lb e) _))
  · intro H ne
    specialize H (count v x l s.zeros)
    rwa [(g.best d hl hs ne).eq,exp_le_exp,sub_le_sub_iff_left] at H

lemma near (g : P.Sound v) (d : P.Disk v x) (hs : P.Primitive v n s) :
    v.abs (PowerSeries.coeff (nearCount v s x) (d.expansion n s)) = 1 ∧
      ∀ i < nearCount v s x, v.abs (PowerSeries.coeff i (d.expansion n s)) < 1 := by
  have B := g.best d (show (0:ℝ) ≤ 0 from le_rfl) hs.pure hs.ne
  have e : count v x 0 s.zeros = nearCount v s x := by simp [count,nearCount]
  rw [gauss_zero,hs.root_eq,e] at B
  constructor
  · simpa using B.eq
  · simpa using B.strict

lemma disk_full (g : P.Sound v) (d : P.Disk v x) (a : Qbar) (ha : v.abs a < 1) :
    ∃ y, P.chord v x y < 1 ∧ d.loc y = a := by
  have p := d.ray_primitive g ha.le
  have e := g.endpoint p x
  rw [Disk.ray_value _ _ (show P.chord v x x < 1 by simp),d.loc_self,zero_sub,
    AbsoluteValue.map_neg] at e
  by_contra! bad
  have : P.rootProd v (d.ray a) x = 1 := by
    apply Finset.prod_eq_one
    intro y hy
    change P.chord v y x ^ _ = 1
    rw [g.metric.chord_comm]
    rcases (P.chord_le_one v x y).eq_or_lt with h | h
    · rw [h,one_pow]
    · have z := (Disk.mem_zero p _).mp (Finsupp.mem_support_iff.mp hy)
      rw [Disk.ray_value _ _ h,sub_eq_zero] at z
      exact False.elim (bad y h z)
  exact ha.ne (e.trans this)

end Sound

open scoped Classical

section Generic
open Polynomial

private lemma residue_new (na : ¬ v.IsArch)
    (S : Finset Qbar) (sn : S.Nonempty) (ok : ∀ a ∈ S, v.abs a ≤ 1) :
    ∃ c, ∀ a ∈ S, v.abs (c + a) = 1 := by
  let f := ∏ a ∈ S, (X + C a)
  have hp : 0 < natDegree f := by
    unfold f
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simpa using Finset.card_pos.mpr sn
  have hd : 0 < degree (f - 1) := by
    rw [← natDegree_pos_iff_degree_pos,natDegree_sub_eq_left_of_natDegree_lt (by simpa)]
    exact hp
  obtain ⟨c,e⟩ := IsAlgClosed.exists_aeval_eq_zero Qbar _ hd.ne'
  have prod : ∏ a ∈ S, v.abs (c+a) = 1 := by
    rw [← map_prod]
    rw [map_sub,map_one,sub_eq_zero] at e
    simp [f] at e
    rw [e,map_one]
  have hc : v.abs c ≤ 1 := by
    by_contra! h
    rw [Finset.prod_congr rfl (fun a ha =>
      (AbsPlace.nonarch na).add_eq_left_of_lt v.abs.map_neg ((ok a ha).trans_lt h)),
      Finset.prod_const] at prod
    exact (one_lt_pow₀ h (Finset.card_pos.mpr sn).ne').ne' prod
  have le a (ha : a ∈ S) : v.abs (c+a) ≤ 1 := (AbsPlace.nonarch na ..).trans (max_le hc (ok a ha))
  refine ⟨c,fun a ha => le_antisymm (le a ha) (prod.ge.trans ?_)⟩
  rw [← Finset.mul_prod_erase _ _ ha]
  apply mul_le_of_le_one_right (v.abs.nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) (fun _ hz => le _ (Finset.mem_of_mem_erase hz))

end Generic

namespace Sound

lemma fork (g : P.Sound v) (x : P.Point) (a : Qbar) (ha : v.abs a < 1) :
    ∃ q : ℕ → P.Point,
      (∀ i, P.chord v x (q i) = v.abs a) ∧
      Pairwise fun i j => P.chord v (q i) (q j) = v.abs a := by
  have sym : Std.Symm (fun c b => v.abs (c-b) = 1) :=
    ⟨fun _ _ h => by rwa [← AbsoluteValue.map_neg, neg_sub]⟩
  obtain ⟨b,hb,bb⟩ := exists_seq_of_forall_finset_exists' (fun c => v.abs c = 1)
    (fun c b => v.abs (c-b) = 1) (fun S h => by
      obtain ⟨c,hc⟩ := residue_new g.nonarch (insert 0 S) (Finset.insert_nonempty ..) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · exact (h _ hz).le)
      exact ⟨-c,by simpa using hc 0 (by simp),fun z hz =>
        by rw [sub_neg_eq_add,add_comm,hc z (Finset.mem_insert_of_mem hz)]⟩)
  let d := g.disk x
  choose q lt eq using fun i => g.disk_full d (a*b i) (by rwa [map_mul,hb,mul_one])
  refine ⟨q,fun i => by rw [← d.abs_loc (lt i),eq,map_mul,hb,mul_one], ?_⟩
  intro i j ne
  rw [← d.isometry (lt i) (lt j),← Disk.loc,← Disk.loc,eq,eq,← mul_sub,map_mul]
  rw [show v.abs (b i-b j) = 1 from bb ne,mul_one]

/-- Infinite branching at arbitrarily long nodes. -/
lemma branch (g : P.Sound v) (x : P.Point) (b : ℝ) :
    ∃ (l : ℝ) (q : ℕ → P.Point), 0 < l ∧ b ≤ l ∧
      (∀ i, P.chord v x (q i) = exp (-l)) ∧
      Pairwise fun i j => P.chord v (q i) (q j) = exp (-l) := by
  let F : Level := Classical.ofNonempty
  obtain ⟨w,hw⟩ := AbsPlace.finite_of_not_isArch g.nonarch F
  let a : Qbar := ((w.p.val : F) : Qbar)
  let d := Real.log (w.p.val : ℝ)
  have hp : 1 < (w.p.val : ℝ) := by exact_mod_cast w.p.prop.one_lt
  have ha : v.abs a = exp (-d) := by
    rw [AbsPlace.abs_coe,hw,map_natCast,exp_neg, Real.exp_log (zero_lt_one.trans hp)]
    change ‖(w.p.val : w.Completion)‖ = _
    rw [← map_natCast (algebraMap ℚ_[w.p] w.Completion),norm_algebraMap',Padic.norm_p]
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 b / d)
  rw [div_lt_iff₀ (Real.log_pos hp),max_lt_iff] at hn
  have e : v.abs (a^n) = exp (-(n*d)) := by rw [map_pow,ha,← exp_nat_mul,mul_neg]
  obtain ⟨q,h⟩ := g.fork x (a^n) (by simpa [e] using hn.1)
  exact ⟨_,q,hn.1,hn.2.le,e ▸ h⟩

end Sound

lemma GaussLB.add {t} (g : P.Sound v) (hl : 0 ≤ l)
    (hs : GaussLB v s x l h) (ht : GaussLB v t x l h)
    (sp : P.At n s) (tp : P.At n t) :
    GaussLB v (s+t) x l h := by
  let d := g.disk x
  rw [g.value d sp hl] at hs
  rw [g.value d tp hl] at ht
  rw [g.value d (sp.add tp) hl]
  intro i
  rw [map_add,map_add]
  exact (AbsPlace.nonarch g.nonarch ..).trans (max_le (hs _) (ht _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
