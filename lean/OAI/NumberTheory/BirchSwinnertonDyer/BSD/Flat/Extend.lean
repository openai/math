module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

open Filter Topology

/-!
Scalar extension via weak ultraproduct lift. The lift only needs existence,
norm convergence, and closure under pointwise operations. Application to
dense embeddings and CPlus. Independence of choice of lifts of a tensor uses
continuity of ordinary sum log-sum-exp.
-/

variable {P K L : Type} [Field K] [NormedField L]

structure WeakLift (f : K →+* L) where
  u : Ultrafilter ℕ
  R : L → (ℕ → K) → Prop
  surj x : ∃ a, R x a
  base x : R (f x) (fun _ => x)
  add {x y a b} : R x a → R y b → R (x+y) (fun n => a n + b n)
  mul {x y a b} : R x a → R y b → R (x*y) (fun n => a n * b n)
  norm_lim {x a} : R x a → Tendsto (fun n => ‖f (a n)‖) u (𝓝 ‖x‖)

namespace WeakLift

variable {f : K →+* L}

def dense (hd : DenseRange f) : WeakLift f where
  u := Ultrafilter.of atTop
  R x a := Tendsto (fun n => f (a n)) atTop (𝓝 x)
  surj x := by
    obtain ⟨a,h,g⟩ := mem_closure_iff_seq_limit.mp (hd x)
    choose b hb using h
    exact ⟨b,(funext hb).symm ▸ g⟩
  base _ := tendsto_const_nhds
  add h g := by simpa using h.add g
  mul h g := by simpa using h.mul g
  norm_lim h := h.norm.mono_left (Ultrafilter.of_le _)

variable (l : WeakLift f)

lemma zero : l.R 0 (fun _ => 0) := by simpa using l.base 0
lemma one : l.R 1 (fun _ => 1) := by simpa using l.base 1

lemma sub {x y a b} (h : l.R x a) (g : l.R y b) :
    l.R (x-y) (fun n => a n - b n) := by
  simpa [sub_eq_add_neg] using l.add h (l.mul (l.base (-1)) g)

lemma sum {I : Type} (s : Finset I) {x : I → L} {a : I → ℕ → K}
    (h : ∀ i, l.R (x i) (a i)) :
    l.R (∑ i ∈ s, x i) (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using l.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact l.add (h i) ih

lemma prod {I : Type} (s : Finset I) {x : I → L} {a : I → ℕ → K}
    (h : ∀ i, l.R (x i) (a i)) :
    l.R (∏ i ∈ s, x i) (fun n => ∏ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using l.one
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact l.mul (h i) ih

variable {b c : Box P}

lemma kernel (k : Ker b c L) :
    ∃ m : ℕ → Ker b c K, ∀ i j, l.R (k.val i j) (fun n => (m n).val i j) := by
  classical
  choose z hz using l.surj
  cases isEmpty_or_nonempty P
  · refine ⟨fun n => ⟨fun i j => z (k.val i j) n, ?_⟩,fun _ _ => hz _⟩
    intro s i j
    have hh a b' : (b.fmt.prod c.fmt).mix s a b' = a :=
      (b.fmt.prod c.fmt).sep (fun p => isEmptyElim p)
    rw [hh,hh]
  · rename_i h
    obtain ⟨p⟩ := h
    let s := insert p (b.support ∪ c.support)
    have g : k.In ⊤ := fun _ _ => trivial
    obtain ⟨a,_,e⟩ := g.factorOn (s:=s) (by simp [s])
      (b.on_support.mono (by simp [s]; grind)) (c.on_support.mono (by simp [s]; grind))
    refine ⟨fun n => Ker.ofFactorsOn s (fun q i j => z (a q i j) n),?_⟩
    intro i j
    simp only [←e, Ker.ofFactorsOn_val]
    exact l.prod s (fun q => hz _)

lemma act {k : Ker b c L} {m : ℕ → Ker b c K}
    (h : ∀ i j, l.R (k.val i j) (fun n => (m n).val i j))
    {x : b.I → L} {a : ℕ → b.I → K} (g : ∀ i, l.R (x i) (fun n => a n i)) (j) :
    l.R (k.act x j) (fun n => (m n).act (a n) j) := by
  let := Fintype.ofFinite b.I
  simp only [Ker.act,finsum_eq_sum_of_fintype]
  exact l.sum _ (fun i => l.mul (g i) (h i j))

lemma cont {I : Type} [Finite I] (w : ℝ) :
    Continuous (lse (L:=I) w) := by
  let := Fintype.ofFinite I
  unfold lse
  by_cases h : 0 < w
  · simp only [h,_root_.ite_true,finsum_eq_sum_of_fintype]
    exact (continuous_wbScale h).comp (wbExp.symm.continuous.comp
      (continuous_finsetSum _ (fun i _ => wbExp.continuous.comp
        ((continuous_wbScale (inv_pos.mpr h)).comp (continuous_apply i)))))
  · simp only [h,_root_.ite_false]
    exact Continuous.finset_sup_apply (fun i _ => continuous_apply i)

lemma tendsto {I : Type} [Finite I] {w : ℝ} {x : I → WithBot ℝ}
    {a : ℕ → I → WithBot ℝ} {u : Filter ℕ}
    (h : ∀ i, Tendsto (fun n => a n i) u (𝓝 (x i))) :
    Tendsto (fun n => lse w (a n)) u (𝓝 (lse w x)) :=
  ((cont w).tendsto x).comp (tendsto_pi_nhds.mpr h)

lemma reduce (w : ℝ) (x : WithBot ℝ) :
    lse w (fun i : Bool => cond i x ⊥) ≤ x := by
  rcases le_or_gt w 0 with hw|hw
  · rw [lse_nonpos_le hw]
    rintro (_|_) <;> simp
  rw [←(wbExpScaled w hw).le_iff_le,wbExpScaled_lse,finsum_eq_sum_of_fintype]
  simp

/-- Candidate price has the right limits. -/
def Lim (F : TF P K) (G : Ten P L → WithBot ℝ) : Prop :=
  ∀ (b : Box P) (x : b.I → L) (a : ℕ → b.I → K),
    (∀ i, l.R (x i) (fun n => a n i)) →
      Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 (G (b.tensor x)))

variable (F : TF P K) (v : L → WithBot ℝ)

def Scalars : Prop :=
  ∀ ⦃x a⦄, l.R x a → Tendsto (fun n => F.logVal (a n)) l.u (𝓝 (v x))

variable (h : l.Scalars F v)
include h

lemma vz : v 0 = ⊥ := tendsto_nhds_unique (h l.zero) (by simp)

lemma cap {x : b.I → L} {a : ℕ → b.I → K} (ha : ∀ i, l.R (x i) (fun n => a n i)) :
    ∃ r ≤ lse (F.width b.support) (fun i => v (x i)),
      Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 r) := by
  let w := F.width b.support
  let c := lse w (fun i => v (x i))
  let d n := lse w (fun i => F.logVal (a n i))
  have t : Tendsto d l.u (𝓝 c) := tendsto (fun i => h (ha i))
  have g n : F (b.tensor (a n)) ≤ d n := F.entry_lse _ b.on_support
  obtain ⟨k,hk⟩ := exists_gt c
  obtain ⟨r,_,tr⟩ := (isCompact_Icc (a:=⊥) (b:=k)).ultrafilter_le_nhds'
    (l.u.map fun n => F (b.tensor (a n))) ((t.eventually (ge_mem_nhds hk)).mono
      (fun i hi => ⟨bot_le,(g i).trans hi⟩))
  exact ⟨r,le_of_tendsto_of_tendsto' tr t g,tr⟩

lemma tiny {a : ℕ → b.I → K} (ha : ∀ i, l.R 0 (fun n => a n i)) :
    Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 ⊥) := by
  obtain ⟨r,hr,t⟩ := cap l F v h (x:=fun _ => 0) ha
  have le := hr.trans (lse_le (F.width_nonneg _) (x:=⊥) (by simp [vz l F v h]))
  simp at le
  rwa [←le]

lemma compare {x : b.I → L} {a d : ℕ → b.I → K}
    (ha : ∀ i, l.R (x i) (fun n => a n i)) (hd : ∀ i, l.R (x i) (fun n => d n i))
    {r s} (ta : Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 r))
    (td : Tendsto (fun n => F (b.tensor (d n))) l.u (𝓝 s)) :
    r ≤ s := by
  have t := tiny l F v h (b:=b) (a:=fun n => a n - d n)
    (fun i => by simpa using l.sub (ha i) (hd i))
  refine le_trans ?_ (reduce (F.width b.support) s)
  refine le_of_tendsto_of_tendsto' ta (tendsto (a:=fun n i =>
    cond i (F (b.tensor (d n))) (F (b.tensor (a n-d n)))) (by rintro (_|_); exact t; exact td)) (fun n => ?_)
  · simpa only [add_sub_cancel] using F.add_le_lse b.on_support (d n) (a n-d n)

omit h in
lemma entries (b : Box P) (x : b.I → L) :
    ∃ a : ℕ → b.I → K, ∀ i, l.R (x i) (fun n => a n i) := by
  choose z hz using fun i => l.surj (x i)
  exact ⟨fun n i => z i n,hz⟩

lemma existsLim : ∃ G, l.Lim F G := by
  choose z hz using l.entries (P:=P)
  choose r _ t using fun b x => cap l F v h (a:=z b x) (hz b x)
  refine ⟨fun u => r u.toBox u.val,fun b x a ha => ?_⟩
  obtain ⟨s,_,ts⟩ := cap l F v h ha
  have e := le_antisymm (compare l F v h ha (hz b x) ts (t b x))
    (compare l F v h (hz b x) ha (t b x) ts)
  subst s
  exact ts

lemma isVal : ∃ v' : LogVal L, v'.toFun = v := by
  refine ⟨⟨v,vz l F v h,tendsto_nhds_unique (h l.one) (by simp),?_,?_⟩,rfl⟩
  · intro x y
    obtain ⟨a,ha⟩ := l.surj x
    obtain ⟨b,hb⟩ := l.surj y
    exact tendsto_nhds_unique (h (l.mul ha hb)) (by simpa using (h ha).add (h hb))
  · intro x y
    obtain ⟨a,ha⟩ := l.surj x
    obtain ⟨b,hb⟩ := l.surj y
    exact le_of_tendsto_of_tendsto' (h (l.add ha hb)) ((h ha).max (h hb))
      (fun _ => F.logVal.map_add_le_max ..)

lemma action {G} (g : l.Lim F G) (k : Ker b c L) (hk : ∀ i j, v (k.val i j) ≤ 0)
    (x : b.I → L) :
    G (c.tensor (k.act x)) ≤ G (b.tensor x) := by
  obtain ⟨a,ha⟩ := l.entries _ x
  obtain ⟨m,hm⟩ := l.kernel k
  let := Fintype.ofFinite (b.I × c.I)
  let maxCost (z : b.I × c.I → WithBot ℝ) := Finset.univ.sup z
  have co : Continuous maxCost := Continuous.finset_sup_apply (fun i _ => continuous_apply i)
  have t : Tendsto (fun n => maxCost (fun i => F.logVal ((m n).val i.1 i.2)))
      l.u (𝓝 (maxCost (fun i => v (k.val i.1 i.2)))) :=
    (co.tendsto _).comp (tendsto_pi_nhds.mpr fun i => h (hm _ _))
  refine le_trans (le_of_tendsto_of_tendsto'
    (g c _ (fun n => (m n).act (a n)) (l.act hm ha))
    ((g b _ a ha).add t) (fun n =>
      F.act_bound _ _ (fun i j => Finset.le_sup (b:=(i,j))
        (f:=fun z => F.logVal ((m n).val z.1 z.2)) (Finset.mem_univ _)))) ?_
  exact add_le_of_nonpos_right (Finset.sup_le fun _ _ => hk _ _)

lemma extend : ∃ G : TF P L, G.pullCoeff f = F ∧ G.logVal.toFun = v := by
  obtain ⟨G,g⟩ := existsLim l F v h
  obtain ⟨v,rfl⟩ := isVal l F v h
  refine ⟨⟨G,v,?_,?_,?_,action l F _ h g,?_⟩,?_,rfl⟩
  · intro t
    rw [t.nz_iff]
    obtain ⟨a,ha⟩ := l.entries t.toBox t.val
    constructor
    · contrapose!
      intro h0
      exact tendsto_nhds_unique (g _ _ a ha) (tiny l F _ h (fun i => h0 i ▸ ha i))
    · rintro ⟨i,hi⟩
      have le := le_of_tendsto_of_tendsto' (h (ha i)) (g _ _ a ha)
        (fun n => F.entry_le (t.toBox.tensor (a n)) i)
      exact ne_bot_of_le_ne_bot ((v.eq_bot_iff _).not.mpr hi) le
  · intro x
    obtain ⟨a,ha⟩ := l.surj x
    have t : Tendsto (fun n => F (Ten.scalar (a n))) l.u (𝓝 (G (Ten.scalar x))) :=
      g _ _ (fun n _ => a n) (fun _ => ha)
    simp only [F.scalar] at t
    exact tendsto_nhds_unique t (h ha)
  · intro t u
    obtain ⟨a,ha⟩ := l.entries _ t.val
    obtain ⟨b,hb⟩ := l.entries _ u.val
    have T : Tendsto (fun n => F (t.toBox.tensor (a n) * u.toBox.tensor (b n)))
        l.u (𝓝 (G (t*u))) :=
      g (t*u).toBox (t*u).val (fun n i => a n i.1 * b n i.2)
        (fun i => l.mul (ha _) (hb _))
    simp only [F.mul] at T
    exact tendsto_nhds_unique T ((g _ _ a ha).add (g _ _ b hb))
  · intro s
    obtain ⟨C,hC⟩ := F.add_bound s
    refine ⟨C,fun b hb x y => ?_⟩
    obtain ⟨a,ha⟩ := l.entries b x
    obtain ⟨d,hd⟩ := l.entries b y
    exact le_of_tendsto_of_tendsto'
      (g b _ (fun n => a n + d n) (fun i => l.add (ha i) (hd i)))
      (((g b _ a ha).max (g b _ d hd)).add_const _)
      (fun _ => hC b hb _ _)
  · refine TF.ext fun t => tendsto_nhds_unique
      (g t.toBox _ (fun _ => t.val) (fun i => l.base (t.val i))) tendsto_const_nhds

omit h in
include l in
theorem temp (t : ℝ) (ht : 0 < t)
    (H : ∀ x, x ≠ 0 → F.logVal x = ↑(Real.log ‖f x‖ / t)) :
    ∃ G : TF P L, G.pullCoeff f = F ∧ G.AtTemp t := by
  let q (r : ℝ) := wbScale t⁻¹ (wbExp.symm r.toNNReal)
  have c : Continuous q := (continuous_wbScale (inv_pos.mpr ht)).comp
    (wbExp.symm.continuous.comp continuous_real_toNNReal)
  have e {r : ℝ} (hr : 0 < r) : q r = ↑(Real.log r / t) := by
    have r1 : wbExp.symm r.toNNReal = ↑(Real.log r) := by
      apply wbExp.injective
      apply NNReal.eq
      simp [hr.le,Real.exp_log hr]
    unfold q; rw [r1,wbScale_coe,div_eq_inv_mul]
  have z : wbExp.symm 0 = ⊥ := by rw [←wbExp_bot,wbExp.symm_apply_apply]
  have hf x : F.logVal x = q ‖f x‖ := by
    by_cases x0 : x = 0
    · simp [x0,q,z]
    · rw [H x x0,e (norm_pos_iff.mpr ((map_ne_zero f).mpr x0))]
  have sc : l.Scalars F (fun x => q ‖x‖) := by
    intro x a ha
    simp only [hf]
    exact (c.tendsto _).comp (l.norm_lim ha)
  obtain ⟨G,hg,r⟩ := l.extend F _ sc
  exact ⟨G,hg,fun x hx => (congrFun r x).trans (e (norm_pos_iff.mpr hx))⟩

end WeakLift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
