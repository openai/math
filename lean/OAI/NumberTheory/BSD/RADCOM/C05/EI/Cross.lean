module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-! Comparisons, payments and reindexing charge flags. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Filter Topology

variable {B : Blocks} {v : Dims B} {ι τ : Type*} {t : ℝ}

namespace Energy

/-- Prepend to a family. -/
def prepend {α : Type*} (x : α) (f : ι → α) : Option ι → α :=
  fun i => i.elim x f

@[simp] theorem prepend_none {α : Type*} (x : α) (f : ι → α) : prepend x f none = x := rfl

@[simp] theorem prepend_some {α : Type*} (x : α) (f : ι → α) (i : ι) :
    prepend x f (some i) = f i := rfl

theorem prepend_all {α : Type*} {P : α → Prop} {x : α} {f : ι → α}
    (hx : P x) (hf : ∀ i, P (f i)) : ∀ i, P (prepend x f i)
  | none => hx
  | some i => hf i

theorem prepend_nonneg {c : ℝ} {a : ι → ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    0 ≤ prepend c a :=
  prepend_all (P := (0 ≤ ·)) hc ha

namespace Coeff
variable {a b z : ι → ℝ}

theorem pure (ha : 0 ≤ a) (hb : 0 ≤ b) : Coeff a b 0 :=
  ⟨ha, hb, fun i => by simpa using mul_nonneg (ha i) (hb i)⟩

theorem symm (h : Coeff a b z) : Coeff b a z :=
  ⟨h.right, h.left, fun i => by rw [mul_comm]; exact h.sq i⟩

theorem scale_right (h : Coeff a b z) (ht : 0 ≤ t) : Coeff a (t • b) (√t • z) := by
  refine ⟨h.left, smul_nonneg ht h.right, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ht, mul_left_comm (a i) t]
  exact mul_le_mul_of_nonneg_left (h.sq i) ht

theorem cons (h : Coeff a b z) {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : e^2 ≤ c*d) :
    Coeff (prepend c a) (prepend d b) (prepend e z) := by
  refine ⟨prepend_nonneg hc h.left, prepend_nonneg hd h.right, ?_⟩
  rintro (_|i)
  · exact he
  · exact h.sq i

theorem comp (h : Coeff a b z) (f : τ → ι) : Coeff (a ∘ f) (b ∘ f) (z ∘ f) :=
  ⟨fun i => h.left (f i), fun i => h.right (f i), fun i => h.sq (f i)⟩
end Coeff

namespace Side

def cons (c : ℝ) (a : Side v ι) : Side v (Option ι) :=
  (a.1, prepend c a.2)

@[simp] theorem cons_fst (c : ℝ) (a : Side v ι) : (cons c a).1 = a.1 := rfl
@[simp] theorem cons_snd (c : ℝ) (a : Side v ι) : (cons c a).2 = prepend c a.2 := rfl

theorem cons_nonneg {c : ℝ} {a : Side v ι} (hc : 0 ≤ c) (ha : 0 ≤ a) : 0 ≤ cons c a :=
  ⟨ha.1, prepend_nonneg hc ha.2⟩

@[simp] theorem cons_zero_zero : cons 0 (0 : Side v ι) = 0 := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|_) <;> rfl

theorem cons_add (c d : ℝ) (a b : Side v ι) :
    cons c a + cons d b = cons (c+d) (a+b) := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|_) <;> rfl

theorem cons_smul (t c : ℝ) (a : Side v ι) :
    t • cons c a = cons (t*c) (t • a) := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|_) <;> rfl

def reindex (f : τ → ι) : Side v ι →ₗ[ℝ] Side v τ where
  toFun a := (a.1, a.2 ∘ f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem reindex_fst (f : τ → ι) (a : Side v ι) :
    (reindex f a).1 = a.1 := rfl

@[simp] theorem reindex_snd (f : τ → ι) (a : Side v ι) :
    (reindex f a).2 = a.2 ∘ f := rfl

theorem reindex_nonneg (f : τ → ι) {a : Side v ι} (ha : 0 ≤ a) : 0 ≤ reindex f a :=
  ⟨ha.1, fun i => ha.2 (f i)⟩

end Side

namespace Compatible

variable {a b z : Side v ι} {k : ℝ}

theorem coeff (h : Compatible a b z k) : Coeff a.2 b.2 z.2 := by
  cases h with
  | pure ha hb => exact .pure ha.2 hb.2
  | mixed _ _ hc => exact hc

theorem symm (h : Compatible a b z k) : Compatible b a z k := by
  cases h with
  | pure ha hb => exact .pure hb ha
  | mixed p q hc =>
    rw [Probe.k_comm, Probe.xy_comm]
    exact .mixed q p hc.symm

theorem left (h : Compatible a b z k) : 0 ≤ a := by
  cases h with
  | pure ha _ => exact ha
  | mixed p _ hc => exact ⟨p.sq_nonneg, hc.left⟩

theorem right (h : Compatible a b z k) : 0 ≤ b := h.symm.left

theorem scale_right (h : Compatible a b z k) (ht : 0 ≤ t) :
    Compatible a (t • b) (√t • z) k := by
  cases h with
  | pure ha hb => rw [smul_zero]; exact .pure ha (smul_nonneg ht hb)
  | mixed p q hc =>
    simpa only [Prod.smul_mk, Probe.xy_smul, Probe.sq_smul, Probe.k_smul, Real.sq_sqrt ht] using
      Compatible.mixed p (√t • q) (hc.scale_right ht)

theorem cons (h : Compatible a b z k)
    {c d e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : e^2 ≤ c*d) (he0 : z = 0 → e = 0) :
    Compatible (a.cons c) (b.cons d) (z.cons e) k := by
  cases h with
  | pure ha hb =>
    rw [he0 rfl, Side.cons_zero_zero]
    exact .pure (Side.cons_nonneg hc ha) (Side.cons_nonneg hd hb)
  | mixed p q hh =>
    exact .mixed p q (hh.cons hc hd he)

theorem reindex (h : Compatible a b z k) (f : τ → ι) :
    Compatible (Side.reindex f a) (Side.reindex f b) (Side.reindex f z) k := by
  cases h with
  | pure ha hb =>
    rw [map_zero]
    exact .pure (Side.reindex_nonneg _ ha) (Side.reindex_nonneg _ hb)
  | mixed p q hc => exact .mixed p q (hc.comp f)

end Compatible

theorem tendsto_clm_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Type*} {l : Filter S} {E : S → V →L[ℝ] W} {X : S → V}
    {e : V →L[ℝ] W} {x : V}
    (he : Tendsto E l (𝓝 e)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun s => E s (X s)) l (𝓝 (e x)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (e, x)).comp (he.prodMk_nhds hx)

theorem Euler.tendsto_apply {S : Type*} {l : Filter S}
    {E : S → Euler v} {X Y : S → Form v} {e : Euler v} {x y : Form v}
    (he : Tendsto E l (𝓝 e)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun s => E s (X s) (Y s)) l (𝓝 (e x y)) :=
  tendsto_clm_apply (tendsto_clm_apply he hx) hy

variable [Fintype ι]

theorem tendsto_payment {S : Type*} {l : Filter S}
    {E : S → Euler v} {M : S → ι → Form v} {G : S → ι → ι → ℝ} {A C : S → Side v ι}
    {e : Euler v} {m : ι → Form v} {g : ι → ι → ℝ} {a b : Side v ι}
    (he : Tendsto E l (𝓝 e))
    (hm : ∀ i, Tendsto (fun s => M s i) l (𝓝 (m i)))
    (hg : ∀ i j, Tendsto (fun s => G s i j) l (𝓝 (g i j)))
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto C l (𝓝 b)) :
    Tendsto (fun s => payment (E s) (M s) (G s) (A s) (C s)) l (𝓝 (payment e m g a b)) := by
  have a' := tendsto_pi_nhds.mp ha.snd_nhds
  have b' := tendsto_pi_nhds.mp hb.snd_nhds
  simp only [payment_apply]
  refine ((Euler.tendsto_apply he ha.fst_nhds hb.fst_nhds).add ?_ |>.add ?_).add ?_
  · exact tendsto_finsetSum _ fun i _ => (a' i).mul (Form.tendsto_dot hb.fst_nhds (hm i))
  · exact tendsto_finsetSum _ fun i _ => (b' i).mul (Form.tendsto_dot ha.fst_nhds (hm i))
  · exact tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => ((a' i).mul (b' j)).mul (hg i j)

theorem payment_reindex [Fintype τ] (r : τ ≃ ι)
    (e : Euler v) (m : ι → Form v) (g : ι → ι → ℝ) (a b : Side v ι) :
    payment e (fun j => m (r j)) (fun i j => g (r i) (r j))
      (Side.reindex r a) (Side.reindex r b) =
    payment e m g a b := by
  simp only [payment_apply, ← r.sum_comp, Side.reindex_fst, Side.reindex_snd,
    Function.comp_apply]

end Energy

namespace Deg

variable {L : Type*} [RankLat L] [Fintype ι]
variable (d : Deg L (Form v)) (e : Euler v) (f : ι → F L)
variable (a b z : Side v ι) (k : ℝ)

theorem cross_apply :
    d.cross e f a b = e a.1 b.1 +
      (∑ i, a.2 i * b.1.dot (d.fd (f i))) +
      (∑ i, b.2 i * a.1.dot (d.fd (f i))) +
      ∑ i, ∑ j, a.2 i * b.2 j * pair (f i) (f j) := rfl

theorem cross_comm {e : Euler v} (he : e.IsSymm) :
    d.cross e f a b = d.cross e f b a := by
  rw [cross_apply, cross_apply, he, add_right_comm (e _ _)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pair_comm, mul_comm (a.2 _)]

theorem cross_test_right (Y : Form v) :
    d.cross e f a (Y, 0) = e a.1 Y + ∑ i, a.2 i * Y.dot (d.fd (f i)) := by
  simp [cross_apply]

theorem cross_test_left (X : Form v) :
    d.cross e f (X, 0) b = e X b.1 + ∑ i, b.2 i * X.dot (d.fd (f i)) := by
  simp [cross_apply]

@[simp] theorem cross_test (X Y : Form v) :
    d.cross e f (X, 0) (Y, 0) = e X Y := by simp [cross_apply]

theorem cross_empty [IsEmpty ι] :
    d.cross e f a b = e a.1 b.1 := by simp [cross_apply]

theorem cross_euler :
    d.cross e f a b = e a.1 b.1 + d.cross 0 f a b := by
  simp [cross_apply, add_assoc]

theorem cross_fd_left (hf : ∀ i, d.Adm (f i)) :
    d.cross e f a b =
      d.cross e f (a.1, 0) b + ∑ i, a.2 i * (d.side f b).fd (f i) := by
  rw [cross_test_left, cross_apply]
  simp only [fun i => (hf i).fd_side f b, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_right_comm (e _ _), ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair_comm]; ring

theorem cross_fd_right (hf : ∀ i, d.Adm (f i)) :
    d.cross e f a b =
      d.cross e f a (b.1, 0) + ∑ i, b.2 i * (d.side f a).fd (f i) := by
  rw [cross_test_right, cross_apply]
  simp only [fun i => (hf i).fd_side f a, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

@[simp] theorem adjust_pure :
    d.adjust e f a b z 0 = d.cross e f a b := by simp [adjust]

@[simp] theorem adjust_test (Z : Form v) :
    d.adjust e f a b (Z, 0) k = d.cross e f a b := by simp [adjust]

theorem adjust_comm {e : Euler v} (he : e.IsSymm) :
    d.adjust e f a b z k = d.adjust e f b a z k := by
  unfold adjust; rw [cross_comm d _ _ _ he]

theorem adjust_scale_right (ht : 0 ≤ t) :
    d.adjust e f a (t • b) (√t • z) k = t * d.adjust e f a b z k := by
  simp only [adjust, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc (√t), ← pow_two, Real.sq_sqrt ht]; ring

section Cons
variable (x : F L) (s t : ℝ)

theorem side_cons :
    d.side (prepend x f) (a.cons s) = (d.side f a).charge x s :=
  Deg.ext (fun _ => Iff.rfl) fun _ => by
    simp [deg_side, deg_charge, Fintype.sum_option]
    abel

/-- Incremental expansion, not requiring Adm of existing charging flags. -/
theorem cross_cons {x : F L} (hx : d.Adm x) :
    d.cross e (prepend x f) (a.cons s) (b.cons t) =
      d.cross e f a b + s * (d.side f b).fd x + t * (d.side f a).fd x +
        s*t*size x ^ 2 := by
  have hs (c : Side v ι) : (d.side f c).fd x =
      c.1.dot (d.fd x) + ∑ i, c.2 i * pair (f i) x := by
    rw [hx.fd_side]; simp [mul_comm]
  simp only [cross_apply, Fintype.sum_option, Side.cons_fst, Side.cons_snd,
    prepend_none, prepend_some, Finset.sum_add_distrib, hs, pair_self]
  simp only [pair_comm x, mul_left_comm (a.2 _) t, mul_assoc, ← Finset.mul_sum]
  ring

end Cons

section Reindex
variable [Fintype τ] (r : τ ≃ ι)

theorem cross_reindex :
    d.cross e (f ∘ r) (Side.reindex r a) (Side.reindex r b) = d.cross e f a b := by
  unfold cross
  simp only [Function.comp_apply]
  exact payment_reindex r e (fun i => d.fd (f i)) (fun i j => pair (f i) (f j)) a b

theorem adjust_reindex :
    d.adjust e (f ∘ r) (Side.reindex r a) (Side.reindex r b) (Side.reindex r z) k =
      d.adjust e f a b z k := by
  simp only [adjust, cross_reindex]

theorem side_reindex :
    d.side (f ∘ r) (Side.reindex r a) = d.side f a :=
  Deg.ext (fun _ => Iff.rfl) fun _ => by
    simp only [deg_side, ← r.sum_comp, Side.reindex_fst, Side.reindex_snd,
      Function.comp_apply]

end Reindex

variable {d e f a b z k}

/-- The inequality with FinReg charging flags of any universe. -/
theorem Ineq.any (h : d.Ineq e) (hf : ∀ i, d.FinReg (f i)) (hc : Compatible a b z k) :
    (d.side f a).energy + (d.adjust e f a b z k : EReal) ≤ (d.side f (a+b)).energy := by
  let r := (Fintype.equivFin ι).symm
  simpa only [← map_add, side_reindex, adjust_reindex] using
    h (f := f ∘ r) (fun _ => hf _) (hc.reindex r)

theorem Ineq.pure (h : d.Ineq e) (hf : ∀ i, d.FinReg (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d.side f a).energy + (d.cross e f a b : EReal) ≤ (d.side f (a+b)).energy := by
  simpa only [adjust_pure] using h.any hf (.pure ha hb)

theorem Ineq.test (h : d.Ineq e) {X Y : Form v} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (d.test X).energy + (e X Y : EReal) ≤ (d.test (X+Y)).energy := by
  simpa only [side_test, cross_test, Prod.mk_add_mk, add_zero] using
    h.pure (f := Empty.elim) (a := (X, 0)) (b := (Y, 0))
      (fun i => i.elim) ⟨hX, le_rfl⟩ ⟨hY, le_rfl⟩

variable {e' : Euler v}

theorem Ineq.weaken (h : d.Ineq e) (h' : (e - e').Nonneg) : d.Ineq e' := by
  intro ι _ f hf a b z k hc
  apply le_trans _ (h hf hc)
  gcongr
  unfold adjust
  rw [d.cross_euler e', d.cross_euler e]
  gcongr
  exact sub_nonneg.mp (h' hc.left.1 hc.right.1)

theorem EI.weaken (h : d.EI e) (he' : e'.IsSymm) (h' : (e - e').Nonneg) : d.EI e' :=
  ⟨h.toEGrowth, he', Ineq.weaken h.ineq h'⟩

theorem EIGood.weaken (h : d.EIGood e) (he' : e'.IsSymm) (h' : (e - e').Nonneg) : d.EIGood e' :=
  ⟨h.toEI.weaken he' h', h.closed⟩

end Deg
end OAI.NumberTheory.BSD.RADCOM
