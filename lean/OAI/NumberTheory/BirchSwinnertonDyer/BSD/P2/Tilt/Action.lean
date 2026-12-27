module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt

open Score SharedCat Filter Topology

universe u

/-- Complete length lattice. -/
structure LL where
  T : Type u
  [lat : CompleteLattice T]
  [metric : MetricSpace T]
  [length : LengthLattice T]
  [complete : CompleteSpace T]

attribute [instance] LL.lat LL.metric LL.length LL.complete
instance : CoeSort LL (Type u) := ⟨LL.T⟩

abbrev LL.of (L : Type*) [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L] : LL := ⟨L⟩

abbrev LL.mass (L : LL) := size (⊤ : L)

/-- A score with its boundedness property. -/
@[ext] structure B (L : LL) where
  val : Score L
  b : val.Bounded

variable {L : LL} {K : LL}

namespace B

variable (f g : B L)

lemma l1 : f.val.L1 := f.b.l1
lemma l2 : f.val.L2 := f.b.l2

def shift (f : B L) (t : ℝ) : B L := ⟨_,f.b.shift t⟩
def scale (f : B L) (t : ℝ) : B L := ⟨_,f.b.scale t⟩

instance : Zero (B L) := ⟨⟨0,.zero⟩⟩
instance : Add (B L) := ⟨fun x y => ⟨_,x.b.add y.b⟩⟩
instance : Min (B L) := ⟨fun x y => ⟨_,x.b.inf y.b⟩⟩
instance : PartialOrder (B L) := PartialOrder.lift val (fun _ _ => B.ext)


@[simp] lemma val_shift (t) : (f.shift t).val = f.val.shift t := rfl
@[simp] lemma val_scale (t) : (f.scale t).val = f.val.scale t := rfl
@[simp] lemma val_zero : (0 : B L).val = 0 := rfl
@[simp] lemma val_add : (f+g).val = f.val+g.val := rfl
@[simp] lemma val_inf : (f ⊓ g).val = f.val ⊓ g.val := rfl
lemma le_def : f ≤ g ↔ f.val ≤ g.val := Iff.rfl

@[simp] lemma plus_zero : f+0 = f := B.ext (add_zero _)
@[simp] lemma shift0 : f.shift 0 = f := B.ext (shift_zero _)

lemma shifts (a b) : (f.shift a).shift b = f.shift (a+b) :=
  B.ext (Score.ext fun _ => by simp only [val_shift, level_shift, sub_sub, add_comm])

instance : MetricSpace (B L) where
  dist x y := x.val.d₂ y.val
  dist_self x := d₂_self _
  dist_comm x y := d₂_comm ..
  dist_triangle x y z := d₂_triangle x.l2 y.l2 z.l2
  eq_of_dist_eq_zero {x y} h := B.ext ((d₂_eq_zero x.l2 y.l2).mp h)

lemma dist_def : dist f g = f.val.d₂ g.val := rfl
lemma one_sq : f.val.d₁ g.val ^ 2 ≤ L.mass * dist f g ^ 2 := d₁_sq_le f.l2 g.l2

end B

structure Near (f g : B L) (c : ℝ) : Prop where
  le : f ≤ g.shift c
  ge : g ≤ f.shift c


variable {f g k : B L} {c d : ℝ}

lemma B.shiftMono (h : f ≤ g) (hc : c ≤ d) : f.shift c ≤ g.shift d :=
  shift_mono ((B.le_def ..).mp h) hc

namespace Near

lemma symm (h : Near f g c) : Near g f c := ⟨h.ge,h.le⟩
lemma mono (h : Near f g c) (e : c ≤ d) : Near f g d :=
  ⟨h.le.trans (B.shiftMono le_rfl e), h.ge.trans (B.shiftMono le_rfl e)⟩
lemma refl (f : B L) : Near f f 0 := ⟨by simp, by simp⟩

lemma trans (h : Near f g c) (j : Near g k d) : Near f k (c+d) :=
  ⟨by rw [add_comm, ← B.shifts]; exact h.le.trans (B.shiftMono j.le le_rfl),
    by rw [← B.shifts]; exact j.ge.trans (B.shiftMono h.ge le_rfl)⟩

lemma lo (h : Near f g c) : g.shift (-c) ≤ f := by
  refine (B.shiftMono h.ge le_rfl).trans ?_
  rw [B.shifts, add_neg_cancel, B.shift0]

lemma of_sandwich (hi : f ≤ g.shift c) (lo : g.shift (-c) ≤ f) : Near f g c :=
  ⟨hi, by simpa [B.shifts] using B.shiftMono lo (le_refl c)⟩

lemma zero (f : B L) : ∃ c : ℝ, 0 ≤ c ∧ Near f 0 c := by
  obtain ⟨a,b,l,u⟩ := f.b
  refine ⟨|a|+|b|, by positivity, of_sandwich ?_ ?_⟩
  · simpa [B.le_def] using u.trans (const_mono (show b ≤ |a|+|b| by
      linarith [le_abs_self b, abs_nonneg a]))
  · simp only [B.le_def, B.val_shift, B.val_zero, zero_shift]
    exact (const_mono (by linarith [neg_le_abs a, abs_nonneg b])).trans l

lemma sq (h : Near f g c) : dist f g ^ 2 ≤ c * f.val.d₁ g.val :=
  d₂_sq_le f.l2 g.l2 h.le h.ge

lemma bound (h : Near f g c) (hc : 0 ≤ c) : dist f g ≤ c * √L.mass := by
  have hl : f.val.d₁ g.val ≤ √L.mass * dist f g := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (size_nonneg _)]
    exact B.one_sq ..
  rcases (dist_nonneg (x:=f) (y:=g)).eq_or_lt with e|e
  · rw [← e]; positivity
  · apply le_of_mul_le_mul_right _ e
    rw [mul_assoc c, ← pow_two]
    exact h.sq.trans (mul_le_mul_of_nonneg_left hl hc)

end Near

/-- The two operations used along the tilt. -/
inductive Op where | min | blend (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1)

namespace Op

def act : Op → B L → B L → B L
| min => fun x y => x ⊓ y
| blend t _ => fun x y => x.scale (1-t) + y.scale t

instance : CoeFun Op (fun _ => {L : LL} → B L → B L → B L) :=
  ⟨fun op => op.act⟩

def mid := blend (1/2) ⟨by norm_num,by norm_num⟩

variable (o : Op) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

lemma middle (x y : B L) :
    (mid x y).val = x.val.scale (1/2) + y.val.scale (1/2) :=
  by norm_num [mid, act]

lemma cat (x y z : B L) :
    dist (blend t ht x y) z ^ 2 ≤ (1-t) * dist x z ^ 2 + t * dist y z ^ 2 -
      t * (1-t) * dist x y ^ 2 :=
  Score.cat x.l2 y.l2 z.l2 ht

lemma first (x y : B L) : dist x (blend t ht x y) ^ 2 ≤ t^2 * dist x y ^ 2 := by
  have h := cat ht x y x
  rw [dist_self, dist_comm y x] at h
  rw [dist_comm]
  linarith only [h]

lemma last (x y : B L) : dist y (blend t ht x y) ^ 2 ≤ (1-t)^2 * dist x y ^ 2 := by
  have h := cat ht x y y
  rw [dist_self] at h
  rw [dist_comm]
  linarith only [h]

@[simp] lemma idem (x : B L) : o x x = x := by
  cases o
  · exact B.ext (inf_idem x.val)
  · rename_i t ht
    have h := first ht x x
    rw [dist_self] at h
    symm
    exact dist_eq_zero.mp (by nlinarith)

lemma mono {x y : B L} (h : f ≤ g) (j : x ≤ y) : o f x ≤ o g y := by
  rw [B.le_def] at *
  cases o
  · exact inf_le_inf h j
  · exact add_mono (scale_mono _ h) (scale_mono _ j)

lemma near (h : Near f k c) (j : Near g k c) : Near (o f g) k c :=
  Near.of_sandwich (by simpa using o.mono h.le j.le) (by simpa using o.mono h.lo j.lo)

lemma dist_left (x y z : B L) : dist (o x z) (o y z) ≤ dist x y := by
  cases o
  · exact d₂_inf x.l2 y.l2 z.l2
  · rename_i t ht
    refine (d₂_add (x.l2.scale _) (y.l2.scale _) (z.l2.scale _)).trans ?_
    rw [d₂_scale x.l2 y.l2 (sub_nonneg.mpr ht.2), B.dist_def]
    exact mul_le_of_le_one_left (d₂_nonneg ..) (sub_le_self 1 ht.1)

lemma dist_right (x y z : B L) : dist (o z x) (o z y) ≤ dist x y := by
  cases o <;> simp only [act,B.dist_def,B.val_inf,B.val_add,B.val_scale]
  · rw [inf_comm, inf_comm z.val]
    exact d₂_inf x.l2 y.l2 z.l2
  · rename_i t ht
    rw [add_comm, add_comm _ (y.val.scale t)]
    refine (d₂_add (x.l2.scale _) (y.l2.scale _) (z.l2.scale _)).trans ?_
    rw [d₂_scale x.l2 y.l2 ht.1]
    exact mul_le_of_le_one_left (d₂_nonneg ..) ht.2

lemma dist_both (x y z w : B L) : dist (o x y) (o z w) ≤ dist x z + dist y w :=
  (dist_triangle _ (o z y) _).trans (add_le_add (o.dist_left ..)
    (o.dist_right ..))
end Op

structure Action (L : LL) (K : LL) where
  apply : B L → B K
  mono : Monotone apply
  shift (f : B L) (t) : apply (f.shift t) = (apply f).shift t
  diff (f g : B L) : (apply f).val.trace - (apply g).val.trace = f.val.trace - g.val.trace

instance : CoeFun (Action L K) (fun _ => B L → B K) := ⟨Action.apply⟩

namespace Action

def plus (x : B L) : Action L L where
  apply y := x+y
  mono := fun _ _ h => add_mono (le_refl x.val) ((B.le_def ..).mp h)
  shift _ _ := B.ext (add_shift ..)
  diff f g := by
    rw [B.val_add, B.val_add, trace_add x.l1 f.l1, trace_add x.l1 g.l1]
    abel

variable (D : Action L K)

lemma near (h : Near f g c) : Near (D f) (D g) c :=
  ⟨by rw [← D.shift]; exact D.mono h.le,
    by rw [← D.shift]; exact D.mono h.ge⟩

variable (x y : B L)

/-- Loss of excess = trace error commuting min. -/
lemma loss (r) :
    x.val.excess y.val r - (D x).val.excess (D y).val r =
      ((D x) ⊓ D (y.shift r)).val.trace - (D (x ⊓ y.shift r)).val.trace := by
  have h := D.diff x (x ⊓ y.shift r)
  rw [D.shift, excess_inf x.l1 y.l1, excess_inf (D x).l1 (D y).l1]
  simp only [B.val_inf, B.val_shift] at *
  linarith only [h]

lemma le_inf : (D (x ⊓ y)).val ≤ (D x ⊓ D y).val :=
  _root_.le_inf ((B.le_def ..).mp (D.mono ((B.le_def ..).mpr inf_le_left)))
    ((B.le_def ..).mp (D.mono ((B.le_def ..).mpr inf_le_right)))

lemma excess (r) : (D x).val.excess (D y).val r ≤ x.val.excess y.val r := by
  rw [← sub_nonneg, D.loss, sub_nonneg]
  exact trace_mono (B.l1 _) (B.l1 _) (D.le_inf _ _)

lemma contracts :
    dist (D x) (D y) ≤ dist x y ∧ (D x).val.d₁ (D y).val ≤ x.val.d₁ y.val ∧
      (x.val.d₁ y.val - (D x).val.d₁ (D y).val)^2 ≤
        L.mass * (dist x y ^ 2 - dist (D x) (D y)^2) :=
  loss_of_excess_le x.l2 y.l2 (D x).l2 (D y).l2
    (fun _ _ => add_le_add (D.excess ..) (D.excess ..))

lemma contract : dist (D x) (D y) ≤ dist x y := (D.contracts x y).1

lemma comm_min_trace :
    (D (x ⊓ y)).val.d₁ (D x ⊓ D y).val = (x.val.d₁ y.val - (D x).val.d₁ (D y).val)/2 := by
  rw [d₁_of_le (B.l1 _) (B.l1 _) (D.le_inf _ _), d₁_excess x.l1 y.l1,
    d₁_excess (D x).l1 (D y).l1]
  have h := D.loss x y 0
  rw [B.shift0] at h
  have e := D.loss y x 0
  rw [B.shift0, show D y ⊓ D x = D x ⊓ D y from B.ext (inf_comm _ _),
    show y ⊓ x = x ⊓ y from B.ext (inf_comm _ _)] at e
  linarith only [h,e]

lemma comm_min (h : Near x y c) (hc : 0 ≤ c) :
    dist (D (x ⊓ y)) (D x ⊓ D y) ^ 2 ≤
      c * (x.val.d₁ y.val - (D x).val.d₁ (D y).val) := by
  have e := (Near.refl y).mono hc
  have n : Near (D (x ⊓ y)) (D x ⊓ D y) (c+c) :=
    (D.near (Op.min.near h e)).trans (Op.min.near (D.near h) (D.near e)).symm
  refine n.sq.trans_eq ?_
  rw [D.comm_min_trace]
  ring

lemma comm_blend {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (D (Op.blend t ht x y)) (Op.blend t ht (D x) (D y)) ^ 2 ≤
      t * (1-t) * (dist x y ^ 2 - dist (D x) (D y)^2) := by
  have lx := (pow_le_pow_left₀ dist_nonneg (D.contract x _) 2).trans (Op.first ht x y)
  have ly := (pow_le_pow_left₀ dist_nonneg (D.contract y _) 2).trans (Op.last ht x y)
  rw [dist_comm]
  exact (Op.cat ..).trans (by
    linarith only [mul_le_mul_of_nonneg_left lx (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left ly ht.1])
end Action


section
variable {ι : Type*} {F : Filter ι} {u v : ι → ℝ}

lemma zero_of_sq (h : ∀ i, (u i)^2 ≤ v i) (hv : Tendsto v F (𝓝 0)) :
    Tendsto u F (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using!
    (squeeze_zero (fun i => sq_nonneg (u i)) h hv).sqrt

variable {X : ι → LL} {Z : ι → LL}

def Close (F : Filter ι) (x y : ∀ i, B (X i)) :=
  Tendsto (fun i => dist (x i) (y i)) F (𝓝 0)

variable {x x' y y' : ∀ i, B (X i)} {M : ℝ}

namespace Close

lemma of_eq (h : ∀ i, x i = y i) : Close F x y := by
  simp [Close, h]
  exact tendsto_const_nhds

lemma symm (h : Close F x y) : Close F y x := by
  simpa only [Close, dist_comm] using h

lemma trans (h : Close F x y) (k : Close F y y') : Close F x y' :=
  squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (y i) _)
    (by simpa using Tendsto.add h k)

lemma op (o : Op) (h : Close F x x') (k : Close F y y') :
    Close F (fun i => o (x i) (y i)) (fun i => o (x' i) (y' i)) :=
  squeeze_zero (fun _ => dist_nonneg) (fun _ => o.dist_both ..)
    (by simpa using Tendsto.add h k)


lemma diff (h : Close F x x') (k : Close F y y') :
    Tendsto (fun i => dist (x i) (y i) - dist (x' i) (y' i)) F (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have e : Tendsto (fun i => dist (x i) (x' i) + dist (y i) (y' i)) F (𝓝 0) := by
    simpa using Tendsto.add h k
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ e
  intro i
  have a := abs_le.mp (abs_dist_sub_le (x i) (x' i) (y i))
  have b := abs_le.mp (abs_dist_sub_le (y i) (y' i) (x' i))
  rw [dist_comm (y i) (x' i), dist_comm (y' i)] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma one (h : Close F x y) (mass : ∀ i, (X i).mass = M) :
    Tendsto (fun i => (x i).val.d₁ (y i).val) F (𝓝 0) :=
  zero_of_sq (fun i => B.one_sq ..) (by
    simp only [mass]
    simpa using (Tendsto.pow h 2).const_mul M)

lemma map (h : Close F x y) (D : ∀ i, Action (X i) (Z i)) :
    Close F (fun i => D i (x i)) (fun i => D i (y i)) :=
  squeeze_zero (fun _ => dist_nonneg) (fun _ => Action.contract ..) h

lemma brings (h : Close F x x') (k : Close F y y')
    (lim : Tendsto (fun i => dist (x' i) (y' i)) F (𝓝 d)) :
    Tendsto (fun i => dist (x i) (y i)) F (𝓝 d) := by
  simpa using (h.diff k).add lim

end Close

lemma commutes_loss (o : Op) (D : ∀ i, Action (X i) (Z i))
    (mass : ∀ i, (X i).mass = M)
    (near : ∃ c, 0 ≤ c ∧ ∀ i, Near (x i) (y i) c)
    (loss : Tendsto (fun i => dist (x i) (y i) ^ 2 - dist (D i (x i)) (D i (y i)) ^ 2)
      F (𝓝 0)) :
    Close F (fun i => D i (o (x i) (y i))) (fun i => o (D i (x i)) (D i (y i))) := by
  cases o with
  | blend t ht =>
    exact zero_of_sq (fun _ => Action.comm_blend ..)
      (by simpa using loss.const_mul (t*(1-t)))
  | min =>
    obtain ⟨c,hc,h⟩ := near
    apply zero_of_sq (fun i => (D i).comm_min _ _ (h i) hc)
    rw [← mul_zero c]
    apply Tendsto.const_mul
    exact zero_of_sq (fun i => ((D i).contracts _ _).2.2) (by
      simp only [mass]
      simpa using loss.const_mul M)

variable (D : ∀ i, Action (X i) (Z i))

/-- One arrow along the path, extending correspondence to an operation
when there's no distance loss. -/
lemma passes (o : Op) (mass : ∀ i, (X i).mass = M)
    (near : ∃ c, 0 ≤ c ∧ ∀ i, Near (x i) (y i) c)
    {a b : ∀ i, B (Z i)}
    (cx : Close F (fun i => D i (x i)) a)
    (cy : Close F (fun i => D i (y i)) b)
    (before : Tendsto (fun i => dist (x i) (y i)) F (𝓝 d))
    (after : Tendsto (fun i => dist (a i) (b i)) F (𝓝 d)) :
    Close F (fun i => D i (o (x i) (y i))) (fun i => o (a i) (b i)) := by
  apply (commutes_loss o D mass near _).trans (cx.op o cy)
  simpa using (before.pow 2).sub ((cx.brings cy after).pow 2)

/-- u upstream, v downstream. -/
def shrinks (F : Filter ι) (u v : ι → ℝ) :=
  ∃ w : ι → ℝ, Tendsto w F (𝓝 0) ∧ ∀ i, v i ≤ u i + w i

lemma less
    {a b : ∀ i, B (Z i)}
    (cx : Close F (fun i => D i (x i)) a)
    (cy : Close F (fun i => D i (y i)) b) :
    shrinks F (fun i => dist (x i) (y i)) (fun i => dist (a i) (b i)) :=
  ⟨_, cx.symm.diff cy.symm, fun i => by linarith [(D i).contract (x i) (y i)]⟩

lemma shrinks.trans {w} (h : shrinks F u v) (k : shrinks F v w) :
    shrinks F u w := by
  obtain ⟨a,p,h⟩ := h
  obtain ⟨b,q,k⟩ := k
  exact ⟨_, p.add q |>.trans_eq (by simp), fun i => by linarith [h i,k i]⟩

lemma shrinks.squeeze {w} (h : shrinks F u v) (k : shrinks F v w)
    (hu : Tendsto u F (𝓝 d)) (hw : Tendsto w F (𝓝 d)) :
    Tendsto v F (𝓝 d) := by
  obtain ⟨a,p,h⟩ := h
  obtain ⟨b,q,k⟩ := k
  have lo := hw.sub q
  have hi := hu.add p
  rw [sub_zero] at lo
  rw [add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun i => sub_le_iff_le_add.mpr (k i)) h
end


lemma converges {u : ℕ → ℝ} {c : ℝ} (b : ∀ i, u i ∈ Set.Icc 0 c)
    (quasi : ∀ j k : ℕ → ℕ, Tendsto j atTop atTop → j ≤ k →
      shrinks atTop (u ∘ j) (u ∘ k)) :
    ∃ d, Tendsto u atTop (𝓝 d) := by
  obtain ⟨d,_,j,s,h⟩ := isCompact_Icc.tendsto_subseq b
  refine ⟨d, tendsto_of_subseq_tendsto ?_⟩
  intro k hk
  choose m le using fun n => (hk.eventually (eventually_ge_atTop (j n))).exists
  have t := tendsto_atTop_mono (g:=k ∘ m) le s.tendsto_atTop
  exact ⟨m, (quasi j (k ∘ m) s.tendsto_atTop le).squeeze
    (quasi _ (j ∘ k ∘ m) t fun _ => s.id_le _) h (h.comp t)⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt
