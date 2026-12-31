module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Basic raw lemmas
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

open Topology

/-- Price at the vertical site of time t. -/
def vert (t b : ℝ) : Price := (t • Complex.I, b)

@[simp] lemma vert_snd (t b) : (vert t b).2 = b := rfl

lemma vert_add (s t b c) : vert s b + vert t c = vert (s+t) (b+c) :=
  Prod.ext (add_smul _ _ _).symm rfl

lemma vert_neg (t b) : - vert t b = vert (-t) (-b) :=
  Prod.ext (neg_smul _ _).symm rfl

lemma vert_sub (s t b c) : vert s b - vert t c = vert (s-t) (b-c) :=
  Prod.ext (sub_smul _ _ _).symm rfl

lemma smul_vert (a t b : ℝ) : a • vert t b = vert (a*t) (a*b) :=
  Prod.ext (smul_smul _ _ _) rfl

@[simp] lemma eval_add (f g q) : eval (f + g) q = eval f q + eval g q := by
  simp only [eval, Prod.fst_add, Prod.snd_add, inner_add_left]
  exact add_add_add_comm ..

@[simp] lemma eval_neg (f q) : eval (-f) q = -eval f q := by
  simp [eval, inner_neg_left, add_comm]

@[simp] lemma eval_sub (f g q) : eval (f-g) q = eval f q - eval g q := by
  rw [sub_eq_add_neg, eval_add, eval_neg, ← sub_eq_add_neg]

@[simp] lemma eval_smul (a : ℝ) (f q) : eval (a • f) q = a * eval f q := by
  simp only [eval, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul, mul_add]

@[simp] lemma eval_vert (t b q) : eval (vert t b) q = t * q.im + b := by
  simp [eval, vert, mul_comm]

lemma continuous_eval (f) : Continuous (eval f) := by unfold eval; fun_prop

lemma open_region (s) : IsOpen (region s) := by
  have : region s = ⋂ f ∈ s, {q | eval f q < 0} := by ext; simp [region]
  rw [this]
  exact isOpen_biInter_finset fun f _ => isOpen_lt (continuous_eval f) continuous_const

@[simp] lemma site_vert (a : Apt N) (t b) : a.site (vert t b).1 = (0,t) := by
  simp [Apt.site, vert]

namespace Data

lemma secured_vert {d : Data p N L} (w : d.W) (a : Apt N) x t b :
    d.Secured w a x (vert t b) ↔ d.Read w (0,t) x b := by
  rw [Secured, site_vert, vert_snd]

variable {d : Data p N L} [BaseLaw d] {u v w : d.W} {x y : d.Z}
  {t b c : ℝ}

open BaseLaw

lemma Cost.le (h : d.Cost u v b) : u ≤ v := cost_le h

lemma Cost.mono (h : d.Cost u v b) (he : b ≤ c) : d.Cost u v c := cost_mono h he

lemma Cost.trans_free (h : d.Cost u v b) (k : d.Free v w) : d.Cost u w b := by
  simpa using cost_trans h k

lemma Cost.free_trans (h : d.Free u v) (k : d.Cost v w b) : d.Cost u w b := by
  simpa using cost_trans h k

lemma Live.has (hx : d.Live w t x) : ∃ b, d.Val w t x b := by
  obtain ⟨b,h⟩ := live_has hx
  exact ⟨b,hx,h⟩

lemma Live.extend (hx : d.Live u t x) (h : u ≤ v) : d.Live v t x := live_ext h hx

lemma Live.add (hx : d.Live w t x) (hy : d.Live w t y) : d.Live w t (x+y) := live_add hx hy

lemma Live.neg (hx : d.Live w t x) : d.Live w t (-x) := live_neg hx

lemma Live.sub (hx : d.Live w t x) (hy : d.Live w t y) : d.Live w t (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Live.mul (hx : d.Live w t x) (hy : d.Live w t y) : d.Live w t (x*y) := live_mul hx hy

lemma live_zero : d.Live w t 0 := by rw [← sc_zero]; exact live_sc

lemma live_one : d.Live w t 1 := by rw [← sc_one]; exact live_sc

lemma read_zero {z} : d.Read w z 0 b := by rw [← sc_zero]; exact read_sc grade_zero

lemma read_one {z} : d.Read w z 1 0 := by rw [← sc_one]; exact read_sc grade_one

lemma val_zero : d.Val w t 0 b := ⟨live_zero, read_zero⟩

lemma val_one : d.Val w t 1 0 := ⟨live_one, read_one⟩

lemma Val.sc {r} (h : Grade r b) : d.Val w t (d.sc r) b := ⟨live_sc, read_sc h⟩

lemma Val.extend (hx : d.Val u t x b) (h : u ≤ v) : d.Val v t x b :=
  ⟨hx.1.extend h, read_ext hx.1 h hx.2⟩

lemma Val.mono (hx : d.Val w t x b) (h : c ≤ b) : d.Val w t x c :=
  ⟨hx.1, read_mono hx.1 hx.2 h⟩

lemma Val.add (hx : d.Val w t x b) (hy : d.Val w t y b) : d.Val w t (x+y) b := val_add hx hy

lemma Val.neg (hx : d.Val w t x b) : d.Val w t (-x) b :=
  ⟨hx.1.neg, read_neg hx.1 hx.2⟩

lemma Val.sub (hx : d.Val w t x b) (hy : d.Val w t y b) : d.Val w t (x-y) b := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Val.mul (hx : d.Val w t x b) (hy : d.Val w t y c) : d.Val w t (x*y) (b+c) :=
  ⟨hx.1.mul hy.1, read_mul hx.1 hy.1 hx.2 hy.2⟩

lemma Val.pow (hx : d.Val w t x b) (n : ℕ) : d.Val w t (x^n) (n*b) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact val_one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hx

lemma Live.pow (hx : d.Live w t x) (n : ℕ) : d.Live w t (x^n) :=
  let ⟨_,h⟩ := hx.has; (h.pow n).1

lemma Live.read_of_free (hx : d.Live u t x) (h : d.Free u v) {z}
    (hr : d.Read v z x b) : d.Read u z x b :=
  read_reflect hx fun _ he => ⟨_, h.mono he.le, hr⟩

lemma Live.val_of_free (hx : d.Live u t x) (h : d.Free u v)
    (hr : d.Val v t x b) : d.Val u t x b := ⟨hx, hx.read_of_free h hr.2⟩

lemma Live.val_iff_of_free (hx : d.Live u t x) (h : d.Free u v) :
    d.Val v t x b ↔ d.Val u t x b :=
  ⟨hx.val_of_free h, fun hv => hv.extend h.le⟩

lemma null_zero : d.Null w t 0 := fun _ => val_zero

omit [BaseLaw d] in
lemma Null.live (h : d.Null w t x) : d.Live w t x := (h 0).1

lemma Null.extend (h : d.Null u t x) (k : u ≤ v) : d.Null v t x := fun b => (h b).extend k

lemma Live.null_of_free (hx : d.Live u t x) (h : d.Free u v)
    (hr : d.Null v t x) : d.Null u t x := fun b => hx.val_of_free h (hr b)

lemma Null.add (hx : d.Null w t x) (hy : d.Null w t y) : d.Null w t (x+y) :=
  fun b => (hx b).add (hy b)

lemma Null.neg (hx : d.Null w t x) : d.Null w t (-x) := fun b => (hx b).neg

lemma Null.sub (hx : d.Null w t x) (hy : d.Null w t y) : d.Null w t (x-y) :=
  fun b => (hx b).sub (hy b)

lemma Null.mul (hx : d.Null w t x) (hy : d.Live w t y) : d.Null w t (x*y) := by
  obtain ⟨c,h⟩ := hy.has
  intro b
  simpa using (hx (b-c)).mul h

lemma null_sub_self : d.Null w t (x-x) := by rw [sub_self]; exact null_zero

lemma Null.symm (h : d.Null w t (x-y)) : d.Null w t (y-x) := by rw [← neg_sub]; exact h.neg

lemma Null.trans {z} (h : d.Null w t (x-y)) (k : d.Null w t (y-z)) : d.Null w t (x-z) := by
  rw [← sub_add_sub_cancel x y z]
  exact h.add k

lemma Val.of_null_sub (hx : d.Val w t x b) (h : d.Null w t (x-y)) : d.Val w t y b := by
  simpa using hx.sub (h b)

section Reading

variable {a : Apt N} {f g : Price}

/-- An achievable ray adds to any secured price. -/
lemma Secured.along (hg : d.Secured w a x g) (hx : d.Live w t x)
    (hf : d.Ray w a x f) {r : ℝ} (hr : 0 ≤ r) :
    d.Secured w a x (g + r • f) := by
  obtain ⟨h,hh⟩ := hf
  have hc : Continuous fun s : ℝ => (1-s) • g + (s • h + r • f) := by fun_prop
  have cl := (isClosed_secured hx a).preimage hc
  have hs := closure_minimal (s := Set.Ioc (0:ℝ) 1) (fun s hs => by
    change d.Secured w a x _
    dsimp only
    rw [show r • f = s • ((r/s) • f) by
      rw [smul_smul, mul_div_cancel₀ _ hs.1.ne'], ← smul_add]
    exact convex_secured hx a hg (hh _ (div_nonneg hr hs.1.le))
      (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel ..)) cl
  rw [closure_Ioc zero_ne_one] at hs
  simpa using hs (Set.left_mem_Icc.mpr zero_le_one)

lemma Secured.mono (hg : d.Secured w a x g) (hx : d.Live w t x)
    (h : f.1 = g.1) (k : f.2 ≤ g.2) :
    d.Secured w a x f := by
  rw [Secured, h]; exact read_mono hx hg k

omit [BaseLaw d] in
lemma Val.secured (hx : d.Val w t x b) (a) : d.Secured w a x (vert t b) :=
  (secured_vert ..).mpr hx.2

lemma Live.secured (hx : d.Live w t x) (a) : ∃ f, d.Secured w a x f :=
  let ⟨_,h⟩ := hx.has; ⟨_, h.secured a⟩

lemma Secured.extend (hg : d.Secured u a x g) (hx : d.Live u t x) (h : u ≤ v) :
    d.Secured v a x g := read_ext hx h hg

lemma Ray.extend (hf : d.Ray u a x f) (hx : d.Live u t x) (h : u ≤ v) :
    d.Ray v a x f := by
  obtain ⟨g,hg⟩ := hf
  exact ⟨g,fun r hr => (hg r hr).extend hx h⟩

lemma Live.ray_of_free (hx : d.Live u t x) (h : d.Free u v)
    (hf : d.Ray v a x f) : d.Ray u a x f := by
  obtain ⟨g,hg⟩ := hf
  exact ⟨g,fun r hr => hx.read_of_free h (hg r hr)⟩

/-- Test a ray from any secured base price. -/
lemma Secured.ray_iff (hg : d.Secured w a x g) (hx : d.Live w t x) :
    d.Ray w a x f ↔ ∀ r : ℝ, 0 ≤ r → d.Secured w a x (g + r • f) :=
  ⟨fun hf _ hr => hg.along hx hf hr, fun h => ⟨_, h⟩⟩

lemma Live.isClosed_ray (hx : d.Live w t x) (a) : IsClosed {f | d.Ray w a x f} := by
  obtain ⟨g,hg⟩ := hx.secured a
  simp only [hg.ray_iff hx, Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun _ =>
    (isClosed_secured hx a).preimage
      (show Continuous (fun f => g + r • f) by fun_prop)

lemma Ray.mono (hf : d.Ray w a x f) (hx : d.Live w t x) (h : g.1 = f.1) (k : g.2 ≤ f.2) :
    d.Ray w a x g := by
  obtain ⟨z,hz⟩ := hf
  refine ⟨z, fun r hr => (hz r hr).mono hx (by simp [h]) ?_⟩
  simpa using mul_le_mul_of_nonneg_left k hr

omit [BaseLaw d] in
lemma Ray.smul (hf : d.Ray w a x f) {r : ℝ} (hr : 0 ≤ r) : d.Ray w a x (r • f) := by
  obtain ⟨z,hz⟩ := hf
  refine ⟨z, fun s hs => ?_⟩
  rw [smul_smul]; exact hz _ (mul_nonneg hs hr)

lemma Ray.add (hf : d.Ray w a x f) (hg : d.Ray w a x g) (hx : d.Live w t x) :
    d.Ray w a x (f+g) := by
  obtain ⟨z,hz⟩ := hf
  refine ⟨z, fun s hs => ?_⟩
  rw [smul_add, ← add_assoc]; exact (hz s hs).along hx hg hs

end Reading

lemma Live.read_of_lt [Nontrivial N] (hx : d.Live w t x) {z}
    (h : ∀ r < b, d.Read w z x r) : d.Read w z x b := by
  obtain ⟨a,⟨y,rfl⟩,_⟩ := Book.exists_apt z z
  have hc := (isClosed_secured hx a).preimage
    (show Continuous (fun r : ℝ => (y,r)) by fun_prop)
  apply closure_minimal (s := Set.Iio b) (fun r hr => h r hr) hc
  rw [closure_Iio]
  exact (le_refl b)

lemma Live.val_of_lt [Nontrivial N] (hx : d.Live w t x)
    (h : ∀ r < b, d.Val w t x r) : d.Val w t x b :=
  ⟨hx,hx.read_of_lt fun r hr => (h r hr).2⟩

/-! ## Vertical rails -/

omit [BaseLaw d] in
lemma Right.val (hx : d.Right w t x b c) : d.Val w t x b := by simpa using hx t le_rfl

lemma Right.neg (hx : d.Right w t x b c) : d.Right w t (-x) b c :=
  fun _ h => (hx _ h).neg

lemma Right.add (hx : d.Right w t x b c) (hy : d.Right w t y b c) :
    d.Right w t (x+y) b c :=
  fun _ h => (hx _ h).add (hy _ h)

lemma Right.sub (hx : d.Right w t x b c) (hy : d.Right w t y b c) :
    d.Right w t (x-y) b c :=
  fun _ h => (hx _ h).sub (hy _ h)

lemma Right.extend (hx : d.Right u t x b c) (h : u ≤ v) : d.Right v t x b c :=
  fun _ hs => (hx _ hs).extend h

lemma Right.mono (hx : d.Right w t x b c) {b' c'} (hb : b' ≤ b) (hc : c ≤ c') :
    d.Right w t x b' c' :=
  fun _ h => (hx _ h).mono <|
    sub_le_sub hb (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h))

lemma Right.mul (hx : d.Right w t x b c) {b' c'} (hy : d.Right w t y b' c') :
    d.Right w t (x*y) (b+b') (c+c') := by
  intro s h
  rw [mul_add, add_sub_add_comm]
  exact (hx s h).mul (hy s h)

omit [BaseLaw d] in
lemma Right.ray (hx : d.Right w t x b c) (a) : d.Ray w a x (vert 1 (-c)) := by
  refine ⟨vert t b, fun r hr => ?_⟩
  rw [smul_vert, mul_one, vert_add]
  simpa [sub_eq_add_neg] using (hx (t+r) (by linarith)).secured a

lemma Right.of_ray {a} (hx : d.Ray w a x (vert 1 (-c))) (hb : d.Val w t x b)
    (live : ∀ s ≥ t, d.Live w s x) : d.Right w t x b c := by
  intro s hs
  refine ⟨live s hs, ?_⟩
  have h := (hb.secured a).along hb.1 hx (sub_nonneg.mpr hs)
  rwa [smul_vert, mul_one, vert_add, add_sub_cancel, mul_neg, ← sub_eq_add_neg,
    secured_vert] at h

omit [BaseLaw d] in
lemma Left.val (hx : d.Left w t x b c) : d.Val w t x b := by simpa using hx t le_rfl

lemma Left.neg (hx : d.Left w t x b c) : d.Left w t (-x) b c :=
  fun _ h => (hx _ h).neg

lemma Left.add (hx : d.Left w t x b c) (hy : d.Left w t y b c) :
    d.Left w t (x+y) b c :=
  fun _ h => (hx _ h).add (hy _ h)

lemma Left.sub (hx : d.Left w t x b c) (hy : d.Left w t y b c) :
    d.Left w t (x-y) b c :=
  fun _ h => (hx _ h).sub (hy _ h)

lemma Left.extend (hx : d.Left u t x b c) (h : u ≤ v) : d.Left v t x b c :=
  fun _ hs => (hx _ hs).extend h

lemma Left.mono (hx : d.Left w t x b c) {b' c'} (hb : b' ≤ b) (hc : c' ≤ c) :
    d.Left w t x b' c' :=
  fun _ h => (hx _ h).mono <|
    sub_le_sub hb (mul_le_mul_of_nonpos_left hc (sub_nonpos.mpr h))

lemma Left.mul (hx : d.Left w t x b c) {b' c'} (hy : d.Left w t y b' c') :
    d.Left w t (x*y) (b+b') (c+c') := by
  intro s h
  rw [mul_add, add_sub_add_comm]
  exact (hx s h).mul (hy s h)

omit [BaseLaw d] in
lemma Left.ray (hx : d.Left w t x b c) (a) : d.Ray w a x (vert (-1) c) := by
  refine ⟨vert t b, fun r hr => ?_⟩
  rw [smul_vert, mul_neg_one, vert_add]
  simpa using (hx (t + -r) (by linarith)).secured a

lemma Left.of_ray {a} (hx : d.Ray w a x (vert (-1) c)) (hb : d.Val w t x b)
    (live : ∀ s ≤ t, d.Live w s x) : d.Left w t x b c := by
  intro s hs
  refine ⟨live s hs, ?_⟩
  have h := (hb.secured a).along hb.1 hx (sub_nonneg.mpr hs)
  rwa [smul_vert, mul_neg_one, vert_add, neg_sub, add_sub_cancel, ← neg_sub s t, neg_mul, ← sub_eq_add_neg,
    secured_vert] at h

lemma Compact.extend (hx : d.Compact u x) (h : u ≤ v) : d.Compact v x := by
  obtain ⟨_, _, _, _, h₁, h₂⟩ := hx
  exact ⟨_, _, _, _, h₁.extend h, h₂.extend h⟩

lemma Compact.neg (hx : d.Compact w x) : d.Compact w (-x) := by
  obtain ⟨_, _, _, _, h₁, h₂⟩ := hx
  exact ⟨_, _, _, _, h₁.neg, h₂.neg⟩

omit [BaseLaw d] in
lemma Compact.live (hx : d.Compact w x) (t) : d.Live w t x := by
  obtain ⟨s, _, _, _, h₁, h₂⟩ := hx
  rcases le_total t s with h | h
  · exact (h₁ _ h).1
  · exact (h₂ _ h).1

lemma compact_sc (z) : d.Compact w (d.sc z) := by
  obtain ⟨b, hb⟩ := exists_grade z
  refine ⟨0, b, 0, 0, fun s _ => ?_, fun s _ => ?_⟩
  all_goals rw [mul_zero, sub_zero]; exact Val.sc hb

lemma compact_zero : d.Compact w 0 := by rw [← sc_zero]; exact compact_sc _

lemma compact_one : d.Compact w 1 := by rw [← sc_one]; exact compact_sc _

variable [Nontrivial N]

lemma Compact.at_time (hx : d.Compact w x) (t) :
    ∃ b c C, d.Left w t x b c ∧ d.Right w t x b C := by
  have hl := hx.live
  obtain ⟨_, _, _, _, h₁, h₂⟩ := hx
  obtain ⟨_,hb⟩ := (hl t).has
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  exact ⟨_, _, _, .of_ray (h₁.ray a) hb (fun _ _ => hl _), .of_ray (h₂.ray a) hb (fun _ _ => hl _)⟩

lemma Compact.add (hx : d.Compact w x) (hy : d.Compact w y) : d.Compact w (x+y) := by
  obtain ⟨t, b, c, C, h₁, h₂⟩ := hx
  obtain ⟨b', c', C', h₃, h₄⟩ := hy.at_time t
  exact ⟨t, min b b', min c c', max C C',
    (h₁.mono (min_le_left ..) (min_le_left ..)).add
      (h₃.mono (min_le_right ..) (min_le_right ..)),
    (h₂.mono (min_le_left ..) (le_max_left ..)).add
      (h₄.mono (min_le_right ..) (le_max_right ..))⟩

lemma Compact.sub (hx : d.Compact w x) (hy : d.Compact w y) : d.Compact w (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Compact.mul (hx : d.Compact w x) (hy : d.Compact w y) : d.Compact w (x*y) := by
  obtain ⟨t, _, _, _, h₁, h₂⟩ := hx
  obtain ⟨_, _, _, h₃, h₄⟩ := hy.at_time t
  exact ⟨_, _, _, _, h₁.mul h₃, h₂.mul h₄⟩

lemma Compact.pow (hx : d.Compact w x) (n : ℕ) : d.Compact w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact compact_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

end Data

namespace Data
variable {d : Data p N L} [CoreLaw d]

/-- Split a band `(c,C)` at nonzero `k`. -/
lemma split_band {w t x b c C} (hl : d.Left w t x b c) (hr : d.Right w t x b C)
    {k} (hi : c ≤ k) (hj : k ≤ C) (hne : k ≠ 0) :
    ∃ v, d.Free w v ∧ ∃ y z, x = y + z ∧
      (d.Left v t y b c ∧ d.Right v t y b k) ∧ (d.Left v t z b k ∧ d.Right v t z b C) := by
  obtain ⟨v, hv, y, hy, hz⟩ := CoreLaw.vertical hl.val hne
  refine ⟨v, hv, y, x-y, by abel, ⟨?_, hy⟩, hz, (hr.extend hv.le).sub (hy.mono le_rfl hj)⟩
  simpa using (hl.extend hv.le).sub (hz.mono le_rfl hi)

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
