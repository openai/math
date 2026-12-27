module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

structure Market (D A : Type*) [AddCommMonoid D] [CommSemiring A] where
  mass : D →+ ℝ
  nonneg d : 0 ≤ mass d
  /-- Fee rule for a binary sum. -/
  stack : ℝ → ℝ → ℝ
  left b b' : b ≤ stack b b'
  right b b' : b' ≤ stack b b'
  translate b b' c : stack (b+c) (b'+c) = stack b b' + c
  /-- Ambient control in degree d at fee b. -/
  fits : D → ℝ → A → Prop
  zero {d b} : fits d b 0
  mono {d b b' x} : fits d b x → b ≤ b' → fits d b' x
  add {d b b' x x'} : fits d b x → fits d b' x' → fits d (stack b b') (x+x')
  mul {d d' b b' x x'} : fits d b x → fits d' b' x' → fits (d+d') (b+b') (x*x')

variable {D A : Type*} [AddCommMonoid D] [CommSemiring A]

structure Gauge (M : Market D A) where
  /-- Control at degree d, fee b and absolute threshold z. -/
  Pass : D → ℝ → ℝ → A → Prop
  fits {d b z x} : Pass d b z x → M.fits d b x
  zero {d b z} : Pass d b z 0
  mono {d b b' z z' x} : Pass d b z x → b ≤ b' → z' ≤ z → Pass d b' z' x
  add {d b b' z x x'} : Pass d b z x → Pass d b' z x' → Pass d (M.stack b b') z (x+x')
  mul {d d' b b' z z' x x'} :
    Pass d b z x → Pass d' b' z' x' → Pass (d+d') (b+b') (z+z') (x*x')

namespace Gauge

variable {M : Market D A}

def const (M : Market D A) (c : ℝ) : Gauge M where
  Pass d b z x := M.fits d b x ∧ (z ≤ M.mass d*c ∨ x = 0)
  fits := And.left
  zero := ⟨M.zero,.inr rfl⟩
  mono h hb hz := ⟨M.mono h.1 hb,h.2.imp_left hz.trans⟩
  add h h' := by
    refine ⟨M.add h.1 h'.1,or_iff_not_imp_left.mpr fun hgt ↦ ?_⟩
    rw [h.2.resolve_left hgt,h'.2.resolve_left hgt,add_zero]
  mul h h' := by
    refine ⟨M.mul h.1 h'.1,?_⟩
    rcases h.2 with hz | rfl
    · rcases h'.2 with hz' | rfl
      · rw [map_add,add_mul]; exact .inl (add_le_add hz hz')
      · exact .inr (mul_zero _)
    · exact .inr (zero_mul _)

def both (v w : Gauge M) : Gauge M where
  Pass d b z x := v.Pass d b z x ∧ w.Pass d b z x
  fits h := v.fits h.1
  zero := ⟨v.zero,w.zero⟩
  mono h hb hz := ⟨v.mono h.1 hb hz,w.mono h.2 hb hz⟩
  add h h' := ⟨v.add h.1 h'.1,w.add h.2 h'.2⟩
  mul h h' := ⟨v.mul h.1 h'.1,w.mul h.2 h'.2⟩

def shift (v : Gauge M) (c : ℝ) : Gauge M where
  Pass d b z x := v.Pass d b (z-M.mass d*c) x
  fits h := v.fits h
  zero := v.zero
  mono h hb hz := v.mono h hb (sub_le_sub_right hz _)
  add h h' := v.add h h'
  mul h h' := by rw [map_add,add_mul,add_sub_add_comm]; exact v.mul h h'

def rescale (v : Gauge M) {c : ℝ} (hc : 0 < c) : Gauge M where
  Pass d b z x := v.Pass d b (z/c) x
  fits h := v.fits h
  zero := v.zero
  mono h hb hz := v.mono h hb (by gcongr)
  add h h' := v.add h h'
  mul h h' := by rw [add_div]; exact v.mul h h'

inductive Hull (v w : Gauge M) (d : D) (z : ℝ) : ℝ → A → Prop
  | corner {b α β x} : v.Pass d b α x → w.Pass d b β x → z ≤ α+β → Hull v w d z b x
  | split {b b' c x x'} : Hull v w d z b x → Hull v w d z b' x' → M.stack b b' ≤ c →
      Hull v w d z c (x+x')

variable {v w : Gauge M} {d d' : D} {b b' z z' : ℝ} {x x' : A}

lemma Hull.mul_corner {α β} (h : Hull v w d z b x)
    (hv : v.Pass d' b' α x') (hw : w.Pass d' b' β x') (h' : z' ≤ α+β) :
    Hull v w (d+d') (z+z') (b+b') (x*x') := by
  induction h with
  | corner ha hb hz => exact .corner (v.mul ha hv) (w.mul hb hw) (by linarith)
  | split _ _ hb i j =>
    rw [add_mul]
    exact .split i j (by rw [M.translate]; gcongr)

def combine (v w : Gauge M) : Gauge M where
  Pass d b z := Hull v w d z b
  fits h := by
    induction h with
    | corner h => exact v.fits h
    | split _ _ hb i j => exact M.mono (M.add i j) hb
  zero := .corner v.zero w.zero (add_zero _).symm.le
  mono {_ _ b' _ _ _} h hb hz := by
    induction h generalizing b' with
    | corner h h' e => exact .corner (v.mono h hb le_rfl) (w.mono h' hb le_rfl) (hz.trans e)
    | split _ _ h i j => exact .split (i le_rfl) (j le_rfl) (h.trans hb)
  add h h' := .split h h' le_rfl
  mul h h' := by
    induction h' with
    | corner hv hw hz => exact h.mul_corner hv hw hz
    | @split b b' c _ _ _ _ hb i j =>
      rw [mul_add]
      refine .split i j ?_
      rw [add_comm _ b,add_comm _ b',M.translate,add_comm]
      gcongr

end Gauge

variable {ι : Type*} {M : Market D A}

/-- Evaluation as gauges. -/
def gauge (u : ι → Gauge M) : Term ι → Gauge M
  | .atom i => u i
  | .const c => .const M c
  | .inf e f => (gauge u e).both (gauge u f)
  | .shift e c => (gauge u e).shift c
  | .scale e c => if hc : 0 < c then (gauge u e).rescale hc else .const M 0
  | .add e f => (gauge u e).combine (gauge u f)

/-- Basic score floor if leaves are non-negative. -/
def low : Term ι → ℝ
  | .atom _ => 0
  | .const c => c
  | .inf e f => min (low e) (low f)
  | .shift e c => low e + c
  | .scale e c => c⁺*low e
  | .add e f => low e + low f

def Bill (u : ι → Gauge M) (e : Term ι) := (gauge u e).Pass

namespace Bill

variable {u : ι → Gauge M} {e f : Term ι} {d d' : D} {b b' z z' c : ℝ} {x x' : A}

lemma fits (h : Bill u e d b z x) : M.fits d b x := (gauge u e).fits h

lemma zero : Bill u e d b z 0 := (gauge u e).zero

lemma mono (h : Bill u e d b z x) (hb : b ≤ b') (hz : z' ≤ z) : Bill u e d b' z' x :=
  (gauge u e).mono h hb hz

lemma add (h : Bill u e d b z x) (h' : Bill u e d b' z x') :
    Bill u e d (M.stack b b') z (x+x') := (gauge u e).add h h'

lemma mul (h : Bill u e d b z x) (h' : Bill u e d' b' z' x') :
    Bill u e (d+d') (b+b') (z+z') (x*x') := (gauge u e).mul h h'

lemma atom {i} : Bill u (.atom i) d b z x ↔ (u i).Pass d b z x := Iff.rfl

lemma const : Bill u (.const c) d b z x ↔ M.fits d b x ∧ (z ≤ M.mass d*c ∨ x = 0) :=
  Iff.rfl

lemma inf : Bill u (e.inf f) d b z x ↔ Bill u e d b z x ∧ Bill u f d b z x := Iff.rfl

lemma shift : Bill u (e.shift c) d b z x ↔ Bill u e d b (z - M.mass d*c) x := Iff.rfl

lemma scale (hc : 0 < c) : Bill u (e.scale c) d b z x ↔ Bill u e d b (z/c) x := by
  rw [Bill,gauge,_root_.dite_eq_left hc]; rfl

lemma scale_zero (hc : c ≤ 0) : Bill u (e.scale c) d b z x ↔ Bill u (.const 0) d b z x := by
  rw [Bill,gauge,_root_.dite_eq_right hc.not_gt]; rfl

lemma hull : Bill u (e.add f) d b z x ↔ Gauge.Hull (gauge u e) (gauge u f) d z b x := Iff.rfl

lemma corner {α β} (h : Bill u e d b α x) (h' : Bill u f d b β x) (hz : z ≤ α+β) :
    Bill u (e.add f) d b z x := hull.mpr (.corner h h' hz)

lemma basic (h : M.fits d b x) (hu : ∀ i, (u i).Pass d b 0 x) (e) :
    Bill u e d b (M.mass d * low e) x := by
  have hm := M.nonneg d
  induction e with
  | atom i => rw [low,mul_zero,atom]; exact hu i
  | const c => exact ⟨h,.inl le_rfl⟩
  | inf _ _ i j =>
    rw [low,inf]
    exact ⟨i.mono le_rfl (by gcongr; exact min_le_left ..),
      j.mono le_rfl (by gcongr; exact min_le_right ..)⟩
  | shift _ _ i =>
    rw [low,shift,mul_add,add_sub_cancel_right]
    exact i
  | scale _ c i =>
    rw [low]
    obtain hc|hc := lt_or_ge 0 c
    · rw [scale hc,posPart_of_nonneg hc.le,mul_left_comm,mul_div_cancel_left₀ _ hc.ne']
      exact i
    · rw [scale_zero hc,posPart_of_nonpos hc,zero_mul]
      exact ⟨h,.inl le_rfl⟩
  | add _ _ i j => rw [low,mul_add]; exact i.corner j le_rfl

end Bill

/-- Fixed finite coarsening of the half-plane inside the floors. -/
lemma stairs (l r : ℝ) {s t : ℝ} (h : s < t) :
    ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, s < p.1+p.2) ∧
      ∀ α β : ℝ, t ≤ α+β → ∃ p ∈ S, p.1 ≤ max l α ∧ p.2 ≤ max r β := by
  obtain ⟨w,hs,hw⟩ := exists_between h
  have cover (a : ℝ) : ∃ x, a ∈ Set.Ioo x (x+(t-w)) :=
    ⟨a-(t-w)/2,by linarith,by linarith⟩
  obtain ⟨u,hu⟩ := isCompact_Icc (a := l) (b := t-r) |>.elim_finite_subcover
    (fun x ↦ Set.Ioo x (x+(t-w))) (fun _ ↦ isOpen_Ioo)
    (fun {a} _ ↦ Set.mem_iUnion.mpr (cover a))
  let S := insert (t-r,r) (u.image fun x ↦ (x,w-x))
  refine ⟨S, ?_, fun α β hab ↦ ?_⟩
  · simp [S, h, hs]
  obtain ha|ha := le_total (t-r) (max l α)
  · exact ⟨_,Finset.mem_insert_self ..,ha,le_max_left ..⟩
  obtain ⟨x,hx,hxa,hax⟩ := Set.mem_iUnion₂.mp (hu (show max l α ∈ _ from ⟨le_max_left ..,ha⟩))
  exact ⟨(x,w-x), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx),
    hxa.le,le_max_of_le_right (by change w-x ≤ β; linarith [le_max_right l α])⟩

/-- Unpack addition bills *uniformly*, regardless of the number of splits
in a bill. Used to read bills into weak levels. -/
lemma unpack {u : ι → Gauge M}
    (hu : ∀ i {d b x}, M.fits d b x → (u i).Pass d b 0 x)
    (e f) {s t : ℝ} (h : s < t) :
    ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, s < p.1+p.2) ∧
      ∀ {d b x}, 0 < M.mass d → Bill u (e.add f) d b (M.mass d*t) x →
        ∃ y : S → A, ∑ p, y p = x ∧ ∀ p,
          Bill u e d b (M.mass d*p.val.1) (y p) ∧
          Bill u f d b (M.mass d*p.val.2) (y p) := by
  obtain ⟨S,hS,cover⟩ := stairs (low e) (low f) h
  refine ⟨S, hS, ?_⟩
  intro d b x hm hb
  rw [Bill.hull] at hb
  induction hb with
  | @corner b α β x he hf hz =>
    obtain ⟨p,hp,pe,pf⟩ := cover (α/M.mass d) (β/M.mass d) (by
      rw [← add_div,le_div_iff₀ hm,mul_comm]
      exact hz)
    refine ⟨Pi.single ⟨p,hp⟩ x, by simp [Pi.single_apply], fun q ↦ ?_⟩
    by_cases eq : q = ⟨p,hp⟩
    · have lift {g z r} (h : Bill u g d b z x) (hr : r ≤ max (low g) (z/M.mass d)) :
          Bill u g d b (M.mass d*r) x := by
        rcases le_max_iff.mp hr with hr|hr
        · exact (Bill.basic h.fits (fun i ↦ hu i h.fits) g).mono le_rfl (by gcongr)
        exact h.mono le_rfl (by rw [mul_comm]; exact (le_div_iff₀ hm).mp hr)
      rw [eq,Pi.single_eq_same]
      exact ⟨lift he pe,lift hf pf⟩
    · rw [Pi.single_eq_of_ne eq]
      exact ⟨Bill.zero,Bill.zero⟩
  | split _ _ hb i j =>
    obtain ⟨x,rfl,hx⟩ := i
    obtain ⟨y,rfl,hy⟩ := j
    exact ⟨fun p ↦ x p + y p, Finset.sum_add_distrib, fun p ↦
      ⟨((hx p).1.add (hy p).1).mono hb le_rfl, ((hx p).2.add (hy p).2).mono hb le_rfl⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous
