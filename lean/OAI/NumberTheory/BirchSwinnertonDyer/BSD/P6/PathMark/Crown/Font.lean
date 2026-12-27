module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Algebra

/-!
# Alphabet and words

`Font` is an alphabet graded by positive ranks and positive degrees. Here we build
the free associative algebra over ℚ[u], where the central scalar u carries rank one
and degree zero; we realize its basis by an exponent and a list in **reverse order**.
Thus a word ending in x is represented by a pair (n, x :: L).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

structure Font where
  X : Type
  rk : X → ℤ
  deg : X → ℤ
  rp (x) : 0 < rk x
  dp (x) : 0 < deg x

namespace Font

variable (F : Font)

abbrev Mn := ℕ × List F.X
abbrev Page := Free F.Mn

def g : Grade F.Mn where
  rk w := w.1 + (w.2.map F.rk).sum
  deg w := (w.2.map F.deg).sum

@[simp] theorem rk_nil (n) : F.g.rk (n, []) = n := by simp [g]
@[simp] theorem deg_nil (n) : F.g.deg (n, []) = 0 := by simp [g]

@[simp] theorem rk_cons (n x L) :
    F.g.rk (n, x :: L) = F.g.rk (n, L) + F.rk x := by
  simp [g]; omega

@[simp] theorem deg_cons (n x L) :
    F.g.deg (n, x :: L) = F.g.deg (n, L) + F.deg x := by
  simp [g, add_comm]

theorem rk_nn (w) : 0 ≤ F.g.rk w := by
  rcases w with ⟨n, L⟩
  induction L with
  | nil => simp
  | cons x _ ih => rw [rk_cons]; exact add_nonneg ih (F.rp x).le

theorem deg_nn (w) : 0 ≤ F.g.deg w := by
  rcases w with ⟨n, L⟩
  induction L with
  | nil => simp
  | cons x _ ih => rw [deg_cons]; exact add_nonneg ih (F.dp x).le

theorem rk_zero {w} (h : F.g.rk w = 0) : w = (0, []) := by
  rcases w with ⟨n, _|⟨x, L⟩⟩
  · simp_all
  · rw [rk_cons] at h
    have := F.rp x
    have := F.rk_nn (n, L)
    omega

theorem deg_zero {w} (h : F.g.deg w = 0) : w.2 = [] := by
  rcases w with ⟨n, _|⟨x, L⟩⟩
  · rfl
  · rw [deg_cons] at h
    have := F.dp x
    have := F.deg_nn (n, L)
    omega

theorem deg_mem {w : F.Mn} {x} (hx : x ∈ w.2) : F.deg x ≤ F.g.deg w := by
  rcases w with ⟨n, L⟩
  change x ∈ L at hx
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [deg_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_add_of_nonneg_left (F.deg_nn _)
    · exact le_add_of_le_of_nonneg (ih hx) (F.dp y).le

theorem rk_mem {w : F.Mn} {x} (hx : x ∈ w.2) :
    w = (0, [x]) ∨ F.rk x < F.g.rk w := by
  rcases w with ⟨n, L⟩
  change x ∈ L at hx
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [rk_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · rcases (F.rk_nn (n, L)).eq_or_lt with h|h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (F.rk_zero h.symm)
        exact .inl rfl
      · right; omega
    · right
      have := F.rp y
      rcases ih hx with h|h
      · rw [h]; simpa
      · omega

/-! ## Algebra -/

def u (n : ℕ) : F.Page := dot (n, [])

def letter (x : F.X) : F.Page := dot (0, [x])

def cat (v w : F.Mn) : F.Mn := (v.1 + w.1, w.2 ++ v.2)

def mul : F.Page →ₗ[ℚ] F.Page →ₗ[ℚ] F.Page :=
  Free.lift fun v => Free.lift fun w => dot (F.cat v w)

theorem mul_dot (v w) : F.mul (dot v) (dot w) = dot (F.cat v w) := by
  simp [mul]

theorem dot_cons (n x L) :
    dot (n, x::L) = F.mul (dot (n, L)) (F.letter x) := by
  simp [letter, mul_dot, cat]

theorem u_pure (n) : F.g.Pure (F.u n) n 0 := .atom (by simp)
theorem letter_pure (x) : F.g.Pure (F.letter x) (F.rk x) (F.deg x) := .atom (by simp)

@[simp] theorem sign_u (n) : F.g.sign (F.u n) = F.u n := by
  simp [(F.u_pure n).sign_eq]


theorem mul_pure {a b r d s e}
    (ha : F.g.Pure a r d) (hb : F.g.Pure b s e) :
    F.g.Pure (F.mul a b) (r+s) (d+e) := by
  apply ha.map₂ hb
  rintro v ⟨rfl, rfl⟩ w ⟨rfl, rfl⟩
  rw [mul_dot]
  apply Over.atom
  simp [cat, g]; omega

theorem sign_mul (a b) :
    F.g.sign (F.mul a b) = F.mul (F.g.sign a) (F.g.sign b) :=
  F.g.sign_map₂ _ _ F.mul
    (fun v w => (F.mul_pure (F.g.pure_dot v) (F.g.pure_dot w)).mono fun _ => And.right) a b

theorem assoc (a b c) :
    F.mul (F.mul a b) c = F.mul a (F.mul b c) := by
  induction a using Free.ind with
  | atom =>
    induction b using Free.ind with
    | atom =>
      induction c using Free.ind with
      | atom => simp [mul_dot, cat, add_assoc]
      | _ => simp_all
    | _ => simp_all
  | _ => simp_all

theorem u_mul_u (n m) : F.mul (F.u n) (F.u m) = F.u (n+m) := F.mul_dot _ _

@[simp] theorem mul_u_zero (a) : F.mul a (F.u 0) = a := by
  induction a using Free.ind with
  | atom => simp [u, mul_dot, cat]
  | _ => simp_all

theorem mul_u (a n) : F.mul a (F.u n) = F.mul (F.u n) a := by
  induction a using Free.ind with
  | atom => simp [u, mul_dot, cat, add_comm]
  | _ => simp_all

@[simp] theorem u_zero_mul (a) : F.mul (F.u 0) a = a := by rw [← mul_u, mul_u_zero]


theorem scalar_coeff {a r} (ha : F.g.Pure a r 0) :
    a = a (r.toNat, []) • F.u r.toNat := by
  classical
  ext w
  by_cases h : (r.toNat, []) = w
  · subst w; simp [u, dot]
  · simp [u, dot, h]
    by_contra hne
    obtain ⟨hw1, hw2⟩ := ha w hne
    have := F.deg_zero hw2
    rcases w with ⟨n, L⟩
    change L = [] at this
    subst L
    apply h
    simp [← hw1]

@[elab_as_elim]
theorem ind {motive : F.Page → Prop} (a : F.Page)
    (unit : ∀ n, motive (F.u n))
    (more : ∀ a x, motive a → motive (F.mul a (F.letter x)))
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (c : ℚ) a, motive a → motive (c • a)) :
    motive a := by
  refine Free.ind a ?_ zero add smul
  rintro ⟨n, L⟩
  induction L with
  | nil => exact unit n
  | cons x L ih => rw [dot_cons]; exact more _ _ ih


/-! ## Evaluation -/

variable {α : Type} (A : Alg α) (f : F.X → Free α)

def evaluate (n : ℕ) : List F.X → Free α
  | [] => A.u n
  | x::L => A.mul (evaluate n L) (f x)

def ev : F.Page →ₗ[ℚ] Free α := Free.lift fun w => F.evaluate A f w.1 w.2

@[simp] theorem ev_u (n) : F.ev A f (F.u n) = A.u n := by
  simp [u, ev, evaluate]

@[simp] theorem ev_letter (x) : F.ev A f (F.letter x) = f x := by
  simp [letter, ev, evaluate]

theorem ev_more (a x) :
    F.ev A f (F.mul a (F.letter x)) = A.mul (F.ev A f a) (f x) := by
  induction a using Free.ind with
  | atom => simp [letter, mul_dot, cat, ev, evaluate]
  | _ => simp_all

theorem ev_shift (n a) :
    F.ev A f (F.mul (F.u n) a) = A.mul (A.u n) (F.ev A f a) := by
  induction a using F.ind with
  | unit => simp [u_mul_u, A.u_mul_u]
  | more b x ih => rw [← assoc, ev_more, ih, ev_more, A.assoc]
  | _ => simp_all

theorem ev_mul (a b) :
    F.ev A f (F.mul a b) = A.mul (F.ev A f a) (F.ev A f b) := by
  induction b using F.ind with
  | unit => rw [mul_u, ev_shift, ev_u, A.mul_u_comm (F.ev A f a)]
  | more b x ih => rw [← assoc, ev_more, ih, ev_more, A.assoc]
  | _ => simp_all

theorem ev_pure (hf : ∀ x, A.Pure (f x) (F.rk x) (F.deg x))
    {a r d} (ha : F.g.Pure a r d) : A.Pure (F.ev A f a) r d := by
  have aux (w) : A.Pure (F.ev A f (dot w)) (F.g.rk w) (F.g.deg w) := by
    rcases w with ⟨n, L⟩
    induction L with
    | nil => rw [rk_nil, deg_nil, ← u, ev_u]; exact A.u_pure n
    | cons x L ih => rw [rk_cons, deg_cons, dot_cons, ev_more]; exact A.mul_pure ih (hf x)
  apply ha.map
  rintro w ⟨rfl, rfl⟩
  exact aux w

/-! ## Rename -/

variable {F} {G : Font}

structure Rename (F G : Font) where
  ι : F.X → G.X
  rk (x) : G.rk (ι x) = F.rk x
  deg (x) : G.deg (ι x) = F.deg x
  inj : Function.Injective ι

namespace Rename

variable (e : F.Rename G)

def run (w : F.Mn) : G.Mn := (w.1, w.2.map e.ι)

def render : F.Page →ₗ[ℚ] G.Page := Free.map e.run

@[simp] theorem render_dot (w) : e.render (Paint.dot w) = Paint.dot (e.run w) := Free.map_dot ..

theorem run_inj : Function.Injective e.run := by
  rintro ⟨n, L⟩ ⟨m, M⟩ h
  obtain ⟨rfl, h'⟩ := Prod.mk.inj h
  exact Prod.ext rfl (List.map_injective_iff.mpr e.inj h')

theorem render_inj : Function.Injective e.render := Free.inj e.run_inj

@[simp] theorem rk_run (w) : G.g.rk (e.run w) = F.g.rk w := by
  simp [run, g, Function.comp_def, e.rk]

@[simp] theorem deg_run (w) : G.g.deg (e.run w) = F.g.deg w := by
  simp [run, g, Function.comp_def, e.deg]

theorem pure {a r d} (ha : F.g.Pure a r d) : G.g.Pure (e.render a) r d := by
  apply ha.map
  rintro w ⟨rfl, rfl⟩
  simp

theorem sign (a) : e.render (F.g.sign a) = G.g.sign (e.render a) :=
  (F.g.sign_map G.g e.render
    (fun w => (e.pure (F.g.pure_dot w)).mono fun _ => And.right) a).symm

@[simp] theorem u (n) : e.render (F.u n) = G.u n := e.render_dot _
@[simp] theorem letter (x) : e.render (F.letter x) = G.letter (e.ι x) := e.render_dot _

theorem mul (a b) : e.render (F.mul a b) = G.mul (e.render a) (e.render b) := by
  induction a using Free.ind with
  | atom =>
    induction b using Free.ind with
    | atom => simp [mul_dot, run, cat]
    | _ => simp_all
  | _ => simp_all

theorem ev (g : G.X → Free α) (h : ∀ x, g (e.ι x) = f x) (a) :
    G.ev A g (e.render a) = F.ev A f a := by
  induction a using F.ind with
  | unit => simp
  | more b x ih => rw [mul, letter, ev_more, ih, h, ev_more]
  | _ => simp_all

theorem pullback {w : G.Mn} (hw : ∀ y ∈ w.2, y ∈ Set.range e.ι) :
    ∃ v, e.run v = w := by
  rcases w with ⟨n, L⟩
  change ∀ y ∈ L, _ at hw
  induction L with
  | nil => exact ⟨(n, []), rfl⟩
  | cons y L ih =>
    obtain ⟨x, rfl⟩ := hw y List.mem_cons_self
    obtain ⟨⟨m, M⟩, h⟩ := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨(m, x::M), rfl⟩

end Rename
end Font

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
