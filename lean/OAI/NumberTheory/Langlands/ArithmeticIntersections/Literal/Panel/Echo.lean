module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.JetLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Bezoutian

/-!
# Controlled panel functions and Echo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

/-!
## Controlled functions on panels
-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

/-- Stability under the chosen jet disks. -/
def Guard (b : Pin p) (G : Set (Pt P)) : Prop :=
  ∀ ⦃x⦄, x ∈ G → ∀ ⦃y⦄, dist y x ≤ ‖b.a‖ → y ∈ G

structure Control (G : Set (Pt P)) (M : ℝ) (E : Subfield K) (f : Pt P → K) : Prop where
  bound ⦃x⦄ : x ∈ G → ‖f x‖ ≤ M
  over ⦃x⦄ : x ∈ G → Over E x → f x ∈ E
  reg {Ω : Type} {A : Arena K Ω} {x : Ω → Pt P} :
    A.Divides → Reg A x → (∀ s, x s ∈ G) → A.Reg (fun s => f (x s))

variable {b : Pin p} {G G' : Set (Pt P)} {M N : ℝ} {E : Subfield (Cp p)}
  {x y : Pt P} {f : Pt P → Cp p}

/-- Analytic bounds and coefficients pass to all jets. -/
lemma Control.small (h : Control G M E f) (hg : Guard b G) (hx : x ∈ G) :
    b.Small x f M :=
  ⟨h.reg disk_divides (b.reg_ball x) (fun _ => hg hx (b.ball_mem ..)),
    fun _ hd => h.bound (hg hx hd)⟩

lemma Control.mono (h : Control G M E f) (hg : G' ⊆ G) (hm : M ≤ N) :
    Control G' N E f :=
  ⟨fun _ hx => (h.bound (hg hx)).trans hm, fun _ hx => h.over (hg hx),
    fun ha hr hx => h.reg ha hr (fun s => hg (hx s))⟩

lemma Control.jet (h : Control G M E f) (hg : Guard b G) (hE : b.FieldOK P E)
    {c : K} (hc : c ∈ E) (hc' : ‖c‖ ≤ 1) (n i : ℕ) :
    Control G (M * b.R ^ n) E (fun x => b.jet x c n f i) where
  bound _ hx := (h.small hg hx).jet hc' ..
  over _ hx hxE := Pin.jet_mem hE hxE hc (h.small hg hx).reg (fun _ hd => h.over (hg hx hd)) ..
  reg ha hr hx := Pin.reg_jet hr (fun s => h.small hg (hx s))
    (fun _ => h.reg ha (b.reg_ball_at hr _) (fun s => hg (hx s) (b.ball_mem ..))) ..

lemma Control.coef_mem (h : Control G M E f) (hg : Guard b G) (hE : b.FieldOK P E)
    (hx : x ∈ G) (hxE : Over E x) (n : ℕ) : b.coef x f n ∈ E :=
  Pin.coef_mem hE hxE (h.small hg hx).reg (fun _ hd => h.over (hg hx hd)) n

structure Pair (b : Pin p) (r M : ℝ) (E : Subfield K) (F : Pt P → Pt P → K) : Prop where
  stable (x : Pt P) : Guard b {y | r ≤ dist x y}
  bound (x y : Pt P) : r ≤ dist x y → ‖F x y‖ ≤ M
  over ⦃x y : Pt P⦄ : r ≤ dist x y → Over E x → Over E y → F x y ∈ E
  reg {Ω : Type} {A : Arena K Ω} {x y : Ω → Pt P} :
    A.Divides → Reg A x → Reg A y → (∀ s, r ≤ dist (x s) (y s)) →
    A.Reg (fun s => F (x s) (y s))

namespace Pair

variable {r : ℝ} {F : Pt P → Pt P → Cp p}

lemma swap (h : Pair b r M E F) : Pair b r M E (fun y x => F x y) :=
  ⟨h.stable, fun _ _ hd => h.bound _ _ (hd.trans_eq (dist_comm ..)),
    fun _ _ hd hy hx => h.over (hd.trans_eq (dist_comm ..)) hx hy,
    fun ha hy hx hd => h.reg ha hx hy (fun s => (hd s).trans_eq (dist_comm ..))⟩

lemma small (h : Pair b r M E F) (hd : r ≤ dist x y) : b.Small y (F x) M :=
  ⟨h.reg disk_divides (reg_const _ x) (b.reg_ball y)
    (fun _ => h.stable x hd (b.ball_mem ..)),
    fun _ he => h.bound _ _ (h.stable x hd he)⟩

lemma bi (h : Pair b r M E F) (hd : r ≤ dist x y) : b.Bi x y F M :=
  ⟨fun z he => h.swap.small ((dist_comm x z) ▸ (show r ≤ dist x z from h.stable x hd he)),
    fun z he => h.small ((dist_comm y z) ▸ (show r ≤ dist y z from
      h.stable y (hd.trans_eq (dist_comm ..)) he))⟩

lemma jet (h : Pair b r M E F) (hE : b.FieldOK P E)
    (hy : Over E y) {c : K} (hc : c ∈ E) (hc' : ‖c‖ ≤ 1) (n i : ℕ) :
    Control {x | r ≤ dist x y} (M * b.R ^ n) E (fun x => b.jet y c n (F x) i) where
  bound _ hd := (h.small hd).jet hc' ..
  over _ hd hx := Pin.jet_mem hE hy hc (h.small hd).reg
    (fun _ he => h.over (h.stable _ hd he) hx) ..
  reg ha hx hd := Pin.reg_jet (reg_const _ y) (fun s => h.small (hd s))
    (fun _ => h.reg ha hx (reg_const _ _) (fun s => h.stable _ (hd s) (b.ball_mem ..))) ..

end Pair

lemma guard_far {r : ℝ} (hr : ‖b.a‖ < r) (x : Pt P) : Guard b {y | r ≤ dist x y} := by
  intro y hy z hd
  change r ≤ dist x y at hy
  exact (le_max_iff.mp (hy.trans (dist_triangle_max x z y))).resolve_right
    (hd.trans_lt hr).not_ge

lemma pair_cauchy (hE : BaseField P E) {r : ℝ} (hr : ‖b.a‖ < r) :
    Pair b r (2/r) E (cauchy (P:=P)) :=
  ⟨guard_far hr, fun _ _ => norm_cauchy (b.pos.trans hr),
    fun _ _ _ => cauchy_mem hE, fun ha hx hy => Reg.cauchy ha hx hy (b.pos.trans hr)⟩

lemma pair_numerator (hE : BaseField P E) : Pair b 0 2 E (numerator (P:=P)) :=
  ⟨fun _ _ _ _ _ => dist_nonneg, fun _ _ _ => norm_numerator ..,
    fun _ _ _ => numerator_mem hE, fun _ hx hy _ => hx.numerator hy⟩

end Panel

end

/-!
## Echo: the double-jet kernel with a clearing factor

At mutually separated arguments evaluate jets of

    echo_n(v,w) := cauchy(v,w) * (w.z - o.z)^n,

in fixed coordinates centered at o. Its double jet can be taken
in either order, a key point for thin variation in either argument.

Fixing v, the jet in v lives on the complement of v as a function of w,
and for v=o it extends across w=o: this is `center`. At o its jet in w gives
reversal, and for v far its jet in w there is zero.

-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Pin

variable {b : Pin p} {x y : Pt P} {f : Pt P → Cp p} {M : ℝ}
local notation "D" => diskArena K

variable {E : Subfield (Cp p)} {o v t : Pt P}

/-- Center-source column (v-index i). -/
def center (b : Pin p) (o : Pt P) (n i : ℕ) (w : Pt P) : K :=
  (∑ j ∈ Finset.range (i+1),
    b.coef o (fun v => numerator v w) j * (w.z-o.z)^j) * (w.z-o.z)^(n-1-i)

lemma center_control (hE : b.FieldOK P E) (ho : Over E o)
    {n i : ℕ} (hi : i < n) :
    Control Set.univ (2 * b.R^n) E (b.center o n i) := by
  have h := (pair_numerator (b:=b) hE.toBaseField).swap
  refine ⟨fun w _ => ?_,fun w _ hw => ?_,?_⟩
  · have pow (m : ℕ) : ‖(w.z-o.z)^m‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Ultra.sub w.norm_z o.norm_z)
    have := b.R_pos
    refine Ultra.right (Ultra.sum (by positivity) (fun j hj => ?_)) (pow _)
    rw [Finset.mem_range] at hj
    exact (Ultra.right ((h.small dist_nonneg).coef j) (pow _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b.R_ge (by omega)) (by norm_num))
  · exact E.mul_mem (sum_mem (fun _ _ => E.mul_mem
      (coef_mem hE ho (h.small dist_nonneg).reg (fun _ _ => h.over dist_nonneg hw) _)
      (E.pow_mem (E.sub_mem hw.1 ho.1) _))) (E.pow_mem (E.sub_mem hw.1 ho.1) _)
  · intro Ω A w ha hw _
    have pow := A.pow (A.sub hw.1 (A.const o.z))
    exact A.mul (A.sum (fun _ _ => A.mul
      (reg_coef (fun _ => h.small dist_nonneg)
        (fun _ => h.reg ha hw (reg_const _ _) (fun _ => dist_nonneg)) _)
      (pow _))) (pow _)

lemma jet_center_source (hE : b.FieldOK P E) (ho : Over E o)
    {n i j : ℕ} (hi : i < n) (hj : j < n) :
    b.jet o o.z n (b.center o n i) j = if j = n-1-i then 1 else 0 := by
  have hc := center_control hE ho hi
  have hn := (pair_numerator (b:=b) hE.toBaseField).swap
  rw [jet_center _ hj]
  trans b.coef o (fun w => (w.z-o.z)^(n-1-i)) j
  · refine coef_eq (b:=b) (g:=fun w => (w.z-o.z)^(n-1-i)) (hc.small (fun _ _ _ _ => trivial) (Set.mem_univ o)).reg
      ((D).pow ((D).sub (b.reg_ball o).1 ((D).const _)) _) (M:=2) ?_ hj
    intro t
    let w := b.ball o t
    let Q := ∑ j ∈ Finset.range (i+1),
      b.coef o (fun v => numerator v w) j * (w.z-o.z)^j
    have hd : dist 1 Q ≤ 2 * ‖t.val‖^(i+1) := by
      rw [← numerator_self w]
      exact (hn.small dist_nonneg).tail t (i+1)
    change dist (Q * _) _ ≤ _
    rw [dist_comm, dist_eq_norm, ← one_sub_mul, norm_mul, norm_pow, ← dist_eq_norm]
    have he : ‖w.z-o.z‖ ≤ ‖t.val‖ := by
      rw [ball_z,add_sub_cancel_left,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) b.lt_one.le
    exact (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) he (n-1-i)) (by positivity)
      (by positivity)).trans_eq (by rw [mul_assoc, ← pow_add, show i+1+(n-1-i)=n by omega])
  · rw [coef_power,sub_self,shiftCoeff_zero]

/-- Modified Cauchy kernel. -/
def echo (o : Pt P) (n : ℕ) (v w : Pt P) : K :=
  cauchy v w * (w.z-o.z)^n

lemma pair_echo (hE : BaseField P E) (ho : Over E o) {r : ℝ} (hr : ‖b.a‖ < r)
    (n : ℕ) : Pair b r (2/r) E (echo o n) := by
  have h := pair_cauchy hE hr
  refine ⟨h.stable,fun v w hd => Ultra.right (h.bound v w hd) ?_,
    fun v w hd hv hw => E.mul_mem (h.over hd hv hw) (E.pow_mem (E.sub_mem hw.1 ho.1) _), ?_⟩
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Ultra.sub w.norm_z o.norm_z)
  · intro Ω A v w ha hv hw hd
    exact A.mul (h.reg ha hv hw hd) (A.pow (A.sub hw.1 (A.const _)) _)

def outer (b : Pin p) (o v : Pt P) (n i : ℕ) (w : Pt P) : K :=
  b.jet v o.z n (fun y => echo o n y w) i

def pickup (b : Pin p) (o t : Pt P) (n i : ℕ) (v : Pt P) : K :=
  b.jet t o.z n (echo o n v) i

variable {r : ℝ} {n i j : ℕ}

lemma outer_control (hE : b.FieldOK P E) (ho : Over E o) (hr : ‖b.a‖ < r)
    (hv : Over E v) (n i : ℕ) :
    Control {w | r ≤ dist w v} (2/r * b.R^n) E (b.outer o v n i) :=
  (pair_echo hE.toBaseField ho hr n).swap.jet hE hv ho.1 o.norm_z n i

lemma pickup_control (hE : b.FieldOK P E) (ho : Over E o) (hr : ‖b.a‖ < r)
    (ht : Over E t) (n i : ℕ) :
    Control {v | r ≤ dist v t} (2/r * b.R^n) E (b.pickup o t n i) :=
  (pair_echo hE.toBaseField ho hr n).jet hE ht ho.1 o.norm_z n i

lemma outer_pickup (hE : BaseField P E) (ho : Over E o) (hr : ‖b.a‖ < r)
    (hd : r ≤ dist v t) (n i j : ℕ) :
    b.jet t o.z n (b.outer o v n i) j = b.jet v o.z n (b.pickup o t n j) i :=
  ((pair_echo hE ho hr n).bi hd).jet_comm .. |>.symm

lemma center_far (hE : BaseField P E) (hr : ‖b.a‖ < r)
    (hd : r ≤ dist o t) (hi : i < n) :
    b.center o n i t = b.outer o o n i t := by
  have h := (pair_cauchy hE hr).swap
  have hd' := hd.trans_eq (dist_comm ..)
  have hs := h.small hd'
  simp only [center,outer,echo]
  rw [jet_center _ hi,coef_mul_const hs.reg, telescope hs.reg _ (g:=fun v => numerator v t),
    mul_assoc, ← pow_add,show i+1+(n-1-i)=n by omega]
  intro v hv
  have dt : r ≤ dist t v := h.stable t hd' hv
  exact (cauchy_z (dist_pos.mp ((b.pos.trans hr).trans_le dt)).symm).symm

lemma center_pickup (hE : BaseField P E) (ho : Over E o) (hr : ‖b.a‖ < r)
    (hd : r ≤ dist o t) (hi : i < n) (j : ℕ) :
    b.jet t o.z n (b.center o n i) j = b.jet o o.z n (b.pickup o t n j) i :=
  (jet_congr (fun _ hw => center_far hE hr (guard_far hr o hd hw) hi) ..).trans
    (outer_pickup hE ho hr hd n i j)

lemma pickup_zero (hE : BaseField P E) (ho : Over E o) (hr : ‖b.a‖ < r)
    (hd : r ≤ dist v o) (hj : j < n) :
    b.pickup o o n j v = 0 := by
  rw [pickup,jet_center _ hj]
  refine (coef_eq ((pair_echo hE ho hr n).small hd).reg (g:=fun _ => 0) ((D).const 0)
    (M:=2/r) (n:=n) ?_ hj).trans (coef_zero _)
  intro t
  rw [dist_zero_right,echo,norm_mul,norm_pow,ball_z,add_sub_cancel_left,norm_mul]
  have := b.pos.trans hr
  exact mul_le_mul (((pair_cauchy hE hr).small hd).ball t)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) b.lt_one.le) n)
    (by positivity) (by positivity)

lemma outer_zero (hE : BaseField P E) (ho : Over E o) (hr : ‖b.a‖ < r)
    (hd : r ≤ dist v o) (hj : j < n) (i : ℕ) :
    b.jet o o.z n (b.outer o v n i) j = 0 := by
  rw [outer_pickup hE ho hr hd]
  have hd' := hd.trans_eq (dist_comm ..)
  trans b.jet v o.z n (fun _ => 0) i
  · apply jet_congr
    intro y hy
    exact pickup_zero hE ho hr
      ((show r ≤ dist o y from guard_far hr o hd' hy).trans_eq (dist_comm ..)) hj
  · simp [jet,coef_zero]

end Pin
end Panel

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
