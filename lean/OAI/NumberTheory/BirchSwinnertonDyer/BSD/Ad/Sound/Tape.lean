module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Env

/-!
# Tape slots

Finite families of modes with positive limiting length. Throughout,
a *tape* means a `Slot` with both `Live` (nonempty everywhere) and
`Span` (macroscopic with finite extent). It is convenient to split the
predicates as the former does not depend on `e`.

Also:
* labels and runs of modes `tag`, `Run`, default run `atWidth`.
* fresh slot allowing any short default run to embed as a tensor factor.
* subexponential size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open Filter H.Row Mat
open scoped Topology

/-- The width if it exists. -/
def width (e : Env) (P : Slot) :=
  limUnder (e.u : Filter ℕ) (fun n => e.lam n * P.dim n)

/-- Slot has a positive limiting width. -/
class Span (e : Env) (P : Slot) : Prop where
  limit : Tendsto (fun n => e.lam n * P.dim n) e.u (𝓝 (width e P))
  pos : 0 < width e P

variable {e : Env} {P Q A : Slot}

theorem width_eq {r : ℝ}
    (h : Tendsto (fun n => e.lam n * P.dim n) e.u (𝓝 r)) :
    width e P = r :=
  h.limUnder_eq

theorem span_mk {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => e.lam n * P.dim n) e.u (𝓝 r)) :
    Span e P := by
  constructor <;> rw [width_eq h] <;> assumption

theorem width_lim (e : Env) (P : Slot) [Span e P] :
    Tendsto (fun n => e.lam n * P.dim n) e.u (𝓝 (width e P)) := Span.limit

theorem width_pos (e : Env) (P : Slot) [Span e P] : 0 < width e P := Span.pos

section
variable [Span e P] [Span e Q]

theorem width_ratio :
    Tendsto (fun n => P.dim n / Q.dim n) e.u (𝓝 (width e P / width e Q)) := by
  apply ((width_lim e P).div (width_lim e Q) Span.pos.ne').congr
  intro n
  exact mul_div_mul_left _ _ (e.pos n).ne'

theorem fits [Live Q] : e.Fits Q.own P := by
  refine Place.fits_iff.mpr ⟨width e P / width e Q + 1, ?_⟩
  exact (width_ratio.eventually (ge_mem_nhds (lt_add_one (width e P / width e Q)))).mono
    fun n => (div_le_iff₀ (Q.dim_pos n)).mp

theorem peers [Live P] [Live Q] : e.Peers P Q :=
  ⟨fits,fits⟩

theorem cell_peers [Live P] [Live Q] [Live A] : e.Peers (P*A) (Q*A) :=
  peers.mul .refl

theorem cell_ratio [Live P] [Live Q] [Live A] :
    width e Q * e.ratio (P*A) (Q*A) = width e P := by
  rw [mul_comm]
  apply (eq_div_iff Span.pos.ne').mp
  apply tendsto_nhds_unique cell_peers.tendsto
  refine width_ratio.congr (fun n => ?_)
  simp only [Shape.dim_mul, Pi.mul_apply, mul_div_mul_right _ _ (A.dim_pos n).ne']

theorem limit_add :
    Tendsto (fun n => e.lam n * (P+Q).dim n) e.u (𝓝 (width e P + width e Q)) := by
  simp only [Shape.dim_add, Pi.add_apply,mul_add]
  exact Span.limit.add Span.limit

instance : Span e (P + Q) :=
  span_mk (add_pos Span.pos Span.pos) limit_add

@[simp] theorem width_add : width e (P+Q) = width e P + width e Q :=
  width_eq limit_add

end

/-- Tagging. -/
abbrev tag (ι : Type) [Fintype ι] : Slot := Shape.const ι

section
variable {ι : Type} [Fintype ι] [Span e P]

theorem limit_tag_mul :
    Tendsto (fun n => e.lam n * (tag ι * P).dim n) e.u (𝓝 (Fintype.card ι * width e P)) := by
  refine (Span.limit.const_mul _).congr (fun n => ?_)
  rw [Shape.dim_mul, Pi.mul_apply, mul_left_comm]; rfl

@[simp] theorem width_tag_mul : width e (tag ι * P) = Fintype.card ι * width e P :=
  width_eq limit_tag_mul

instance [Nonempty ι] : Span e (tag ι * P) :=
  span_mk (mul_pos (show (0:ℝ) < Fintype.card ι from Nat.cast_pos.mpr Fintype.card_pos) Span.pos) limit_tag_mul

scoped instance [Nonempty ι] : Live (tag ι) :=
  ⟨fun _ => ‹Nonempty ι›⟩

end

theorem dim_pays [Span e P] : e.Pays P.dim 0 := by
  intro r hr
  have z : Tendsto (fun n => e.lam n * (e.lam n * P.dim n)) e.u (𝓝 0) := by
    simpa using e.tendsto.mul (width_lim e P)
  have h : 0 < r^2 / 2 := by positivity
  filter_upwards [z.eventually (ge_mem_nhds h)] with n hn
  have pn := e.pos n
  have : P.dim n ≤ (r / e.lam n)^2 / 2 := by
    rw [div_pow,div_right_comm,le_div_iff₀' (by positivity),sq (e.lam n),mul_assoc]
    exact hn
  exact this.trans ((le_add_of_nonneg_left (by positivity)).trans
    (Real.quadratic_le_exp_of_nonneg (by positivity)))

/-- A run of modes. -/
structure Run (e : Env) where
  len : ℕ → ℕ
  pos (n) : 0 < len n
  span : Span e (Shape.of fun n => Fin (len n))

instance : CoeFun (Run e) (fun _ => ℕ → ℕ) := ⟨Run.len⟩

namespace Run
variable (L M : Run e)

abbrev slot : Slot := Shape.of fun n => Fin (L n)

instance : Span e L.slot := L.span
instance inst_live : Live L.slot := ⟨fun n => ⟨⟨0,L.pos n⟩⟩⟩

@[simp] theorem card (n) : L.slot.card n = L n := Fintype.card_fin _
@[simp] theorem dim (n) : L.slot.dim n = L n := congrArg _ (L.card n)

abbrev w := width e L.slot

theorem wp : 0 < L.w := Span.pos

theorem limit : Tendsto (fun n => e.lam n * L n) e.u (𝓝 L.w) := by
  simpa using width_lim e L.slot

theorem tendsto : Tendsto L.len e.u atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  have h := L.wp
  have low : Tendsto (fun n => e.lam n * b) e.u (𝓝 0) := by simpa using e.tendsto.mul_const (b:ℝ)
  filter_upwards [low.eventually_lt L.limit h] with i hi
  exact_mod_cast ((mul_lt_mul_iff_right₀ (e.pos i)).mp hi).le

theorem eventual_lt (h : L.w < M.w) :
    ∀ᶠ n in e.u, L n < M n := by
  filter_upwards [L.limit.eventually_lt M.limit h] with n hn
  exact_mod_cast ((mul_lt_mul_iff_right₀ (e.pos n)).mp hn)

def bySize (f : ℕ → ℕ) (pos : ∀ n, 0 < f n) {w : ℝ} (wp : 0 < w)
    (h : Tendsto (fun n => e.lam n * f n) e.u (𝓝 w)) : Run e where
  len := f
  pos := pos
  span := span_mk wp (by
    have this (n) : ((Shape.of fun n => Fin (f n)) : Slot).dim n = f n :=
      congrArg _ (Fintype.card_fin _)
    simpa only [this] using h)

theorem bySize_w (f : ℕ → ℕ) (pos : ∀ n, 0 < f n) {w : ℝ} (wp : 0 < w)
    (h : Tendsto (fun n => e.lam n * f n) e.u (𝓝 w)) :
    (bySize f pos wp h).w = w :=
  tendsto_nhds_unique (bySize f pos wp h).limit h

instance : Add (Run e) := ⟨fun L M => bySize (fun n => L n + M n)
  (fun n => add_pos (L.pos n) (M.pos n)) (add_pos L.wp M.wp)
  (by simp only [Nat.cast_add, mul_add]; exact L.limit.add M.limit)⟩

@[simp] theorem add_len (n) : (L + M) n = L n + M n := rfl
@[simp] theorem add_w : (L + M).w = L.w + M.w := by
  apply tendsto_nhds_unique (L+M).limit
  simp only [add_len,Nat.cast_add, mul_add]
  exact L.limit.add M.limit

def double : Run e :=
  bySize (fun n => 2 * L n) (fun n => by have := L.pos n; omega) (add_pos L.wp L.wp)
    (by simp only [two_mul, Nat.cast_add, mul_add]; exact L.limit.add L.limit)

@[simp] theorem double_len (n) : L.double n = 2 * L n := rfl

@[simp] theorem double_w : L.double.w = 2 * L.w := by
  apply tendsto_nhds_unique L.double.limit
  simp only [double_len,two_mul,Nat.cast_add, mul_add]
  exact L.limit.add L.limit

end Run

/-- The default run of a given width. -/
def atWidth (e : Env) {t : ℝ} (h : 0 < t) : Run e :=
  Run.bySize (fun n => ⌈t / e.lam n⌉₊) (fun n => Nat.ceil_pos.mpr (div_pos h (e.pos n))) h (by
    have hi : Tendsto (fun n => t + e.lam n) e.u (𝓝 t) := by
      simpa using e.tendsto.const_add t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi ?_ ?_
    · exact fun n => (div_le_iff₀' (e.pos n)).mp (Nat.le_ceil _)
    · intro n
      have pn := e.pos n
      rw [← le_div_iff₀' pn, add_div, div_self pn.ne']
      exact (Nat.ceil_lt_add_one (by positivity)).le)

@[simp] theorem atWidth_w (e : Env) {t : ℝ} (h : 0 < t) : (atWidth e h).w = t :=
  Run.bySize_w ..

/-- Slot wide enough to allow any short default run. -/
def studio (e : Env) : Slot :=
  Shape.of fun n => Fin (atWidth e zero_lt_one n).factorial

theorem card_studio (e n) : (studio e).card n = (atWidth e zero_lt_one n).factorial :=
  Fintype.card_fin _

instance : Live (studio e) :=
  live_iff.mpr fun _ => by rw [card_studio]; exact Nat.factorial_pos _

theorem studio_factor (e : Env) {t : ℝ} (h : 0 < t) (ht : t ≤ 1) :
    ∃ A : Slot, Live A ∧ Nonempty (Reindex (A * (atWidth e h).slot) (studio e)) := by
  let L := atWidth e h
  let A : Slot := Shape.of fun n => Fin ((studio e).card n / L n)
  have card (n) : A.card n * L.slot.card n = (studio e).card n := by
    rw [show A.card n = _ from Fintype.card_fin _, L.card]
    refine Nat.div_mul_cancel ?_
    rw [card_studio]
    exact Nat.dvd_factorial (L.pos n) (Nat.ceil_mono
      (div_le_div_of_nonneg_right ht (e.pos n).le))
  refine ⟨A, live_iff.mpr (fun n => ?_), ⟨fun n => Fintype.equivOfCardEq ?_⟩⟩
  · have := Live.pos (A:=studio e) n
    rw [← card n] at this
    exact Nat.pos_of_mul_pos_right this
  · exact (Shape.card_mul _ _ _).trans (card n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
