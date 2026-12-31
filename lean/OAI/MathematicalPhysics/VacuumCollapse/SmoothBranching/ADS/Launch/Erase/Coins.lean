module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Price coins for erasure

We will use standard-order jet estimates with one cheap budget
(polynomial losses in `d⁻¹`). For convenience, use symbolic prices
(coins) involving the following scales, with the gap provided when
setting up an estimate.

* `ch`: h
* `cr`: r0
* `cj`: √R, `cR`: R
* `cL`: r1
* `cg`: the gap (squashed width) at the point, between m and r1
  modulo the cheap budget; also `cs`: √(gap × r1)
* `cm`: m

Compare by simply rewriting monomials in terms of large ratios,
comparing exponents componentwise. This only needs certain fixed-power
separations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open scoped Ultra.Auction

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open Ultra Matrix
open scoped Real

abbrev Coin := Fin 6 → Multiplicative ℤ

def token (i : Fin 6) : Coin := fun j => .ofAdd (if j = i then 1 else 0)

def ch := (token 0)⁻¹
def cr := ch ^ 64 / token 1
def cj := cr ^ 64 / token 2
def cR := cj ^ 2
def cL := cR ^ 64 / token 3
def cs := cL / token 4
def cg := cL / token 4 ^ 2
def cm := cg / token 5
def ca := cm / cR ^ 2
def cb := cm / (cR * cL ^ 2)

-- Kept scoped; order comparisons are frequent here.

scoped instance (a b : Coin) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (∀ i, a i ≤ b i))

section

def worth (r : Fin 6 → ℝ) (c : Coin) : ℝ :=
  ∏ i, r i ^ (c i).toAdd

lemma worth_token (r : Fin 6 → ℝ) (i) : worth r (token i) = r i := by
  simp [worth, token]

variable {r : Fin 6 → ℝ} (hr : ∀ i, 0 < r i)
include hr

lemma worth_pos (c : Coin) : 0 < worth r c :=
  Finset.prod_pos fun i _ => zpow_pos (hr i) _

omit hr in
lemma worth_one : worth r 1 = 1 := by simp [worth]

lemma worth_mul (b c : Coin) : worth r (b * c) = worth r b * worth r c := by
  simp [worth, zpow_add₀ (hr _).ne', Finset.prod_mul_distrib]

omit hr in
lemma worth_inv (b : Coin) : worth r b⁻¹ = (worth r b)⁻¹ := by
  simp [worth]

lemma worth_pow (b : Coin) (k : ℕ) : worth r (b ^ k) = worth r b ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, worth_one]
  | succ k ih => rw [pow_succ, pow_succ, worth_mul hr, ih]

lemma worth_div (b c : Coin) : worth r (b / c) = worth r b / worth r c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, worth_mul hr, worth_inv]

end

variable [Request] [Design]

section
variable [Moment]

def units (g : ℝ) : Fin 6 → ℝ :=
  ![h⁻¹, h^64 / r0, r0^64 / √R, R^64 / r1, √(r1 / g), g / m]

def bill (g : ℝ) : Coin → ℝ := worth (units g)

variable {g : ℝ} (hg : 0 < g)
include hg

lemma units_pos (i) : 0 < units g i := by
  have := h_pos
  have := r0_pos
  have := r1_pos
  have := R_pos
  have := m_pos
  fin_cases i <;> simp [units] <;> positivity

lemma bill_pos (c) : 0 < bill g c := worth_pos (units_pos hg) _

omit hg in
lemma bill_token (i) : bill g (token i) = units g i := worth_token ..

omit hg in
lemma bill_one : bill g 1 = 1 := worth_one

lemma bill_mul (b c) : bill g (b * c) = bill g b * bill g c :=
  worth_mul (units_pos hg) ..

omit hg in
lemma bill_inv (b) : bill g b⁻¹ = (bill g b)⁻¹ := worth_inv ..

lemma bill_pow (b) (k : ℕ) : bill g (b ^ k) = bill g b ^ k :=
  worth_pow (units_pos hg) ..

lemma bill_div (b c) : bill g (b / c) = bill g b / bill g c :=
  worth_div (units_pos hg) ..

omit hg in
lemma bill_h : bill g ch = h := by rw [ch, bill_inv, bill_token]; exact inv_inv h

lemma bill_r : bill g cr = r0 := by
  rw [cr, bill_div hg, bill_pow hg, bill_h, bill_token]
  exact div_div_cancel₀ (pow_pos h_pos _).ne'

lemma bill_j : bill g cj = √R := by
  rw [cj, bill_div hg, bill_pow hg, bill_r hg, bill_token]
  exact div_div_cancel₀ (pow_pos r0_pos _).ne'

lemma bill_R : bill g cR = R := by
  rw [cR, bill_pow hg, bill_j hg, Real.sq_sqrt R_pos.le]

lemma bill_L : bill g cL = r1 := by
  rw [cL, bill_div hg, bill_pow hg, bill_R hg, bill_token]
  exact div_div_cancel₀ (pow_pos R_pos _).ne'

lemma bill_g : bill g cg = g := by
  rw [cg, bill_div hg, bill_L hg, bill_pow hg, bill_token]
  change r1 / √(r1 / g) ^ 2 = g
  rw [Real.sq_sqrt (div_pos r1_pos hg).le, div_div_cancel₀ r1_pos.ne']

lemma bill_m : bill g cm = m := by
  rw [cm, bill_div hg, bill_g hg, bill_token]
  exact div_div_cancel₀ hg.ne'

lemma bill_a : bill g ca = amp := by
  rw [ca, bill_div hg, bill_m hg, bill_pow hg, bill_R hg]; rfl

lemma bill_b : bill g cb = load := by
  rw [cb, bill_div hg, bill_m hg, bill_mul hg, bill_pow hg, bill_R hg, bill_L hg]; rfl

end

omit [Request] [Design] in
lemma cs_sq : cs ^ 2 = cg * cL := le_antisymm (by decide) (by decide)

variable [Scene]

def cheap : Budget := .poly 0 d⁻¹

namespace Tips
open scoped Price

attribute [scoped price_def] R amp load

@[scoped price_rule cheap]
lemma hint [Sparse] : d ≐[cheap] 1 ∧ d ^ (S 201 : ℝ) ≺[cheap] 1 :=
  Price.hint201 (by price [])

end Tips

open scoped Price Tips

lemma h_tiny [Sparse] : h ≺[cheap] 1 := by price []
lemma cheap_le [Sparse] : cheap ≤ b0 := by price []

structure Bank where
  gap : Hy ℝ
  pos : Ev (0 < gap)
  low : m ≲[cheap] gap
  high : gap ≲[cheap] r1

namespace Bank
variable (b : Bank)

def cost (c : Coin) : Hy ℝ := bill b.gap c

lemma positive (c) : Ev (0 < b.cost c) := b.pos.mono fun hg => bill_pos hg _

lemma large [Sparse] (i : Fin 6) : 1 ≲[cheap] units b.gap i := by
  fin_cases i <;> simp [units]
  · price []
  · price []
  · price []
  · price []
  · price [b.pos, b.high]
  · price [b.low]

omit [Request] [Design] [Scene] in
private lemma compare {x : Hy ℝ} {v : Budget} {a c : ℤ} (hle : a ≤ c)
    (hp : Ev (0 < x)) (hx : 1 ≲[v] x) :
    x ^ a ≲[v] x ^ c := by
  aprice [hle, hp, hx]

lemma mono [Sparse] {c d} (hle : c ≤ (d : Coin)) :
    b.cost c ≲[cheap] b.cost d := by
  unfold cost bill worth
  generalize (Finset.univ : Finset (Fin 6)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .refl _
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (compare (hle i) (b.pos.mono fun hg => units_pos hg i) (b.large i)).mul ih

lemma one : Ev (b.cost 1 = 1) := .of_forall bill_one

lemma mul (c d) : Ev (b.cost (c * d) = b.cost c * b.cost d) :=
  b.pos.mono fun hg => bill_mul hg ..

lemma inv (c) : Ev (b.cost (c⁻¹) = (b.cost c)⁻¹) := .of_forall (bill_inv _)

lemma div (c d) : Ev (b.cost (c / d) = b.cost c / b.cost d) :=
  b.pos.mono fun hg => bill_div hg ..

lemma small [Sparse] : b.cost ch ≺[cheap] 1 := by
  have e : Ev (b.cost ch = h) := .of_forall bill_h
  aprice [e, h_tiny]

end Bank

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Spot (E : Type) where
  bank : Bank
  point : Hy E

def Paid (p : Spot E) (c : Coin) (f : Hy (E → F)) : Prop :=
  AllJetAt cheap (p.bank.cost c) f p.point

omit [Request] [Design] [Scene] in
lemma bound_of_eq {b : Budget} {x y : Hy ℝ} (e : Ev (y = x)) :
    x ≲[b] y := by aprice [e]

variable {p : Spot E} {c d : Coin} {f g : Hy (E → F)}

namespace Paid

lemma jets (hf : Paid p c f) : AllJetAt cheap (p.bank.cost c) f p.point := hf

lemma up [Sparse] (hf : Paid p c f) (hle : c ≤ d := by decide) : Paid p d f :=
  hf.jets.mono (p.bank.mono hle)

lemma congr (hf : Paid p c f) (e : Ev (g =ᶠ[𝓝 p.point] f)) : Paid p c g :=
  hf.jets.congr e

lemma val (hf : Paid p c f) : ‖f p.point‖ ≲[cheap] p.bank.cost c :=
  hf.jets.val

lemma of_jets {x : Hy ℝ} (hf : AllJetAt cheap x f p.point)
    (h : x ≲[cheap] p.bank.cost c) : Paid p c f := hf.mono h

lemma one_iff : Paid p 1 f ↔ AllJetAt cheap 1 f p.point :=
  ⟨fun h => h.jets.mono (by aprice [p.bank.one]),
   fun h => h.mono (bound_of_eq p.bank.one)⟩

lemma just (hf : Paid p 1 f) : AllJetAt cheap 1 f p.point := one_iff.mp hf

lemma zero : Paid p c (fun _ => (0 : F)) := AllJetAt.zero

lemma const {x : Hy F} (hx : ‖x‖ ≲[cheap] p.bank.cost c) :
    Paid p c (fun _ => x) := AllJetAt.const hx

lemma std (x : F) : Paid p 1 (fun _ => x) :=
  one_iff.mpr (AllJetAt.const (by aprice []))

lemma id (hx : ‖p.point‖ ≲[cheap] 1) : Paid p 1 (fun x => x) :=
  one_iff.mpr (AllJetAt.id hx)

lemma neg (hf : Paid p c f) : Paid p c (fun x => -f x) := hf.jets.neg

lemma addSame (hf : Paid p c f) (hg : Paid p c g) :
    Paid p c (fun x => f x + g x) := hf.jets.add hg.jets

lemma subSame (hf : Paid p c f) (hg : Paid p c g) :
    Paid p c (fun x => f x - g x) := hf.jets.sub hg.jets

lemma add [Sparse] (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c ⊔ d) (fun x => f x + g x) :=
  (hf.up le_sup_left).addSame (hg.up le_sup_right)

lemma sub [Sparse] (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c ⊔ d) (fun x => f x - g x) :=
  (hf.up le_sup_left).subSame (hg.up le_sup_right)

lemma mul {f g : Hy (E → ℝ)} (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c * d) (fun x => f x * g x) :=
  (hf.jets.mul hg.jets).mono (bound_of_eq (p.bank.mul ..))

lemma smul {f : Hy (E → ℝ)} (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c * d) (fun x => f x • g x) :=
  (hf.jets.smul hg.jets).mono (bound_of_eq (p.bank.mul ..))

lemma scale (hf : Paid p c f) (a : ℝ) :
    Paid p c (fun x => a • f x) := one_mul c ▸ ((std a).smul hf)

lemma sq {f : Hy (E → ℝ)} (hf : Paid p c f) :
    Paid p (c ^ 2) (fun x => f x ^ 2) := by simpa only [pow_two] using hf.mul hf

lemma via (hf : Paid p c f) (L : F →L[ℝ] G) :
    Paid p c (fun x => L (f x)) := hf.jets.map L

lemma ev {f : Hy (E → F →L[ℝ] G)} (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c * d) (fun x => f x (g x)) :=
  (hf.jets.clm_apply hg.jets).mono (bound_of_eq (p.bank.mul ..))

lemma pair {g : Hy (E → G)} (hf : Paid p c f) (hg : Paid p c g) :
    Paid p c (fun x => (f x, g x)) := hf.jets.prodMk hg.jets

lemma fst {f : Hy (E → F × G)} (hf : Paid p c f) :
    Paid p c (fun x => (f x).1) := hf.jets.fst

lemma snd {f : Hy (E → F × G)} (hf : Paid p c f) :
    Paid p c (fun x => (f x).2) := hf.jets.snd

lemma deri (hf : Paid p c f) : Paid p c (fderiv ℝ f) := hf.jets.fderiv

lemma next {g : Hy (F → G)} (hf : Paid p 1 f)
    (hg : Paid ⟨p.bank, f p.point⟩ c g) :
    Paid p c (fun x => g (f x)) :=
  hf.just.comp_left hg

lemma post {g : F → G} (hf : Paid p 1 f) {y : F}
    (hs : ContDiffAt ℝ ∞ g y) (h : Near (𝓝 y) (f p.point)) :
    Paid p 1 (fun x => g (f x)) :=
  one_iff.mpr (hf.just.comp_left (AllJetAt.of_near hs h))

lemma near_zero [Sparse] (hf : Paid p c f) (hle : c ≤ ch := by decide) :
    Near (𝓝 0) (f p.point) := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  aprice [(hf.up hle).val, p.bank.small]

lemma near [Sparse] {y : F} (hf : Paid p c (fun x => f x - y))
    (hle : c ≤ ch := by decide) :
    Near (𝓝 y) (f p.point) := by
  simpa only [sub_add_cancel, zero_add] using (hf.near_zero hle).add (Near.const y)

lemma post_sub [CompleteSpace G] {Φ : F → G} {y : F}
    (hf : Paid p 1 f) (hg : Paid p 1 g) (hd : Paid p c (fun x => f x - g x))
    (hs : ContDiffAt ℝ ∞ Φ y) (hf' : Near (𝓝 y) (f p.point)) (hg' : Near (𝓝 y) (g p.point)) :
    Paid p c (fun x => Φ (f x) - Φ (g x)) :=
  hd.jets.comp_sub_of_near hf.just hg.just hs hf' hg'

lemma post_center [CompleteSpace G] {Φ : F → G} {y : F}
    (hf : Paid p 1 f) (hd : Paid p c (fun x => f x - y))
    (hs : ContDiffAt ℝ ∞ Φ y) (hf' : Near (𝓝 y) (f p.point)) :
    Paid p c (fun x => Φ (f x) - Φ y) :=
  hf.post_sub (std y) hd hs hf' (.const _)

variable {J : Type} [Fintype J]

lemma sum {f : Hy (J → E → F)} (h : ∀ j, Paid p c (f j)) :
    Paid p c (fun x => ∑ j, f j x) :=
  AllJetAt.sum fun j _ => h j

lemma pi {f : Hy (E → J → F)} (h : ∀ j, Paid p c (fun x => f x j)) :
    Paid p c f := AllJetAt.pi h

lemma idx {f : Hy (E → J → F)} (h : Paid p c f) (j : J) :
    Paid p c (fun x => f x j) := h.jets.apply j

lemma dot {f g : Hy (E → J → ℝ)} (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c * d) (fun x => f x ⬝ᵥ g x) :=
  sum fun j => (hf.idx j).mul (hg.idx j)

lemma mat {f : Hy (E → Matrix J J ℝ)} (h : ∀ i j, Paid p c (fun x => f x i j)) :
    Paid p c f := pi (f := fun x i => f x i) fun i => pi (h i)

lemma rows {f : Hy (E → Matrix J J ℝ)} (h : Paid p c f) :
    Paid p c (fun x i => f x i) := h

lemma trans {f : Hy (E → Matrix J J ℝ)} (h : Paid p c f) :
    Paid p c (fun x => (f x)ᵀ) := mat fun i j => (h.rows.idx j).idx i

lemma mv {f : Hy (E → Matrix J J ℝ)} {g : Hy (E → J → ℝ)} (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c * d) (fun x => f x *ᵥ g x) :=
  pi fun i => (hf.rows.idx i).dot hg

lemma dyad {f g : Hy (E → J → ℝ)} (hf : Paid p c f) (hg : Paid p d g) :
    Paid p (c * d) (fun x => vecMulVec (f x) (g x)) :=
  mat fun i j => (hf.idx i).mul (hg.idx j)

lemma exp {f : Hy (E → ℝ)} (hf : Paid p 1 f)
    (he : Real.exp (f p.point) ≲[cheap] p.bank.cost c) :
    Paid p c (fun x => Real.exp (f x)) :=
  of_jets (fun k => JPrice.exp (hf.just k) (.refl _)) he

lemma real_val {f : Hy (E → ℝ)} (hf : Paid p c f) :
    f p.point ≲[cheap] p.bank.cost c := by aprice [hf.val]

end Paid

structure Exact (p : Spot E) (c : Coin) (f : Hy (E → ℝ)) : Prop where
  paid : Paid p c f
  le : p.bank.cost c ≲[cheap] f p.point

namespace Exact
variable {f g : Hy (E → ℝ)}

lemma size (h : Exact p c f) : f p.point ≐[cheap] p.bank.cost c :=
  ⟨h.paid.real_val, h.le⟩

lemma ne (h : Exact p c f) : Ev (f p.point ≠ 0) :=
  h.le.nz ((p.bank.positive c).mono fun hp => hp.ne')

lemma congr (h : Exact p c f) (e : Ev (g =ᶠ[𝓝 p.point] f)) : Exact p c g :=
  ⟨h.paid.congr e, h.le.trans (bound_of_eq (e.mono fun he => he.self_of_nhds))⟩

lemma mul (hf : Exact p c f) (hg : Exact p d g) :
    Exact p (c * d) (fun x => f x * g x) :=
  ⟨hf.paid.mul hg.paid, by aprice [p.bank.mul c d, hf.le, hg.le]⟩

lemma inv (hf : Exact p c f) : Exact p c⁻¹ (fun x => (f x)⁻¹) :=
  ⟨Paid.of_jets (fun k => JPrice.inv (hf.paid.jets k) ⟨hf.ne, hf.le⟩)
    (bound_of_eq (p.bank.inv c)), by aprice [p.bank.inv c, hf.size]⟩

lemma div (hf : Exact p c f) (hg : Exact p d g) :
    Exact p (c / d) (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]; exact hf.mul hg.inv

lemma sqrt (hf : Exact p (c*c) f) (hp : Ev (0 < f p.point)) :
    Exact p c (fun x => √(f x)) :=
  ⟨Paid.of_jets (fun k => JPrice.sqrt (hf.paid.jets k) ⟨hp, hf.le⟩)
    (by aprice [p.bank.mul c c]), by aprice [p.bank.mul c c, hf.size, hp]⟩

lemma fix (a : ℝ) (ha : a ≠ 0) : Exact p 1 (fun _ => a) :=
  ⟨Paid.std _, by aprice [ha, p.bank.one]⟩

lemma constant {a : Hy ℝ} (he : Ev (p.bank.cost c = a)) :
    Exact p c (fun _ => a) :=
  ⟨Paid.const (by aprice [he]), by aprice [he]⟩

end Exact

lemma Paid.div {f g : Hy (E → ℝ)} (hf : Paid p c f) (hg : Exact p d g) :
    Paid p (c / d) (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]; exact hf.mul hg.inv.paid

namespace Bank
variable (b : Bank)

lemma cost_h : Ev (b.cost ch = h) := .of_forall bill_h

lemma cost_r : Ev (b.cost cr = r0) := b.pos.mono bill_r

lemma cost_j : Ev (b.cost cj = √R) := b.pos.mono bill_j

lemma cost_R : Ev (b.cost cR = R) := b.pos.mono bill_R

lemma cost_L : Ev (b.cost cL = r1) := b.pos.mono bill_L

lemma cost_g : Ev (b.cost cg = b.gap) := b.pos.mono bill_g

lemma cost_m : Ev (b.cost cm = m) := b.pos.mono bill_m

lemma cost_a : Ev (b.cost ca = amp) := b.pos.mono bill_a

lemma cost_b : Ev (b.cost cb = load) := b.pos.mono bill_b

end Bank

namespace Spot
variable (p : Spot E)

lemma ex_h : Exact p ch (fun _ => h) := Exact.constant p.bank.cost_h

lemma ex_r : Exact p cr (fun _ => r0) := Exact.constant p.bank.cost_r

lemma ex_j : Exact p cj (fun _ => √R) := Exact.constant p.bank.cost_j

lemma ex_R : Exact p cR (fun _ => R) := Exact.constant p.bank.cost_R

lemma ex_L : Exact p cL (fun _ => r1) := Exact.constant p.bank.cost_L

lemma ex_g : Exact p cg (fun _ => p.bank.gap) := Exact.constant p.bank.cost_g

lemma ex_m : Exact p cm (fun _ => m) := Exact.constant p.bank.cost_m

lemma ex_a : Exact p ca (fun _ => amp) := Exact.constant p.bank.cost_a

lemma ex_b : Exact p cb (fun _ => load) := Exact.constant p.bank.cost_b

end Spot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
