module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWindow

/-!
# Ratio widths

In the hard band the centered width is proportional to one plus
normal distance (see ADS jbelt). This width condition is useful
even for fields without bounded support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Zoom] {p : Plane} {N : ℝ}

/-- Hard scale width on a working interval `Price (-N) (x^2)`, after
centering at `y`. Constrains the field in that region but places no
restrictions on the label, support, or field on the rest of space. -/
def Ratio {A : Type} [Arcs A] (p : Plane) (N : ℝ) (y : K) (f : K4 → A) : Prop :=
  ∀ x s, Price (-N) (x^2) →
    Hol (onSlice (p.centered y f)) (ratioDisc N x ×ˢ disc N s)

/-! ## Ratio discs -/

namespace Roc
variable {q x t : K} {a b : ℝ}

theorem weight_low (x : K) : Low 0 (1+|x|) :=
  ExactPrice.one.low.of_abs_le (by
    rw [abs_one, abs_of_pos (by positivity)]
    exact le_add_of_nonneg_right (abs_nonneg _))

theorem weight_price (ha : a ≤ 0) (hx : Price a x) : Price a (1+|x|) :=
  ((Price.one).mono ha).add hx.abs

theorem price_of_weight (hx : Price a (1+|x|)) : Price a x :=
  hx.of_abs_le (by rw [abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x))]
                   exact le_add_of_nonneg_left zero_le_one)

theorem ratioDisc_sub_disc (hx : Price a (1+|x|)) :
    ratioDisc N x ⊆ disc (N+a) x := by
  intro t h
  change High N ((t-x)/(1+|x|)) at h
  simpa only [div_mul_cancel₀ _ (weight_low x).ne_zero, mem_disc] using h.mul_price hx

theorem disc_sub_ratioDisc (hx : Low a (1+|x|)) :
    disc (N+a) x ⊆ ratioDisc N x := by
  intro t h
  simpa only [ratioDisc, mem_ofPred_eq, add_sub_cancel_right] using (mem_disc.mp h).div hx

theorem disc_in_ratioDisc : disc N x ⊆ ratioDisc N x := by
  simpa only [add_zero] using disc_sub_ratioDisc (N := N) (weight_low x)

theorem ratioDisc_eq (hx : ExactPrice a (1+|x|)) :
    ratioDisc N x = disc (N+a) x :=
  (ratioDisc_sub_disc hx.price).antisymm (disc_sub_ratioDisc hx.low)

theorem ratioDisc_eq_small (hx : Price 0 x) :
    ratioDisc N x = disc N x := by
  rw [ratioDisc_eq ⟨weight_price le_rfl hx,weight_low x⟩, add_zero]

theorem same_weight (hx : ExactPrice a (1+|x|))
    (ht : Price 0 (t-x) ∨ High a (t-x)) :
    ExactPrice a (1+|t|) := by
  have ha := hx.price.le (weight_low x)
  rcases ha.eq_or_lt with e|e
  · subst a
    refine ⟨weight_price le_rfl ?_,weight_low _⟩
    rw [← sub_add_cancel t x]
    exact (ht.elim id High.price).add (price_of_weight hx.price)
  · have h := ht.elim (fun h => h.high e) id
    rw [show 1+|t| = 1+|x| + (|t|-|x|) by abel]
    exact hx.add (h.of_abs_le (abs_abs_sub_abs_le_abs_sub t x))

theorem zone_iff_ratio (hn : 0 ≤ N) (hq : Price (-N) q) (ht : t ∈ ratioDisc N x) :
    t ∈ zone N q ↔ x ∈ zone N q := by
  by_cases h : q = 0
  · simp [zone,h]
  obtain ⟨b,hb⟩ := exists_exact h
  have h₀ : (-N-b)/2 ≤ 0 := by linarith only [hq.le hb.low]
  obtain ⟨a,hx⟩ := exists_exact (weight_low x).ne_zero
  rw [ratioDisc_eq hx, mem_disc] at ht
  have ht := same_weight hx (.inr (ht.mono (by linarith only [hn])))
  rw [zone_mem hb, zone_mem hb]
  exact ⟨fun h => price_of_weight (hx.price.mono ((weight_price h₀ h).le ht.low)),
    fun h => price_of_weight (ht.price.mono ((weight_price h₀ h).le hx.low))⟩

theorem work_of_zone (hq : Low 0 q) (hx : x ∈ zone N q) : Price (-N) (x^2) := by
  change Price _ (q*x^2) at hx
  simpa only [inv_mul_cancel_left₀ hq.ne_zero, neg_zero, zero_add] using hq.inv.mul hx

theorem work_zone : x ∈ zone N 1 ↔ Price (-N) (x^2) := by simp [zone]

theorem work_iff : Price (-N) (x^2) ↔ Price (-N/2) x := by
  rw [← work_zone, zone_mem ExactPrice.one, sub_zero]

theorem work_disc (hn : 0 ≤ N) (hx : Price (-N) (x^2)) :
    ratioDisc N x ⊆ disc (N/2) x :=
  (ratioDisc_sub_disc (weight_price (by linarith only [hn]) (work_iff.mp hx))).trans
    (disc_anti (by linarith only))

end Roc

variable {A B S T : Type} [Arcs A] {l : Label} {y : K} {f g : K4 → A}

/-! ## Algebra -/

namespace Ratio

variable [Arcs B]

theorem const (c : A) : Ratio p N y (fun _ => c) := fun _ _ _ => .const _

theorem zero [Zero A] : Ratio p N y (0 : K4 → A) := const 0

theorem pair {g : K4 → B} (hf : Ratio p N y f) (hg : Ratio p N y g) :
    Ratio p N y (fun X => (f X, g X)) :=
  fun x s h => (hf x s h).pair (hg x s h)

theorem post (hf : Ratio p N y f) {g : A → B} (hg : Hol g univ) :
    Ratio p N y (fun X => g (f X)) :=
  fun x s h => hg.comp_univ (hf x s h)

section
variable {ι : Type} {E : ι → Type} [∀ i, Arcs (E i)] {f : K4 → ∀ i, E i}

theorem apply (hf : Ratio p N y f) (i) : Ratio p N y (fun X => f X i) :=
  fun x s h => (hf x s h).apply i

theorem pi (hf : ∀ i, Ratio p N y (fun X => f X i)) : Ratio p N y f :=
  fun x s h => hol_pi_iff.mpr fun i => hf i x s h

end

section
variable {m n : Type} {f : K4 → Matrix m n A}

theorem entry (hf : Ratio p N y f) (i j) : Ratio p N y (fun X => f X i j) :=
  (apply (f := fun X i j => f X i j) hf i).apply j

theorem matrix (hf : ∀ i j, Ratio p N y (fun X => f X i j)) : Ratio p N y f :=
  pi fun i => pi (hf i)

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem add (hf : Ratio p N y f) (hg : Ratio p N y g) :
    Ratio p N y (fun X => f X + g X) :=
  fun x s h => (hf x s h).add (hg x s h)

theorem neg (hf : Ratio p N y f) : Ratio p N y (fun X => -f X) :=
  fun x s h => (hf x s h).neg

theorem sub (hf : Ratio p N y f) (hg : Ratio p N y g) :
    Ratio p N y (fun X => f X - g X) :=
  fun x s h => (hf x s h).sub (hg x s h)

theorem sum {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (hf : ∀ i ∈ s, Ratio p N y (fun X => f X i)) :
    Ratio p N y (fun X => ∑ i ∈ s, f X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

theorem linear [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    (hf : Ratio p N y f) (L : A →ₗ[K] B) :
    Ratio p N y (fun X => L (f X)) :=
  fun x s h => (hf x s h).linear L

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]

theorem smul [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    {g : K4 → B} (hf : Ratio p N y f) (hg : Ratio p N y g) :
    Ratio p N y (fun X => f X • g X) :=
  fun x s h => (hf x s h).smul' (hg x s h)

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul (hf : Ratio p N y f) (hg : Ratio p N y g) :
    Ratio p N y (fun X => f X * g X) :=
  hf.smul hg

theorem pow (hf : Ratio p N y f) (n : ℕ) :
    Ratio p N y (fun X => f X ^ n) :=
  fun x s h => (hf x s h).pow n

end

theorem ofK {f : K4 → K} (hf : Ratio p N y f) :
    Ratio p N y (fun X => (f X : KC)) :=
  hf.linear (Algebra.linearMap K KC)

open scoped ComplexConjugate in
theorem conjKC {f : K4 → KC} (hf : Ratio p N y f) :
    Ratio p N y (fun X => conj (f X)) :=
  hf.linear (starLinearEquiv K).toLinearMap

theorem bar {f : MF} (hf : Ratio p N y f) : Ratio p N y (bar f) :=
  matrix fun i j => (hf.entry i j).conjKC

end Ratio

theorem Invoice.Coeff.ratio {d n} {f : Base KC → KC}
    (hf : Coeff d n f) {g : K4 → Base KC} (hg : Ratio p N y g) :
    Ratio p N y (fun X => f (g X)) :=
  hg.post hf.hol

/-! ## Recovering the full width condition -/

theorem Within.hol_ratioDisc {q : K} [Zero A] (hs : Within N q f)
    (hn : 0 ≤ N) (hq : Price (-N) q)
    (h : ∀ x s, x ∈ Roc.zone N q →
      Hol (onSlice f) (ratioDisc N x ×ˢ disc N s)) (x s) :
    Hol (onSlice f) (ratioDisc N x ×ˢ disc N s) := by
  by_cases hx : x ∈ Roc.zone N q
  · exact h x s hx
  · exact (Hol.const 0).congr fun _ ht =>
      (hs.eq_zero (mt (Roc.zone_iff_ratio hn hq ht.1).mp hx)).symm

theorem Ratio.hol_full [Zero A] {q : K} (h : Ratio p N y f)
    (hn : 0 ≤ N) (hq : Price (-N) q) (hl : Low 0 q)
    (hs : Within N q (p.centered y f)) (x s) :
    Hol (onSlice (p.centered y f)) (ratioDisc N x ×ˢ disc N s) :=
  hs.hol_ratioDisc hn hq (fun _ _ hx => h _ _ (Roc.work_of_zone hl hx)) x s

namespace Hard
variable [Reps A S]

section
variable [Zero A] [SMul KC A]

theorem ratio (h : Hard p N l f) : Ratio p N l.pitch f :=
  fun x s _ => h.hol x s

theorem of_ratio (hn : 0 ≤ N) (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (hf : Profile l f) (hs : Within N l.q (p.centered l.pitch f))
    (hh : Ratio p N l.pitch f) :
    Hard p N l f :=
  ⟨hf,hs,hh.hol_full hn hq hl hs⟩

end

end Hard

theorem Ratio.of_hol (hn : 0 ≤ N)
    (h : ∀ x s, Price (-N) (x^2) →
      Hol (onSlice (p.centered y f)) (disc (N/2) x ×ˢ disc N s)) :
    Ratio p N y f :=
  fun x s hx => (h x s hx).mono (prod_mono (Roc.work_disc hn hx) Subset.rfl)

theorem Ratio.of_sleeve [Reps A S] (hn : 0 ≤ N)
    (h : Sleeve (N/2) N (p.centered y f)) :
    Ratio p N y f :=
  of_hol hn fun x s _ => h.hol x s

/-! ## Top charge

At top charge the ratio and energy width conditions coincide (near
the support).
-/

namespace Roc

theorem top_zone {x q : K} (hq : ExactPrice (-N) q) :
    x ∈ zone N q ↔ Price 0 x := by
  rw [zone_mem hq, sub_self, zero_div]

theorem top_width {x q : K} (hq : ExactPrice (-N) q) :
    width N q x = disc N x := by
  rw [width_eq hq, show (N - -N) / 2 = N by ring]

end Roc

namespace Within
variable {q : K} [Zero A]

theorem hol_top (hs : Within N q f) (hn : 0 ≤ N) (hq : ExactPrice (-N) q)
    (h : ∀ x s, Price 0 x → Hol (onSlice f) (disc N x ×ˢ disc N s)) (x s) :
    Hol (onSlice f) (ratioDisc N x ×ˢ disc N s) :=
  hs.hol_ratioDisc hn hq.price (fun x s hx =>
    let hx' := (Roc.top_zone hq).mp hx
    Roc.ratioDisc_eq_small hx' ▸ h x s hx') x s

end Within

theorem hol_wide_top {q x s : K} (hq : ExactPrice (-N) q)
    (h : Hol (onSlice f) (ratioDisc N x ×ˢ disc N s)) :
    Hol (onSlice f) (Roc.width N q x ×ˢ disc N s) := by
  rw [Roc.top_width hq]
  exact h.mono (prod_mono Roc.disc_in_ratioDisc Subset.rfl)

/-! ## Plaited fields -/

/-- Width for products and linear equations at a common site.

No assumptions that the label is hard, or even has nonzero
charge; at zero charge the support requirement is automatic. Can
use for subexpressions of a larger calculation, without having to
return to hard bands (or even proving bounded support) at every
step of that calculation. -/
structure Plait (p : Plane) (N : ℝ) (y : K)
    {A S : Type} [Arcs A] [Reps A S] [Zero A] [SMul KC A]
    (l : Label) (f : K4 → A) : Prop where
  reg : Reg f
  flo : Flo l f
  within : Within N l.q (p.centered y f)
  ratio : Ratio p N y f

variable [Reps A S] {l' : Label}

theorem Hard.plait_pitch [Zero A] [SMul KC A] (hf : Hard p N l f) :
    Plait p N l.pitch l f :=
  ⟨hf.reg,hf.flo,hf.within,hf.ratio⟩

namespace Plait

section
variable [Zero A] [SMul KC A]

theorem cong (hf : Plait p N y l f) (e : ∀ X, f X = g X) :
    Plait p N y l g :=
  funext e ▸ hf

theorem syn (hf : Plait p N y l f) (e : l.Syn l') : Plait p N y l' f :=
  ⟨hf.reg, hf.flo.syn e, e.q ▸ hf.within, hf.ratio⟩

theorem of_no_charge (hq : l.q = 0) (hr : Reg f) (hf : Flo l f)
    (hw : Ratio p N y f) :
    Plait p N y l f :=
  ⟨hr,hf,fun _ _ => by simp [hq],hw⟩

end

section
variable [Zero A] [MulAction KC A]

theorem of_still (hf : Still f) (hr : Reg f) (hw : Ratio p N y f) :
    Plait p N y 0 f :=
  of_no_charge rfl hr hf.flo hw

theorem const (c : A) : Plait p N y 0 (fun _ => c) :=
  of_still (.const _) (.const _) (.const _)

end

section
variable {ι : Type} {E D : ι → Type}
         [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         [∀ i, Zero (E i)] [∀ i, SMul KC (E i)] {u : K4 → ∀ i, E i}

theorem apply (h : Plait p N y l u) (i) : Plait p N y l (fun X => u X i) :=
  ⟨h.reg.apply i,h.flo.apply i,h.within.apply i,h.ratio.apply i⟩

theorem pi [Finite ι] (h : ∀ i, Plait p N y l (fun X => u X i)) : Plait p N y l u :=
  ⟨.pi fun i => (h i).reg, .pi fun i => (h i).flo,
   .pi fun i => (h i).within, .pi fun i => (h i).ratio⟩

end

section
variable [Zero A] [SMul KC A] {m n : Type} {u : K4 → Matrix m n A}

theorem entry (h : Plait p N y l u) (i j) : Plait p N y l (fun X => u X i j) :=
  (apply (u := fun X i j => u X i j) h i).apply j

theorem matrix [Finite m] [Finite n] (h : ∀ i j, Plait p N y l (fun X => u X i j)) :
    Plait p N y l u :=
  pi fun i => pi (h i)

end

section
variable [AddCommGroup A] [Module KC A]

theorem zero : Plait p N y l (0 : K4 → A) :=
  ⟨.zero,.zero,.zero,.zero⟩

variable [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add (hf : Plait p N y l f) (hg : Plait p N y l g) :
    Plait p N y l (fun X => f X + g X) :=
  ⟨hf.reg.add hg.reg, hf.flo.add hg.flo, hf.within.add hg.within, hf.ratio.add hg.ratio⟩

theorem neg (hf : Plait p N y l f) : Plait p N y l (fun X => -f X) :=
  ⟨hf.reg.neg, hf.flo.neg, hf.within.neg, hf.ratio.neg⟩

theorem sub (hf : Plait p N y l f) (hg : Plait p N y l g) :
    Plait p N y l (fun X => f X - g X) :=
  (hf.add hg.neg).cong fun _ => (sub_eq_add_neg _ _).symm

theorem sum {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (hf : ∀ i ∈ s, Plait p N y l (fun X => f X i)) :
    Plait p N y l (fun X => ∑ i ∈ s, f X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

theorem linear [Arcs B] [Reps B T] [AddCommGroup B] [Module KC B]
    [Module K B] [Prices B] [Cart B] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    [IsScalarTower K KC A] [IsScalarTower K KC B]
    (hf : Plait p N y l f) (L : A →ₗ[KC] B) :
    Plait p N y l (fun X => L (f X)) :=
  ⟨hf.reg.linear (L.restrictScalars K), hf.flo.linear L,
    hf.within.mono (fun _ e => (congrArg L e).trans (map_zero L)),
    hf.ratio.linear (L.restrictScalars K)⟩

theorem const_smul [IsScalarTower K KC A] {R : Type*} [Monoid R]
    [DistribMulAction R A] [SMulCommClass KC R A]
    (hf : Plait p N y l f) (c : R) :
    Plait p N y l (fun X => c • f X) :=
  hf.linear (c • LinearMap.id)

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem smul [SMul KC A] [Arcs B] [Reps B T]
    [AddCommGroup B] [Module K B] [Prices B] [Cart B] [MulAction KC B]
    [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    [Module A B] [IsScalarTower K A B] [IsScalarTower KC A B]
    [SMulCommClass K A B] [SMulCommClass KC A B]
    {g : K4 → B} (hf : Plait p N y l f) (hg : Plait p N y l' g) :
    Plait p N y (l+l') (fun X => f X • g X) := by
  refine ⟨hf.reg.smul hg.reg, hf.flo.smul hg.flo, fun X h => ?_, hf.ratio.smul hg.ratio⟩
  change p.centered y f X • p.centered y g X ≠ 0 at h
  change Price (-N) ((l.q+l'.q) * _)
  rw [add_mul]
  refine (hf.within X (fun e => h ?_)).add (hg.within X (fun e => h ?_))
  · rw [e,zero_smul]
  · rw [e,smul_zero]

variable [Module KC A] [IsScalarTower K A A] [IsScalarTower KC A A]
         [SMulCommClass K A A] [SMulCommClass KC A A]

theorem mul (hf : Plait p N y l f) (hg : Plait p N y l' g) :
    Plait p N y (l+l') (fun X => f X * g X) :=
  hf.smul hg

theorem mul_left (hf : Plait p N y 0 f) (hg : Plait p N y l g) :
    Plait p N y l (fun X => f X * g X) :=
  zero_add l ▸ hf.mul hg

theorem mul_right (hf : Plait p N y l f) (hg : Plait p N y 0 g) :
    Plait p N y l (fun X => f X * g X) :=
  add_zero l ▸ hf.mul hg

theorem matMul {m n k : Type} [Fintype k] [Finite m] [Finite n]
    {f : K4 → Matrix m k A} {g : K4 → Matrix k n A}
    (hf : Plait p N y l f) (hg : Plait p N y l' g) :
    Plait p N y (l+l') (fun X => f X * g X) :=
  matrix fun i j => sum (fun v _ => (hf.entry i v).mul (hg.entry v j))

end

open scoped ComplexConjugate in
theorem conjKC {f : K4 → KC} (hf : Plait p N y l f) :
    Plait p N y (-l) (fun X => conj (f X)) :=
  ⟨hf.reg.conjKC, hf.flo.conjKC,
    hf.within.neg_q.mono (fun _ e => (congrArg conj e).trans (map_zero _)), hf.ratio.conjKC⟩

theorem bar {f : MF} (hf : Plait p N y l f) : Plait p N y (-l) (bar f) :=
  matrix fun _ _ => (hf.entry ..).conjKC

theorem keepOff {f : MF} (hf : Plait p N y l f) (a) : Plait p N y l (keepOff a f) := by
  refine matrix fun i j => ?_
  by_cases e : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left e]
    exact zero
  · simp only [keepOff_apply, ite_eq_right e]
    exact hf.entry i j

end Plait

theorem Invoice.Coeff.plait {d n} {f : Base KC → KC} (hf : Coeff d n f)
    {g : K4 → Base KC} (hg : Plait p N y 0 g) :
    Plait p N y 0 (fun X => f (g X)) := by
  induction hf with
  | atom a => exact hg.apply a
  | zero | one | half => exact .const _
  | mono _ _ i => exact i
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul_left j

/-! ## Passing from wide to ratio -/

namespace Roc

theorem weight_zone {x q : K} {a : ℝ} (hq : Price (-N) q)
    (hx : x ∈ zone N q) (hw : ExactPrice a (1+|x|)) :
    Price (-N-2*a) q := by
  by_cases h : q = 0
  · rw [h]; exact .zero
  obtain ⟨b,hb⟩ := exists_exact h
  have h1 : (-N-b)/2 ≤ 0 := by linarith only [hq.le hb.low]
  have h2 := (weight_price h1 ((zone_mem hb).mp hx)).le hw.low
  exact hb.price.mono (by linarith only [h2])

theorem ratio_in_width {x q : K} (hq : Price (-N) q) (hx : x ∈ zone N q) :
    ratioDisc N x ⊆ width N q x := by
  obtain ⟨a,ha⟩ := exists_exact (weight_low x).ne_zero
  rw [ratioDisc_eq ha]
  exact (disc_anti (by linarith only)).trans (sub_width (weight_zone hq hx ha))

end Roc

theorem Window.hol_ratio [Zero A] [SMul KC A] (hf : Wide N l f)
    (hn : 0 ≤ N) (hq : Price (-N) l.q) (x s) :
    Hol (onSlice f) (ratioDisc N x ×ˢ disc N s) :=
  hf.within.hol_ratioDisc hn hq (fun _ _ hx =>
    (hf.hol' ..).mono (prod_mono (Roc.ratio_in_width hq hx) Subset.rfl)) x s

/-! ## Allowing worse geometry widths -/

theorem Plane.Reg.weakenField {w w' : ℝ} {f : K → K}
    (h : Plane.Reg f w) (hw : w ≤ w') :
    Plane.Reg f w' :=
  ⟨h.lifts, fun s => (h.hol s).mono (disc_anti hw), h.even, h.periodic⟩

theorem Plane.Valid.weakenField {w w'} (h : p.Valid w) (hw : w ≤ w') :
    p.Valid w' :=
  { h with
    nonneg := h.nonneg.trans hw
    A_reg := h.A_reg.weakenField hw
    B_reg := h.B_reg.weakenField hw
    C_reg := h.C_reg.weakenField hw
    ρ_reg := h.ρ_reg.weakenField hw
    ξ_reg := h.ξ_reg.weakenField hw }

theorem Drift.Valid.weakenField {d : Drift} {w w'} (h : d.Valid w) (hw : w ≤ w') :
    d.Valid w' :=
  let h' := neg_le_neg hw
  ⟨h.τ_pos,h.ct_ne,h.cu_ne,h.ct_price.mono h',h.cz_price.mono h',
    h.cu_price.mono h',h.τ_price.mono h',h.dz_price.mono h',
    h.ct_inv_price.mono h',h.cu_inv_price.mono h',h.τ_inv_price.mono h'⟩

theorem Frame.Valid.weakenField {f : Frame} {w w'} (h : f.Valid w) (hw : w ≤ w') :
    f.Valid w' :=
  ⟨h.plane.weakenField hw,h.drift.weakenField hw,h.α_pos⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
