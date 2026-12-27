module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BitBasic

/-!
# Staircase operations and clock bits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.P3.Vol
namespace BSD.P4.Time

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] {X Y : C}

namespace Dial
variable (d : Dial X) {f : ℝ → ℝ} (hf : Stair f)

/-- Elementary evaluation (for bounded dials). -/
def eval (hf : Stair f) : End X := ∑ᶠ c : ℝ, c • d.p (hf.level c)

omit [Linear ℝ C] in
lemma level_outside {B} (h : d.Around B) {c : ℝ} (m : c ∉ (hf.image_finite B).toFinset) :
    d.p (hf.level c) = 0 :=
  h _ fun x k hx => m ((hf.image_finite B).mem_toFinset.mpr ⟨x,k,hx⟩)

lemma eval_sum {B} (h : d.Around B) :
    d.eval hf = ∑ c ∈ (hf.image_finite B).toFinset, c • d.p (hf.level c) :=
  finsum_eq_sum_of_support_subset _ <| by
    intro c hc
    by_contra m
    exact hc (by dsimp; rw [d.level_outside hf h m, smul_zero])

lemma eval_mem (h : d.Bounded) (s : Subalgebra ℝ (End X))
    (hs : ∀ U, d.p U ∈ s) : d.eval hf ∈ s := by
  obtain ⟨B,b⟩ := h
  rw [d.eval_sum hf b]
  exact s.sum_mem fun _ _ => s.smul_mem (hs _) _

omit [Linear ℝ C] in
lemma sum_level {B} (h : d.Around B) :
    ∑ c ∈ (hf.image_finite B).toFinset, d.p (hf.level c) = 1 :=
  Supports.sum_level h hf _ fun x k => (hf.image_finite B).mem_toFinset.mpr ⟨x,k,rfl⟩

lemma eval_level (h : d.Bounded) (c : ℝ) :
    d.eval hf * d.p (hf.level c) = c • d.p (hf.level c) := by
  obtain ⟨B,b⟩ := h
  by_cases m : c ∈ (hf.image_finite B).toFinset
  · rw [d.eval_sum hf b,Finset.sum_mul,Finset.sum_eq_single_of_mem c m,smul_mul_assoc,d.idem]
    intro c' _ ne
    rw [smul_mul_assoc,d.disjoint (fun _ e e' => ne (Eq.trans (Eq.symm e) e')),smul_zero]
  rw [d.level_outside hf b m,mul_zero,smul_zero]

end Dial

namespace Pane
variable {p : Pane X} {Ω : ℝ → ℝ → Prop}

theorem Law.eval_x (cv : p.Covers Ω) (h : p.x.Bounded) {f : ℝ → ℝ} (hf : Stair f) :
    p.Law Ω (p.x.eval hf) (fun x _ => f x) := by
  obtain ⟨B,b⟩ := h
  refine ⟨cv, detects_of_sum (hf.image_finite B).toFinset
    hf.level (fun _ => ⊤)
    (by simpa only [rect_x] using p.x.sum_level hf b) ?_⟩
  exact fun c _ => ⟨c,by rw [rect_x,p.x.eval_level hf ⟨_,b⟩],fun _ _ _ m n => m⟩

theorem Law.eval_y (cv : p.Covers Ω) (h : p.y.Bounded) {f : ℝ → ℝ} (hf : Stair f) :
    p.Law Ω (p.y.eval hf) (fun _ y => f y) := by
  obtain ⟨B,b⟩ := h
  refine ⟨cv, detects_of_sum (hf.image_finite B).toFinset
    (fun _ => ⊤) hf.level
    (by simpa only [rect_y] using p.y.sum_level hf b) ?_⟩
  exact fun c _ => ⟨c,by rw [rect_y,p.y.eval_level hf ⟨_,b⟩],fun _ _ _ m n => n⟩

end Pane

lemma Dial.Through.eval {d : Dial X} {e : Dial Y} {a : X ⟶ Y} (h : d.Through e a)
    (hd : d.Bounded) (he : e.Bounded) {f : ℝ → ℝ} (hf : Stair f) :
    d.eval hf ≫ a = a ≫ e.eval hf :=
  (Pane.Law.eval_x d.diag.covers hd hf).natural
    (Pane.Law.eval_x e.diag.covers he hf) (.of h h)

namespace Ticks

/-- Unit clock. -/
def clock (a : ℝ) : Ticks := ⟨a,1,zero_lt_one⟩

def unit : Ticks := clock 0

def std (n : ℕ) : Ticks := unit.dyadic n

lemma dyadic_h (g : Ticks) (n) : (g.dyadic n).h = g.h * Bit.mesh n :=
  div_eq_mul_inv ..

lemma clock_h (a) (n) : ((clock a).dyadic n).h = Bit.mesh n :=
  (dyadic_h ..).trans (one_mul _)

lemma std_h (n) : (std n).h = Bit.mesh n :=
  clock_h ..

end Ticks

namespace Pane
variable {p : Pane X} {Ω : ℝ → ℝ → Prop}
variable {b : Bit X} {g : Ticks} {f : ℝ → ℝ → ℝ}

/-- The bit projector law. -/
def BitLaw (p : Pane X) (Ω : ℝ → ℝ → Prop) (b : Bit X) (g : Ticks)
    (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ j : ℕ, p.Law Ω (b.bit j)
    (fun x y => lamp (f x y ∈ (g.dyadic (j+1)).stripe))

namespace BitLaw

theorem pref_mul (h : p.BitLaw Ω b g f) (n : ℕ) :
    p.Law Ω (g.h • b.pref n) (fun x y =>
      (g.dyadic n).round (f x y) - g.round (f x y)) := by
  classical
  induction n with
  | zero =>
    simpa only [Bit.pref_zero,smul_zero,Ticks.dyadic_zero,sub_self] using Law.zero (h 0).covers
  | succ n ih =>
    rw [Bit.pref_succ, smul_add, Bit.term, smul_smul, ←Ticks.dyadic_h]
    refine (ih.add ((h n).smul _)).congr (fun x y _ => ?_)
    rw [Ticks.round_dyadic,lamp]
    split <;> ring

theorem pref (h : p.BitLaw Ω b g f) (n : ℕ) :
    p.Law Ω (b.pref n) (fun x y =>
      ((g.dyadic n).round (f x y) - g.round (f x y)) / g.h) := by
  simpa only [inv_smul_smul₀ g.pos.ne',← div_eq_inv_mul] using (h.pref_mul n).smul g.h⁻¹

theorem aff (h : p.BitLaw Ω b g f)
    (hf : ∀ x y, Ω x y → f x y ∈ Set.Ico g.o (g.o + g.h)) (n : ℕ) :
    p.Law Ω (g.o • 1 + g.h • b.pref n) (fun x y =>
      (g.dyadic n).round (f x y)) := by
  refine ((Law.const (h 0).covers _).add (h.pref_mul n)).congr (fun x y k => ?_)
  simp only [g.round_first _ (hf x y k)]
  ring

end BitLaw

end Pane

lemma Ticks.dyadic_add (g : Ticks) (j k) :
    g.dyadic (j+k) = (g.dyadic j).dyadic k := by
  ext
  · rfl
  simp only [dyadic,pow_add,div_div]

namespace Pane
variable {p : Pane X} {Ω : ℝ → ℝ → Prop}

lemma BitLaw.shift {b : Bit X} {g : Ticks} {f}
    (h : p.BitLaw Ω b g f) (k : ℕ) :
    p.BitLaw Ω (b.shift k) (g.dyadic k) f := by
  intro j
  simpa only [←Ticks.dyadic_add,← Nat.add_assoc, Bit.bit_shift] using h (k+j)

def bits (p : Pane X) (g : Ticks) : Bit X where
  bit j := p.stripe (g.dyadic (j+1))
  idem _ := stripe_idem ..
  commute _ _ := stripe_commute ..

lemma bit_bits (p : Pane X) (g : Ticks) (j) :
    (p.bits g).bit j = p.stripe (g.dyadic (j+1)) := rfl

lemma bits_shift (p : Pane X) (g : Ticks) (k : ℕ) :
    (p.bits g).shift k = p.bits (g.dyadic k) := by
  ext j
  simp only [Bit.bit_shift,bit_bits,←Ticks.dyadic_add,←Nat.add_assoc]

theorem bit_law (h : ∀ g, p.HasStripe g) (cv : p.Covers Ω) (g) :
    p.BitLaw Ω (p.bits g) g (fun x y => x-y) :=
  fun _ => (h _).law.restricts cv

end Pane

namespace Dial

omit [Linear ℝ C] in
def bits (d : Dial X) (g : Ticks) : Bit X where
  bit j := d.p (g.dyadic (j+1)).zone
  idem _ := d.idem _
  commute _ _ := d.commute ..

omit [Linear ℝ C] in
lemma bit_bits (d : Dial X) (g : Ticks) (j) :
    (d.bits g).bit j = d.p (g.dyadic (j+1)).zone := rfl

def snap (d : Dial X) (g : Ticks) : End X :=
  d.eval g.stair_round

def xps (d : Dial X) (g : Ticks) (r : ℝ) : End X :=
  d.eval (g.stair_round.then fun t => Real.exp (r*t))

theorem snap_bits {d : Dial X} (bd : d.Bounded) {g : Ticks}
    (hs : d.Supports fun x => x ∈ Set.Ico g.o (g.o+g.h)) (n : ℕ) :
    d.snap (g.dyadic n) = g.o • 1 + g.h • (d.bits g).pref n := by
  have h : d.diag.BitLaw (fun x y => x=y ∧ x ∈ Set.Ico g.o (g.o+g.h))
      (d.bits g) g (fun x _ => x) :=
    fun j => Pane.Law.x hs.diag (g.dyadic (j+1)).zone
  exact (Pane.Law.eval_x hs.diag bd (g.dyadic n).stair_round).unique
    (h.aff (fun _ _ k => k.2) n)

theorem xps_neg {d : Dial X} (bd : d.Bounded) (g : Ticks) (r : ℝ) :
    d.xps g r * d.xps g (-r) = 1 := by
  have law (r : ℝ) : d.diag.Law (fun _ _ => True) (d.xps g r)
      (fun x _ => Real.exp (r*g.round x)) :=
    Pane.Law.eval_x d.diag.covers bd _
  refine ((law r).mul (law (-r))).eq (.one d.diag.covers) (fun x _ _ => ?_)
  simp [←Real.exp_add]

end Dial

namespace Pane

variable (p : Pane X) (g : Ticks)

def xorOp (u v : End X) : End X := u*(1-v)+(1-u)*v

theorem Law.xorOp {Ω P Q : ℝ → ℝ → Prop} {p : Pane X} {u v}
    (h : p.Law Ω u (fun x y => lamp (P x y))) (k : p.Law Ω v (fun x y => lamp (Q x y))) :
    p.Law Ω (xorOp u v) (fun x y => lamp (¬ (P x y ↔ Q x y))) := by
  have o := Law.one h.covers
  refine ((h.mul (o.sub k)).add ((o.sub h).mul k)).congr (fun x y _ => ?_)
  by_cases hp : P x y <;> by_cases hq : Q x y <;> simp [lamp,hp,hq]

/-- Carry bit for relative subtraction. -/
def carry : End X :=
  xorOp (p.x.p g.zone) (xorOp (p.y.p g.atZero.zone) (p.stripe g))

/-- Relative rounded time. -/
def snap : End X :=
  p.x.snap g - p.y.snap g.atZero - g.h • p.carry g

/-- Exponential of the relative rounded time. -/
def xps (r : ℝ) : End X :=
  let z := p.x.xps g r * p.y.xps g.atZero (-r)
  z + (Real.exp (-(r*g.h)) - 1) • (z * p.carry g)

variable {p g}

theorem HasStripe.carry (h : p.HasStripe g) :
    p.Law (fun _ _ => True) (p.carry g) (fun x y => g.carry x y) := by
  refine ((Law.x p.covers g.zone).xorOp ((Law.y p.covers g.atZero.zone).xorOp h.law)).congr
    (fun x y _ => ?_)
  change lamp (¬ (x ∈ g.stripe ↔ ¬ (y ∈ g.atZero.stripe ↔ _))) = _
  rw [show ∀ P Q : Prop, (¬ (P ↔ ¬ Q)) = (P ↔ Q) by intros; exact propext (by tauto),
    ← g.carry_one_iff]
  rcases g.carry_values x y with e|e <;> simp [e,lamp]

theorem HasStripe.snap (h : p.HasStripe g) (hx : p.x.Bounded) (hy : p.y.Bounded) :
    p.Law (fun _ _ => True) (p.snap g) (fun x y => g.round (x-y)) := by
  refine (((Law.eval_x p.covers hx g.stair_round).sub
    (.eval_y p.covers hy g.atZero.stair_round)).sub (h.carry.smul g.h)).congr
    (fun x y _ => ?_)
  rw [g.round_sub x y,mul_comm g.h]

theorem HasStripe.xps (h : p.HasStripe g) (hx : p.x.Bounded) (hy : p.y.Bounded) (r) :
    p.Law (fun _ _ => True) (p.xps g r) (fun x y => Real.exp (r * g.round (x-y))) := by
  have z := (Law.eval_x p.covers hx (g.stair_round.then (fun t => Real.exp (r*t)))).mul
    (.eval_y p.covers hy (g.atZero.stair_round.then (fun t => Real.exp (-r*t))))
  refine (z.add ((z.mul h.carry).smul (Real.exp (-(r*g.h)) - 1))).congr (fun x y _ => ?_)
  rw [g.round_sub x y]
  rcases g.carry_values x y with e|e
  · rw [e, Int.cast_zero,mul_zero,mul_zero,add_zero,←Real.exp_add]
    congr 1; ring
  · rw [e, Int.cast_one,mul_one,sub_mul,one_mul,
      add_sub_cancel,←Real.exp_add,←Real.exp_add]
    congr 1; ring

end Pane
end BSD.P4.Time

end OAI.NumberTheory.BirchSwinnertonDyer
