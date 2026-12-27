module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

def plain (d : Depth A) : Stride A := ⟨orig d.sub, by rw [wt_orig]; exact d.mass_obj⟩

lemma plain_sub (d : Depth A) : (plain d).sub = orig d.sub := rfl

lemma plain_zero : plain (0 : Depth A) = 0 := rfl

lemma plain_charge (d : Depth A) : (plain d).charge = d.cost := by
  rw [Stride.charge, plain_sub, valn_orig]; rfl

lemma plain_base (d : Depth A) (p : Subobject X) :
    Cell.base (d.onSub p) (Env.unit A) = Cell.box p d.sub := by
  change d.onSub p ⊗ₛ (⊤ : Subobject (𝟙_ A.C)) = _
  apply Subobject.push_injective (ρ_ X).hom
  rw [Subobject.push_tensor_top_rightUnitor, Cell.box, Subobject.tensor_via_right,
    ← Subobject.push_comp, Depth.onSub_eq_push_fmap]
  rfl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Cell in
lemma srep_plain (d : Depth A) :
    SRep (E := fun _ => Env.unit A) (plain d) (fun _ => d.sub) := by
  change Rep (orig d.sub) _
  apply (rep_orig d.sub (fun _ => Env.unit A)).congr
  intro _
  have e := plain_base d (⊤ : Subobject (𝟙_ A.C))
  rw [Depth.onSub_top, Depth.down_unit] at e
  exact e

lemma act_plain_orig [Bundle X] (d : Depth A) (p : Subobject X) :
    act (plain d) (orig p) = orig (d.onSub p) :=
  ((srep_plain d).act_orig p).unique ((rep_orig _ _).congr fun _ => plain_base d p)

lemma plain_add (d c : Depth A) :
    plain (d+c) = plain d + plain c := Stride.sub_inj <| by
  rw [Stride.sub_add, plain_sub, plain_sub, act_plain_orig, Depth.add_sub]

namespace Literal

variable (A) [Shifts A] {p q : Pole}

def base (p : Pole) : Flux A :=
  Flux.embed (plain (A.depth p.pin))

lemma base_nonneg (p : Pole) : 0 ≤ base A p := Flux.embed_nonneg _

lemma base_charge (hp : 0 ≤ p) :
    Flux.charge (base A p) = p.pin.width := by
  rw [base, Flux.charge_embed, plain_charge,
    A.depth_cost (Pole.pin_nonneg hp) p.isPin_pin]

lemma base_zero : base A 0 = 0 := by simp [base, plain_zero]

lemma base_add (hp : 0 ≤ p) (hq : 0 ≤ q) :
    base A (p+q) = base A p + base A q := by
  rw [base, Pole.pin_add, A.depth_add (Pole.pin_nonneg hp) p.isPin_pin
    (Pole.pin_nonneg hq) q.isPin_pin, plain_add, map_add]
  rfl

def raw (p : Pole) : Flux A := base A p⁺ - base A p⁻

lemma raw_of_nonneg (hp : 0 ≤ p) : raw A p = base A p := by
  rw [raw, posPart_eq_self.mpr hp, negPart_eq_zero.mpr hp, base_zero, sub_zero]

def pre : Pole →+ Flux A where
  toFun := raw A
  map_zero' := by rw [raw_of_nonneg A le_rfl, base_zero]
  map_add' p q := by
    simp only [raw, sub_add_sub_comm]
    rw [sub_eq_sub_iff_add_eq_add, ← base_add A (negPart_nonneg _) (negPart_nonneg _),
      ← base_add A (posPart_nonneg _) (posPart_nonneg _)]
    rw [← base_add A (posPart_nonneg _) (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
      ← base_add A (add_nonneg (posPart_nonneg _) (posPart_nonneg _)) (negPart_nonneg _)]
    apply congrArg
    rw [← sub_eq_sub_iff_add_eq_add, ← sub_add_sub_comm, posPart_sub_negPart,
      posPart_sub_negPart, posPart_sub_negPart]

lemma pre_of_nonneg (hp : 0 ≤ p) : pre A p = base A p := raw_of_nonneg A hp

lemma pre_inf_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) :
    pre A (p ⊓ q) = pre A p ⊓ pre A q := by
  rw [pre_of_nonneg A (le_inf hp hq), pre_of_nonneg A hp, pre_of_nonneg A hq,
    base, base, base, Pole.pin_inf, ← Flux.embed_inf]
  exact congrArg _ (Stride.sub_inj <| by
    rw [Stride.sub_inf, plain_sub, plain_sub, plain_sub,
      A.depth_inf (Pole.pin_nonneg hp) p.isPin_pin (Pole.pin_nonneg hq) q.isPin_pin,
      orig_sup])

lemma pre_inf (p q : Pole) :
    pre A (p ⊓ q) = pre A p ⊓ pre A q := by
  let z := p ⊓ q
  have e := pre_inf_nonneg A (p := p-z) (q := q-z) (sub_nonneg.mpr inf_le_left)
    (sub_nonneg.mpr inf_le_right)
  rw [← inf_sub, map_sub, map_sub, map_sub, ← inf_sub, sub_left_inj] at e
  exact e

lemma pre_sup (p q : Pole) :
    pre A (p ⊔ q) = pre A p ⊔ pre A q := by
  have e := pre_inf A (-p) (-q)
  rw [← neg_sup, map_neg, map_neg, map_neg, ← neg_sup, neg_inj] at e
  exact e

lemma pre_norm (p : Pole) : ‖pre A p‖ = |p|.pin.width := by
  rw [Flux.norm_eq, abs, ← map_neg, ← pre_sup]
  rw [show p ⊔ -p = |p| from rfl, pre_of_nonneg A (abs_nonneg _), base_charge A (abs_nonneg _)]

lemma pre_cont (p : Pole) : Continuous fun t : ℝ => pre A (t • p) := by
  suffices LipschitzWith (nnnorm (pre A p)) (fun t : ℝ => pre A (t • p)) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h : |(s-t) • p| = |s-t| • |p| := by
    ext x
    change |(s-t) * p x| = |s-t| * |p x|
    exact abs_mul ..
  rw [dist_eq_norm, ← map_sub, ← sub_smul, pre_norm, h, Pole.pin_smul,
    Pole.width_smul, coe_nnnorm, pre_norm, Real.dist_eq, mul_comm]

def read (p : Pole) : Ray A :=
  ⟨⟨⟨fun t => pre A (t • p), by simp⟩, fun _ _ => by dsimp; rw [add_smul, map_add]⟩, pre_cont A p⟩

lemma read_focus (p : Pole) : (read A p).focus = pre A p :=
  congrArg (pre A) (one_smul ℝ p)

end Literal

variable (A) [Shifts A]

/-- Literal pin depth, extended linearly (ignoring non-pin parts). -/
def paper : Pole →ₗ[ℝ] Ray A where
  toFun := Literal.read A
  map_add' _ _ := Ray.focus_inj (by simp [Literal.read_focus])
  map_smul' _ _ := Ray.focus_inj (by rw [Ray.focus_smul, Literal.read_focus]; rfl)

lemma paper_focus (p : Pole) : (paper A p).focus = Literal.pre A p :=
  Literal.read_focus A p

variable {p : Pole}

lemma paper_inf (p q : Pole) : paper A (p ⊓ q) = paper A p ⊓ paper A q :=
  Ray.focus_inj (by simp [paper_focus, Literal.pre_inf])

lemma paper_sup (p q : Pole) : paper A (p ⊔ q) = paper A p ⊔ paper A q :=
  Ray.focus_inj (by simp [paper_focus, Literal.pre_sup])

lemma paper_mono : Monotone (paper A) := Monotone.of_map_inf (paper_inf A)

lemma paper_nonneg (h : 0 ≤ p) : 0 ≤ paper A p :=
  (map_zero _).symm.trans_le (paper_mono A h)

lemma paper_cost (h : 0 ≤ p) (k : p.IsPin) : cost (paper A p) = p.width := by
  rw [Ray.cost_def, paper_focus, Literal.pre_of_nonneg A h,
    Literal.base_charge A h, k.pin_eq]

lemma paper_step (h : 0 ≤ p) (k : p.IsPin) : (paper A p).step = plain (A.depth p) :=
  Flux.embed_inj (by
    rw [Ray.embed_step_of_nonneg (paper_nonneg A h), paper_focus,
      Literal.pre_of_nonneg A h, Literal.base, k.pin_eq])

variable {A} in
lemma paper_orig [Bundle X] (h : 0 ≤ p) (k : p.IsPin) (U : Subobject X) :
    slide (paper A p) (orig U) = orig ((A.depth p).onSub U) := by
  rw [slide, paper_step A h k, act_plain_orig]

/-- Unit literal shift at one place. -/
def coin (F : Level) (w : Place F) : Ray A :=
  paper A (Cell.place F w).pole

lemma coin_nonneg (F : Level) (w : Place F) : 0 ≤ coin A F w :=
  paper_nonneg A (Cell.pole_nonneg _)

lemma cost_coin (F : Level) (w : Place F) : cost (coin A F w) = F.mass w := by
  rw [coin, paper_cost A (Cell.pole_nonneg _) (Cell.isPin_place _ _)]
  simp

variable {F L : Level} {v w : Place F}

lemma coin_inf (h : v ≠ w) : coin A F v ⊓ coin A F w = 0 := by
  classical
  rw [coin, coin, ← paper_inf, ← map_zero (paper A)]
  congr 1
  apply Pole.ext'
  · intro x
    by_cases e : x.res F = v
    · simp [e, h]
    · simp [Cell.place_pole_inl, e]
      split <;> simp
  · simp

lemma coin_below (h : F ≤ L) (w : Place F) :
    coin A F w = ∑ᶠ v ∈ {v | Level.below h v = w}, coin A L v := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Level.finite_below h w)]
  simp only [coin, ← map_sum]
  apply congrArg
  apply Pole.ext'
  · intro x; simp [Pole.sum_apply, Cell.place_pole_inl]
  · simp [Pole.sum_apply]

variable {A} in
lemma coin_slide [Bundle X] (w : Place F) {t : ℝ} (ht : 0 ≤ t) (U : Subobject X) :
    slide (t • coin A F w) (orig U) = orig ((A.shiftAt F w t).onSub U) := by
  rw [coin, ← map_smul, paper_orig (smul_nonneg ht (Cell.pole_nonneg _))
    ((Cell.isPin_place _ _).smul _), A.depth_place _ _ ht]

lemma sum_coin_le_paper (s : Finset (Place F)) (f : Place F → ℝ)
    (hp : 0 ≤ p) (hl : p.AtLevel F) (hf : ∀ w ∈ s, f w ≤ p.down F w) :
    ∑ w ∈ s, f w • coin A F w ≤ paper A p := by
  classical
  simp only [coin, ← map_smul, ← map_sum]
  apply paper_mono
  intro x
  cases x with
  | inl x =>
    simp [Pole.sum_apply, Cell.place_pole_inl, ← hl.down_res x]
    split
    · exact hf _ ‹_›
    · exact Pole.down_nonneg hp _
  | inr z => simpa [Pole.sum_apply] using hp (.inr z)

lemma coin_le_paper (w : Place F) {c : ℝ}
    (hp : 0 ≤ p) (hl : p.AtLevel F) (hc : c ≤ p.down F w) :
    c • coin A F w ≤ paper A p := by
  classical
  simpa using sum_coin_le_paper A {w} (fun _ => c) hp hl (by simpa)

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
