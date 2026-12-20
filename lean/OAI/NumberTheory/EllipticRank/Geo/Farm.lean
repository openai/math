module

public import OAI.NumberTheory.EllipticRank.Geo.Beam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

variable (b : Batch p)

/-- Slots with given lane data and location condition. -/
def farm (s : Board p) (k : ℕ) (a : f.Strand) (w : ℝ) (P : Point p.e.d → Prop) : Set (Slot p) :=
  {x | b.Owns x ∧ x.node.s = s ∧ f.digit x.node = k ∧ f.strand x.node = a ∧ P (x.node.loc w)}

variable {s : Board p} {n : ℕ} (c : Cylinder s f.a n (pool f.s f.i))

def seat (a : f.Strand) (k : Fin n) (g : Grid s) : Slot p :=
  stageSlot b (Node.run s ((f.chart c).symm (a.1,k)) a.2 g)

theorem seat_inj (a k) : Function.Injective (f.seat b c a k) := by
  intro g g' h
  simp [seat,stageSlot,Node.run] at h
  exact h

theorem seat_in (a : f.Strand) (k : Fin n) {w} {P : Point p.e.d → Prop} {g : Grid s}
    (h : P (knots w g)) : f.seat b c a k g ∈ f.farm b s k.val a w P :=
  ⟨rfl,rfl,f.read_chart c _,Prod.ext (f.pass_chart c _) rfl,h⟩

include c in
theorem farm_card (k : Fin n) (a w P) :
    (Nat.card (f.farm b s k.val a w P) : ℝ) =
      (s.gridN:ℝ)^p.e.d * freq (fun g : Grid s => P (knots w g)) := by
  let domain := {g : Grid s // P (knots w g)}
  let fn (g : domain) : f.farm b s k.val a w P := ⟨_,f.seat_in b c a k g.property⟩
  have inj : Function.Injective fn := fun _ _ h =>
    Subtype.ext (f.seat_inj b c a k (congrArg Subtype.val h))
  have sur : Function.Surjective fn := by
    have make (x : Node p) (hx : x.s = s) (hd : f.digit x = k.val) (ha : f.strand x = a)
        (hp : P (x.loc w)) : ∃ g : domain, (fn g).val = stageSlot b x := by
      rcases x with ⟨t,l,z,g⟩
      change t = s at hx
      subst t
      have cl : f.chart c l = (a.1,k) := by
        apply Prod.ext
        · rw [chart_pass]
          exact congrArg Prod.fst ha
        apply Fin.ext
        rw [chart_read]
        exact hd
      have ez : a.2 = z := congrArg Prod.snd ha.symm
      refine ⟨⟨g,hp⟩, ?_⟩
      change f.seat b c a k g = _
      rw [seat, ←cl, Equiv.symm_apply_apply,ez]
    rintro ⟨x,own,hx,hd,ha,hp⟩
    obtain ⟨g,e⟩ := make x.node hx hd ha hp
    exact ⟨g,Subtype.ext (e.trans own.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective fn ⟨inj,sur⟩),
    Nat.card_eq_fintype_card]
  have e := card_mul_freq (fun g : Grid s => P (knots w g))
  rw [card_pad,Nat.cast_pow] at e
  exact e.symm

include c in
theorem farm_weight (k : Fin n) (a w P) :
    p.stock.weight (f.farm b s k.val a w P) =
      freq (fun g : Grid s => P (knots w g)) *
        (s.total b.1.1 ^ p.e.d / s.level b.1.1 ^ (p.e.d+8)) := by
  have value (x) (h : x ∈ f.farm b s k.val a w P) :
      (p.stock.place x).payload =
        s.width b.1.1 ^ p.e.d / s.level b.1.1 ^ (p.e.d+8) := by
    rw [h.1.booth]
    simp only [Cell.payload,Shape.booth,Rect.vol,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,h.2.1]
  rw [Stock.weight_const _ value,f.farm_card b c,Shape.width,div_pow]
  field_simp [show (s.gridN:ℝ) ≠ 0 by rises]

include c in
/-- Coverage of a nominal box core using cells centered within the box. -/
theorem farm_cover (k : Fin n) (a : f.Strand)
    {w scale d : ℝ} {u q : Point p.e.d}
    (ht : s.total b.1.1 = scale*w) (hw : 0 < w) (hscale : 0 < scale)
    (hle : w / s.gridN ≤ p.e.margin*d)
    (hu : ∀ i, |u i| + d/2 ≤ w/2)
    (hq : Inside ((1-p.e.margin)*d) u (fun i => (q i-s.level b.1.1)/scale)) :
    ∃ x ∈ f.farm b s k.val a w (Inside d u),
      (p.stock.place x).tag = s.paint ∧ (p.stock.place x).box.Mem q := by
  let y i := (q i-s.level b.1.1)/scale
  have small (i) : |y i| ≤ w/2 := by
    have hm : 0 ≤ p.e.margin * d := le_trans (by positivity) hle
    have hy : |y i-u i| ≤ (1-p.e.margin)*d/2 := hq i
    cash only [hm,hu i,hy]
  choose g hg using fun i => Apex.knot_cover hw (NeZero.pos s.gridN) (small i)
  have inG : Inside d u (knots w g) := by
    intro i
    have hy : |y i-u i| ≤ (1-p.e.margin)*d/2 := hq i
    change |Apex.knot w (g i)-u i| ≤ d/2
    cash only [hle,hg i,hy]
  refine ⟨_, f.seat_in b c a k inG,rfl,fun i => ?_⟩
  change |q i - s.center b.1.1 g i| ≤ s.width b.1.1/2
  rw [Shape.center,Shape.width,ht,knot_mul,mul_div_assoc,mul_div_assoc]
  have eq : q i - s.level b.1.1 = scale*y i := by
    exact (mul_div_cancel₀ _ hscale.ne').symm
  rw [←sub_sub,eq,←mul_sub,abs_mul,abs_of_pos hscale]
  exact mul_le_mul_of_nonneg_left (hg i) hscale.le

end Step
end OAI.NumberTheory.EllipticRank.Geo
