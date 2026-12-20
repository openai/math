module
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
import OAI.NumberTheory.BSD.Cat.CutProd
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Penalized slopes of direct sums

Pressure adds on finite direct sums with penalties given by a template
at split references. We allow intervals with split endpoints and regular
lower endpoint. Inside the interval, the strict optimizer splits, by
functoriality of the penalized optimizer along maps that respect references
and endpoints.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC}

namespace Hom

variable {B C : A.Bundle} (f : B ⟶ᵦ C)
  {x : B.Cut} {y : C.Cut}

private theorem price_sort (hx : B.Good x) (hy : C.Good y) :
    B.price x + C.price y ≤
      B.price (x ⊓ f.fiber.comap y) + C.price (y ⊔ f.fiber.map x) := by
  rw [price_def B x, price_def C y, B.dlen_uncross C f.obj]
  refine add_le_add ((B.dlen_le_price _).trans_eq ?_) ((C.dlen_le_price _).trans_eq ?_)
  · rw [generic_inf, f.generic_comap, hx.generic_sat, hy.generic_sat]
  · rw [generic_sup, f.generic_map, hx.generic_sat, hy.generic_sat]

private theorem gap_sort (x y) {u v} (h : f.fiber.map u ≤ v) :
    gap (x ⊓ f.fiber.comap y) u + gap (y ⊔ f.fiber.map x) v ≤ gap x u + gap y v := by
  rw [← le_sub_iff_add_le', add_sub_right_comm, ← sub_le_iff_le_add,
    gap_eq_sup (y ⊔ _), gap_eq_sup y, sub_sub_sub_cancel_right,
    sup_comm y (f.fiber.map _), sup_assoc, ← gap_eq_sup, Obj.Hom.gap_map,
    Penalty.gap_sub_clamp inf_le_left le_top, inf_top_eq]
  exact gap_anti_right _ (sup_le (((f.fiber.gc _ _).mp h).trans
    (f.fiber.comap_mono le_sup_right))
    (inf_le_right.trans (f.fiber.comap_mono le_sup_left)))

variable {α : Type*} {p : Penalty α} {u : α → B.Cut} {v : α → C.Cut}
  {s : ℝ} {a b : B.Cut} {c d : C.Cut}
  (h : ∀ i ∈ p, f.fiber.map (u i) ≤ v i)
  (hl : f.fiber.map a ≤ c) (hr : f.fiber.map b ≤ d)

local notation "Db" => B.D.penalize (p.push u)
local notation "Dc" => C.D.penalize (p.push v)

include h hl hr

private theorem sort
    (hx : (Db).OptBetween a b s x)
    (hy : (Dc).OptBetween c d s y) :
    (Db).OptBetween a b s (x ⊓ f.fiber.comap y) := by
  have rx : B.Good x := hx.reg
  have ry : C.Good y := hy.reg
  have ru := rx.inf (ry.comap f)
  have rv := ry.sup (rx.map f)
  have en : (Db).d x + (Dc).d y ≤
      (Db).d (x ⊓ f.fiber.comap y) + (Dc).d (y ⊔ f.fiber.map x) := by
    rw [B.D.d_penalize rx, C.D.d_penalize ry, B.D.d_penalize ru, C.D.d_penalize rv,
      ← add_sub_add_comm, ← add_sub_add_comm]
    refine sub_le_sub (f.price_sort rx ry) ?_
    simp only [Penalty.push_cost, ← Penalty.sum_add]
    exact p.sum_mono fun i hi => f.gap_sort x y (h i hi)
  have len := f.fiber.gap_map x y
  rw [gap_eq_sup, sup_comm, gap_eq] at len
  have lo := le_inf hx.lo ((f.fiber.gc _ _).mp (hl.trans hy.lo))
  have hi := sup_le hy.hi ((f.fiber.map_mono hx.hi).trans hr)
  refine ⟨ru, lo, inf_le_left.trans hx.hi,
    ((Db).le_callBetween ru lo (inf_le_left.trans hx.hi) s).antisymm ?_⟩
  cash only [hx.eqBetween, hy.eqBetween, en, congrArg (s * ·) len,
    (Dc).le_callBetween rv (hy.lo.trans le_sup_left) hi s]

theorem map_strictBetween_penalize_le
    (ra : B.Good a) (hab : a ≤ b) (rc : C.Good c) (hcd : c ≤ d) (s : ℝ) :
    f.fiber.map ((Db).strictBetween a b s) ≤ (Dc).strictBetween c d s :=
  let t := f.sort h hl hr ((B.closed_D.penalize _).opt_strictBetween ra hab s)
    ((C.closed_D.penalize _).opt_strictBetween rc hcd s)
  (f.fiber.gc _ _).mpr (t.strictBetween_le.trans inf_le_right)

end Hom

section pi
variable {ι : Type} [Fintype ι] (B : ι → A.Bundle)
  {a b : ∀ i, (B i).Cut} (ha : ∀ i, (B i).Good (a i)) (hab : ∀ i, a i ≤ b i)
  (p : Penalty (∀ i, (B i).Cut))

local notation "D" => Degree.penalize (Bundle.D (pi B)) (p.push Obj.Cut.pi)
local notation "Di" i:max => Degree.penalize (Bundle.D (B i)) (p.push fun x => x i)

include ha

theorem d_penalize_pi :
    (D).d (Obj.Cut.pi a) = ∑ i, (Di i).d (a i) := by
  rw [(pi B).D.d_penalize ((good_pi _).mpr ha), d_D, price_pi B ha,
    Finset.sum_congr rfl (fun i _ => (B i).D.d_penalize (ha i) (p.push fun x => x i)),
    Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) rfl ?_
  simp only [Penalty.push_cost, Penalty.sum_eq_sum_idx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Obj.Cut.gap_pi, Finset.mul_sum]

include hab

theorem strictBetween_penalize_pi (s : ℝ) :
    (D).strictBetween (Obj.Cut.pi a) (Obj.Cut.pi b) s =
      Obj.Cut.pi fun i => (Di i).strictBetween (a i) (b i) s := by
  classical
  apply le_antisymm
  · rw [Obj.Cut.le_pi]; intro i
    have h (x : ∀ i, (B i).Cut) : (eval B i).fiber.map (Obj.Cut.pi x) ≤ x i :=
      Obj.Cut.le_pi.mp le_rfl i
    exact (eval B i).map_strictBetween_penalize_le (fun x _ => h x) (h a) (h b)
      ((good_pi _).mpr ha) (Obj.Cut.pi_mono hab) (ha i) (hab i) s
  · rw [Obj.Cut.pi_le]; intro i
    exact (single B i).map_strictBetween_penalize_le (fun x _ => Obj.Cut.single_map_le_pi x i)
      (Obj.Cut.single_map_le_pi a i) (Obj.Cut.single_map_le_pi b i)
      (ha i) (hab i) ((good_pi _).mpr ha) (Obj.Cut.pi_mono hab) s

theorem callBetween_penalize_pi (s : ℝ) :
    (D).callBetween (Obj.Cut.pi a) (Obj.Cut.pi b) s =
      ∑ i, (Di i).callBetween (a i) (b i) s := by
  have h := ((pi B).closed_D.penalize (p.push Obj.Cut.pi)).opt_strictBetween
    ((good_pi _).mpr ha) (Obj.Cut.pi_mono hab) s
  have hi (i : ι) := ((B i).closed_D.penalize (p.push fun x => x i)).opt_strictBetween
    (ha i) (hab i) s
  rw [← h.eqBetween, strictBetween_penalize_pi B ha hab,
    d_penalize_pi B (fun i => (hi i).reg), d_penalize_pi B ha, Obj.Cut.len_pi,
    Obj.Cut.len_pi, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (hi i).eqBetween

theorem pressureBetween_pi (s : ℝ) :
    (pi B).D.pressureBetween (Obj.Cut.pi a) (Obj.Cut.pi b) s (p.push Obj.Cut.pi) =
      ∑ i, (B i).D.pressureBetween (a i) (b i) s (p.push fun x => x i) :=
  callBetween_penalize_pi B ha hab p (-s)

omit ha hab in
theorem pressure_pi (s : ℝ) :
    (pi B).D.pressure s (p.push Obj.Cut.pi) =
      ∑ i, (B i).D.pressure s (p.push fun x => x i) := by
  simpa using pressureBetween_pi B (fun i => (B i).good_bot) (fun _ => le_top) p s

theorem lawBetween_penalize_pi (hb : ∀ i, (B i).Good (b i)) :
    (D).lawBetween (Obj.Cut.pi a) (Obj.Cut.pi b) =
      ∑ i, (Di i).lawBetween (a i) (b i) := by
  apply Degree.lawBetween_eq_of_call
  funext s
  rw [Law.call_sum, callBetween_penalize_pi B ha hab]
  exact Finset.sum_congr rfl fun i _ => congrFun
    (((B i).closed_D.penalize _).call_lawBetween (ha i) (hab i) (hb i)) s

theorem strictBetween_pi (s : ℝ) :
    (pi B).D.strictBetween (Obj.Cut.pi a) (Obj.Cut.pi b) s =
      Obj.Cut.pi fun i => (B i).D.strictBetween (a i) (b i) s := by
  simpa using strictBetween_penalize_pi B ha hab 0 s

theorem callBetween_pi (s : ℝ) :
    (pi B).D.callBetween (Obj.Cut.pi a) (Obj.Cut.pi b) s =
      ∑ i, (B i).D.callBetween (a i) (b i) s := by
  simpa using callBetween_penalize_pi B ha hab 0 s

theorem lawBetween_pi (hb : ∀ i, (B i).Good (b i)) :
    (pi B).D.lawBetween (Obj.Cut.pi a) (Obj.Cut.pi b) =
      ∑ i, (B i).D.lawBetween (a i) (b i) := by
  simpa using lawBetween_penalize_pi B ha hab 0 hb

end pi

section Prod
variable (B C : A.Bundle) {a b : B.Cut} {c d : C.Cut}
  (ha : B.Good a) (hab : a ≤ b) (hc : C.Good c) (hcd : c ≤ d)
  (p : Penalty (B.Cut × C.Cut))

local notation "f" => (fun z => Obj.Cut.prod (Prod.fst z) (Prod.snd z))
local notation "Dp" => Degree.penalize (Bundle.D (B ×ᵦ C)) (p.push f)
local notation "Dl" => B.D.penalize (p.push Prod.fst)
local notation "Dr" => C.D.penalize (p.push Prod.snd)

include ha hc

theorem d_penalize_prod :
    (Dp).d (a.prod c) = (Dl).d a + (Dr).d c := by
  rw [(B ×ᵦ C).D.d_penalize ((good_prod _ _).mpr ⟨ha,hc⟩), B.D.d_penalize ha, C.D.d_penalize hc,
    d_D, d_D, d_D, price_prod _ _ ha hc, ← add_sub_add_comm]
  congr 1
  rw [Penalty.push_cost, Penalty.push_cost, Penalty.push_cost, ← Penalty.sum_add]
  exact p.sum_congr fun _ _ => Obj.Cut.gap_prod ..

include hab hcd

theorem strictBetween_penalize_prod (s : ℝ) :
    (Dp).strictBetween (a.prod c) (b.prod d) s =
      ((Dl).strictBetween a b s).prod ((Dr).strictBetween c d s) := by
  have g := (good_prod _ _).mpr ⟨ha,hc⟩
  have le := Obj.Cut.prod_mono hab hcd
  have l (x : B.Cut) (y : C.Cut) :
      (B.fst C).fiber.map (x.prod y) ≤ x ∧ (B.snd C).fiber.map (x.prod y) ≤ y :=
    Obj.Cut.le_prod.mp (le_refl (x.prod y))
  have r (x : B.Cut) (y : C.Cut) :
      (B.inl C).fiber.map x ≤ x.prod y ∧ (B.inr C).fiber.map y ≤ x.prod y :=
    Obj.Cut.prod_le.mp (le_refl (x.prod y))
  apply le_antisymm
  · apply Obj.Cut.le_prod.mpr
    exact ⟨(B.fst C).map_strictBetween_penalize_le (u := f) (v := Prod.fst) (p := p)
        (fun z _ => (l z.1 z.2).1) (l a c).1 (l b d).1 g le ha hab s,
      (B.snd C).map_strictBetween_penalize_le (u := f) (v := Prod.snd) (p := p)
        (fun z _ => (l z.1 z.2).2) (l a c).2 (l b d).2 g le hc hcd s⟩
  · apply Obj.Cut.prod_le.mpr
    exact ⟨(B.inl C).map_strictBetween_penalize_le (u := Prod.fst) (v := f) (p := p)
        (fun z _ => (r z.1 z.2).1) (r a c).1 (r b d).1 ha hab g le s,
      (B.inr C).map_strictBetween_penalize_le (u := Prod.snd) (v := f) (p := p)
        (fun z _ => (r z.1 z.2).2) (r a c).2 (r b d).2 hc hcd g le s⟩

theorem callBetween_penalize_prod (s : ℝ) :
    (Dp).callBetween (a.prod c) (b.prod d) s =
      (Dl).callBetween a b s + (Dr).callBetween c d s := by
  have h := ((B ×ᵦ C).closed_D.penalize (p.push f)).opt_strictBetween
    ((good_prod _ _).mpr ⟨ha,hc⟩) (Obj.Cut.prod_mono hab hcd) s
  have l := (B.closed_D.penalize (p.push Prod.fst)).opt_strictBetween ha hab s
  have r := (C.closed_D.penalize (p.push Prod.snd)).opt_strictBetween hc hcd s
  rw [← h.eqBetween, strictBetween_penalize_prod B C ha hab hc hcd,
    d_penalize_prod B C l.reg r.reg, d_penalize_prod B C ha hc,
    Obj.Cut.len_prod, Obj.Cut.len_prod,
    add_sub_add_comm, add_sub_add_comm (len _), mul_add, add_sub_add_comm,
    l.eqBetween, r.eqBetween]

theorem pressureBetween_prod (s : ℝ) :
    (B ×ᵦ C).D.pressureBetween (a.prod c) (b.prod d) s (p.push f) =
      B.D.pressureBetween a b s (p.push Prod.fst) + C.D.pressureBetween c d s (p.push Prod.snd) :=
  callBetween_penalize_prod B C ha hab hc hcd p (-s)

omit ha hab hc hcd in
theorem pressure_prod (s : ℝ) :
    (B ×ᵦ C).D.pressure s (p.push f) =
      B.D.pressure s (p.push Prod.fst) + C.D.pressure s (p.push Prod.snd) := by
  simpa using pressureBetween_prod B C B.good_bot le_top C.good_bot le_top p s

theorem lawBetween_penalize_prod (hb : B.Good b) (hd : C.Good d) :
    (Dp).lawBetween (a.prod c) (b.prod d) =
      (Dl).lawBetween a b + (Dr).lawBetween c d := by
  apply Degree.lawBetween_eq_of_call
  funext s
  rw [Law.call_add, (B.closed_D.penalize _).call_lawBetween ha hab hb,
    (C.closed_D.penalize _).call_lawBetween hc hcd hd, callBetween_penalize_prod B C ha hab hc hcd]

theorem strictBetween_prod (s : ℝ) :
    (B ×ᵦ C).D.strictBetween (a.prod c) (b.prod d) s =
      (B.D.strictBetween a b s).prod (C.D.strictBetween c d s) := by
  simpa using strictBetween_penalize_prod B C ha hab hc hcd 0 s

theorem callBetween_prod (s : ℝ) :
    (B ×ᵦ C).D.callBetween (a.prod c) (b.prod d) s =
      B.D.callBetween a b s + C.D.callBetween c d s := by
  simpa using callBetween_penalize_prod B C ha hab hc hcd 0 s

theorem lawBetween_prod (hb : B.Good b) (hd : C.Good d) :
    (B ×ᵦ C).D.lawBetween (a.prod c) (b.prod d) =
      B.D.lawBetween a b + C.D.lawBetween c d := by
  simpa using lawBetween_penalize_prod B C ha hab hc hcd 0 hb hd

end Prod

end OAI.NumberTheory.BSD.AC.Bundle
