module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Transport

/-!
# Requests and EI on products

Channel splitting. The same property for energy/pay; stability of EI under
products (sum Euler). The graded channel identity and relative version for
refinements.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Paints

variable {P : Paint} {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

namespace Request

variable (q r : Request P (LatPi M))

/-- View a request in one factor. -/
def coord (i : ι) : Request P (M i) :=
  map (fun x => WProd.get x i) q

variable (i : ι)

@[simp] lemma coord_fst : (q.coord i).1 = q.1 := rfl

@[simp] lemma coord_zero : (0 : Request P (LatPi M)).coord i = 0 :=
  map_zero _

@[simp] lemma coord_add : (q+r).coord i = q.coord i + r.coord i :=
  map_add _ q r

@[simp] lemma coord_smul (c : ℝ) : (c • q).coord i = c • q.coord i :=
  map_smul _ c q

@[simp] lemma coord_bare (X : P.Swatch) : (bare X : Request P (LatPi M)).coord i = bare X :=
  map_bare _ X

@[simp] lemma coord_atom (x : F (LatPi M)) (a : ℝ) :
    (atom x a : Request P (LatPi M)).coord i = atom (WProd.get x i) a :=
  map_atom _ _ _

lemma coord_bid {κ : Type*} [Fintype κ] (X : P.Swatch) (U : κ → LatPi M) (a : κ → ℝ) :
    (bid X U a).coord i = bid X (fun j => U j i) a :=
  map_pushF_bid (LatPi.push_eval i) X U a

lemma coord_nonneg {q : Request P (LatPi M)} (hq : 0 ≤ q) : 0 ≤ q.coord i :=
  map_nonneg _ hq

lemma coord_tally (f : F (M i) → ℝ) :
    (q.coord i).tally f = q.tally (fun x => f (WProd.get x i)) :=
  map_tally ..

lemma tally_pi {f : F (LatPi M) → ℝ} {g : ∀ i, F (M i) → ℝ}
    (h : ∀ x ∈ q.2.support, f x = ∑ i, g i (WProd.get x i)) :
    q.tally f = ∑ i, (q.coord i).tally (g i) := by
  rw [tally_congr h]
  simp only [coord_tally]
  simp only [tally, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma toll_pi (x : F (LatPi M)) : q.toll x = ∑ i, (q.coord i).toll (WProd.get x i) :=
  tally_pi q (fun _ _ => LatPi.pair_get _ x)

lemma exists_eq_of_ask {L : Type*} [RankLat L] {X : P.Swatch} {u : ι → F L} {a : ι → ℝ}
    {x : F L} (hx : x ∈ (ask X u a).2.support) :
    ∃ i, u i = x := by
  classical
  by_contra! h
  rw [Finsupp.mem_support_iff, ask_snd, Finsupp.finsetSum_apply] at hx
  simp [h] at hx

end Request

namespace MatrixDegree
open Paint Request

section Pi
variable (D : ∀ i, MatrixDegree P (M i))
variable {q r : Request P (LatPi M)} {x : F (LatPi M)}

lemma eval_pi (q : Request P (LatPi M)) (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).eval q x = ∑ i, (D i).eval (q.coord i) (WProd.get x i) := by
  simp only [eval, spread_pi D hx, dot_sum_right, toll_pi, coord_fst, Finset.sum_add_distrib]

lemma eval_pi_simple (q : Request P (LatPi M)) (hx : (pi D).Simple x) :
    (pi D).eval q x = ∑ i, (D i).eval (q.coord i) (WProd.get x i) :=
  eval_pi D q fun i => ((simple_pi D).mp hx i).regular

lemma obj_pi (q : Request P (LatPi M)) (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).obj q x = ∑ i, (D i).obj (q.coord i) (WProd.get x i) := by
  simp only [obj, eval_pi D q hx, LatPi.size_sq_get, Finset.sum_sub_distrib, Finset.sum_div]

lemma pay_pi (e : ι → P.Euler)
    (hq : ∀ x ∈ q.2.support, ∀ i, (D i).Regular (WProd.get x i))
    (hr : ∀ x ∈ r.2.support, ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).pay (∑ i, e i) q r = ∑ i, (D i).pay (e i) (q.coord i) (r.coord i) := by
  simp only [pay_eq_right, Biform.sum_apply, Finset.sum_add_distrib, coord_fst]
  refine congrArg₂ _ (congrArg (_ + ·) (tally_pi q ?_)) (tally_pi r ?_)
  · exact fun x hx => by rw [spread_pi D (hq x hx), dot_sum_right]
  · exact fun x hx => eval_pi D q (hr x hx)

lemma tax_pi (hq : ∀ x ∈ q.2.support, ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).tax q = ∑ i, (D i).tax (q.coord i) := by
  simpa only [tax, Finset.sum_const_zero] using pay_pi D (fun _ => 0) hq hq

lemma channel_pi (hq : 0 ≤ q) :
    (pi D).channel q = Degree.pi (fun i => (D i).channel (q.coord i)) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun u hu => ?_)
  change (pi D).reg u at hu
  rw [d_channel _ hq hu, d_pi _ hu, dot_sum_right, toll_pi,
    Degree.d_pi (fun i => (D i).channel (q.coord i)) hu, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [WProd.get_indic, (D i).d_channel (coord_nonneg i hq) (hu i), coord_fst]

lemma finite_pi : (pi D).Finite ↔ ∀ i, (D i).Finite := by
  have h {X} (hx : 0 ≤ X) : ((pi D).view X).Finite ↔ ∀ i, ((D i).view X).Finite := by
    rw [view_pi _ hx, Degree.finite_pi]
  exact ⟨fun hf i _ hx => (h hx).mp (hf hx) i, fun hf _ hx => (h hx).mpr fun i => hf i hx⟩

lemma ok_pi (hq : 0 ≤ q) :
    (pi D).OK q ↔ ∀ i, (D i).OK (q.coord i) := by
  rw [ok_iff _ hq, view_pi _ hq.1, Degree.finite_pi]
  exact forall_congr' fun i => ((D i).ok_iff (coord_nonneg i hq)).symm

lemma OK.coord {D : ∀ i, MatrixDegree P (M i)} (h : (pi D).OK q) (i : ι) :
    (D i).OK (q.coord i) :=
  (ok_pi D h.nonneg).mp h i

lemma energy_pi (h : (pi D).OK q) :
    (pi D).energy q = ∑ i, (D i).energy (q.coord i) := by
  simp only [energy, channel_pi D h.nonneg]
  exact Degree.energy_pi _ fun i => (h.coord i).finite

lemma opt_pi (h : (pi D).OK q) :
    (pi D).opt q = WProd.join (fun i => (D i).opt (q.coord i)) := by
  simp only [opt, channel_pi D h.nonneg]
  exact Degree.probe_pi _ fun i => (h.coord i).finite

lemma maximizer_pi (hq : 0 ≤ q) (hx : ∀ i, (D i).Maximizer (q.coord i) (WProd.get x i)) :
    (pi D).Maximizer q x := by
  have hr := fun i => (hx i).regular
  have ho := (ok_pi D hq).mpr fun i => (hx i).ok
  refine ⟨ho, regular_pi D hr, ?_⟩
  rw [obj_pi D q hr, energy_pi D ho]
  exact Finset.sum_congr rfl fun i _ => (hx i).obj_eq

variable {D} {e : ι → P.Euler}

lemma regular_bid_pi {J : Type*} [Fintype J] {U : J → LatPi M}
    (hu : ∀ j, (pi D).reg (U j)) (X : P.Swatch) (a : J → ℝ) :
    ∀ x ∈ (bid X U a).2.support, ∀ i, (D i).Regular (WProd.get x i) := by
  intro x hx i
  obtain ⟨j,rfl⟩ := exists_eq_of_ask hx
  rw [WProd.get_indic]
  exact (D i).regular_indic (hu j i)

lemma basic_pi (h : ∀ i, (D i).Basic (e i)) :
    (pi D).Basic (∑ i, e i) := by
  have hf : (pi D).Finite := (finite_pi D).mpr fun i => (h i).finite
  refine ⟨hf, fun X Y => ?_, ?_⟩
  · rw [Biform.sum_apply, Biform.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (h i).symm _ _
  intro J _ U hu X Y hx hy a b ha hb
  have h₁ := hf.ok (bid_nonneg U hx ha)
  have h₂ := hf.ok (bid_nonneg U hy hb)
  rw [energy_pi _ h₁, energy_pi _ (h₁.add h₂), pay_pi _ e (regular_bid_pi hu X a) (regular_bid_pi hu Y b),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coord_add, coord_bid, coord_bid]
  exact (h i).dec (fun j => hu j i) hx hy ha hb

lemma ei_pi (h : ∀ i, (D i).EI (e i)) : (pi D).EI (∑ i, e i) := by
  have hbasic := basic_pi fun i => (h i).toBasic
  refine ⟨hbasic, ?_⟩
  intro J _ U hu l x y a b c ha hb hc
  have h₁ := hbasic.finite.ok (bid_nonneg U (P.probe_nonneg l x) ha)
  have h₂ := hbasic.finite.ok (bid_nonneg U (P.probe_nonneg l y) hb)
  rw [energy_pi _ h₁, energy_pi _ (h₁.add h₂), pay_pi _ e (regular_bid_pi hu _ a) (regular_bid_pi hu _ b),
    tax_pi _ (regular_bid_pi hu _ c), Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coord_add, coord_bid, coord_bid, coord_bid]
  exact (h i).mix (fun j => hu j i) l x y ha hb hc

end Pi

/-! ## Channels and grading -/

variable {L : Type*} [RankLat L] (D : MatrixDegree P L) {g h : Grading L}

lemma gradingRegular_channel (q : Request P L) :
    (D.channel q).GradingRegular g ↔ D.GradingRegular g := Iff.rfl

section
variable {q : Request P L}

set_option backward.isDefEq.respectTransparency false in
lemma channel_cell (hg : D.GradingRegular g) (hq : 0 ≤ q) (i : g.I) :
    (D.cell hg i).channel ((Request.map g.gradeF q).coord i) = (D.channel q).cell hg i := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun u hu => ?_)
  rw [d_channel _ (coord_nonneg i (Request.map_nonneg _ hq)) hu, coord_fst, map_fst,
    d_cell D hu, (D.channel q).d_cell hu, d_channel _ hq hu, d_channel _ hq (hg i).1,
    dot_sub_right, add_sub_add_comm]
  congr 1
  rw [toll, coord_tally, map_tally]
  simp only [g.pair_get_gradeF_indic, toll, tally, mul_sub, Finset.sum_sub_distrib]

lemma channel_graded (hg : D.GradingRegular g) (hq : 0 ≤ q) :
    (D.graded hg).channel (Request.map g.gradeF q) = (D.channel q).graded hg := by
  rw [graded, channel_pi _ (Request.map_nonneg _ hq), funext (D.channel_cell hg hq)]
  rfl

end

lemma child_channel_refine (r : g.Refinement h) (hg : D.GradingRegular g)
    (hh : D.GradingRegular h) {q : Request P g.Gr} (hq : 0 ≤ q) (j : h.I) :
    ((D.cell hg (r.parent j)).channel (q.coord (r.parent j))).Child
      ((D.cell hh j).channel ((Request.map r.gradeF q).coord j)) (r.incl j) where
  reg hu := hu
  d_eq {u} hu := by
    change D.reg (u : L) at hu
    have hr : (D.cell hg (r.parent j)).reg (r.incl j u) := hu
    have hb : (D.cell hg (r.parent j)).reg (r.incl j ⊥) := (hh j).1
    rw [d_channel _ (coord_nonneg j (Request.map_nonneg _ hq)) (show (D.cell hh j).reg u from hu),
      d_channel _ (coord_nonneg _ hq) hr, d_channel _ (coord_nonneg _ hq) hb, coord_fst, map_fst,
      coord_fst, add_sub_add_comm, d_cell D hu, d_cell D hr, d_cell D hb, ← dot_sub_right,
      sub_sub_sub_cancel_right]
    refine congrArg (_ + ·) ?_
    rw [toll, coord_tally, map_tally]
    simp only [r.pair_get_gradeF_indic, toll, coord_tally]
    simp only [tally, mul_sub, Finset.sum_sub_distrib]

/-! ## Shifts (changing system, not request) -/

variable {q : Request P L}

lemma channel_shift (s : P.Swatch) (hq : 0 ≤ q) :
    (D.shift s).channel q = (D.channel q).shift (q.1 ⬝ₘ s) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun u hu => ?_
  rw [d_channel (D.shift s) hq hu, d_shift _ hu, (D.channel q).d_shift hu, d_channel _ hq hu,
    dot_add_right, dot_smul_right, add_right_comm, mul_comm (len u)]

lemma finite_view_shift (s : P.Swatch) {X : P.Swatch} (hx : 0 ≤ X) :
    ((D.shift s).view X).Finite ↔ (D.view X).Finite := by
  rw [view_shift _ hx, Degree.finite_shift]

lemma finite_shift (s : P.Swatch) : (D.shift s).Finite ↔ D.Finite :=
  ⟨fun h _ hx => (D.finite_view_shift s hx).mp (h hx),
    fun h _ hx => (D.finite_view_shift s hx).mpr (h hx)⟩

lemma ok_shift (s : P.Swatch) : (D.shift s).OK q ↔ D.OK q :=
  ⟨fun h => D.ok_of_view h.nonneg ((D.finite_view_shift s h.nonneg.1).mp h.view),
    fun h => (D.shift s).ok_of_view h.nonneg ((D.finite_view_shift s h.nonneg.1).mpr h.view)⟩

lemma opt_shift (h : D.OK q) (s : P.Swatch) :
    (D.shift s).opt q = HeckeWeil.AR.shift (D.opt q) (q.1 ⬝ₘ s) := by
  rw [opt, D.channel_shift s h.nonneg, Degree.probe_shift _ h.finite]
  rfl

lemma energy_shift (h : D.OK q) (s : P.Swatch) :
    (D.shift s).energy q =
      D.energy q + (D.eval q (anchor (q.1 ⬝ₘ s)) + total L * (q.1 ⬝ₘ s)^2 / 2) := by
  rw [energy, D.channel_shift s h.nonneg, Degree.energy_shift _ h.finite,
    ← D.spread_channel h.nonneg (D.simple_anchor _).regular, Degree.spread_anchor]
  rfl

lemma eval_shift {x : F L} (hx : D.Regular x) (s : P.Swatch) (q : Request P L) :
    (D.shift s).eval q x = D.eval q x + len x * (q.1 ⬝ₘ s) := by
  rw [eval, eval, D.shift_spread hx, dot_add_right, dot_smul_right, add_right_comm]

end MatrixDegree
end OAI.NumberTheory.BSD.Paints

namespace OAI.NumberTheory.BSD

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]

theorem Degree.probe_tilt_central (D : ∀ i, Degree (M i)) (h : (Degree.pi D).Finite)
    (v : ι → ℝ) :
    ((pi D).tilt (LatPi.central v)).probe = LatPi.slide v (pi D).probe := by
  have hf := (finite_pi D).mp h
  rw [tilt_central, probe_pi D hf, probe_pi _ (fun i => (hf i).shift _)]
  exact WProd.get_ext fun i => by
    rw [WProd.get_join, LatPi.get_slide, WProd.get_join, probe_shift _ (hf i)]

namespace Paints.MatrixDegree
open Paint

variable {P : Paint} (D : ∀ i, MatrixDegree P (M i))
variable {q : Request P (LatPi M)}

lemma channel_pi_shift (s : ι → P.Swatch) (hq : 0 ≤ q) :
    (pi (fun i => (D i).shift (s i))).channel q =
      ((pi D).channel q).tilt (LatPi.central (fun i => q.1 ⬝ₘ s i)) := by
  rw [channel_pi _ hq, channel_pi D hq, Degree.tilt_central]
  exact congrArg Degree.pi (funext fun i =>
    (D i).channel_shift _ (Request.coord_nonneg i hq))

lemma ok_pi_shift (s : ι → P.Swatch) :
    (pi (fun i => (D i).shift (s i))).OK q ↔ (pi D).OK q := by
  constructor
  · intro h
    exact (ok_pi D h.nonneg).mpr fun i => ((D i).ok_shift (s i)).mp (h.coord i)
  · intro h
    exact (ok_pi _ h.nonneg).mpr fun i => ((D i).ok_shift (s i)).mpr (h.coord i)

/-- Translation formula given a central tilt at the channel level. -/
lemma opt_of_channel_tilt (h : (pi D).OK q) (v : ι → ℝ) :
    (((pi D).channel q).tilt (LatPi.central v)).probe =
      LatPi.slide v ((pi D).opt q) := by
  have hf := h.finite
  unfold opt
  rw [channel_pi D h.nonneg] at hf ⊢
  exact Degree.probe_tilt_central _ hf v

lemma energy_of_channel_tilt (h : (pi D).OK q) (v : ι → ℝ) :
    (((pi D).channel q).tilt (LatPi.central v)).energy =
      (pi D).energy q + ((pi D).eval q (LatPi.central v) +
        size (LatPi.central (M := M) v)^2 / 2) := by
  have hf := h.finite
  rw [energy, ← (pi D).spread_channel h.nonneg (simple_central D v).regular]
  rw [channel_pi D h.nonneg] at hf ⊢
  exact Degree.energy_tilt_central _ hf v

lemma obj_of_channel_tilt {x : F (LatPi M)} (hx : (pi D).Simple x) (hq : 0 ≤ q) (v : ι → ℝ) :
    (((pi D).channel q).tilt (LatPi.central v)).obj (LatPi.slide v x) =
      (pi D).obj q x + ((pi D).eval q (LatPi.central v) +
        size (LatPi.central (M := M) v)^2 / 2) := by
  rw [← (pi D).obj_channel hq hx.regular,
    ← (pi D).spread_channel hq (simple_central D v).regular]
  have hs : ((pi D).channel q).Simple x := by simpa only [simple_channel]
  rw [channel_pi D hq] at hs ⊢
  exact Degree.obj_tilt_central _ hs v

lemma opt_pi_shift (h : (pi D).OK q) (s : ι → P.Swatch) :
    (pi (fun i => (D i).shift (s i))).opt q =
      LatPi.slide (fun i => q.1 ⬝ₘ s i) ((pi D).opt q) := by
  rw [opt, channel_pi_shift D s h.nonneg, opt_of_channel_tilt D h]

lemma energy_pi_shift (h : (pi D).OK q) (s : ι → P.Swatch) :
    (pi (fun i => (D i).shift (s i))).energy q =
      (pi D).energy q + ((pi D).eval q (LatPi.central (fun i => q.1 ⬝ₘ s i)) +
        size (LatPi.central (M := M) (fun i => q.1 ⬝ₘ s i))^2 / 2) := by
  rw [energy, channel_pi_shift D s h.nonneg, energy_of_channel_tilt D h]

lemma eval_pi_shift {x : F (LatPi M)} (hx : ∀ i, (D i).Regular (WProd.get x i))
    (s : ι → P.Swatch) (q : Request P (LatPi M)) :
    (pi (fun i => (D i).shift (s i))).eval q x =
      (pi D).eval q x + pair x (LatPi.central fun i => q.1 ⬝ₘ s i) := by
  rw [eval_pi D q hx, eval_pi _ q (fun i => (D i).regular_shift.mpr (hx i)),
    LatPi.pair_central, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(D i).eval_shift (hx i), Request.coord_fst, mul_comm]

end Paints.MatrixDegree
end OAI.NumberTheory.BSD
