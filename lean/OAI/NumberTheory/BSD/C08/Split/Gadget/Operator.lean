module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Rows
public import OAI.NumberTheory.BSD.C08.Split.Gadget.Selection

/-!
# Row operator and estimates

The operator on X and a token S, applying the link projector indexed
by the token's random tag. We check
* slow growth of debt in the image;
* slope conditions (via terminality);
* low exchange error (distinct sites commute in the clash test).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

-- Use the standing category assumptions throughout.
set_option linter.unusedSectionVars false

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]

variable {X Y Z Ω T : C.Obj}

namespace Sampler
variable {I : Type} [Fintype I] (s : Sampler C I)

def batch (p : Slot X Ω) (q : Slot s.Tag Ω) (f : I → X.End) : Ω.End :=
  (s.test.place q).branch (fun i => p.end (f i))

variable (p : Slot X Ω) (q : Slot s.Tag Ω)

lemma batch_const (g : X.End) :
    s.batch p q (fun _ => g) = p.end g :=
  Test.branch_const ..

lemma batch_natCast (k : ℕ) :
    s.batch p q (fun _ => (k : X.End)) = (k : Ω.End) := by
  rw [batch_const, map_natCast]

lemma map_batch (v : Slot Ω Z) (f : I → X.End) :
    v.end (s.batch p q f) = s.batch (v.comp p) (v.comp q) f := by
  rw [batch, batch, Test.branch_map, ← Test.place_place]
  simp_rw [Slot.comp_end]
  rfl

lemma batch_comp (r : Slot Y X) (f : I → Y.End) :
    s.batch (p.comp r) q f = s.batch p q (fun i => r.end (f i)) := by
  simp only [batch, Slot.comp_end]

lemma batch_sub (f g : I → X.End) :
    s.batch p q f - s.batch p q g = s.batch p q (fun i => f i - g i) := by
  simp only [batch, Test.branch_sub, map_sub]

variable {p q}

lemma batch_mul (a : p.Apart q) (f g : I → X.End) :
    s.batch p q f * s.batch p q g = s.batch p q (fun i => f i * g i) := by
  rw [batch, batch, batch, Test.branch_mul_branch]
  · simp_rw [map_mul]
  · exact fun i => a.symm.commute (s.test.p i) (g i)

lemma eval (a : p.Apart q) (h : Ω.vol = X.vol)
    (f : I → X.End) (U : X.Cut) :
    len ((s.batch p q f).map (p.cut U)) = 𝔼 i, len ((f i).map U) := by
  rw [batch, Test.len_branch_map]
  · rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Test.place_p, show (q.end (s.test.p i)).map (p.cut U) =
      q.cut (s.test.p i).range ⊓ p.cut U by
        rw [← Hom.map_top, ← a.symm.map_inf, Slot.cut_top, top_inf_eq]]
    rw [inf_comm, a.map_inf, len_apart' a (by rw [s.vol,mul_one]; exact h), s.weight]
  · exact fun i => a.symm.commute (s.test.p i) (f i)
  · exact fun i => a.symm.stable (s.test.p i) U

end Sampler

/-- Extending just one of two slots across a tensor product. -/
lemma apart_extend_left {p : Slot X Ω} {q : Slot Y Ω}
    (a : p.Apart q) (T : C.Obj) :
    ((Slot.id T).tens p).Apart ((Slot.right T Ω).comp q) := by
  have h := ((Slot.apart_unit_right (Slot.id T)).tens a).pre_right (Slot.right C.unit Y)
  rw [Slot.tens_comp_right] at h
  exact h

lemma apart_extend_right {p : Slot X Ω} {q : Slot Y Ω}
    (a : p.Apart q) (T : C.Obj) :
    (p.tens (Slot.id T)).Apart ((Slot.left Ω T).comp q) := by
  have h := (a.tens (Slot.apart_unit_right (Slot.id T))).pre_right (Slot.left Y C.unit)
  rw [Slot.tens_comp_left] at h
  exact h

namespace Rows

def back (X Y Z : C.Obj) : Slot Z (X ⊗ₒ Y ⊗ₒ Z) :=
  (Slot.right X _).comp (Slot.right Y Z)

lemma fb (X Y Z : C.Obj) : (front X Y Z).Apart (back X Y Z) :=
  apart_extend_left (Slot.apart_left_right ..) X

lemma front_left (X Y Z : C.Obj) :
    (front X Y Z).comp (Slot.left X Y) = Slot.left _ _ := by
  simp [front]

lemma front_nat (p : Slot X Ω) (Y Z : C.Obj) :
    (p.tens (Slot.id (Y ⊗ₒ Z))).comp (front X Y Z) =
      (front Ω Y Z).comp (p.tens (Slot.id Y)) := by
  simp [front, ← Slot.tens_comp]

lemma back_nat (p : Slot X Ω) (Y Z : C.Obj) :
    (p.tens (Slot.id (Y ⊗ₒ Z))).comp (back X Y Z) = back Ω Y Z := by
  simp [back]

variable {n L m D : ℕ} (b : Bank T n X) (d : Device T L) (s : Sampler C (Sample n L))

abbrev token (T : C.Obj) (s : Sampler C (Sample n L)) := T ⊗ₒ s.Tag

local notation "S" => token T s

lemma token_vol (ht : T.vol = 1) : (S).vol = 1 := by simp [token,ht,s.vol]

def pulse (z : Sample n L) : (X ⊗ₒ T).End := (b.link d z.1).p z.2

/-- Raw row operator. -/
def op : (X ⊗ₒ S).End :=
  s.batch (front X T _) (back ..) (pulse b d)

lemma op_nat (p : Slot X Y) :
    (p.tens (Slot.id S)).end (op b d s) = op (b.post p) d s := by
  have h : pulse (b.post p) d = fun z => (p.tens (Slot.id T)).end (pulse b d z) := by
    funext z
    simp only [pulse, Bank.post_link, Test.place_p]
  rw [op, op, s.map_batch, front_nat, back_nat, s.batch_comp, h]

lemma front_cut_left (Y Z : C.Obj) (U : X.Cut) :
    (front X Y Z).cut ((Slot.left X Y).cut U) = (Slot.left _ _).cut U := by
  rw [← Slot.comp_cut, front_left]

lemma len_image (U : X.Cut) :
    len (image (op b d s) U) = b.score d U := by
  rw [image, op, ← front_cut_left, s.eval (fb ..) (by simp [s.vol])]
  rfl

section debt
variable (g : Graph n D m) (w : Script D m L)

private def veto (a : Idx D m) : (X ⊗ₒ T).End :=
  1 - (b.test d (g.pair a)).p (w a)

private def fail (a : Idx D m) (U : X.Cut) (z : Sample n L) : ℝ :=
  len ((veto b d g w a * pulse b d z).map ((Slot.left X T).cut U))

private lemma owing_eq (a : Idx D m) (U : X.Cut) :
    (b.post (Slot.left X S)).owing d g w (image (op b d s) U) a =
      𝔼 z, fail b d g w a U z := by
  let p := front X T s.Tag
  let q := back X T s.Tag
  let f := veto b d g w a
  have eq : p.end f =
      1 - ((b.post (Slot.left X S)).edge d (g.edge a)).p (w a) := by
    unfold p f veto
    rw [map_sub, map_one, Graph.pair, Bank.test_internal, Bank.post_edge,
      Test.place_p, Test.place_p, ← Slot.comp_end, front_left]
  rw [Bank.owing, Test.block_ker, ← eq, ← Hom.len_map, image, ← Hom.mul_map,
    ← s.batch_const p q f, op, s.batch_mul (fb ..), ← front_cut_left,
    s.eval (fb ..) (by simp [s.vol])]
  rfl

private lemma total_fail (U : X.Cut) (z : Sample n L) :
    ∑ a, fail b d g w a U z ≤ b.debt d g w U + D * len U := by
  have vol : (X ⊗ₒ T).vol = X.vol := by simp [d.vol]
  refine (sum_charge univ (g.star (some z.1)) _ (b.owing d g w U)
    _ (len_nonneg U) (fun a _ => ?_) (fun a _ h => ?_)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (g.card_star _)) (len_nonneg U)))
  · unfold fail
    refine (Hom.len_map_le ..).trans ?_
    rw [len_slot_eq _ vol]
    exact le_add_of_nonneg_left (gap_nonneg ..)
  · have dis : Disjoint (linkPair z.1).support (g.pair a).support :=
      link_disjoint _ (g.edge a) (fun hv => h (g.mem_star.mpr hv))
    have com : Commute (veto b d g w a) (pulse b d z) := by
      rw [pulse, ← Bank.test_link]
      exact (Commute.one_left _).sub_left (b.far d dis.symm _ _)
    rw [fail, com.eq, Hom.mul_map]
    refine (Hom.len_map_le ..).trans ?_
    rw [Hom.len_map, veto, ← Test.block_ker, Graph.pair,
      Bank.test_internal, Test.place_block, gap_slot _ (r := 1) (by rwa [mul_one]), mul_one]
    exact le_rfl

lemma cost_image [NeZero n] [NeZero L] (U : X.Cut) :
    (b.post (Slot.left X S)).cost d g w (image (op b d s) U) ≤
      b.cost d g w U + D * len U := by
  rw [Bank.cost, Bank.cost, show (X ⊗ₒ S).vol = X.vol by simp [token_vol s d.vol],
    add_right_comm (b.debt ..)]
  refine add_le_add ?_ le_rfl
  rw [Bank.debt]
  simp_rw [owing_eq]
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty fun z _ => total_fail b d g w U z

end debt

section slope
variable {g : Graph n D m} {w : Script D m L} {ζ : ℝ}
    (U : X.Cut)

private lemma any_slope (term : b.Terminal d g w U ζ)
    (c : Bank T n Y) (V : Y.Cut) (hv : len V ≤ 1)
    (cost : c.cost d g w V ≤ b.cost d g w U + D) :
    Slope (op c d s) V (b.score d U) ζ := by
  intro Z A h
  rw [later, op_nat, len_image]
  have vol : (Y ⊗ₒ Z).vol = Y.vol * Z.vol := by simp
  apply term
  · refine (len_mono h).trans ?_
    rw [len_slot _ vol]
    exact mul_le_of_le_one_left Z.vol_nonneg hv
  · refine ((c.post (Slot.left Y Z)).cost_mono d g w h).trans ?_
    rw [Bank.cost_slot _ _ _ _ _ vol]
    exact mul_le_mul_of_nonneg_right cost Z.vol_nonneg

lemma slope (hu : len U = 1) (term : b.Terminal d g w U ζ) :
    Slope (op b d s) U (b.score d U) ζ :=
  any_slope b d s U term b U hu.le (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma slope_next [NeZero n] [NeZero L] (hu : len U = 1)
    (term : b.Terminal d g w U ζ) :
    Slope ((later X S S).end (op b d s)) (image (op b d s) U) (b.score d U) ζ := by
  rw [later, op_nat]
  refine any_slope b d s U term _ _
    ((len_image_le _ _ (token_vol s d.vol)).trans hu.le) ?_
  simpa only [hu,mul_one] using cost_image b d s g w U

end slope

section collision

/-- Test commutator size in doubled layout, allowing variants with tags dropped. -/
private def testCost (U : X.Cut) (f : (X ⊗ₒ Y).End) (h : (X ⊗ₒ Z).End) : ℝ :=
  let f' := (Slot.left _ Z).end f
  let h' := (later X Y Z).end h
  len ((h'*f'-f'*h').map ((Slot.left _ Z).cut ((Slot.left X Y).cut U)))

private lemma peel_right (U : X.Cut) (f : (X ⊗ₒ Y).End) :
    testCost U f (op b d s) =
      𝔼 z, testCost U f (pulse b d z) := by
  unfold testCost
  dsimp only
  rw [op, later, s.map_batch, front_nat, back_nat, s.batch_comp]
  let p := front (X ⊗ₒ Y) T s.Tag
  let q := back (X ⊗ₒ Y) T s.Tag
  have const :
      s.batch p q (fun _ => (Slot.left _ T).end f) =
        (Slot.left _ S).end f := by
    rw [s.batch_const, ← Slot.comp_end, front_left]
  rw [← const, s.batch_mul (fb ..), s.batch_mul (fb ..), s.batch_sub,
    ← front_cut_left, s.eval (fb ..) (by simp [s.vol])]
  rfl

private lemma peel_left (U : X.Cut) (h : (X ⊗ₒ Z).End) :
    testCost U (op b d s) h =
      𝔼 z, testCost U (pulse b d z) h := by
  let p := (front X T s.Tag).tens (Slot.id Z)
  let q := (Slot.left (X ⊗ₒ S) Z).comp (back X T s.Tag)
  have a : p.Apart q := apart_extend_right (fb ..) Z
  have left : p.comp (Slot.left _ Z) =
      (Slot.left _ Z).comp (front X T s.Tag) := Slot.tens_comp_left ..
  have right : p.comp (later X T Z) = later X S Z := by
    rw [later, ← Slot.tens_comp, front_left, Slot.id_comp]
    rfl
  have batch : (Slot.left _ Z).end (op b d s) =
      s.batch p q (fun z => (Slot.left _ Z).end (pulse b d z)) := by
    rw [op, s.map_batch, ← left, s.batch_comp]
  have const :
      s.batch p q (fun _ => (later X T Z).end h) =
        (later X S Z).end h := by
    rw [s.batch_const, ← Slot.comp_end, right]
  have dom : p.cut ((Slot.left _ Z).cut ((Slot.left X T).cut U)) =
      (Slot.left _ Z).cut ((Slot.left X S).cut U) := by
    rw [← Slot.comp_cut, left, Slot.comp_cut, front_cut_left]
  unfold testCost
  dsimp only
  rw [batch, ← const, s.batch_mul a, s.batch_mul a, s.batch_sub,
    ← dom, s.eval a (by simp [s.vol])]

private lemma distinct {i j : Fin n} (ne : i ≠ j) :
    ((Slot.left _ T).comp ((b.site i).tens (Slot.id T))).Apart
      ((later X T T).comp ((b.site j).tens (Slot.id T))) := by
  let p := Slot.iso (X.assoc T T).symm
  have l : p.comp ((b.site i).tens (Slot.left T T)) =
      (Slot.left _ T).comp ((b.site i).tens (Slot.id T)) := by
    apply Slot.ext_lr <;> simp [p]
  have r : p.comp ((b.site j).tens (Slot.right T T)) =
      (later X T T).comp ((b.site j).tens (Slot.id T)) := by
    apply Slot.ext_lr <;> simp [p, later]
  rw [← l, ← r]
  exact ((b.joint.apart ne).tens (Slot.apart_left_right ..)).post p

private lemma testCost_bound (U : X.Cut) (z z' : Sample n L) :
    testCost U (pulse b d z) (pulse b d z') ≤
      if z.1 = z'.1 then len U else 0 := by
  split
  · unfold testCost
    refine (Hom.len_map_le ..).trans ?_
    rw [len_slot_eq _ (by simp [d.vol]), len_slot_eq _ (by simp [d.vol])]
  · rename_i ne
    unfold testCost
    dsimp only
    rw [pulse, pulse, Bank.link, Bank.link, Test.place_p, Test.place_p,
      ← Slot.comp_end, ← Slot.comp_end, ((distinct b ne).commute _ _).eq,
      sub_self, Hom.zero_map]
    simp

lemma clash_bound [NeZero n] [NeZero L] (U : X.Cut) (hu : len U = 1) :
    clash (op b d s) U ≤ 1 / (n : ℝ) := by
  change testCost U (op b d s) (op b d s) ≤ _
  rw [peel_right]
  refine expect_le univ_nonempty fun z' _ => ?_
  rw [peel_left]
  refine (expect_le_expect (fun z _ => testCost_bound b d U z z')).trans ?_
  rw [← univ_product_univ, expect_product]
  change (𝔼 i, 𝔼 _j : Fin L, if i = z'.1 then len U else 0) ≤ _
  simp_rw [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, hu]
  simp

end collision

end Rows
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
