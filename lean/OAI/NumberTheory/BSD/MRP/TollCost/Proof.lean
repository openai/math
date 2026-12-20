module

import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.MRP.MoveProd
import OAI.NumberTheory.BSD.MRP.BankLaws
import OAI.NumberTheory.BSD.MRP.Match.All
public import OAI.NumberTheory.BSD.MRP.TollCost.Spec
import OAI.NumberTheory.BSD.MRP.MuxBasic
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C05.Flags.SectorTransfer

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP.TollCost
open ShaFiniteness Stage Stage.Obj HeckeWeil.AR
open scoped Function

variable {C : Stage} [C.Full] {X Y : C.Obj}

-- Price normalization
def fee (F : X.Flt) (w : ℝ) (u : X.End) : ℝ :=
  move F u / √X.vol / w

section

variable [C.Tensor] [C.TensorFlat] [C.TensorVol] {Z : C.Obj}

lemma cylinder (p : Slot X Y) : Embed p.aux.vol p.cut where
  nonneg := p.aux.vol_nonneg
  mono := p.cut_mono
  top := p.cut_top
  inf := p.cut_inf
  len_eq U := by rw [p.len_cut, mul_comm]

lemma inflate {u : X.End} (hu : IsUnit u)
    (p : Slot X Y) (h : 0 < Y.vol) (F : X.Flt) (w : ℝ) :
    fee (pushF p.cut F) w (p.end u) = fee F w u := by
  have hp : 0 < √p.aux.vol := Real.sqrt_pos.mpr (p.aux_vol_pos h)
  rw [fee, move_embed hu (hu.map p.end) (cylinder p) (fun t => (p.cut_map _ _).symm),
      p.vol, mul_comm X.vol, Real.sqrt_mul p.aux.vol_nonneg,
      mul_div_mul_left _ _ hp.ne', fee]

-- Flag extension by spectators
def flag (F : X.Flt) (Y : C.Obj) : (X ⊗ₒ Y).Flt :=
  pushF Y.tensRight.cut F

lemma cut_flag (F : X.Flt) (Y : C.Obj) (t : ℝ) :
    cut (flag F Y) t = cut F t ⊗ₛ ⊤ := by
  have e : Y.tensRight.cut = (Slot.left X Y).cut :=
    funext fun U => by rw [Slot.left_cut, tensRight_cut]
  rw [flag, e, ← Slot.left_cut]
  exact (cylinder _).toPush.cut_push (Y := (X ⊗ₒ Y).Flt) _ _

lemma inflate_flag (p : Slot Y Z) (F : X.Flt) :
    pushF ((Slot.id X).tens p).cut (flag F Y) = flag F Z := by
  apply cut_ext
  intro t
  refine ((cylinder _).toPush.cut_push (Y := (X ⊗ₒ Z).Flt) _ _).trans ?_
  rw [cut_flag, cut_flag, Slot.tens_cut, Slot.id_cut, Slot.cut_top]

lemma free (F : X.Flt) (g : Y.End) :
    X.id ⊗ₕ g ∈ cheap (flag F Y) := by
  apply mem_cheap.mpr
  intro t
  rw [cut_flag, Hom.Stable, Hom.map_tens, Hom.id_map]
  exact Cut.tens_mono le_rfl le_top

end

section
omit [C.Full]

lemma read_mux [C.Tensor] {S : Type} [Finite S] (A : S → C.Obj)
    (r : S → Y.End) (s : S) :
    (maskHom A {s} ⊗ₕ Y.id) * (mux A Y r) =
    ((C.pi A).id ⊗ₕ r s) * (maskHom A {s} ⊗ₕ Y.id) := by
  classical
  rw [← mux_mask, ← mux_const, ← map_mul, ← map_mul]
  refine congrArg _ (funext fun t => ?_)
  change (if t ∈ ({s} : Set S) then 1 else 0) * r t =
    r s * (if t ∈ ({s} : Set S) then 1 else 0)
  by_cases h : t = s
  · subst t
    simp
  · simp [h]
end

-- Scalar cleanups
lemma root_bound {m L w n δ V : ℝ}
    (hL : 0 ≤ L) (hw : 0 < w) (hn : 0 ≤ n) (hs : L * √n ≤ w)
    (hd : 0 ≤ δ) (hv : 0 < V)
    (h : m ^ 2 ≤ n * (4 * L ^ 2 * (δ * V))) :
    m / √V / w ≤ 4 * √δ := by
  rw [div_le_iff₀ hw, div_le_iff₀ (Real.sqrt_pos.mpr hv)]
  calc
    m ≤ √(n * (4 * L ^ 2 * (δ * V))) := Real.le_sqrt_of_sq_le h
    _ = 2 * √δ * (L * √n) * √V := by
        rw [Real.sqrt_mul hn, Real.sqrt_mul' _ (mul_nonneg hd hv.le),
          Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_mul hd,
          Real.sqrt_sq hL, show √(4:ℝ) = 2 by
            rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
    _ ≤ _ := by gcongr; norm_num

lemma bit_bound {m V W w k : ℝ}
    (hv : 0 < V) (hw' : 0 < W) (hw : 0 < w)
    (h : m ≤ 2 * √(W * k)) :
    m / √(V * W) / w ≤ 2 * √k / √V / w := by
  rw [Real.sqrt_mul hv.le]
  refine div_le_div_of_nonneg_right ?_ hw.le
  rw [mul_comm, div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rwa [div_le_iff₀ (Real.sqrt_pos.mpr hw'), mul_assoc, mul_comm (√k),
    ← Real.sqrt_mul hw'.le]

/-! ## Joint actions -/

variable [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]
  {S ι : Type} [Fintype S] [Fintype ι]
  {B B' : Bank C ι} {A : S → C.Obj}
  (π : S → Equiv.Perm ι) (F : (C.pi A).Flt)

def price (w : ℝ) (u : B.End) : ℝ :=
  fee (flag F B.obj) w (B.actAll A π u)

lemma free_one (s : B.EndL) (i : ι) :
    B.actOne A π i (B.inL s) ∈ cheap (flag F B.obj) := by
  rw [B.actOne_inL]
  apply free

lemma free_all (s : B.EndL) :
    B.actAll A π (B.inL s) ∈ cheap (flag F B.obj) := by
  rw [B.actAll_prod]
  exact cheap_ncp (free_one π F s) _ _

omit [C.Full] [C.TensorFlat] [Slot.Core C] in
lemma pos (hx : 0 < (C.pi A).vol) (B : Bank C ι) :
    0 < (C.pi A ⊗ₒ B.obj).vol := by
  rw [TensorVol.vol_tens]
  exact mul_pos hx B.obj_pos

lemma price_push (w : ℝ) (hx : 0 < (C.pi A).vol)
    (e : Enlarge B B') {u : B.End} (hu : IsUnit u) :
    price π F w (e.push u) = price π F w u := by
  rw [price, ← e.total_actAll, ← inflate_flag e.total]
  exact inflate (hu.map _) _ (pos hx _) _ _

omit [C.TensorFlat] in
lemma apart (A : S → C.Obj) {i j : ι} (h : i ≠ j) (u v : B.End) :
    Commute (B.actOne A π i u) (B.actOne A π j v) :=
  B.commute_actOne A π h u v

lemma price_ut {w : ℝ} (hw : 0 < w) {u v : B.End} {p : B.EndL}
    (hu : IsUnit u) (hv : IsUnit v) (hp : p * p = p)
    (hc : Commute v (B.inL p))
    (h₁ : u * B.inL p = v * B.inL p)
    (h₂ : (1 - B.inL p) * u = (1 - B.inL p) * v) :
    price π F w v ≤ price π F w u := by
  simp only [price, fee, B.actAll_prod]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hw.le
  refine move_ncp_triangular
    (fun i => hu.map _) (fun i => hv.map _)
    (fun i j h => apart π A h (B.inL p) _) (fun i j h => apart π A h (B.inL p) _)
    (fun i => by rw [← map_mul, ← map_mul, hp]) (free_one π F p)
    (fun i => by rw [← map_mul, ← map_mul, h₁]) ?_ _ _ _
  intro i
  rw [← map_one (B.actOne A π i), ← map_sub, ← map_mul, ← map_mul,
    h₂, ((Commute.one_right v).sub_right hc).eq]

/-! ## Low rank -/

lemma price_rank (hx : 0 < (C.pi A).vol)
    {L w : ℝ} (hL : 0 < L) (hw : 0 < w) (hscale : L * √(Fintype.card ι) ≤ w)
    (hlag : ∀ i j t, (maskHom A {s | π s i = j}).map (cut F t) ≤ cut F (t - L))
    {u : B.End} {δ : ℝ} {s : B.EndL}
    (hu : IsUnit u) (hd : 0 ≤ δ) (hr : (u - 1).RankLE δ)
    (hs : s * s = 1) (hi : (u * B.inL s) * (u * B.inL s) = 1) :
    price π F w u ≤ 4 * √δ := by
  apply root_bound hL.le hw (Nat.cast_nonneg _) hscale hd (pos hx B)
  rw [B.actAll_prod]
  have hm (i : ι) : Mirror (flag F B.obj)
      (B.actOne A π i u) (B.actOne A π i (u * B.inL s)) := by
    have hus : IsUnit s := ⟨⟨s, s, hs, hs⟩, rfl⟩
    rw [map_mul]
    apply mirror_mul (hu.map _) ((hus.map B.inL).map _) (free_one π F s i)
    rw [← map_mul, ← map_mul, hi, map_one]
  refine (move_ncp_sq (fun i => hu.map _) hm (fun _ _ h => apart π A h _ _) _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine ((hm i).move_sq_le (hu.map _) hL.le ?lag).trans ?_
  · -- bounded lag of the one-site action, because it reads a single permutation entry
    intro t
    rw [cut_flag, cut_flag, B.actOne_sum]
    apply Hom.sum_map_le
    intro j _
    rw [Hom.map_tens]
    exact Cut.tens_mono (hlag i j t) le_top
  · -- rank, with no loss from assembling the blocks
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← map_one (B.actOne A π i), ← map_sub]
    exact hr.rk_actOne_le A π i

/-! ## Bit budget

A shear with right-local coefficient, using a left-local bit, is performed
via transporting fresh bits along the permutations. We apply the
abstract ring trick of `move_bit_ncp`.
-/

omit [C.TensorFlat] in
lemma read_one (x : B.EndR) (s : S) (i : ι) :
    (maskHom A {s} ⊗ₕ B.obj.id) * B.actOne A π i (B.inR x) =
      B.actOne A (fun _ => 1) (π s i) (B.inR x) * (maskHom A {s} ⊗ₕ B.obj.id) := by
  rw [B.actOne_inR, B.actOne_inR, read_mux, mux_const]
  rfl

lemma free_right (x : B.EndR) (i : ι) :
    B.actOne A (fun _ => 1) i (B.inR x) ∈ cheap (flag F B.obj) := by
  rw [B.actOne_inR, mux_const]
  apply free

omit [C.TensorFlat] in
lemma commute_lr (A : S → C.Obj) (x : B.EndR) (i j : ι) (y : B.EndL) :
    Commute (B.actOne A π j (B.inR x)) (B.actOne A π i (B.inL y)) := by
  by_cases h : j = i
  · subst j
    exact (B.inL_inR_commute y x).symm.map _
  exact apart π A h _ _

lemma price_bit
    (hx : 0 < (C.pi A).vol) {w : ℝ} (hw : 0 < w)
    (b : BitPair B.EndL) (x : B.EndR) :
    price π F w (1 + B.inL b.e * B.inR x) ≤
      2 * √(permCost π F) / √(C.pi A).vol / w := by
  let a := fun i => (b.map B.inL).map (B.actOne A π i)
  let r := fun i => B.actOne A π i (B.inR x)
  have hj : Pairwise (BitPair.Joint on a) := fun _ _ h =>
    ⟨⟨apart π A h.symm _ _, apart π A h.symm _ _⟩,
     ⟨apart π A h.symm _ _, apart π A h.symm _ _⟩⟩
  have hc : ∀ i j, (a i).Central (r j) :=
    fun i j => ⟨commute_lr π A x i j _, commute_lr π A x i j _⟩
  rw [price, fee, TensorVol.vol_tens]
  apply bit_bound hx B.obj_pos hw
  have cost : permCost π ((piTens A B.obj).mapF (flag F B.obj)) = B.obj.vol * permCost π F :=
    permCost_piTens ..
  rw [← cost, B.actAll_prod]
  simp only [map_add, map_one, map_mul]
  exact move_bit_ncp (flag F B.obj) (piTens A B.obj) π _ (fun s => piTens_maskHom A B.obj {s})
    a hj (free_one π F b.e) (free_one π F b.f)
    r _ (read_one π x) (free_right F x)
    (fun _ _ h => apart π A h _ _) (fun _ _ h => apart _ A h _ _) hc _

/-! ## Assembly -/

lemma produce (hx : 0 < (C.pi A).vol)
    {L w : ℝ} (hL : 0 < L) (hw : 0 < w) (hscale : L * √(Fintype.card ι) ≤ w)
    (hlag : ∀ i j t, (maskHom A {s | π s i = j}).map (cut F t) ≤ cut F (t - L)) :
    ∃ T : Toll C ι, T.bit = 2 * √(permCost π F) / √(C.pi A).vol / w ∧
      ∀ (B : Bank C ι) (u : B.End),
        move (flag F B.obj) (B.actAll A π u) =
          T.cost u * w * √((C.pi A).vol * B.obj.vol) := by
  refine ⟨{
    bit := _
    bit_nonneg := ?nonneg
    cost := price π F w
    cost_nonneg := ?norm
    cost_mul := ?mul
    cost_inv := ?inv
    cost_push := price_push π F w hx
    cost_inL := ?free
    cost_bit := price_bit π F hx hw
    cost_rank := price_rank π F hx hL hw hscale hlag
    cost_ut := price_ut π F hw
  }, rfl, ?eq⟩
  case nonneg => positivity
  case norm =>
    intro B u
    exact div_nonneg (div_nonneg (move_nonneg ..) (Real.sqrt_nonneg _)) hw.le
  case mul =>
    intro B u v hu hv
    unfold price fee
    rw [map_mul, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (move_mul_le _ (hu.map _) (hv.map _)) (Real.sqrt_nonneg _))
      hw.le
  case inv =>
    intro B u v h g
    have hu : IsUnit u := ⟨⟨u, v, h, g⟩, rfl⟩
    have hv : IsUnit v := ⟨⟨v, u, g, h⟩, rfl⟩
    unfold price fee
    rw [move_inverse _ (hu.map (B.actAll A π)) (hv.map _) (by rw [← map_mul, h, map_one])]
  case free =>
    intro B s hs
    rw [price, fee, move_eq_zero ((hs.map B.inL).map _) (free_all π F s), zero_div, zero_div]
  case eq =>
    intro B u
    change _ = price π F w u * w * _
    rw [price, fee, div_mul_cancel₀ _ hw.ne', ← TensorVol.vol_tens,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos hx B)).ne']

end OAI.NumberTheory.BSD.MRP.TollCost

namespace OAI.NumberTheory.BSD.MRP.TollCost

public theorem concrete : ConcreteToll := ⟨produce⟩

end OAI.NumberTheory.BSD.MRP.TollCost
