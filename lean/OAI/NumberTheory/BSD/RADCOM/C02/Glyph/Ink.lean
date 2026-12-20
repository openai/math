module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.CastGoal
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Spec
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Stencil
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mtrx
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTransport
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsJoin
import OAI.NumberTheory.HeckeWeil.AR.Idempotent
import OAI.NumberTheory.HeckeWeil.G.Mix
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! # Crossing from graph stage to category -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology


open C03.Casting

variable {P : Type} {ν : P → ℝ} {W : Coh}

section

variable {S : Stage ν}

lemma isInd_of_act {A B : S.F} {x : S.X A} {g : A ⟶ᵍ B} (h : IsInd (g ▷ᵍ x)) : IsInd x := by
  rw [IsInd, ← le_act_iff g, ← le_act_iff g x]
  simp only [IsInd, Web.size_act, len_act] at h
  simpa only [Web.act_zero, act_anchor] using h

lemma isInd_of_mix {A : S.F} {I : Slots} {g : I.GLQ} {x : S.X (S.F.copy I ▣ A)}
    (h : IsInd (mix I g x)) : IsInd x := by
  rw [IsInd, ← mix_le_iff I g, ← mix_le_iff I g x]
  simp only [IsInd, size_mix, len_mix] at h
  simpa only [mix_zero, mix_anchor] using h

variable [W.G.Linear ℚ] {sh : P → ℝ → W.C.Ob → W.C.Ob}
variable {A : S.F} {B : W.C.Ob} (d : Deck S sh A B)

lemma cut_stack_axis (I : Slots) (src : I → Bool) :
    (d.slots I).cut (G.stack I (fun i => if src i then anchor 1 else 0)) =
      ((W.η.ob B).colsStack I).box
        (fun i => if src i then (W.η.ob B).full else ⊥) := by
  rw [d.raw_stack]
  · congr 1; funext; split
    · exact d.raw.cut_one
    · exact d.raw.cut_zero
  · intro; split
    · exact isInd_one
    · exact isInd_zero

lemma cut_perm (I L : Slots) (e : I ≃ L) (x : S.X (S.F.copy I ▣ A)) (hx : IsInd x)
    (y : L → W.G.El) :
    ((W.η.ob B).colsStack L).pack y ∈
        (d.slots L).cut (S.F.rowsPerm A I L e ▷ᵍ x) ↔
      ((W.η.ob B).colsStack I).pack (fun i => y (e i)) ∈ (d.slots I).cut x := by
  let s := (W.η.ob B).colsStack I
  let t := (W.η.ob B).colsStack L
  rw [d.cut_perm I L e hx (s.compare (t.reindex e)) ⟨rfl,rfl⟩ (s.compare_inc _ rfl)]
  rw [← t.reindex_pack e y, ← s.compare_pack (t.reindex e) rfl]
  exact (s.iso_compare (t.reindex e) rfl).mono.apply_mem_map_iff (s.pack_mem _)

lemma cut_sum (J I L : Slots) (e : (J × I) ≃ L)
    (x : J → S.X (S.F.copy I ▣ A)) (hx : ∀ j, IsInd (x j)) (y : L → W.G.El) :
    let u := S.F.rowsPerm A (J.prod I) L e ▷ᵍ
      (S.F.rowsFuse A J I ▷ᵍ G.stack J x)
    IsInd u →
      (((W.η.ob B).colsStack L).pack y ∈ (d.slots L).cut u ↔
        ∀ j, ((W.η.ob B).colsStack I).pack (fun i => y (e (j,i))) ∈ (d.slots I).cut (x j)) := by
  let X := W.η.ob B
  dsimp only; intro hu
  rw [cut_perm d _ _ e _ (isInd_of_act hu),
    d.cut_stack J I hx _ (X.colsJoin_on J I) (X.colsJoin_inc J I),
    ← (X.colsPair J I).compare_pack (X.colsStack (J × I)) rfl]
  refine ((X.iso_colsJoin J I).mono.apply_mem_map_iff ((X.colsPair J I).pack_mem _)).trans ?_
  simp only [Ob.colsPair, Stack.prod_pack]
  rw [Stack.mem_box, and_iff_right (Stack.pack_mem _ _)]
  apply forall_congr'; intro j; rw [Stack.pr_pack_of_mem]
  intro; exact Stack.pack_mem _ _

abbrev diagPt (S : Stage ν) (A : S.F) : S.X (S.F.copy .two ▣ A) :=
  mix .two (Slots.two.dual dualShear)
    (G.stack .two (fun i => if Bool.not i then anchor 1 else 0))

lemma cut_diag (h : IsInd (diagPt S A)) {x} (hx : x ∈ (W.η.ob B).full) :
    ((W.η.ob B).colsStack Slots.two).pack (fun _ => x) ∈
      (d.slots .two).cut (diagPt S A) := by
  classical
  let X := W.η.ob B
  let s := X.colsStack Slots.two
  have ht (i : Slots.two) :
      LinearMap.toMatrix' (Slots.two.dual dualShear).toLinearMap i (false : Slots.two) = 1 := by
    erw [Slots.two.toMatrix'_dual dualShear, Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    cases i <;> simp [dualShear]
  unfold diagPt
  rw [d.cut_mix _ _ (isInd_of_mix h), cut_stack_axis d .two Bool.not]
  refine Arr.mem_map.mpr ⟨s.inc false x, s.inc_mem_box ?_, ?_⟩
  · exact hx
  · refine s.el_ext ?_ (s.pack_mem _) ?_
    · wt
    intro i
    rw [Stack.pr_pack, ← Arr.comp_apply, ← Arr.comp_apply,
      Arr.comp_assoc, X.pr_mtrx_inc, ht, Ob.sca_one]
    rfl

lemma cut_ctrl_diag (g : Slots.two → (A ⟶ᵍ A))
    (h : IsInd (S.F.ctrl .two g ▷ᵍ diagPt S A)) {x} (hx : x ∈ (W.η.ob B).full) :
    ((W.η.ob B).colsStack Slots.two).pack (fun i => W.η.arr (d.act (g i)) x) ∈
      (d.slots .two).cut (S.F.ctrl .two g ▷ᵍ diagPt S A) := by
  rw [d.cut_ctrl _ _ (isInd_of_act h)]
  exact Arr.mem_map.mpr ⟨_, cut_diag d (isInd_of_act h) hx,
    Stack.diag_pack _ _ (fun _ => W.η.arr_on (d.act_on _)) _⟩

end

variable {F : NF} {S : Stage ν} (w : S.Windows)
  {v : P → F → ℝ} {active : P → Prop} (a : Witness F v active S 1)

def plot {I n} (c : Code F I n) :
    (S.rev w).X (reg a.A I n) := ⟨a.g c⟩

lemma ind {I n} (c : Code F I n) : IsInd (plot w a c) :=
  ⟨(a.laws.range c).2, (a.laws.range c).1, by
    change size (a.g c)^2 = -len (a.g c)
    simpa using a.laws.shape c⟩

lemma bound {I n} (c : Code F I n) : (S.rev w).h (plot w a c) ≤ ↑(c.price 1) :=
  a.bound c

lemma fin {I n} (c : Code F I n) : (S.rev w).h (plot w a c) ≠ ⊤ :=
  ((bound w a c).trans_lt (WithTop.coe_lt_top _)).ne

lemma plot_sum {J I L : Slots} {n} {e : (J × I) ≃ L}
    {c : J → Code F I n} {u : Code F L n} (h : Code.Sum e c u) :
    plot w a u = (S.rev w).F.rowsPerm _ (J.prod I) L e ▷ᵍ
      ((S.rev w).F.rowsFuse _ J I ▷ᵍ G.stack J (fun j => plot w a (c j))) := by
  apply Rev.ext
  have := a.laws.sum J I L n e c u h
  rw [sumGate, Web.act_seq] at this
  exact this

lemma plot_axis {I n} (c : Code F I n) (hm : ∀ D, c.mat D = 0) :
    plot w a c = G.stack I (fun i => if c.src i then anchor 1 else 0) := by
  apply Rev.ext
  refine (a.laws.axes c hm).trans ?_
  change _ = G.stack I (fun i => (if c.src i then (anchor 1 : (S.rev w).X _) else 0).val)
  congr 1; funext; split <;> rfl

abbrev twistGate (n m k) (h : n+m = k) :
    Slots.two → (powReg a.A k ⟶ᵍ powReg a.A k)
  | false => S.F.id _
  | true => (powGlue a.A n m k h)⁻¹ᵍ ≫ᵍ S.F.swap _ _ ≫ᵍ powGlue a.A m n k (by omega)

lemma plot_swap {n m k} {h : n+m=k} {c : Code F .two k} (hc : Code.Swap n m k h c) :
    plot w a c = (S.rev w).F.ctrl .two (twistGate a n m k h) ▷ᵍ diagPt (S.rev w) _ := by
  apply Rev.ext
  refine (a.laws.swap n m k h c hc).trans ?_
  change _ = S.F.ctrl .two (twistGate a n m k h) ▷ᵍ
    mix _ (Slots.two.dual (Slots.two.dual dualShear))
      (G.stack .two (fun i => (if Bool.not i then
        (anchor 1 : (S.rev w).X _) else 0).val))
  rw [Slots.dual_dual]
  unfold pairStack
  congr 3
  funext i; cases i <;> rfl

variable [W.Strict] {B : W.C.Ob}

lemma rk (hb : W.r B = 1) (n : ℕ) (I : Slots) :
    W.r ((B^n).cols I) = Fintype.card I := by
  unfold Coh.r at *
  have hn : (W.η.ob (B^n)).rk = 1 := by
    induction n with
    | zero => rw [pow_zero, W.η.ob_one, Ob.rk_one]
    | succ n ih => rw [pow_succ, W.η.ob_mulT, Ob.rk_mul, ih, hb, one_mul]
  rw [W.η.ob_cols I (W.η.dom_all _), Ob.rk_cols, hn, mul_one, Nat.card_eq_fintype_card]

variable [W.G.Linear ℚ] (q : P → W.Place)
  (r : Power (S.rev w) (fun p => (q p).shift) a.A B)

def ink (r : Power (S.rev w) (fun p => (q p).shift) a.A B) : Stencil W F where
  B := B
  rank := r.rank
  neutral n I := by
    let s := (r.pow n).slots I
    exact ⟨s.bundle, by rw [s.total, zero_mul], fun h => by rw [zero_mul]; exact s.nonpos h⟩
  U := a.U
  fine := a.fine
  cut {I n} c := ((r.pow n).slots I).cut (plot w a c)
  reg c := Item.reg _ (ind w a c) (fin w a c)
  cost {I n} c := by
    have hh := ((r.pow n).slots I).le_deg (ind w a c) (fin w a c)
    rw [rk r.rank, neg_le] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := bound w a c
    cases hm : (S.rev w).h (plot w a c) <;> rw [hm] at this
    · simp at this
    · simpa using this
  lim c d := by
    rw [← Item.cut_inf _ (ind w a c) (ind w a d),
      Item.len_cut _ ((ind w a c).inf (ind w a d)), rk r.rank]
    exact (a.rank c d).const_mul _
  axis c hm := by rw [plot_axis w a c hm, cut_stack_axis]
  sum {J I L n} {_ _ u} h x := by
    have hu := ind w a u
    rw [plot_sum w a h] at hu ⊢
    exact cut_sum (r.pow n) J I L _ _ (fun _ => ind w a _) _ hu
  cyl {I n m k h c u} hc := by
    have hu : plot w a u = cylGate a.A I n m k h ▷ᵍ (plot w a c ⊗ᵍ 0) :=
      Rev.ext (a.laws.cyl I n m k h c u hc)
    rw [hu]
    exact r.cut_right I n m k h (ind w a c)
  swap {n m k h c} hc x hx := by
    have hi := ind w a c
    rw [plot_swap w a hc] at hi ⊢
    convert cut_ctrl_diag (r.pow k) _ hi hx using 2
    funext i
    cases i
    · change x = W.η.arr ((r.pow k).act ((S.rev w).F.id _)) x
      rw [Deck.act_id, W.η.arr_idT]
      exact (Ob.id_apply hx).symm
    · rw [show (r.pow k).act (twistGate a n m k h true) = _ from r.act_swap n m k h,
        W.η.arr_swapT]; rfl

lemma ink_spec [SpecTheory] (wt : ∀ p, (q p).weight = ν p) (p : P) (hp : active p) :
    (ink w a q r).Spec (v p) (q p) := by
  intro I n c d s t close ht hs
  apply ((r.pow n).slots I).spec_eq p (q p) rfl (wt p) ht.le
    (ind w a c) (ind w a d) (fin w a c) (fin w a d)
  exact Rev.ext (a.spec p c d s t hp close ht (by simpa))

public theorem castGoal [SpecTheory] [DecodeStencil] : CastGoal where
  get h graphs _ _ _ q wt supply := by
    obtain ⟨a⟩ := graphs 1 zero_lt_one
    obtain ⟨_,r⟩ := supply.power a.A
    obtain ⟨π,read⟩ := DecodeStencil.get (ink h.windows a q r.some)
    refine ⟨π, fun i hi p v e => read p v (q i) ?_⟩
    rw [funext e]
    exact ink_spec h.windows a q _ wt i hi

end OAI.NumberTheory.BSD.RADCOM.Graph
