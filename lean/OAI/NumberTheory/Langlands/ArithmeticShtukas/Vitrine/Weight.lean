module

public import OAI.NumberTheory.Langlands.Base.BaseSplitting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.VitrineRank
public import OAI.NumberTheory.Langlands.Opp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Shade
import OAI.NumberTheory.Langlands.Sq.SqBasic

/-!
# Rigidity of weight on neutral wires

In particular any authenticated palette's neutral wires have
their literal ranks in **any** passive rank model used for
a rank year. Does not claim all years use such palettes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Weight

open scoped Ac
open LatticeModifications

private theorem bounded {x y : ℝ} (hx : 0 ≤ x)
    (h : ∀ m n : ℕ, n * x ≤ m → n * y ≤ m) :
    y ≤ x := by
  by_contra! e
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (y - x))
  have a := (div_lt_iff₀ (sub_pos.mpr e)).mp hn
  have b := h _ n (Nat.le_ceil _)
  have c := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx)
  linarith

private theorem rigid {A : Type} (r t : A → ℝ)
    (hz : ∃ z, r z = 0 ∧ t z = 0) (hu : ∃ u, r u = 1 ∧ t u = 1)
    (add : ∀ x y, ∃ z, r z = r x + r y ∧ t z = t x + t y)
    (hr : ∀ x, 0 ≤ r x) (ht : ∀ x, 0 ≤ t x)
    (all : ∀ x, 0 ≤ x → ∃ z, r z = x) (same : ∀ x y, r x = r y → t x = t y) :
    ∀ x, t x = r x := by
  obtain ⟨u,hu,hu'⟩ := hu
  have mono x y (h : r x ≤ r y) : t x ≤ t y := by
    obtain ⟨d,hd⟩ := all _ (sub_nonneg.mpr h)
    obtain ⟨z,hz,hz'⟩ := add x d
    rw [← same z y (by rw [hz,hd]; ring),hz']
    exact le_add_of_nonneg_right (ht d)
  have mul (x) (n : ℕ) : ∃ y, r y = n * r x ∧ t y = n * t x := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      obtain ⟨y,hy,hy'⟩ := ih
      simp only [Nat.cast_succ,add_mul,one_mul,← hy,← hy']
      exact add y x
  have le (x) : t x ≤ r x := by
    refine bounded (hr x) fun m n e => ?_
    obtain ⟨a,ha,ha'⟩ := mul x n
    obtain ⟨b,hb,hb'⟩ := mul u m
    rw [← ha', ← mul_one (m : ℝ), ← hu', ← hb']
    exact mono a b (by rw [ha,hb,hu,mul_one]; exact e)
  intro x
  refine le_antisymm (le x) ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (r x)
  obtain ⟨a,ha,ha'⟩ := mul u n
  rw [hu,mul_one] at ha
  rw [hu',mul_one] at ha'
  obtain ⟨b,hb⟩ := all _ (sub_nonneg.mpr hn.le)
  obtain ⟨c,hc,hc'⟩ := add b x
  have h := same c a (by rw [hc,hb,sub_add_cancel,ha])
  rw [hc',ha'] at h
  linarith only [le b,hb,h]

open ArithmeticIntersections Arith

variable [Transverse.BaseStrongAPI] [LargeBatteryAPI] (B : Base) [B.Valid] [B.R.NeutralTensor]

variable {Ω : Store.{0}} {book : ChartBook Ω} (M : PackOn book B.R.N)
    (rich : M.Rich (len B.R.N)) {b} (bank : Ω.Bank b)
    {I : Type} [Countable I]

include rich bank in
theorem spectator (m : Realm B.R) (X Y : I → m.K)
    (x : ∀ i, m.functor.Covered (X i)) (y : ∀ i, m.functor.Covered (Y i))
    (h : ∀ i, len m.K (X i) = len m.K (Y i)) :
    ∃ j, book.loc j ≤ b ∧ ∀ i,
      Nonempty (IsoA (m.functor (M.bat j) ⊗ₒ X i) (m.functor (M.bat j) ⊗ₒ Y i)) := by
  obtain ⟨W,hW,e⟩ := B.splitting I _
    (fun i => SplitRequest.iso m (x i) (y i) (h i))
  obtain ⟨j,hj,⟨a⟩⟩ := single M rich bank W hW
  refine ⟨j,hj,fun i => ?_⟩
  obtain ⟨f⟩ := e i
  let g X := (tBraid _ _).trans ((tLeft X).iso (m.functor.iso a))
  exact ⟨(g _).trans (f.trans (g _).symm)⟩

include rich bank in
theorem neutral (X Y : I → B.R.N)
    (h : ∀ i, len B.R.N (X i) = len B.R.N (Y i)) :
    ∃ j, book.loc j ≤ b ∧ ∀ i, Nonempty (IsoA (M.bat j ⊗ₒ X i) (M.bat j ⊗ₒ Y i)) :=
  spectator B M rich bank (Realm.neutral _) X Y
    (fun _ => TFun.covered ..) (fun _ => TFun.covered ..) h

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K] [TensorMeasured K]

include rich in
theorem weight (m : TFun B.R.N K) (unit : ∀ j, len K (m (M.bat j)) = 1) :
    ∀ X, len K (m X) = len B.R.N X := by
  refine rigid _ _ ?_ ?_ ?_ (len _).nonneg (fun _ => (len _).nonneg _)
    (Transverse.BaseStrongAPI.strong B).all_sizes ?_
  · exact ⟨0, (len _).zero, ((len K).iso m.zeroIso).trans (len K).zero⟩
  · exact ⟨_,len_tUnit _, ((len K).iso m.unit.symm).trans (len_tUnit _)⟩
  · intro X Y
    exact ⟨_, (len _).bip X Y, ((len K).iso (m.bipIso ..)).trans ((len K).bip ..)⟩
  · intro X Y h
    obtain ⟨j,-,e⟩ := neutral B M rich Ω.bank_top (fun _ : Unit => X) (fun _ => Y) (fun _ => h)
    obtain ⟨a⟩ := e ()
    have h := (len K).iso ((m.mul ..).trans ((m.iso a).trans (m.mul ..).symm))
    simpa only [len_tObj,unit,one_mul] using h

open Couture
variable {S : WireSys B.R.N.op} (d : RankDress S M.op)

include rich in
theorem passive_weight : ∀ X, len d.m.cat (d.m.wire X.op) = len B.R.N X := by
  have := Galleries.measured_op d.m.cat
  refine weight B M rich d.m.wire.op fun j => ?_
  exact ((len d.m.cat).sb_top _).symm.trans (d.console.amp.small j)

include rich bank in
theorem passive (X Y : I → d.m.cat)
    (h : ∀ i, len d.m.cat (X i) = len d.m.cat (Y i)) :
    ∃ j, book.loc j ≤ b ∧ ∀ i,
      Nonempty (IsoA (d.m.wire (M.op.bat j) ⊗ₒ X i)
                     (d.m.wire (M.op.bat j) ⊗ₒ Y i)) := by
  have := Galleries.measured_op d.m.cat
  let m : Realm B.R :=
    { K := d.m.cat.op, functor := d.m.wire.op, weight := passive_weight B M rich d }
  have cover (z : d.m.cat) : m.functor.Covered z.op := by
    obtain ⟨x,y,i,e,a,b⟩ := d.m.dense z
    let s := (Sq.epi _ (i.epic_op.mpr a)).seq (.mono _ (e.monic_op.mpr b))
    exact ⟨x.unop, _, s.hi.incl,s.proj,s.hi.incl_monic,s.proj_epic⟩
  obtain ⟨j,hj,eq⟩ := spectator B M rich bank m (fun i => (X i).op) (fun i => (Y i).op)
    (fun _ => cover _) (fun _ => cover _) h
  exact ⟨j,hj,fun i => (eq i).map (fun e => IsoA.unop e.symm)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Weight
