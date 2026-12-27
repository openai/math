module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stage

/-!
# The depth grid

For the arithmetic maneuver in P6 we work over a grid including
mixed adjacent depths. There are two coordinates `Beat.pos`, `Beat.neg`
differing by at most one. Positive blocks measured at pos and
negative blocks at neg. The rail uses pos for precision.
Any reindexing moving the two coordinates monotonically
(pos increases, neg decreases) is called a `Beat.Turn`.

The positive objects in the maneuver, at the level of *coefficients*,
are simply pulled from the ordinary samples at pos.
Similarly for negative objects at neg.
This file gives the formalism of these reindexings; used both
by the synthesis and for the geometric maneuver.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open Motion _root_.CategoryTheory CategoryTheory BSD.Bound P3.Vol Log

inductive Beat
| mono (n : ℕ)
| up (n : ℕ)
| down (n : ℕ)

namespace Beat

instance : Inhabited Beat := ⟨mono 0⟩

abbrev pos : Beat → ℕ
  | mono n => n
  | up n => n
  | down n => n+1

abbrev neg : Beat → ℕ
  | mono n => n
  | up n => n+1
  | down n => n

lemma pos_close (b : Beat) : b.pos ≤ b.neg+1 := by
  cases b <;> simp [pos,neg]
  omega

lemma neg_close (b : Beat) : b.neg ≤ b.pos+1 := by
  cases b <;> simp [pos,neg]
  omega

structure Turn where
  beat : Beat → Beat
  pos (b) : b.pos ≤ (beat b).pos
  neg (b) : (beat b).neg ≤ b.neg

instance : CoeFun Turn fun _ => Beat → Beat := ⟨Turn.beat⟩

lemma Turn.close (r : Turn) (b : Beat) : (r b).pos ≤ b.pos + 2 :=
  (r b).pos_close.trans <| Nat.add_le_add_right ((r.neg b).trans b.neg_close) _

end Beat

abbrev Grid := Motion.Place × Beat

namespace Grid

abbrev ahead : Grid → Motion.Place × ℕ := Prod.map id Beat.pos
abbrev behind : Grid → Motion.Place × ℕ := Prod.map id Beat.neg
abbrev diagonal : Motion.Place × ℕ → Grid := Prod.map id Beat.mono

abbrev u : Grid → ℝ := walkParam ∘ ahead

lemma len_cost : Lin u (fun i => i.1.cost) := by
  refine (Lin.refl u).of_le' fun i => le_add_of_nonneg_right (ell_nonneg _)

lemma len_pos : ExpLin u (fun i => i.2.pos) := by
  refine (Lin.refl u).of_le' fun i => ?_
  rw [abs_of_nonneg (ell_nonneg _)]
  exact le_add_of_nonneg_left (abs_nonneg _)

lemma len_neg : ExpLin u (fun i => i.2.neg) :=
  (len_pos.add (.const _ 1)).of_le' fun i =>
    by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast i.2.neg_close

lemma len_behind : Lin u (walkParam ∘ behind) :=
  len_cost.abs.add len_neg.ell

abbrev high : Rise u := ⟨_,len_pos⟩
abbrev low : Rise u := ⟨_,len_neg⟩

abbrev budget := Bgt.basic u
abbrev spend := Spend.ofRise budget high false

abbrev rail := spend.rail

lemma spend_prec (i : Grid) : spend.N i = (i.2.pos : ℝ) := rfl

lemma can : Bgt.plasma.Change budget Prod.fst :=
  Bgt.change_basic _ len_cost

end Grid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid

namespace Beat.Turn

variable (r : Beat.Turn)

abbrev row : Grid → Grid := Prod.map id r

lemma lin : Lin u (u ∘ r.row) :=
  len_cost.abs.add
    ((len_pos.add (.const _ 2)).of_le' (fun i => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast r.close i.2)).ell

lemma back_lin : Lin (u ∘ r.row) u := by
  apply (Lin.refl (u ∘ r.row)).of_le
  intro i
  change |(|i.1.cost|) + ell i.2.pos| ≤ |(|i.1.cost|) + ell (r i.2).pos|
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (ell_nonneg _))]
  apply le_trans _ (le_abs_self _)
  apply add_le_add_right
  rw [ell_le_iff, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (r.pos _)

lemma change : spend.Change spend r.row :=
  Spend.Change.of_le (Bgt.change_basic u r.lin) id (fun _ => Nat.cast_le.mpr (r.pos _))

end Beat.Turn

section regions

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
  [CostLinear ℝ C] {W : C}
  (s : Region W)

namespace Grid

abbrev base := s.base u
abbrev prec : Precision (base s) :=
  ⟨spend.N,spend.nonneg,spend.bound.moderate,false⟩
abbrev pm := (prec s).base

lemma k {s t z : Region W} (h : s.Joint t z) :
    Kronecker (pm s).ctrl (pm t).ctrl (pm z).ctrl :=
  PMBase.kronecker _ _ _
    (PMBase.weaken _ _ (Poly.refl _) (fun _ => h.left) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl))
    (PMBase.weaken _ _ (Poly.refl _) (fun _ => h.right) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl))
    (fun _ => h.comm)

lemma changeAhead : s.stage.Pos.Change (prec s) ahead :=
  .of_le (PBase.can_pull _ _ _ (Poly.refl u)) id (fun _ => le_rfl)

lemma changeBehind : s.stage.Pos.Change (prec s) behind :=
  .soft (PBase.can_pull _ _ _ len_behind.poly) id zero_lt_one (Poly.const _ 1) (by
    intro i
    change 1 * (i.2.pos : ℝ) ≤ i.2.neg + (1:ℝ)
    rw [one_mul]
    exact_mod_cast i.2.pos_close)

lemma changeWalk : (prec s).Change s.stage.Pos diagonal :=
  .of_le (PBase.can_pull _ _ _ (Poly.refl walkParam)) id (fun _ => le_rfl)

abbrev forward : (s.pm false).Cat ⥤ (pm s).Cat :=
  (changeAhead s).functor

abbrev back : (s.pm false).Cat ⥤ (pm s).Cat :=
  (changeBehind s).functor

abbrev walk : (pm s).Cat ⥤ (s.pm false).Cat :=
  (changeWalk s).functor

abbrev point : PCat s.stage ⥤ PCat (base s) :=
  PCat.reindex (PBase.can_pull _ Prod.fst _ len_cost.poly)

abbrev upper (X : PCat s.stage) := (forward s).obj (s.soft X)
abbrev lower (X : PCat s.stage) := (back s).obj (s.soft X)

end Grid

namespace Beat.Turn

variable (r : Beat.Turn)

lemma precChange : (prec s).Change (prec s) r.row :=
  .of_le (PBase.can_pull _ _ _ r.lin.poly) id (fun _ => Nat.cast_le.mpr (r.pos _))

abbrev spin : (pm s).Cat ⥤ (pm s).Cat :=
  (r.precChange s).functor

abbrev shift (d : Rise u) : Rise u := d.pull r.row r.lin

/-- Positive transition: projection. -/
def π (X : PCat s.stage) :
    (r.spin s).obj (upper s X) ⟶ upper s X :=
  (prec s).π ((point s).obj X) (r.shift high).level high.level

/-- Negative transition: inclusion. -/
def ι (X : PCat s.stage) :
    (r.spin s).obj (lower s X) ⟶ lower s X :=
  (prec s).π ((point s).obj X) (r.shift low).level low.level

end Beat.Turn

namespace Grid

lemma stable {X Y : PCat (base s)} {f : X ⟶ Y} (hf : Forward f) :
    (prec s).Stable high.level high.level f :=
  Precision.stable_forward hf le_rfl zero_lt_one (fun i => by
    change 1 * (i.2.pos : ℝ) * 1 ≤ i.2.pos
    simp)

@[reassoc]
lemma project {X Y : PCat s.stage} {f : X ⟶ Y} (hf : Forward f)
    {d : Rise u} (h : high ≤ d) :
    (prec s).cut d.level d.level ((point s).map f) ((stable s (hf.map _)).ok) ≫
        (prec s).π _ d.level high.level =
      (prec s).π _ d.level high.level ≫ (forward s).map (s.read hf) :=
  ((prec s).cut_π _ h).trans ((stable s (hf.map _)).stable _).symm

end Grid

@[reassoc]
lemma Beat.Turn.π_natural (r : Beat.Turn)
    {X Y : PCat s.stage} {f : X ⟶ Y} (hf : Forward f) :
    (r.spin s).map ((forward s).map (s.read hf)) ≫ r.π s Y =
      r.π s X ≫ (forward s).map (s.read hf) :=
  project s hf (d := r.shift high) (fun i => r.pos i.2)



end regions
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
