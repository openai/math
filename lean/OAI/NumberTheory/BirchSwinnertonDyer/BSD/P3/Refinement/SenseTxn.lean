module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Accord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Sense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Agreement

/-!
# Refined sensing transactions

Apply the ordinary agreement, reductions and family evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat


namespace P3.Refinement
variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
    (M : Refinement R z c p) {k m n : ℕ}

abbrev accord (n : ℕ) :
    Scalar.Accord (incl z) (R.framem (c.val ^ n)) (M.fplus n) where
  ok := M.le_plus n
  e := M.agree n

abbrev redBase (h : m ≤ n) : (M.fplus n).Rebase (M.fplus m) where
  F := M.plusRedHom h
  ok := M.plusRedHom_supported h
  eq := M.fplus_baseChange h

variable {I : Type} [Finite I] [LinearOrder I]

section Point

abbrev agreeTxn (n : ℕ) (B : AxBlock (Axis z) I) :
    Txn (Obj.change (M.agreeOver n B)) (Twist.ordMap (RefinedPole p))
      ((R.framem (c.val ^ n)).mat B.ord) ((M.fplus n).mat B) :=
  (M.accord n).txn B

abbrev redTxn (h : m ≤ n) (B : AxBlock (Axis z) I) :
    Txn (Obj.change (M.redOver h B.s)) (TMap.id _)
      ((M.fplus n).mat B) ((M.fplus m).mat B) :=
  (M.redBase h).txn B

variable (B : AxBlock (Axis z) I)

theorem redTxn_refl (x : Pt ((M.fplus m).mat B)) :
    (M.redTxn (le_refl m) B).pt x = x :=
  (M.redBase (le_refl m)).self B (RingHom.ext R.red_rfl) x

theorem redTxn_trans (h : m ≤ n) (g : k ≤ m) (x : Pt ((M.fplus n).mat B)) :
    (M.redTxn g B).pt ((M.redTxn h B).pt x) = (M.redTxn (g.trans h) B).pt x :=
  (M.redBase h).trans B (M.redBase g) (M.redBase (g.trans h))
    (RingHom.ext (R.red_red _ _)) x

theorem agreeTxn_red (h : m ≤ n) (x : Pt ((R.framem (c.val ^ n)).mat B.ord)) :
    (M.redTxn h B).pt ((M.agreeTxn n B).pt x) =
      (M.agreeTxn m B).pt ((R.redTxn (pow_dvd_pow _ h) B.ord).pt x) :=
  (M.accord n).rebase (M.accord m) (R.redBase (pow_dvd_pow c.val h)) (M.redBase h)
    rfl (M.agree_red h) B x

def pointTxn (n : ℕ) : Txn (Obj.change (M.point B n)) (Twist.ordMap (RefinedPole p))
    (R.frame.mat B.ord) ((M.fplus n).mat B) :=
  (R.reduceTxn (c.val ^ n) B.ord).chainChange (M.agreeTxn n B)
    (M.point B n) rfl (Twist.ordMap (RefinedPole p)) rfl

theorem pointTxn_pt (n : ℕ) (x : Pt (R.frame.mat B.ord)) :
    (M.pointTxn B n).pt x =
      (M.agreeTxn n B).pt ((R.reduceTxn (c.val ^ n) B.ord).pt x) :=
  (R.reduceTxn (c.val ^ n) B.ord).pt_chainChange (M.agreeTxn n B)
    (M.point B n) rfl (Twist.ordMap (RefinedPole p)) rfl (fun _ => .refl _) x

theorem pointTxn_red (h : m ≤ n) (x : Pt (R.frame.mat B.ord)) :
    (M.redTxn h B).pt ((M.pointTxn B n).pt x) = (M.pointTxn B m).pt x := by
  rw [pointTxn_pt, pointTxn_pt, agreeTxn_red, Realization.reduceTxn_trans]

variable (n)

theorem agree_unit :
    (M.agreeTxn n B).pt ((R.framem (c.val ^ n)).unitPt B.ord) = (M.fplus n).unitPt B :=
  (M.accord n).unit B

theorem point_unit :
    (M.pointTxn B n).pt (R.frame.unitPt B.ord) = (M.fplus n).unitPt B := by
  rw [pointTxn_pt, (R.reduceBase _).unit, agree_unit]

section
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {B} {C : AxBlock (Axis z) J}
  {D : AxBlock (Axis z) K}

theorem agree_grow {e} (h : B.Sub e C)
    (x : Pt ((R.framem (c.val ^ n)).mat B.ord)) :
    (M.agreeTxn n C).pt (((R.framem (c.val ^ n)).grow e h.ord).pt x) =
      ((M.fplus n).grow e h).pt ((M.agreeTxn n B).pt x) := by
  exact (M.accord n).grow h x

theorem agree_stack {e f}
    (h : B.Sub e D) (l : C.Sub f D)
    (hd : Disjoint B.s C.s)
    (x : Pt ((R.framem (c.val ^ n)).mat B.ord))
    (y : Pt ((R.framem (c.val ^ n)).mat C.ord)) :
    (M.agreeTxn n D).pt (((R.framem (c.val ^ n)).stack e f
      h.ord l.ord (AxBlock.disjoint_ord hd)).pt x y) =
      ((M.fplus n).stack e f h l hd).pt
        ((M.agreeTxn n B).pt x) ((M.agreeTxn n C).pt y) := by
  exact (M.accord n).stack h l hd x y
end

section
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {B} {C : AxBlock (Axis z) J}
  {D : AxBlock (Axis z) K}

theorem point_grow {e} (h : B.Sub e C)
    (x : Pt (R.frame.mat B.ord)) :
    (M.pointTxn C n).pt ((R.frame.grow e h.ord).pt x) =
      ((M.fplus n).grow e h).pt ((M.pointTxn B n).pt x) := by
  rw [pointTxn_pt, pointTxn_pt, (R.reduceBase _).grow, agree_grow]

theorem point_stack {e f}
    (h : B.Sub e D) (l : C.Sub f D)
    (hd : Disjoint B.s C.s)
    (x : Pt (R.frame.mat B.ord))
    (y : Pt (R.frame.mat C.ord)) :
    (M.pointTxn D n).pt ((R.frame.stack e f
      h.ord l.ord (AxBlock.disjoint_ord hd)).pt x y) =
      ((M.fplus n).stack e f h l hd).pt
        ((M.pointTxn B n).pt x) ((M.pointTxn C n).pt y) := by
  rw [pointTxn_pt, pointTxn_pt, pointTxn_pt, (R.reduceBase _).stack, agree_stack]
end

end Point

variable {ι : Type}

/-- VP palette increase into refined window. -/
abbrev fagreeOver (n : ℕ) (b : Budget ι) (B : ι → AxBlock (Axis z) I) :
    VP (R.plotMod (c.val ^ n)) b (fun i => R.paletteMod _ (B i).ord.s) ⥤
    VP (R.plotMod (c.val ^ n)) b (fun i => M.palettePlus n (B i).s) :=
  VP.enlarge (fun i => show R.paletteMod _ (B i).ord.s ≤ _ from M.le_plus n (B i).s)

abbrev fagreeTxn (n : ℕ) (b : Budget ι) (B : ι → AxBlock (Axis z) I) :
    Txn (Obj.change (M.fagreeOver n b B)) (Twist.fordMap (RefinedPole p) b.u)
      ((R.framem (c.val ^ n)).fmat b (fun i => (B i).ord)) ((M.fplus n).fmat b B) :=
  (M.accord n).ftxn b B

abbrev fredTxn (h : m ≤ n) (b : Budget ι) (B : ι → AxBlock (Axis z) I) :=
  (M.redBase h).ftxn b B

variable (b : Budget ι)

variable (B : ι → AxBlock (Axis z) I)

theorem fredTxn_refl (x : Pt ((M.fplus m).fmat b B)) :
    (M.fredTxn (le_refl m) b B).pt x = x :=
  (M.redBase (le_refl m)).fself b B (RingHom.ext R.red_rfl) x

theorem fredTxn_trans (h : m ≤ n) (g : k ≤ m) (x : Pt ((M.fplus n).fmat b B)) :
    (M.fredTxn g b B).pt ((M.fredTxn h b B).pt x) = (M.fredTxn (g.trans h) b B).pt x :=
  (M.redBase h).ftrans b B (M.redBase g) (M.redBase (g.trans h))
    (RingHom.ext (R.red_red _ _)) x

theorem fagreeTxn_red (h : m ≤ n) (x : Pt ((R.framem (c.val ^ n)).fmat b (fun i => (B i).ord))) :
    (M.fredTxn h b B).pt ((M.fagreeTxn n b B).pt x) =
      (M.fagreeTxn m b B).pt ((R.fredTxn (pow_dvd_pow _ h) b (fun i => (B i).ord)).pt x) :=
  (M.accord n).frebase (M.accord m) (R.redBase (pow_dvd_pow c.val h)) (M.redBase h)
    rfl (M.agree_red h) b B x

section
variable (n)

theorem fagree_unit :
    (M.fagreeTxn n b B).pt ((R.framem (c.val ^ n)).funitPt b (fun i => (B i).ord)) =
      (M.fplus n).funitPt b B :=
  (M.accord n).funit b B

theorem agree_eval (i : ι)
    (x : Pt ((R.framem (c.val ^ n)).fmat b (fun i => (B i).ord))) :
    (M.agreeTxn n (B i)).pt
      (((R.framem (c.val ^ n)).eval b (fun i => (B i).ord) i).pt x) =
    ((M.fplus n).eval b B i).pt ((M.fagreeTxn n b B).pt x) :=
  (M.accord n).eval b B i x

theorem fagree_reidx {κ : Type} {b' : Budget κ}
    (f : κ → ι) (le : (b.comp f).Le b') (lin : Bound.Lin b'.u (b.u ∘ f))
    (x : Pt ((R.framem (c.val ^ n)).fmat b (fun i => (B i).ord))) :
    (M.fagreeTxn n b' (fun j => B (f j))).pt
      (((R.framem (c.val ^ n)).reidx (fun i => (B i).ord) f le lin).pt x) =
    ((M.fplus n).reidx B f le lin).pt ((M.fagreeTxn n b B).pt x) :=
  (M.accord n).reidx b B f le lin x

section
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {B} {C : ι → AxBlock (Axis z) J}
  {D : ι → AxBlock (Axis z) K}

theorem fagree_grow {e} (h : ∀ i, (B i).Sub e (C i))
    (x : Pt ((R.framem (c.val ^ n)).fmat b (fun i => (B i).ord))) :
    (M.fagreeTxn n b C).pt (((R.framem (c.val ^ n)).fgrow b e (fun i => (h i).ord)).pt x) =
      ((M.fplus n).fgrow b e h).pt ((M.fagreeTxn n b B).pt x) := by
  exact (M.accord n).fgrow b h x

theorem fagree_stack {e f}
    (h : ∀ i, (B i).Sub e (D i)) (l : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (x : Pt ((R.framem (c.val ^ n)).fmat b (fun i => (B i).ord)))
    (y : Pt ((R.framem (c.val ^ n)).fmat b (fun i => (C i).ord))) :
    (M.fagreeTxn n b D).pt (((R.framem (c.val ^ n)).fstack b e f
      (fun i => (h i).ord) (fun i => (l i).ord) (fun i => AxBlock.disjoint_ord (hd i))).pt x y) =
      ((M.fplus n).fstack b e f h l hd).pt
        ((M.fagreeTxn n b B).pt x) ((M.fagreeTxn n b C).pt y) := by
  exact (M.accord n).fstack b h l hd x y
end
end

def senseTxn (n : ℕ) (i : ι) :
    Txn (Obj.change (M.sense b B n i))
      ((Twist.evalMap b.u i).trans (Twist.ordMap (RefinedPole p)))
      (R.frame.fmat b (fun i => (B i).ord)) ((M.fplus n).mat (B i)) :=
  (R.frame.eval b (fun i => (B i).ord) i).chainChange (M.pointTxn (B i) n)
    (M.sense b B n i) rfl _ rfl

theorem senseTxn_pt (n : ℕ) (i : ι)
    (x : Pt (R.frame.fmat b (fun i => (B i).ord))) :
    (M.senseTxn b B n i).pt x =
      (M.pointTxn (B i) n).pt ((R.frame.eval b (fun i => (B i).ord) i).pt x) :=
  (R.frame.eval b (fun i => (B i).ord) i).pt_chainChange (M.pointTxn (B i) n)
    (M.sense b B n i) rfl _ rfl (fun _ => .refl _) x

theorem senseTxn_red (h : m ≤ n) (i : ι)
    (x : Pt (R.frame.fmat b (fun i => (B i).ord))) :
    (M.redTxn h (B i)).pt ((M.senseTxn b B n i).pt x) =
      (M.senseTxn b B m i).pt x := by
  rw [senseTxn_pt, senseTxn_pt, pointTxn_red]

variable (n)

theorem sense_unit (i : ι) :
    (M.senseTxn b B n i).pt (R.frame.funitPt b (fun i => (B i).ord)) =
      (M.fplus n).unitPt (B i) := by
  rw [senseTxn_pt, R.frame.eval_unit, point_unit]

theorem sense_reidx {κ : Type} {b' : Budget κ}
    (f : κ → ι) (le : (b.comp f).Le b') (lin : Bound.Lin b'.u (b.u ∘ f)) (j : κ)
    (x : Pt (R.frame.fmat b (fun i => (B i).ord))) :
    (M.senseTxn b' (fun j => B (f j)) n j).pt
      ((R.frame.reidx (fun i => (B i).ord) f le lin).pt x) =
    (M.senseTxn b B n (f j)).pt x := by
  rw [senseTxn_pt, senseTxn_pt, R.frame.eval_reidx (B := fun i => (B i).ord)]

section
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {B} {C : ι → AxBlock (Axis z) J}
  {D : ι → AxBlock (Axis z) K}

theorem sense_grow (i : ι) {e} (h : ∀ i, (B i).Sub e (C i))
    (x : Pt (R.frame.fmat b (fun i => (B i).ord))) :
    (M.senseTxn b C n i).pt ((R.frame.fgrow b e (fun i => (h i).ord)).pt x) =
      ((M.fplus n).grow e (h i)).pt ((M.senseTxn b B n i).pt x) := by
  rw [senseTxn_pt, senseTxn_pt, R.frame.eval_grow, point_grow]

theorem sense_stack (i : ι) {e f}
    (h : ∀ i, (B i).Sub e (D i)) (l : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (x : Pt (R.frame.fmat b (fun i => (B i).ord)))
    (y : Pt (R.frame.fmat b (fun i => (C i).ord))) :
    (M.senseTxn b D n i).pt ((R.frame.fstack b e f
      (fun i => (h i).ord) (fun i => (l i).ord) (fun i => AxBlock.disjoint_ord (hd i))).pt x y) =
      ((M.fplus n).stack e f (h i) (l i) (hd i)).pt
        ((M.senseTxn b B n i).pt x) ((M.senseTxn b C n i).pt y) := by
  rw [senseTxn_pt, senseTxn_pt, senseTxn_pt, R.frame.eval_stack, point_stack]
end

end P3.Refinement
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
