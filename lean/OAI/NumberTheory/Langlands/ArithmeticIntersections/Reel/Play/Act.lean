module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Play.Echo
public import OAI.NumberTheory.Langlands.Jensen.Expression

/-!
Semantic expression/fee rules on cells in C.
The invariant: echo to D is weak signed / weak paid in D.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Play

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
open LForm BLine Jensen Rack

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]
  {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] [LengthComplete D]
  [GenericKit.{0}]
  [LMS.CompletionTheory.{0}] [FBComplement D]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P Q R : FG C} {L N : LForm P} {M : LForm Q}

@[expose] section

variable (p : Play C D) (U : Set (BLine K)) (g : Gens (FB.system D) K)

def Lit (i : Side) (x : K → Cell L) :=
  CellWeakOn U g i (fun z => p.echo (x z))

def Paid (x : K → Cell L) (d : K → ℝ) :=
  CellWeakPaidOn U g (fun z => p.echo (x z)) d

def Star (x : K → Cell L) :=
  CellMarkOn U g (fun z => p.echo (x z))

/-- A row roster back in C. -/
def cast : Gens (FB.system C) K :=
  fun A => {x | (fun z => p.emb (x z)) ∈ g (p.rows.row A)}

end

variable {p : Play C D} {U V : Set (BLine K)} {g : Gens (FB.system D) K} {i : Side}
  {x x' : K → Cell L} {y : K → Cell M} {d d' : K → ℝ}

namespace Lit

lemma sum (hx : p.Lit U g i x) (hy : p.Lit U g i y) :
    p.Lit U g i (fun z => Cell.sum (x z) (y z)) := by
  unfold Lit at *
  simp only [echo_sum]
  exact ((hx.sum hy).reframe _).rebase _

lemma tensor (hx : p.Lit U g i x) (hy : p.Lit U g i y) :
    p.Lit U g i (fun z => Cell.tensor (x z) (y z)) := by
  unfold Lit at *
  simp only [echo_tensor]
  exact ((hx.tensor hy).reframe _).rebase _

lemma reframe (hx : p.Lit U g i x) (e : IsoA P Q) :
    p.Lit U g i (fun z => Cell.reframe e (x z)) := by
  unfold Lit at *
  simp only [echo_reframe]
  exact (hx.reframe _).rebase _

lemma rebase (hx : p.Lit U g i x) (e : EBT.Same (Finish.mk L) (Finish.mk N)) :
    p.Lit U g i (fun z => EBT.Cell.rebase e (x z)) := by
  unfold Lit at *
  simp only [echo_rebase]
  exact hx.rebase _

lemma project (hx : p.Lit U g .pos x) {f : Mor P Q} (h : f.Epic) :
    p.Lit U g .pos (fun z => Cell.project h (x z)) := by
  unfold Lit at *
  simp only [echo_project]
  exact (hx.project _).rebase _

lemma sup (hx : p.Lit U g .pos x) (hw : p.Lit U g .pos x') :
    p.Lit U g .pos (fun z => x z ⊔ x' z) := by
  unfold Lit at *
  simp only [echo_sup]
  exact hx.sup hw

lemma inf (hx : p.Lit U g .neg x) (hw : p.Lit U g .neg x') :
    p.Lit U g .neg (fun z => x z ⊓ x' z) := by
  unfold Lit at *
  simp only [echo_inf]
  exact hx.inf hw

lemma shift [IsAlgClosed K] (hx : p.Lit U g i x) {f} (hf : HarmOn U f) :
    p.Lit U g i (fun z => shift (x z) (f z)) := by
  unfold Lit at *
  simp only [echo_shift]
  exact hx.shift hf

lemma restrict (hx : p.Lit U g .neg x) {f : Mor Q P} (h : f.Monic) :
    p.Lit U g .neg (fun z => Cell.restrict h (x z)) := by
  unfold Lit at *
  simp only [echo_restrict]
  exact (hx.restrict _).rebase _

end Lit

namespace Paid

lemma sum (hx : p.Paid U g x d) (hy : p.Paid U g y d') :
    p.Paid U g (fun z => Cell.sum (x z) (y z)) (fun z => d z + d' z) := by
  unfold Paid at *
  simp only [echo_sum]
  exact ((hx.sum hy).reframe _).rebase _

lemma reframe (hx : p.Paid U g x d) (e : IsoA P Q) :
    p.Paid U g (fun z => Cell.reframe e (x z)) d := by
  unfold Paid at *
  simp only [echo_reframe]
  exact (hx.reframe _).rebase _

lemma rebase (hx : p.Paid U g x d) (e : EBT.Same (Finish.mk L) (Finish.mk N)) :
    p.Paid U g (fun z => EBT.Cell.rebase e (x z)) d := by
  unfold Paid at *
  simp only [echo_rebase]
  exact hx.rebase _

lemma project (hx : p.Paid U g x d) {f : Mor P Q} (h : f.Epic) :
    p.Paid U g (fun z => Cell.project h (x z)) d := by
  unfold Paid at *
  simp only [echo_project]
  exact (hx.project _).rebase _

lemma sup (hx : p.Paid U g x d) (hw : p.Paid U g x' d') :
    p.Paid U g (fun z => x z ⊔ x' z) (fun z => d z + d' z) := by
  unfold Paid at *
  simp only [echo_sup]
  exact hx.sup hw

lemma inf (hx : p.Paid U g x d) (hw : p.Paid U g x' d') :
    p.Paid U g (fun z => x z ⊓ x' z) (fun z => d z + d' z + rk (x z ⊔ x' z)) := by
  unfold Paid at *
  simp only [echo_inf]
  simpa only [← echo_sup, rk_echo] using hx.inf hw

lemma shift [IsAlgClosed K] (hx : p.Paid U g x d) {f} (hf : HarmOn U f) :
    p.Paid U g (fun z => shift (x z) (f z)) d := by
  unfold Paid at *
  simp only [echo_shift]
  exact hx.shift hf

end Paid

lemma Paid.restrict (hx : p.Paid U g x d) {f : Mor Q P} {k : Mor P R} (s : ShortExactA f k) :
    p.Paid U g (fun z => Cell.restrict s.monic (x z))
      (fun z => d z + rk (Cell.project s.epic (x z))) := by
  unfold Paid at *
  have E (a : Cell L) : rk (Cell.project s.epic a) =
      rk (Cell.project (p.exact_fg s).epic (p.echo a)) := by
    rw [← p.rk_echo, echo_project]
    exact rk_back _ (p.good.form_project p.scale L s.epic)
  simp only [echo_restrict, E]
  exact (hx.restrict (p.exact_fg s)).rebase _

lemma Lit.paid (hx : p.Lit U g .pos x) : p.Paid U g x (fun _ => 0) :=
  CellWeakOn.paid hx

lemma Star.const (a : Cell L) : p.Star U g (fun _ => a) :=
  CellMarkOn.const _

lemma Star.lit (hx : p.Star U g x) : p.Lit U g i x :=
  (CellMarkOn.signed hx i).weak

lemma Lit.of_approx_rdist (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, p.Lit b.set g i w ∧
    ∀ z, pt z ∈ b.set → rdist (x z) (w z) ≤ ε) : p.Lit U g i x :=
  CellWeakOn.of_approx_rdist fun b hb ε he =>
    let ⟨_,hw,k⟩ := h b hb ε he
    ⟨_, hw, fun z hz => (p.rdist_echo _ _).trans_le (k z hz)⟩

lemma Lit.of_approx (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, p.Lit b.set g i w ∧
    ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) : p.Lit U g i x :=
  CellWeakOn.of_approx fun b hb ε he =>
    let ⟨_,hw,k⟩ := h b hb ε he
    ⟨_, hw, fun z hz => (p.isometry_echo.dist_eq _ _).trans_le (k z hz)⟩

section
variable [IsAlgClosed K] [CompleteSpace K] [NatTransferWorks.{0,0}]

lemma Lit.rank (hx : p.Lit U g .pos x) (o : IsOpen U) (hg : On (FB.system D) U g) :
    WPSHOn U (fun z => rk (x z)) := by
  simpa only [rk_echo] using CellWeakOn.rank hx o hg

lemma Lit.neg_rank (hx : p.Lit U g .neg x) (o : IsOpen U) (hg : On (FB.system D) U g) :
    WPSHOn U (fun z => -rk (x z)) := by
  simpa only [rk_echo] using CellWeakOn.neg_rank hx o hg

lemma Lit.gap (hx : p.Lit U g .pos x) (hw : p.Lit U g .neg x')
    (o : IsOpen U) (hg : On (FB.system D) U g) :
    WPSHOn U (fun z => gap (x z) (x' z)) := by
  simpa only [gap_echo] using CellWeakOn.gap hx hw o hg

lemma Paid.wpsh (hx : p.Paid U g x d) (o : IsOpen U) (hg : On (FB.system D) U g) :
    WPSHOn U (fun z => rk (x z) + d z) := by
  simpa only [rk_echo] using CellWeakPaidOn.wpsh hx o hg

end

lemma Star.gen (hg : On (FB.system D) U g)
    {A : Row (FB C)} {u} (hu : u ∈ p.cast g A) :
    p.Star U g (fun z => A.asCell (u z)) := by
  unfold Star
  simp only [echo_asCell]
  exact (hg.markOn hu).asCell.rebase _

variable [IsAlgClosed K] [NatTransferWorks.{0,0}] [TransferAPI.{0,0}] [BT.AptAPI.{0}]

lemma Star.interp (hx : p.Star U g x) (hw : p.Star U g x')
    {t} (ht : HarmOn U t) (ht01 : ∀ z, pt z ∈ U → t z ∈ Set.Icc 0 1)
    (hd : HarmOn U (fun z => dist (x z) (x' z) ^ 2)) :
    p.Star U g (fun z => interp (x z) (x' z) (t z)) := by
  unfold Star at *
  simp only [echo_interp]
  refine hx.interp hw ht ht01 ?_
  simpa only [p.isometry_echo.dist_eq]

lemma lit_expr (hg : On (FB.system D) U g) (hx : CellExpr (p.cast g) U i x) : p.Lit U g i x := by
  induction hx with
  | gen h => exact (Star.gen hg h).lit
  | const => exact (Star.const _).lit
  | geo x y ht ht01 =>
    exact ((Star.const x).interp (.const y) ht ht01 (harmOn_const _)).lit
  | shift _ h a => exact (a hg).shift h
  | reframe _ h a => exact (a hg).reframe h
  | rebase _ h a => exact (a hg).rebase h
  | sum _ _ a b => exact (a hg).sum (b hg)
  | tensor _ _ a b => exact (a hg).tensor (b hg)
  | project _ h a => exact (a hg).project h
  | restrict _ h a => exact (a hg).restrict h
  | sup _ _ a b => exact (a hg).sup (b hg)
  | inf _ _ a b => exact (a hg).inf (b hg)
  | limit u _ h a =>
    exact .of_approx_rdist fun b hb ε he => ⟨_, a b hb ε he (hg.mono hb), h b hb ε he⟩

lemma paid_expr (hg : On (FB.system D) U g) (hx : FeeExpr (p.cast g) U x d) :
    p.Paid U g x d := by
  induction hx with
  | start h => exact (lit_expr hg h).paid
  | reframe _ h a => exact a.reframe h
  | rebase _ h a => exact a.rebase h
  | sum _ _ a b => exact a.sum b
  | project _ h a => exact a.project h
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b
  | restrict _ h a => exact a.restrict h
  | shift _ h a => exact a.shift h

theorem comparison [CompleteSpace K] (p : Play C D) (o : IsOpen U) (hg : On (FB.system D) U g) :
    ExprComparison (p.cast g) U where
  pos hx := (lit_expr hg hx).rank o hg
  neg hx := (lit_expr hg hx).neg_rank o hg
  mixed hx hy := (lit_expr hg hx).gap (lit_expr hg hy) o hg
  fees hx := (paid_expr hg hx).wpsh o hg

end Play

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
