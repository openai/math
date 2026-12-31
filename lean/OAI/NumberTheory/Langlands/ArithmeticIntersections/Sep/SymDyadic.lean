module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Bulk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Palette

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Dyadic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymPowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SymBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardSum

/-!
# Dyadic powers — the cube test, raw product gradient
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

open Assay Page

namespace Sheet.Sym

variable (H : S.Sym s p)

lemma val_sq (x : s.Page p A) (k) : H.val (x.sq k) = 2^k * H.val x := by
  induction k with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ k ih =>
    change H.val ((x.sq k).mul (x.sq k)) = _
    rw [H.mul,ih,pow_succ]
    ring

lemma offset_mul (A D : Row s.C) :
    H.offset (A*D) = H.offset A + H.offset D := by
  rw [offset,offset,offset,← H.mul]
  exact (H.iso (H.volume.theory.mul_origin A D)).symm

lemma offset_sq (A : Row s.C) (k) :
    H.offset (A.sq k) = 2^k * H.offset A := by
  induction k with
  | zero => rw [Row.sq,pow_zero,one_mul]
  | succ k ih =>
    rw [Row.sq,H.offset_mul,ih,pow_succ]
    ring

lemma gap_cat (x y : s.Page p A) :
    H.volume.gap x y = H.val (x.cat y) - H.val y := by
  rw [H.volume_gap]
  congr 1
  exact H.iso (e := .refl A) (x.proj_fold y).iso

end Sheet.Sym

open Half


namespace Sheet.Palette

variable [CharZero F]
  (P : S.Palette p) {u : RawX F P.sites} (raw : ∀ K, P.ink K = u)
  {R T C C' : Type} [Fintype R] [Fintype T] [Fintype C] [Fintype C']
  {d : Tensor.Format P.sites T}
  {x y : s.Page p A} {X : Tri F R T C} {Y : Tri F R T C'}
  {r : ∀ K, R ≃ s.I A.obj K} {t : T ≃ s.Tape p A.grade}

include raw

lemma etching (hx : Etch r t X x) (fit : FitTape d (P.layout.fmt s A.grade) t) :
    P.vol x = u.val d X :=
  tendsto_nhds_unique (P.tendsto_vol _)
    (tendsto_const_nhds.congr fun K => by
      rw [← raw K]
      obtain ⟨_,e⟩ := hx K
      rw [e.eq,(P.law K).reindex d hx.sound _ _ _ _ fit])

lemma lower (hx : Etch r t X x) (hy : Etch r t Y y)
    (fit : FitTape d (P.layout.fmt s A.grade) t)
    (k : ℕ) (w : ℝ) :
    u.val (.pi fun _ => d) (((X.pow (N k)).shift w).cat (Y.pow (N k))) ≤
      P.vol (((x.sq k).shift w).cat (y.sq k)) := by
  apply ge_of_tendsto (P.tendsto_vol _)
  apply Eventually.of_forall
  intro K
  rw [← raw K]
  obtain ⟨_,a⟩ := hx K
  obtain ⟨_,b⟩ := hy K
  let tape := P.layout.fmt s A.grade
  trans (P.ink K).val (.pi fun _ => tape)
    ((((x.tri K).pow (N k)).shift w).cat ((y.tri K).pow (N k)))
  · rw [(((a.pow (N k)).shift _).cat (b.pow (N k))).eq]
    apply le_of_eq
    refine ((P.law K).reindex _ (((hx.sound.pow _).shift _).cat _) _ _ _ _ ?_).symm
    exact fun _ _ _ => forall_congr' fun _ => fit ..
  obtain ⟨_,_,_,_,_,f,go⟩ := replica P.layout A K k
  obtain ⟨_,h,_⟩ := go x
  obtain ⟨_,j,_⟩ := go y
  exact ((h.bump (g := fun _ => w) (fun _ _ => rfl)).cat j).bound (P.law K)
    ((((x.sound K).pow _).shift _).cat _) f

variable {H : S.Sym s p}

lemma bulk (h : H.Against P.vol) : Bulk P.layout u H where
  dominates _ _ _ _ _ _ hx fit := (P.etching raw hx fit).ge.trans (h.dominates _)
  lower _ _ x y _ _ _ _ hx hy fit k w := by
    rw [charts_sq,charts_sq]
    change _ ≤ H.volume.gap ((x.sq k).shift w) (y.sq k)
    rw [H.gap_cat,H.val_sq]
    exact sub_le_sub ((P.lower raw hx hy fit k w).trans (h.dominates _)) le_rfl

lemma touch (h : H.val x = P.vol x) : Touch P.layout u H x :=
  fun _ _ _ _ hx fit => h.trans (P.etching raw hx fit)

end Sheet.Palette

private lemma shift_zero (x : s.Page p A) : x.shift 0 = x := by
  have e : (x.shift 0).tri = x.tri := by
    funext K
    exact Tri.ext rfl (funext fun _ => add_zero _)
  cases x; unfold Page.shift; congr

theorem symPowerAPI : SymPowerAPI where
  lower {F B R T C C'} _ _ _ _ _ _ {S u} raw {s p} H {A x y r t X Y} dom hx hy k := by
    rw [charts_sq,charts_sq,H.gap_cat,H.val_sq]
    refine sub_le_sub (le_trans ?_ (dom _ (2^k) ?_)) le_rfl
    · let P := S.mono p
      have g := P.lower (u:=u.unplaced) (fun K => congrArg Raw.unplaced (raw K))
        hx hy (d := (P.layout.fmt s A.grade).pull t.toEmbedding)
        (fun _ _ _ => Iff.rfl) k 0
      have e : (X.pow (N k)).shift 0 = X.pow (N k) :=
        Tri.ext rfl (funext (fun _ => add_zero _))
      rw [shift_zero,e] at g
      exact g
    · suffices ∀ i, (A.sq i).grade = A.grade ^ (2^i : ℕ) from this _
      intro i; induction i with
      | zero => simp [Row.sq]
      | succ i ih => rw [Row.sq,Row.grade_mul,ih,pow_succ,mul_two,pow_add]

namespace Assay.Page

/-- A binary color on the columns. -/
structure Color (x : s.Page p A) where
  ink : ∀ K, x.Col K → ℝ
  bit : ∀ K j, ink K j = 0 ∨ ink K j = 1

namespace Color

variable {x : s.Page p A} (χ : Color x)

/-- Tally across the factors of a shuffle power. -/
def tot (k K) := x.tally (χ.ink K) k

lemma finite_tot (k) : ∃ s : Finset ℝ, ∀ K j, χ.tot k K j ∈ s := by
  induction k with
  | zero => exact ⟨{0,1}, fun K j => by simp; exact χ.bit K j⟩
  | succ k ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨s.image₂ (· + ·) s, fun K j => ?_⟩
    exact Finset.mem_image₂.mpr ⟨_,h K j.2.1,_,h K j.2.2,rfl⟩

lemma bound (k) (f : ℝ → ℝ) :
    ∃ d, ∀ K j, |f (χ.tot k K j)| ≤ d := by
  obtain ⟨s,h⟩ := χ.finite_tot k
  exact ⟨∑ i ∈ s, |f i|, fun K j => Finset.single_le_sum (f := fun i => |f i|) (by intros; positivity) (h K j)⟩

/-- One-color twist page. -/
@[instance_reducible]
def tint (k) (f : ℝ → ℝ) : s.Page p (A.sq k) :=
  (x.sq k).bump _ (χ.bound k f)

end Color

variable {x : s.Page p A} {I : Type} [Fintype I] (χ : I → Color x)

/-- Many-color twist. -/
@[instance_reducible]
def dye (k) (f : I → ℝ → ℝ) : s.Page p (A.sq k) :=
  (x.sq k).bump (fun K j => ∑ i, f i ((χ i).tot k K j)) (by
    choose d h using fun i => (χ i).bound k (f i)
    refine ⟨∑ i, d i, fun K j => ?_⟩
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => h i K j))

variable (P : S.Palette p)

/-- The raw product gradient passes through the ultralimit for a fixed
number of colors on a fixed page, using the copies comparison. -/
theorem pg_multi [CharZero F] (pg : ∀ K, (P.ink K).HasPG) (k) :
    PGMulti (2^k) (fun f => P.vol (dye χ k f) - 2^k * P.vol x) := by
  rw [show 2^k = Fintype.card (N k) by simp [N]] -- Nat
  let n := Fintype.card (N k)
  have hn : (2:ℝ)^k = n := by simp [n]
  rw [hn]
  apply PGMulti.limit (l := (S.U : Filter ℕ+))
    (v := fun K f => (P.ink K).val (P.layout.fmt s (A.sq k).grade)
      ((dye χ k f).tri K) - n * (P.ink K).val (P.layout.fmt s A.grade) (x.tri K))
  · apply Eventually.of_forall
    intro K
    obtain ⟨q,r,test⟩ := pg K (P.layout.fmt s A.grade) (x.sound K) I (N k) (fun i => (χ i).ink K) (fun i => (χ i).bit K)
    refine ⟨q,r,fun t => (test t).trans (sub_le_sub ?_ le_rfl)⟩
    obtain ⟨_,_,_,_,_,fit,go⟩ := replica P.layout A K k
    obtain ⟨c,h,j⟩ := go x
    rw [dye,bump_tri]
    refine (h.bump ?_).bound (P.law K) (((x.sound K).pow _).bump _) fit
    intro a l
    exact Finset.sum_congr rfl fun i _ => congrArg _ (j _ a l)
  · intro f
    exact (P.tendsto_vol _).sub (tendsto_const_nhds.mul (P.tendsto_vol _))

end Assay.Page
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
