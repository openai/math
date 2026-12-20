module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Wind
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Twin

/-! # Tent split semantics on sequences -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}

open scoped Pointwise
open Coil

variable {s : Sat u} {v : View F x r}


namespace Sat

lemma move_prec {r' y} (v : View F x r) (v' : View F y r')
    {U : Set F.M} (hU : IsCell U)
    {g : ℕ → (v.model s).A} {g' : ℕ → (v'.model s).A}
    (j : ∀ n, s.Joint v.place v'.place (g n) (g' n))
    (supp : seg (v'.model s) v'.base U g' = g')
    {k c d} (h : Prec p Height k c g)
    (dom : ∀ z ∈ U, d + ⟪y-x,z⟫ ≤ c) :
    Prec p Height k d g' := by
  induction k generalizing c d U g g' with
  | zero => trivial
  | succ k ih =>
    refine ⟨(j 0).move v v' hU ((seg_head ..).symm.trans (congrFun supp 0)) h.1 dom,
      ih (hU.smul (W.q_pos p)) (fun n => ?_)
        (step_seg_support _ v'.base hU supp) h.2 ?_⟩
    · rw [step_apply, step_apply]
      exact ((j _).sub ((j _).pow _)).smul _
    · rintro _ ⟨z,hz,rfl⟩
      rw [real_inner_smul_right, ← mul_add]
      exact mul_le_mul_of_nonneg_left (dom z hz) (W.q_pos p).le


lemma Reads.prec_tick {v : View F x r}
    {z m} (h : s.Reads v.place z m)
    {y : F.M} {c} (hy : s.Tapped (flat (F.site y) c) z)
    {U} (hU : IsCell U) {d} (dom : ∀ q ∈ U, d ≤ c + ⟪y-x,q⟫)
    (k : ℕ) :
    Prec p Height k d (seg (v.model s) v.base U (tick p m)) := by
  let w : View F y (F.site y) := Classical.ofNonempty
  let n := s.dense w.place (s.den _ z)
  have hn : s.Reads w.place z n := ⟨hy.eval,rfl⟩
  have j : s.Joint w.place v.place n m := ⟨_,hn,h⟩
  refine move_prec w v hU (fun i => ?_) (seg_sube _ v.base hU hU le_rfl _)
    (prec_seg _ w.base hU (layers_deep.prec_tick p k (hn.le hy))) (fun q hq => ?_)
  · rw [seg_apply, seg_apply, Coil.tick, Coil.tick]
    exact (j.pow _).proj w v (hU.smul (pow_pos (W.q_pos p) i))
  · rw [← neg_sub y x,inner_neg_left]; linarith [dom q hq]

end Sat


lemma Sat.layers_tapped (s : Sat u) (r : S.Site) :
    Layers (fun c => s.Tapped (flat r c)) where
  zero _ := s.tapped_zero _
  one := by simpa using s.tapped_const (flat r 0) 1 (by simp [flat])
  add := Sat.Tapped.add
  neg := Sat.Tapped.neg
  mul := Sat.Tapped.flat_mul

/-- A symmetric tent (also permitting zero dilation). -/
structure Apex (F : Frame S) where
  w : F.M
  a : ℝ
  b : ℝ
  valid : w = 0 ∧ a = 0 ∧ b = 0 ∨ w ≠ 0 ∧ 0 < a ∧ a ≤ b

namespace Apex
variable (t : Apex F)

def duo (x : F.M) : Duo S.Site where
  lo := ⟨F.site (x+t.w),-t.a⟩
  hi := ⟨F.site (x-t.w),t.b⟩
  ok := by
    change -t.a < t.b ∨ _
    rcases t.valid with ⟨w,a,b⟩|⟨w,a,b⟩
    · right; simp [w,a,b]
    · left; linarith

def raise (p : Nat.Primes) : Apex F where
  w := t.w
  a := p.val * t.a
  b := p.val * t.b
  valid := t.valid.imp
    (fun ⟨w,a,b⟩ => by simp [w,a,b])
    (fun ⟨w,a,b⟩ => ⟨w,mul_pos (W.q_pos p) a,mul_le_mul_of_nonneg_left b (W.q_pos p).le⟩)


/-- Semantic condition tying a desired assertion P to the sequence test. -/
def Records (x : F.M) (s : Sat u) (k : ℕ) (g : ℕ → s.R) (P : Prop) :=
  (t.w = 0 ∧ P ∧ Prec p (fun c => s.Tapped (flat (F.site x) c)) k 0 g) ∨
  (t.w ≠ 0 ∧ ∃ (v : View F x (F.site x)) (h : ℕ → (v.model s).A),
    (∀ n, s.Reads v.place (g n) (h n)) ∧ Prec p Height k 0 h ∧
    (Crest (v.model s) v.base k t.w t.a t.b h ↔ P))

namespace Records
variable {t} {k : ℕ} {g : ℕ → s.R} {P : Prop}

lemma base (h : t.Records x s 0 g P) : P := by
  rcases h with h|⟨_,_,_,_,_,h⟩
  · exact h.2.1
  · exact h.mp (crest_zero _ _ _)

lemma pay {g : ℕ → u.B} (h : t.Records x s (k+1) (s.of ∘ g) P) (hp : P) :
    Free (mask p (t.duo x).tool (g 0)) u.r := by
  rcases h with ⟨w,_,prec⟩ | ⟨w,v,h,read,prec,eq⟩
  · obtain ⟨_,_,b⟩ := t.valid.resolve_right (fun h => h.1 w)
    refine Free.weaken ?_ ((t.duo x).mask_le_left _)
    have e : (t.duo x).left = flat (F.site x) 0 := by simp [duo,w,b]; rfl
    rw [e]
    exact (s.tapped_of_iff ..).mp prec.head

  · obtain ⟨_,ha,hb⟩ := t.valid.resolve_left (fun h => w h.1)
    exact s.free_tent v (read 0) ha hb w (by simpa [Height] using prec.head)
      (fun V away d hd dom => by
        have H := (eq.mpr hp V away.cell d hd dom).head
        rwa [seg_head] at H)
      (t.duo x) rfl rfl

lemma advance (h : t.Records x s (k+1) g P)
    {l r} (e : g 0 = l+r)
    (hi : s.Tapped (t.duo x).left l)
    (lo : s.Tapped (t.duo x).right r) :
    (t.raise p).Records x s k (nextSeq p g l r) P := by
  change s.Tapped (flat (F.site (x-t.w)) t.b) l at hi
  change s.Tapped (flat (F.site (x+t.w)) (-t.a)) r at lo
  rcases h with ⟨w,hp,prec⟩ | ⟨w,v,h,read,prec,eq⟩
  · obtain ⟨_,a,b⟩ := t.valid.resolve_right (fun h => h.1 w)
    rw [w,b,sub_zero] at hi
    rw [w,a,add_zero,neg_zero] at lo
    exact .inl ⟨w,hp, by simpa only [mul_zero] using (s.layers_tapped _).prec_next e prec hi lo⟩

  · obtain ⟨_,ha,hb⟩ := t.valid.resolve_left (fun h => w h.1)
    obtain ⟨m,hl,hr,nm⟩ := (read 0).tent_int v ha hb w (by simpa [Height] using prec.head) e hi lo
    have hm : Height 0 m := by simpa [Height]
    have e' : h 0 = m + (h 0 - m) := by abel
    refine .inr ⟨w,v,nextSeq p h m (h 0 - m),fun n => ?_,?_,?_⟩
    · exact ((read _).sub ((hl.pow _).add (hr.pow _))).smul _
    · simpa only [mul_zero] using
        layers_deep.prec_next e' prec hm (layers_deep.sub prec.head hm)
    · refine Iff.trans (crest_next (a:=t.a) (b:=t.b) (w:=t.w) _ v.base e' ?_ ?_) eq
      · intro U hU d _ dom
        refine hl.prec_tick hi hU (fun q hq => ?_) _
        rw [sub_sub_cancel_left,inner_neg_left]
        exact (le_min_iff.mp (dom q hq)).2
      · intro U hU d _ dom
        refine hr.prec_tick lo hU (fun q hq => ?_) _
        rw [add_sub_cancel_left]
        exact (le_min_iff.mp (dom q hq)).1

end Records



open Polynomial

/-- Residual sequence after opening a mask. -/
def after (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
    (g : ℕ → A) : ℕ → A[X] :=
  nextSeq p ((CAlgHom : A →ₐ[Cp p] A[X]) ∘ g) (-X) (C (g 0) + X)

/-- Program for splitting the sequence in k steps. -/
def run (p : Nat.Primes) (x : F.M) (k : ℕ) (t : Apex F)
    {A : Type} [CommRing A] [Algebra (Cp p) A] (g : ℕ → A) :
    Asset S p A :=
  match k with
  | 0 => 0
  | k+1 => close (t.duo x).tool
      (expose p (t.duo x).tool (g 0) + run p x k (t.raise p) (after p g))
  termination_by structural k


/-- The semantic assertion throughout all extensions. -/
def Validates (x : F.M) (k : ℕ) (u : Store S p A)
    (g : ℕ → u.B) (z : Asset S p A) :=
  ∀ ⦃u' : Store S p A⦄ ⦃φ⦄, u.Extends u' φ → ∀ s : Sat u',
    t.Records x s k (s.of ∘ φ ∘ g) (u'.Has z)

namespace Validates

variable {t} {k : ℕ} {g : ℕ → u.B} {z : Asset S p A}

lemma advance (h : t.Validates x (k+1) u g z) :
    (t.raise p).Validates x k (u.split (t.duo x).tool (g 0)) (after p g) z := by
  intro v φ e s
  have recd := h ((u.extends_split ..).trans e) s
  have paid := e.free (u.split_free ..)
  rw [expose, issue_pieces, Duo.pieces_taps] at paid
  rw [after,map_next,map_next]
  refine recd.advance ?_ ?_ ?_
  · simp
  · exact (s.tapped_of_iff ..).mpr
      (paid.weaken (le_add_of_nonneg_right (token_nn _)))
  · exact (s.tapped_of_iff ..).mpr
      (paid.weaken (le_add_of_nonneg_left (token_nn _)))


variable [Token z]

lemma pay (h : t.Validates x (k+1) u g z) :
    Free (mask p (t.duo x).tool (g 0)) (u.r + issue u.val z) := by
  have has : (u.more (issue u.val z)).Has z := by
    rw [Store.Has, Store.more_val, Store.more_r, add_comm]
    exact (free_refl _).more _
  exact (h (u.extends_more _) (Classical.ofNonempty)).pay has

/-- Program ledger equals the semantically equivalent target
in presence of the store. -/
lemma eq (h : t.Validates x k u g z) :
    u.r + run p x k t g = u.r + issue u.val z := by
  induction k generalizing t u with
  | zero =>
    rw [run, add_zero]
    exact (Free.eq ((h (.refl _) (Classical.ofNonempty)).base)).symm
  | succ k ih =>
    have h' := congrArg (close (t.duo x).tool) (ih h.advance)
    rw [run, ← close_issue_add, ← add_assoc]
    apply h'.trans
    rw [Store.split_r, Store.split_val, ← issue_issue, close_add_issue,
      close_issue_add, add_right_comm]
    exact h.pay.eq
