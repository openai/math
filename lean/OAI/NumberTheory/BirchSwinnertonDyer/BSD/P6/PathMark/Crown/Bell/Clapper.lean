module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Bell.Knell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Belfry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Configuration bicomplex on free VI cells

The two-color configuration argument gives `sharp`, the slope bound.
Compare the pairs-of-bases argument in
Galatius, Kupers and Randal-Williams, *E∞-cells and general linear
groups of infinite fields*. Here the bound applies to a resolution
over the category of vector spaces and injections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Crown.Bell

open Plate CategoryTheory RankSlope

variable {F : Type} [Field F] {a b c : VI F}

open Paint

/-! ## Word × cell cochains; evaluation -/

abbrev Co (C : Draft F) := (t : C.Cell) → W (C.width t) → ℚ

variable {C : Draft F} (p q : Co C)

def eval (w : W a) : C.Val a →ₗ[ℚ] ℚ :=
  Free.lift fun i => p i.cell (push i.mat w)

lemma eval_dot (w : W a) (i : C.Idx a) :
    eval p w (dot i) = p i.cell (push i.mat w) := Free.lift_dot ..

lemma eval_pull (w : W a) (f : a ⟶ b) (x : C.Val b) :
    eval p w (C.pull f x) = eval p (push f w) x := by
  induction x using Free.ind with
  | atom i =>
    rw [Fan.pull_dot, Fan.pre, eval_dot, eval_dot, ← push_comp]
    exact C.apply_mkIdx (fun t g => p t (push g w)) ..
  | _ => simp [*]

lemma eval_one (t : C.Cell) (w : W (C.width t)) :
    eval p w (C.one t) = p t w := by
  rw [Fan.one, eval_dot]
  refine (C.apply_mkIdx (fun t g => p t (push g w)) ..).trans ?_
  rw [push_id]

def H : Co C := fun t => RankSlope.δ (p t)
def D : Co C := fun t w => eval p w (C.δ.row t)

lemma eval_D (w : W a) (x : C.Val a) :
    eval (D p) w x = eval p w (C.δ.app x) := by
  induction x using Free.ind with
  | atom i =>
    rw [eval_dot, C.dot_eq i, C.δ.natural₀, eval_pull]
    rfl
  | _ => simp [*]

lemma eval_H (w : W a) (x : C.Val a) :
    eval (H p) w x = RankSlope.δ (fun u => eval p u x) w := by
  induction x using Free.ind with
  | atom i =>
    simp only [eval_dot]
    exact δ_map _ _ _
  | _ => simp [*, δ_add, δ_mul]

lemma commute : D (H p) = H (D p) := funext fun _ => funext fun _ => eval_H ..

lemma DD : D (D p) = 0 := by
  funext t w
  change eval _ _ _ = 0
  rw [eval_D, Operator.row, C.square, map_zero]

lemma HH : H (H p) = 0 := funext fun _ => funext fun _ => δ_square ..

lemma H_sub : H (p - q) = H p - H q := funext fun _ => funext fun _ => δ_sub ..

lemma D_sub : D (p - q) = D p - D q := by
  have h {a} (w : W a) (x : C.Val a) :
      eval (p-q) w x = eval p w x - eval q w x := by
    induction x using Free.ind with
    | atom i => simp [eval_dot]
    | add => simp [*, add_sub_add_comm]
    | _ => simp [*, mul_sub]
  exact funext fun _ => funext fun _ => h ..

variable {p q} {P : C.Cell → Prop} {k : ℕ}

lemma eval_congr (h : ∀ t, P t → ∀ w, Len k w → p t w = q t w)
    {w : W a} (hw : Len k w) {x} (hx : C.On P x) :
    eval p w x = eval q w x := by
  apply hx.ind
  · simp
  · intros; simp [*]
  · intros; simp [*]
  · intro i hi; rw [eval_dot, eval_dot]
    exact h _ hi _ ((len_push ..).mpr hw)

lemma eval_zero (h : ∀ t, P t → ∀ w, Len k w → p t w = 0)
    {w : W a} (hw : Len k w) {x} (hx : C.On P x) :
    eval p w x = 0 := by
  refine (eval_congr (q := 0) h hw hx).trans ?_
  clear hx
  induction x using Free.ind <;> simp [*, eval_dot]

/-! ## Assembling along word origins -/

def bundle (f : (s : Source F) → C.Val s.obj →ₗ[ℚ] ℚ) : Co C :=
  fun t w => f (origin w) (C.pull (arrow w) (C.one t))

lemma eval_bundle (f : (s : Source F) → C.Val s.obj →ₗ[ℚ] ℚ)
    (w : W a) (x : C.Val a) :
    eval (bundle f) w x = f (origin w) (C.pull (arrow w) x) := by
  induction x using Free.ind with
  | atom i =>
    rw [eval_dot, C.dot_eq i, ← C.pull_comp]
    exact at_arrow _ (fun s g => f s (C.pull g (C.one i.cell))) (origin_push ..)
      _ (by rw [push_comp, arrow_push])
  | _ => simp [*]

lemma piece (p : Co C) (P : C.Cell → Prop) (k : ℕ)
    (h : ∀ {a} (w : W a), Len k w → ∀ (x : C.Val a), C.On P x → C.δ.app x = 0 →
      eval p w x = 0) :
    ∃ q : Co C, ∀ t, P t → ∀ w, Len k w → D q t w = p t w := by
  have hr (s : Source F) : ∃ g : C.Val s.obj →ₗ[ℚ] ℚ, Len k s.word →
      ∀ x : C.Val s.obj, C.On P x → g (C.δ.app x) = eval p s.word x := by
    by_cases hs : Len k s.word
    · let M : Submodule ℚ (C.Val s.obj) :=
        { carrier := {x | C.On P x}
          zero_mem' := Fan.On.zero
          add_mem' := Fan.On.add
          smul_mem' := fun c _ hx => Fan.On.smul hx c }
      have hm : (eval p s.word).comp M.subtype ∈
          (C.δ.app.comp M.subtype).dualMap.range := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
          Submodule.mem_dualAnnihilator]
        exact fun x hx => h _ hs x x.2 hx
      obtain ⟨g,hg⟩ := hm
      exact ⟨g, fun _ x hx => LinearMap.congr_fun hg ⟨x,hx⟩⟩
    · exact ⟨0, fun hs' => (hs hs').elim⟩
  choose g hg using hr
  refine ⟨bundle g, fun t ht w hw => ?_⟩
  have ho : Len k (origin w).word := by rwa [← len_push _ (arrow w), arrow_push]
  rw [D, Operator.row, eval_bundle, ← C.δ.natural₀, hg _ ho _ ((Fan.On.one ht).pull _),
    eval_pull, arrow_push, eval_one]

/-! ## Extension by zero from one cell -/

open scoped Classical

variable (t : C.Cell) (f : W (C.width t) → ℚ)

def lamp : Co C := Pi.single t f

lemma lamp_self : lamp t f t = f := Pi.single_eq_same ..

lemma lamp_eval_zero
    (hf : ∀ {a} (u v : a ⟶ C.width t) (w : W a), f (push u w) = f (push v w))
    (w : W a) (x : C.Val a) (hx : C.bare x t = 0) :
    eval (lamp t f) w x = 0 := by
  obtain ⟨c,hc⟩ : ∃ c, ∀ v, f (push v w) = c := by
    by_cases h : Nonempty (a ⟶ C.width t)
    · exact ⟨_, fun v => hf v h.some w⟩
    · exact ⟨0, fun v => (h ⟨v⟩).elim⟩
  suffices eval (lamp t f) w x = C.bare x t * c by rw [this, hx, zero_mul]
  clear hx
  induction x using Free.ind with
  | atom i =>
    rw [eval_dot, Fan.bare_dot]
    by_cases e : i.cell = t
    · subst t
      simp [lamp_self, hc, dot]
    · simp [lamp, e, dot]
  | _ => simp [*, add_mul, mul_assoc]

lemma bare_zero {t : C.Cell} {x : C.Val a} (h : C.On P x) (ht : ¬ P t) :
    C.bare x t = 0 := by
  apply h.ind
  · simp
  · intros; simp [*]
  · intros; simp [*]
  · intro i hi
    have e : i.cell ≠ t := fun e => ht (e ▸ hi)
    rw [Fan.bare_dot]
    simp [dot, e]

end BSD.P6.PathMark.Crown.Bell

/-! ## In a fixed rank of a Belfry -/

namespace BSD.P6.PathMark.Crown.Bell

open Plate CategoryTheory RankSlope

variable {F : Type} [Field F] {a b c : VI F}

variable (C : Belfry F) (r : ℕ)

def Here (i : ℕ) (t : C.Cell) : Prop := C.rk t = r ∧ C.deg t = i

lemma here_start (t) : Here C r 0 t ↔ t = C.vertex r := by
  constructor
  · rintro ⟨hr,hd⟩
    have e := C.eq_vertex t (by simpa using hd)
    rw [e, Belfry.rk_vertex] at hr
    rw [e, Nat.cast_inj.mp hr]
  · rintro rfl; simp [Here]

def Same (i k : ℕ) (p q : Co C.toDraft) : Prop :=
  ∀ t, Here C r i t → ∀ w, Len k w → p t w = q t w

variable {C r} (clear : C.Clear r) (quiet : C.Quiet)
  {i k : ℕ} (p : Co C.toDraft)

include clear in
lemma kill (hd : Same C r (i+1) k (D p) 0)
    {w : W a} (hw : Len k w) {x : C.Val a} (hx : C.On (Here C r i) x)
    (hdx : C.δ.app x = 0) (hb : C.bare x (C.vertex r) = 0) :
    eval p w x = 0 := by
  by_cases h : a.rank ≤ r
  · obtain ⟨y,hy,rfl⟩ := clear a h hx hdx hb
    rw [← eval_D]
    apply eval_zero hd hw
    rw [← Nat.cast_add_one] at hy
    exact hy
  · suffices x = 0 by rw [this, map_zero]
    refine Finsupp.ext fun j => not_ne_iff.mp fun hj => ?_
    exact h (j.mat.rank_le.trans (by
      have e := (hx j hj).1
      have := C.le_rk j.cell
      omega))

include clear

/-- Vertical exactness in strictly positive chain degree. -/
lemma positive (hd : Same C r ((i+1)+1) k (D p) 0) :
    ∃ q, Same C r (i+1) k (D q) p := by
  apply piece
  intro a w hw x hx hdx
  exact kill clear p hd hw hx hdx (bare_zero hx (by simp [Here]; omega))

/-- Vertical closedness at chain degree zero gives invariance. -/
lemma invariant (hd : Same C r 1 k (D p) 0)
    (u : C.width (C.vertex r) ⟶ C.width (C.vertex r))
    (w) (hw : Len k w) :
    p (C.vertex r) (push u w) = p (C.vertex r) w := by
  let t := C.vertex r
  have e : C.δ.app (C.one t) = 0 := by
    refine Finsupp.ext fun j => not_ne_iff.mp fun hj => ?_
    have g := C.deg_δ t j hj
    dsimp [t] at g
    rw [Belfry.deg_vertex] at g
    have := C.deg_nonneg j.cell
    omega
  have h : C.On (Here C r 0) (C.one t) := .one ((here_start ..).mpr rfl)
  have g := kill clear p (i := 0) hd hw ((h.pull u).add (h.smul (-1)))
    (by rw [map_add, map_smul, Operator.natural₀, e]; simp)
    (by rw [map_add, map_smul, Fan.bare_pull, neg_one_smul, add_neg_cancel]; rfl)
  rw [map_add, map_smul, eval_pull, eval_one, eval_one] at g
  simpa [← sub_eq_add_neg, sub_eq_zero] using g

lemma base (hk : k < 2*r) (hd : Same C r 1 k (D p) 0)
    (hh : Same C r 0 (k+1) (H p) 0) :
    ∃ q, D q = 0 ∧ Same C r 0 k (H q) p := by
  obtain ⟨g,hg,hp⟩ := low k (by simpa) _ (invariant clear p hd)
    (hh _ ((here_start ..).mpr rfl))
  refine ⟨lamp (C.vertex r) g, ?_, ?_⟩
  · funext t w
    exact lamp_eval_zero _ _ hg w _ (C.vertex_δ t r)
  · intro t ht w hw
    obtain rfl := (here_start ..).mp ht
    rw [H, lamp_self]
    exact hp w hw

include quiet
omit clear in
lemma cone (hh : Same C r i (k+1) (H p) 0) :
    ∃ q, Same C r (i+1) k (D (H q)) (D p) := by
  refine ⟨fun t => insert (p t), fun t ht w hw => ?_⟩
  apply eval_congr (P := fun s => Here C r i s ∧ 0 < (C.width s).rank)
    (fun s hs => contract (p s) hs.2 (hh s hs.1)) hw
  intro j hj
  exact ⟨⟨(C.rk_δ t j hj).trans ht.1, (C.deg_δ t j hj).trans (by rw [ht.2]; simp)⟩, quiet t j hj⟩

/-- Below slope, a joint cocycle has a horizontal primitive that is vertically closed. -/
lemma chase (hk : i+k < 2*r) (hd : Same C r (i+1) k (D p) 0)
    (hh : Same C r i (k+1) (H p) 0) :
    ∃ q, D q = 0 ∧ Same C r i k (H q) p := by
  induction i generalizing k p with
  | zero => exact base clear p (by omega) hd hh
  | succ i ih =>
    obtain ⟨y,hy⟩ := positive clear p hd
    have h : Same C r (i+1) (k+1) (D (H y)) 0 := by
      rw [commute]
      intro t ht w hw
      exact (δ_congr (fun _ f => hy t ht _ (hw.face f))).trans (hh t ht w hw)
    obtain ⟨z,hz,hzy⟩ := ih (H y) (by omega) h
      (by rw [HH]; exact fun _ _ _ _ => rfl)
    have h : Same C r i (k+1) (H (y-z)) 0 := by
      rw [H_sub]
      exact fun t ht w hw => sub_eq_zero.mpr (hzy t ht w hw).symm
    obtain ⟨q,hq⟩ := cone quiet (y-z) h
    rw [commute, D_sub, hz, sub_zero] at hq
    exact ⟨D q, DD q, fun t ht w hw => (hq t ht w hw).trans (hy t ht w hw)⟩

omit clear quiet

/-- Width-zero cells are on or above slope. -/
theorem sharp (F : Type) [Field F] : SharpBelfry F := by
  intro C r clear quiet t hr ht
  by_contra! hn
  let i := (C.deg t).toNat
  let p : Co C.toDraft := lamp t (fun _ => 1)
  obtain ⟨q,-,hq⟩ := chase clear quiet (i := i) (k := 0) p
    (by have := C.deg_nonneg t; unfold i; omega)
    (fun s _ w _ => lamp_eval_zero _ _ (fun _ _ _ => rfl) _ _
      (bare_zero (quiet s) (by simp [ht])))
    (by
      intro s _ w hw
      have e : s ≠ t := fun h => hw.ne_zero (h ▸ ht)
      rw [H]
      exact δ_eq_zero (fun _ _ => by simp [p, lamp, e]))
  have h := hq t ⟨hr, (Int.toNat_of_nonneg (C.deg_nonneg t)).symm⟩ [] (by simp [Len])
  simp [H, p, lamp_self] at h

end BSD.P6.PathMark.Crown.Bell

end OAI.NumberTheory.BirchSwinnertonDyer
