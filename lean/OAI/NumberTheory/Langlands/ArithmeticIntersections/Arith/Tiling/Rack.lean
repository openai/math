module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
public import OAI.NumberTheory.Langlands.Length.LengthBipro
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.NumberTheory.Langlands.ETFun
public import OAI.NumberTheory.Langlands.UFrame.SeqCat
public import Mathlib.Order.Filter.CountableInter

/-!
# Shift towers in additive categories
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling

variable {A B : Ac.{0}} {V W X : A} {n : ℕ} {S : Mor V V} {t : Mor W W}

def Rack.map (r : Rack n S t) (F : AF A B) :
    Rack n (F.map S) (F.map t) where
  col i := F.map (r.col i)
  row i := F.map (r.row i)
  orth i j := by rw [← F.map_seq,r.orth]; split <;> simp
  total := by simp only [← F.map_seq,← F.map_sum,r.total,F.map_aid]
  advance i := by rw [← F.map_seq,r.advance]
  wrap := by rw [← F.map_seq,r.wrap,F.map_seq]

theorem Tiles.map (h : Tiles S) (F : AF A B) : Tiles (F.map S) := by
  intro n
  obtain ⟨_,_,⟨r⟩⟩ := h n
  exact ⟨_,_,⟨r.map F⟩⟩

theorem Tiles₂.map (h : Tiles₂ S) (F : AF A B) : Tiles₂ (F.map S) := by
  intro n
  obtain ⟨_,_,⟨r⟩,k⟩ := h n
  exact ⟨_,_,⟨r.map F⟩,k.map F⟩

namespace Shelf

abbrev stack (n : ℕ) (V : A) : A := bipro fun _ : Fin n => V
abbrev inl (V : A) (i : Fin n) := bipro.incl (fun _ => V) i
abbrev get (V : A) (i : Fin n) := bipro.proj (fun _ => V) i

@[simp] lemma mass_stack [Abel A] [Measured A] (n : ℕ) (V : A) : len _ (stack n V) = n * len _ V := by
  simp [stack,Length.apply_bipro]

lemma inl_get (V : A) (i j : Fin n) :
    inl V i ≫ₐ get V j = if i = j then aid _ else 0 := by
  split
  · subst j; exact bipro.incl_proj _ _
  · exact bipro.incl_proj_ne _ ‹_›

def jog (n : ℕ) (V : A) : Mor (stack n V) (stack n V) :=
  bipro.desc fun i => if h : i.val+1 < n then inl V ⟨_,h⟩ else 0

lemma jog_next (i j : Fin n) (h : i.val+1 = j.val) :
    inl V i ≫ₐ jog n V = inl V j := by
  rw [jog,bipro.incl_desc,dite_eq_left (h ▸ j.isLt)]
  congr

lemma jog_stop (i : Fin n) (h : i.val+1 = n) :
    inl V i ≫ₐ jog n V = 0 := by
  rw [jog,bipro.incl_desc,dite_eq_right (not_lt.mpr h.ge)]

theorem jog_rack (m : ℕ) (V : A) :
    Nonempty (Rack n (jog (m * (n+1)) V) (jog m V)) := by
  let e : Fin m × Fin (n+1) ≃ _ := finProdFinEquiv
  have val (i : Fin (n+1)) (a : Fin m) :
      (e (a,i)).val = i.val + (n+1)*a.val := rfl
  let u (i) := bipro.desc fun a => inl V (e (a,i))
  let v (i) := bipro.lift fun a => get V (e (a,i))
  have cv (i j : Fin (n+1)) (a : Fin m) :
      inl V (e (a,i)) ≫ₐ v j = if i = j then inl V a else 0 := by
    refine bipro.ext_in fun b => ?_
    rw [Mor.seq_assoc,bipro.lift_proj,inl_get]
    by_cases h : i = j
    · rw [ite_eq_left h,inl_get]
      simp [h]
    · simp [h]
  refine ⟨⟨u,v,?_,?_,?_,?_⟩⟩
  · intro i j
    refine bipro.ext_out fun a => ?_
    rw [← Mor.seq_assoc,bipro.incl_desc,cv]
    split <;> simp [inl]
  · refine bipro.ext_out fun x => ?_
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
    rw [Mor.seq_sum,Finset.sum_eq_single i]
    · rw [← Mor.seq_assoc,cv,ite_eq_left rfl,bipro.incl_desc,Mor.seq_aid]
    · intro j _ h; rw [← Mor.seq_assoc,cv,ite_eq_right (Ne.symm h),Mor.zero_seq]
    · simp
  · intro i; refine bipro.ext_out fun a => ?_
    rw [← Mor.seq_assoc,bipro.incl_desc,bipro.incl_desc]
    exact jog_next _ _ (by simp [val]; omega)
  · refine bipro.ext_out fun a => ?_
    rw [← Mor.seq_assoc,bipro.incl_desc,← Mor.seq_assoc]
    by_cases h : a.val+1 < m
    · let b : Fin m := ⟨_,h⟩
      rw [jog_next a b rfl,bipro.incl_desc]
      exact jog_next _ _ (by simp [val,b,mul_add];omega)
    · have g : a.val+1 = m := by omega
      rw [jog_stop a g,Mor.zero_seq]
      exact jog_stop _ (by rw [val,Nat.mul_comm m,← congrArg ((n+1) * ·) g]; simp [mul_add];omega)

end Shelf

open Shelf
namespace Rack

variable (r : Rack n S t)

def frame : IsoA (stack (n+1) W) V where
  hom := bipro.desc r.col
  inv := bipro.lift r.row
  hom_inv := by
    refine bipro.ext_out fun i => bipro.ext_in fun j => ?_
    rw [← Mor.seq_assoc,bipro.incl_desc,Mor.seq_assoc,bipro.lift_proj,r.orth,Mor.seq_aid]
    exact (inl_get W i j).symm
  inv_hom := (bipro.lift_desc _ _).trans r.total

include r

lemma mass [Abel A] [Measured A] : len _ V = (n+1 : ℝ) * len _ W := by
  rw [← (len _).iso r.frame,mass_stack]; simp

lemma ext_col [Abel A] {f g : Mor V X}
    (h : ∀ i, r.col i ≫ₐ f = r.col i ≫ₐ g) : f = g := by
  apply r.frame.hom_epic.cancel.mp
  refine bipro.ext_out fun i => ?_
  simp [frame,h]

lemma first_epic [Abel A] {u : Mor V X} (hu : u.Epic)
    (h : ∃ v : Mor W W, ∀ i : Fin n,
      r.col i.succ ≫ₐ u = v ≫ₐ r.col i.castSucc ≫ₐ u) : (r.col 0 ≫ₐ u).Epic := by
  obtain ⟨v,h⟩ := h
  refine Mor.epic_of_cancel (fun f g e => hu.cancel.mp (r.ext_col ?_))
  intro i
  rw [← Mor.seq_assoc,← Mor.seq_assoc]
  induction i using Fin.induction with
  | zero => exact e
  | succ i ih => rw [h,Mor.seq_assoc,ih,← Mor.seq_assoc]

end Rack

lemma all_mul_small {x y : ℝ} (h : ∀ n : ℕ, (n+1:ℝ) * x ≤ y) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨n,hn⟩ := exists_nat_gt (y/x)
  have := h n
  linarith [(div_lt_iff₀ hx).mp hn]

/-- The difference with an external operator is invertible.
The cokernel is covered by a single column of any rack. -/
theorem Tiles.diff [Abel B] [Measured B] (h : Tiles S)
    (F : AF A B) (u : ∀ X, Mor (F X) (F X))
    (nu : ∀ {X Y} (g : Mor X Y), F.map g ≫ₐ u _ = u _ ≫ₐ F.map g) :
    (u V - F.map S).IsIso := by
  let f := u V - F.map S
  have eq : (F.map S) ≫ₐ f.range.proj = u V ≫ₐ f.range.proj := by
    symm; rw [← sub_eq_zero,← Mor.sub_seq]; exact f.seq_range_proj
  have z : len _ f.range.quot = 0 := by
    refine le_antisymm (all_mul_small (y := len _ (F V)) ?_) ((len _).nonneg _)
    intro n
    obtain ⟨W,t,⟨r⟩⟩ := h n
    rw [(r.map F).mass]
    refine mul_le_mul_of_nonneg_left ((len _).epic_le
      ((r.map F).first_epic f.range.proj_epic ⟨u W,?_⟩)) (by positivity)
    intro i
    rw [← (r.map F).advance,Mor.seq_assoc,eq,← Mor.seq_assoc,
      show (r.map F).col _ = F.map _ from rfl,nu,Mor.seq_assoc]
  have r := (len _).sb_add_quot f.range
  rw [z,add_zero] at r
  exact (len_faithful _).isIso_iff.mpr ⟨r,r⟩

theorem Rack.desc (r : Rack n S t) (u : Fin (n+1) → Mor W X) :
    ∃ g : Mor V X, ∀ i, r.col i ≫ₐ g = u i := by
  refine ⟨r.frame.inv ≫ₐ bipro.desc u, fun i => ?_⟩
  have : inl W i ≫ₐ r.frame.hom = r.col i := bipro.incl_desc _ _
  rw [← this,Mor.seq_assoc,IsoA.hom_inv_seq,bipro.incl_desc]

variable [Abel A] [Measured A]

lemma Rack.tiny (r : Rack n S t) {f : Mor V X}
    (h : ∀ i : Fin n, r.col i.castSucc ≫ₐ f = 0) :
    (n+1 : ℝ) * (len _).rk f ≤ len _ V := by
  let l := Fin.last n
  have : f = r.row l ≫ₐ r.col l ≫ₐ f := by
    refine r.ext_col (Fin.lastCases ?_ ?_)
    · rw [← Mor.seq_assoc,r.orth,ite_eq_left rfl,Mor.aid_seq]
    · intro i
      rw [h,← Mor.seq_assoc,r.orth,ite_eq_right (Fin.castSucc_ne_last i),Mor.zero_seq]
  rw [r.mass,this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((len _).rk_seq_le_right ..).trans ((len _).rk_le_src _)

/-- Split linear data through a tiling with only one column of equivariance loss. -/
theorem Tiles.approx_section (h : Tiles S) (p : Mor X V) (v : Mor X X)
    (hp : v ≫ₐ p = p ≫ₐ S) (w : Mor V X) (hw : w ≫ₐ p = aid _)
    (n : ℕ) :
    ∃ i : Mor V X, i ≫ₐ p = aid _ ∧
      (n+1:ℝ) * (len _).rk (S ≫ₐ i - i ≫ₐ v) ≤ len _ V := by
  obtain ⟨W,t,⟨r⟩⟩ := h n
  let col : ℕ → Mor W X := Nat.rec (r.col 0 ≫ₐ w) (fun _ f => f ≫ₐ v)
  obtain ⟨i,hi⟩ := r.desc fun j => col j.val
  refine ⟨i,r.ext_col ?_,r.tiny ?_⟩
  · intro j
    rw [← Mor.seq_assoc,hi,Mor.seq_aid]
    induction j using Fin.induction with
    | zero =>
      change (r.col 0 ≫ₐ w) ≫ₐ p = _
      rw [Mor.seq_assoc,hw,Mor.seq_aid]
    | succ j ih =>
      change (col j.castSucc.val ≫ₐ v) ≫ₐ p = _
      rw [Mor.seq_assoc,hp,← Mor.seq_assoc,ih,r.advance]
  · intro j
    rw [Mor.seq_sub,sub_eq_zero,← Mor.seq_assoc,r.advance,hi,← Mor.seq_assoc,hi]; rfl

theorem Tiles.isIso (h : Tiles S) : S.IsIso := by
  have : (0 - S).IsIso := h.diff (.id _) (fun _ => 0) (by simp)
  obtain ⟨i,h,g⟩ := this
  exact ⟨-i, by simpa using h, by simpa using g⟩

open Filter
variable {I : Type}

section
variable {A B : Ac.{0}} {L : Filter I} {V W : A} {n : ℕ} {S : Mor V V} {t : Mor W W}

private lemma e_zero (F : EAF L A B) :
    ∀ᶠ i in L, F.map (0 : Mor V W) i = 0 := by
  simpa using F.map_add (0 : Mor V W) 0

private lemma e_sum (F : EAF L A B) {J : Type} (s : Finset J) (f : J → Mor V W) :
    ∀ᶠ i in L, F.map (∑ j ∈ s, f j) i = ∑ j ∈ s, F.map (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e_zero (V := V) (W := W) F
  | @insert j s h ih =>
    filter_upwards [ih,F.map_add (f j) (∑ k ∈ s, f k)] with i a b
    rw [Finset.sum_insert h,Finset.sum_insert h,b,a]

lemma Rack.emap (r : Rack n S t) (F : EAF L A B) :
    ∀ᶠ i in L, Nonempty (Rack n (F.map S i) (F.map t i)) := by
  filter_upwards [F.map_aid V,F.map_aid W,e_zero (V := W) (W := W) F,
    eventually_all.mpr fun j => eventually_all.mpr fun k => F.map_seq (r.col j) (r.row k),
    eventually_all.mpr fun j => F.map_seq (r.row j) (r.col j),
    e_sum F Finset.univ fun j => r.row j ≫ₐ r.col j,
    eventually_all.mpr fun j => F.map_seq (r.col j) S, F.map_seq t (r.col 0)]
    with i a b z cr rc e p q
  refine ⟨⟨fun j => F.map (r.col j) i,fun j => F.map (r.row j) i,?_,?_,?_,?_⟩⟩
  · intro j k; rw [← cr,r.orth]; split <;> assumption
  · simp only [← rc,← e,r.total,a]
  · intro j; rw [← p,r.advance]
  · rw [← p,r.wrap,q]

variable [CountableInterFilter L]

theorem Tiles.emap (h : Tiles S) (F : EAF L A B) :
    ∀ᶠ i in L, Tiles (F.map S i) := by
  apply eventually_countable_forall.mpr
  intro n
  obtain ⟨W,t,⟨r⟩⟩ := h n
  exact (r.emap F).mono fun i a => ⟨_,_,a⟩

theorem Tiles₂.emap (h : Tiles₂ S) (F : EAF L A B) :
    ∀ᶠ i in L, Tiles₂ (F.map S i) := by
  apply eventually_countable_forall.mpr
  intro n
  obtain ⟨W,t,⟨r⟩,g⟩ := h n
  exact ((r.emap F).and (g.emap F)).mono fun i a => ⟨_,_,a⟩

end

namespace Shelf
variable {U : UFrame I} {A : I → Ac.{0}}
    [∀ i, Abel (A i)] [∀ i, Measured (A i)]
    {V W : U.SeqCat A} {B : Ac.{0}} {F : AF (U.SeqCat A) B}

def Soft (F : AF (U.SeqCat A) B) : Prop :=
  ∀ {V W} {f g : Mor V W},
    (∀ᶠ i in U.f, (U.seqEval A i).map f = (U.seqEval A i).map g) → F.map f = F.map g

theorem rack_soft (hf : Soft F) {n : ℕ} {S : Mor V V} {t : Mor W W}
    (h : ∀ᶠ i in U.f, Nonempty (Rack n ((U.seqEval A i).map S) ((U.seqEval A i).map t))) :
    Nonempty (Rack n (F.map S) (F.map t)) := by
  classical
  let Q i := Rack n ((U.seqEval A i).map S) ((U.seqEval A i).map t)
  let c j := U.seqMor W V fun i => if g : Nonempty (Q i) then (Classical.choice g).col j else 0
  let r j := U.seqMor V W fun i => if g : Nonempty (Q i) then (Classical.choice g).row j else 0
  have cc i (g : Nonempty (Q i)) j : (U.seqEval A i).map (c j) = (Classical.choice g).col j :=
    dite_eq_left g
  have rr i (g : Nonempty (Q i)) j : (U.seqEval A i).map (r j) = (Classical.choice g).row j :=
    dite_eq_left g
  refine ⟨⟨fun j => F.map (c j), fun j => F.map (r j),?_,?_,?_,?_⟩⟩
  · intro j k
    rw [← F.map_seq,← F.map_aid W,← F.map_zero,← apply_ite F.map]
    apply hf
    filter_upwards [h] with i g
    rw [AF.map_seq,cc i g, rr i g,Rack.orth]; split <;> simp
  · simp only [← F.map_seq,← F.map_sum,← F.map_aid V]
    apply hf
    filter_upwards [h] with i g
    simp only [AF.map_sum,AF.map_seq,cc i g,rr i g,Rack.total,AF.map_aid]
  · intro j; rw [← F.map_seq]
    exact hf (h.mono fun i g => by rw [AF.map_seq,cc i g,cc i g,Rack.advance])
  · rw [← F.map_seq,← F.map_seq]
    exact hf (h.mono fun i g => by rw [AF.map_seq,AF.map_seq,cc i g,cc i g,Rack.wrap])

/-- Many levels, uniformly bounded mass. -/
structure Drum (U : UFrame I) (A : I → Ac.{0}) [∀ i, Abel (A i)] [∀ i, Measured (A i)] where
  v : ∀ i, (A i)
  n : I → ℕ
  div (k : ℕ) (hk : 0 < k) : ∀ᶠ i in U.f, k ∣ n i
  bound : ∃ m, ∀ᶠ i in U.f, len _ (stack (n i) (v i)) ≤ m

namespace Drum
variable (D : Drum U A)

abbrev obj : U.SeqCat A := ⟨_,D.bound⟩

def spin : Mor D.obj D.obj := U.seqMor _ _ fun i => jog (D.n i) (D.v i)

def shrink (k : ℕ) : Drum U A where
  v := D.v
  n i := D.n i / (k+1)
  div d hd := by
    filter_upwards [D.div ((k+1)*d) (by positivity)] with i h
    obtain ⟨a,e⟩ := h
    rw [e,mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
    exact dvd_mul_right ..
  bound := by
    obtain ⟨m,h⟩ := D.bound
    refine ⟨m,h.mono fun i hi => le_trans ?_ hi⟩
    rw [mass_stack,mass_stack]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self ..) ((len _).nonneg _)

theorem rack_spin (hf : Soft F) (k : ℕ) :
    Nonempty (Rack k (F.map D.spin) (F.map (D.shrink k).spin)) := by
  apply rack_soft hf
  filter_upwards [D.div (k+1) (by omega)] with i h
  change Nonempty (Rack k (jog (D.n i) (D.v i)) (jog (D.n i / (k+1)) (D.v i)))
  have g := Nat.div_mul_cancel h
  generalize D.n i / (k+1) = y at *
  rw [← g]
  exact jog_rack ..


theorem tiles₂_spin (hf : Soft F) : Tiles₂ (F.map D.spin) :=
  fun n => ⟨_,_,D.rack_spin hf n,fun k => ⟨_,_,(D.shrink n).rack_spin hf k⟩⟩
