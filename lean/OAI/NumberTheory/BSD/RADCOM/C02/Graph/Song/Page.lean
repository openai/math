module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Pivot
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bare
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.LatticeGoal

import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Center
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error

/-! # Square packet operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open Print Printer Stamp OAI.NumberTheory.HeckeWeil AR G T Filter
open scoped Classical

variable {K L τ : Type} [Field K] [Field L] [CharZero L]
    {ι : Type 1} [Nonempty ι] {S : Setup L ι} {D : Decor τ} {A B : Rows ι}

@[ext] structure Page (K : Type) (A : Rows ι) where
  mat : ∀ i, Matrix (A i) (A i) K
  wt : Rot.Levels A

namespace Page

variable (F : Printer S D) (σ : K →+* L) (p : Page K A)

abbrev data := Rot.array (fun i => (p.mat i).map σ) p.wt

abbrev deck := F.deck A (p.data σ)
abbrev point := F.point (p.deck F σ)

def Shows (x : Mark.base F.W A) : Prop :=
  F.Lit (p.deck F σ) ∧ p.point F σ = x

omit [Nonempty ι] [CharZero L] in
lemma centered (i) : (p.data σ i).Centered := by
  rintro a ⟨_, _, h⟩
  left
  by_contra h'
  exact h fun e => (h' e).elim

omit [Nonempty ι] [CharZero L] in
lemma near (u) : Near u (p.data σ) :=
  .centered (.of_forall fun i => p.centered σ i)

/- Deck covariance proofs as in Radio/Turntable.lean, for general K. -/
variable [F.Works]

omit [Nonempty ι] [CharZero L] in
private lemma iso {i} {y : Gen L (A i)} (e : A i ≃ y.X) (hy : y.Centered)
    (hs : ∀ j, p.wt i j = y.s (e j))
    (ht : ∀ j k, σ (p.mat i j k) = y.T j (e k)) :
    (p.data σ i).Iso y e := by
  refine ⟨fun a j k => ?_, hs, ht⟩
  rw [(p.centered σ i).view_eq,hy.view_eq]
  exact imp_congr_right fun _ => e.injective.eq_iff.symm

def base (K : Type) [Field K] (A : Rows ι) (t : ℝ) : Page K A where
  mat _ := 1
  wt _ _ := t

lemma deck_base (A : Rows ι) (t : ℝ) :
    (base K A t).deck F σ = (F.X A).lift (F.X A).o t := by
  rw [← Ink.deck_wire, ← Ink.deck_shift .wire]
  refine F.deck_iso (near _ _ _) (.of_forall fun i =>
    ⟨.refl _, ⟨fun _ _ _ => Iff.rfl, fun _ => (zero_add _).symm, fun a b => ?_⟩⟩)
  change ((1 : Matrix _ _ K).map σ) a b = _
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

lemma shows_base (A : Rows ι) (t : ℝ) : (base K A t).Shows F σ (anchor t) := by
  rw [Shows,point,deck_base,F.point_shift (F.lit_o A),F.point_o]
  exact ⟨(F.lit_o A).lift _,rfl⟩

variable {F σ p} {x : Mark.base F.W A}

lemma Shows.perm (h : p.Shows F σ x) (g : A.Gate B) (q : Page K B)
    (wt : ∀ i j, q.wt i (g i j) = p.wt i j)
    (mat : ∀ i j k, q.mat i (g i j) (g i k) = p.mat i j k) :
    q.Shows F σ ((Mark.base F.W).act g x) := by
  obtain ⟨lit,rfl⟩ := h
  have e : q.deck F σ = F.perm g (p.deck F σ) := by
    rw [deck,deck,← Ink.deck_perm _ (near _ _ _)]
    refine F.deck_iso (near _ _ _) (.of_forall fun i =>
      ⟨(g i).symm, iso σ q _ (p.centered σ i) (fun j => ?_) (fun j k => ?_)⟩)
    · simpa using! wt i ((g i).symm j)
    · simpa using! congrArg σ (mat i ((g i).symm j) ((g i).symm k))
  rw [Shows,point,e]
  exact ⟨F.lit_perm g lit,F.point_perm g lit⟩

def join (I : Slots) (p : I → Page K A) : Page K (copies I A) where
  mat i := Matrix.of fun j k => if j.1 = k.1 then (p k.1).mat i j.2 k.2 else 0
  wt i j := (p j.1).wt i j.2

lemma shows_join (I : Slots) (p : I → Page K A) {x : I → Mark.base F.W A}
    (h : ∀ j, (p j).Shows F σ (x j)) :
    (join I p).Shows F σ (stack I x) := by
  have e : (join I p).deck F σ = F.stk I (fun j => (p j).deck F σ) := by
    refine Eq.trans ?_ (Ink.deck_stack I _ (fun _ => near _ _ _))
    refine F.deck_iso (near _ _ _) (.of_forall fun i =>
      ⟨⟨fun j => ⟨j.1,j.2⟩,fun j => (j.1,j.2),fun _ => rfl,fun _ => rfl⟩,
        iso σ _ _ ?_ (fun _ => rfl) (fun j k => ?_)⟩)
    · exact Gen.in_concat (fun j => (p j).centered σ i) le_rfl
    · change _ = if j.1 = k.1 then σ ((p k.1).mat i j.2 k.2) else 0
      simp [join,apply_ite σ]
  have lit := fun j => (h j).1
  rw [Shows,point,e,F.point_stk _ _ lit]
  exact ⟨F.lit_stk _ _ lit,congrArg _ (funext fun j => (h j).2)⟩

def prod (p : Page K A) (q : Page K B) : Page K (A.prod B) where
  mat i := Matrix.of fun j k => p.mat i j.1 k.1 * q.mat i j.2 k.2
  wt i j := p.wt i j.1 + q.wt i j.2

lemma Shows.prod {q : Page K B} {y} (h : p.Shows F σ x) (k : q.Shows F σ y) :
    (p.prod q).Shows F σ (x ⊗ᵍ y) := by
  obtain ⟨lit,rfl⟩ := h
  obtain ⟨lit',rfl⟩ := k
  have e : (p.prod q).deck F σ = F.prod (p.deck F σ) (q.deck F σ) := by
    refine Eq.trans ?_ (Ink.deck_prod (near _ _ _) (near _ _ _))
    exact F.deck_iso (near _ _ _) (.of_forall fun i =>
      ⟨.refl _, iso σ _ _ (Gen.In.prod (p.centered σ i) (q.centered σ i))
        (fun _ => rfl) (fun _ _ => map_mul σ _ _)⟩)
  rw [Shows,point,e]
  exact ⟨F.lit_prod lit lit',F.point_prod lit lit'⟩

def mix (I : Slots) (g : I.GLQ) (p : Page K (copies I A)) : Page K (copies I A) where
  mat i := Matrix.of fun j k => ∑ a, (entry I g j.1 a : K) * p.mat i (a,j.2) k
  wt := p.wt

lemma Shows.mix (I : Slots) (g : I.GLQ) {q : Page K (copies I A)} {y} (h : q.Shows F σ y) :
    (Page.mix I g q).Shows F σ (G.mix I (W := Mark.base F.W) (A := A) g y) := by
  obtain ⟨lit,rfl⟩ := h
  have e : (Page.mix I g q).deck F σ = F.mix I g (q.deck F σ) := by
    refine Eq.trans ?_ (Ink.deck_mix I g (near _ _ _))
    refine F.deck_iso (near _ _ _) (.of_forall fun i =>
      ⟨.refl _, ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun j k => ?_⟩⟩)
    change σ (∑ a, (entry I g j.1 a : K) * q.mat i (a,j.2) k) =
      ∑ a, (entry I g j.1 a : L) * σ (q.mat i (a,j.2) k)
    simp
  rw [Shows,point,e]
  exact ⟨F.lit_mix I g lit,F.point_mix I g lit⟩

end Page

/-- Stream of scored lattices. -/
structure Strip (K : Type) [Field K] (A : Rows ι) [∀ i, DecidableEq (A i)] where
  atIdx (i) : Flat K (A i)

variable [de : ∀ i, DecidableEq (A i)]

namespace Strip

instance : CoeFun (Strip K A) (fun _ => ∀ i, Flat K (A i)) := ⟨atIdx⟩

variable (F : Printer S D) (σ : K →+* L) (x : Strip K A)

abbrev page : Page K A := ⟨fun i => (x i).mat, fun i => (x i).wt⟩
abbrev deck := x.page.deck F σ
abbrev pt := x.page.point F σ

abbrev set (b : Rot.Levels A) : Strip K A := ⟨fun i => (x i).set (b i)⟩

abbrev rot : Rot L A where
  right i := (x i).mat.map σ
  left i := (x i).inv.transpose.map σ

abbrev partner := (x.rot σ).l F x.page.wt

abbrev std (K : Type) [Field K] (A : Rows ι) [∀ i, DecidableEq (A i)] (t : ℝ) :
    Strip K A := ⟨fun _ => Flat.std _ _ t⟩

omit [Nonempty ι] in
lemma std_page (t : ℝ) : (std K A t).page = Page.base K A t := by
  apply Page.ext
  · ext
    simp [Page.base,Matrix.one_apply]
  · rfl

end Strip

/-- Studio condition: costs match, lattice laws hold. -/
structure Studio (F : Printer S D) (σ : K →+* L) (C : ι → Cost K) : Prop where
  val (i : ι) (x : K) : x ≠ 0 → (S.C i).scalar (σ x) = ↑((C i).val x)
  rot {A : Rows ι} (g : Rot L A) : g.Valid S → g.Laws F

namespace Studio

variable {F : Printer S D} {σ : K →+* L} {C : ι → Cost K}
  {x y : Strip K A}

lemma pay (h : Studio F σ C) {i} {a t} (g : (C i).Pay a t) :
    (S.C i).scalar (σ a) ≤ ↑t := by
  by_cases e : a = 0
  · simp [e]
  · rw [h.val i a e]
    exact WithBot.coe_le_coe.mpr (g e)

lemma lattice (h : Studio F σ C) (x : Strip K A) (t : ℝ)
    (mat : ∀ i j k, (C i).Pay ((x i).mat j k) t)
    (inv : ∀ i j k, (C i).Pay ((x i).inv j k) t) :
    (x.rot σ).Laws F := by
  refine h.rot _ ⟨t,.of_forall fun i => ⟨?_,fun j k => h.pay (mat i j k),
    fun j k => h.pay (inv i k j)⟩⟩
  intro d
  obtain rfl : d = de i := Subsingleton.elim _ _
  change (x i).inv.map σ * (x i).mat.map σ = 1
  rw [← Matrix.map_mul,Flat.inv_mul,Matrix.map_one _ (map_zero _) (map_one _)]

variable [F.Works]

lemma mono (h : Studio F σ C) (g : ∀ᶠ i in S.u, (C i).Fits (x i) (y i)) :
    x.deck F σ ≤ y.deck F σ := by
  rw [← (F.X A).lift_zero (y.deck F σ)]
  apply F.le_lift_of_pushes
  intro b hb
  filter_upwards [g] with i gi
  let T := ((y i).trans (x i)).map σ
  refine ⟨y.page.centered σ i,x.page.centered σ i,T.transpose,?_,?_⟩
  · intro j k
    refine (h.pay (gi k j)).trans (WithBot.coe_le_coe.mpr ?_)
    change _ ≤ b - (x i).wt j + (y i).wt k
    linarith
  · intro r j
    have e : (y i).mat.map σ * T = (x i).mat.map σ := by
      rw [show T = _ from rfl,← Matrix.map_mul,Flat.mul_trans]
    change ∑ᶠ k : A i, T k j * ((y i).mat.map σ) r k = ((x i).mat.map σ) r j
    rw [finsum_eq_sum_of_fintype, ← e, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma eq_deck (h : Studio F σ C) (g : ∀ᶠ i in S.u, (C i).Same (x i) (y i)) :
    x.deck F σ = y.deck F σ :=
  le_antisymm (h.mono (g.mono fun _ e => e.1)) (h.mono (g.mono fun _ e => e.2))

lemma eq_pt (h : Studio F σ C) (g : ∀ᶠ i in S.u, (C i).Same (x i) (y i)) :
    x.pt F σ = y.pt F σ :=
  congrArg F.point (h.eq_deck g)

end Studio

/-- Based signal at t. -/
def ToneAt (C : ι → Cost K) (t : ℝ) (x : Strip K A) : Prop :=
  ∀ i, (C i).Based t (x i)

namespace ToneAt

variable {F : Printer S D} {σ : K →+* L} {C : ι → Cost K} {t : ℝ}
  {x y : Strip K A}

omit [Nonempty ι] in
lemma bdd (p : ToneAt C t x) (S : Setup L ι) : Rot.Bdd S x.page.wt := by
  refine ⟨t,.of_forall fun i j => ?_⟩
  obtain ⟨lo,hi⟩ := (p i).wt j
  exact abs_le.mpr ⟨lo,by change (x i).wt j ≤ t; linarith⟩

lemma laws (p : ToneAt C t x) (h : Studio F σ C) : (x.rot σ).Laws F := by
  apply h.lattice x 0
  · intro i j k
    have g := (p i).zero.1
    rw [Cost.Fits,Flat.std_trans] at g
    simpa using! g j k
  · intro i j k
    have g := (p i).zero.2
    rw [Cost.Fits,Flat.trans_std] at g
    simpa using! g j k

lemma aligns (p : ToneAt C t x) (h : Studio F σ C) :
    (F.bare A).Align (x.partner F σ) (x.deck F σ) :=
  (p.laws h).align (p.bdd S)

variable [F.Works]

lemma lit (p : ToneAt C t x) (h : Studio F σ C) : F.Lit (x.deck F σ) := by
  -- As in Radio/Needle
  have a := (p.aligns h).rev
  exact ⟨a.good, ((F.bare_match A).exact (Moment.Desk.align_o _) a).isBoundedUnder_le⟩

lemma deck_zero (p : ToneAt C t x) (h : Studio F σ C) :
    (x.rot σ).r F 0 = (F.X A).o := by
  have e := h.eq_deck (x := x.set 0) (y := Strip.std K A 0)
    (.of_forall fun i => (p i).zero)
  rw [Strip.deck,Strip.deck,Strip.std_page,Page.deck_base,Moment.Plate.lift_zero] at e
  exact e

lemma pt_zero (p : ToneAt C t x) (h : Studio F σ C) :
    (x.rot σ).pt F 0 = 0 := by
  rw [Rot.pt,p.deck_zero h,F.point_o]

lemma range (p : ToneAt C t x) (h : Studio F σ C) :
    anchor (-t) ≤ x.pt F σ ∧ x.pt F σ ≤ 0 := by
  constructor
  · obtain ⟨lit,e⟩ := Page.shows_base F σ A (-t)
    rw [← e]
    refine F.point_mono lit (p.lit h) ?_
    rw [← Strip.std_page]
    apply h.mono
    apply Eventually.of_forall
    intro i
    change (C i).Fits (Flat.std K _ (-t)) _
    rw [← zero_add (-t)]
    exact (p i).lower
  · obtain ⟨lit,e⟩ := Page.shows_base F σ A 0
    rw [anchor_zero] at e
    rw [← e]
    refine F.point_mono (p.lit h) lit ?_
    rw [← Strip.std_page]
    exact h.mono (.of_forall fun i => (p i).upper)

omit [Nonempty ι] de in
lemma bdd_zero : Rot.Bdd S (0 : Rot.Levels A) :=
  ⟨0,.of_forall fun _ _ => by simp⟩

open MeasureTheory

lemma calibration (p : ToneAt C t x) (h : Studio F σ C) (J : ℝ) (hJ : 0 < J) :
    (F.bare A).R (x.partner F σ) (F.X A).o J =
      ∫ s, Real.exp (s / J) ∂(displ (x.pt F σ) 0) := by
  rw [← p.deck_zero h,← p.pt_zero h]
  exact tendsto_nhds_unique ((p.laws h).R (p.bdd S) bdd_zero hJ)
    ((p.laws h).displ (p.bdd S) bdd_zero (fun s => Real.exp (s/J)) (by fun_prop))

end ToneAt
end OAI.NumberTheory.BSD.RADCOM.Graph.Song
