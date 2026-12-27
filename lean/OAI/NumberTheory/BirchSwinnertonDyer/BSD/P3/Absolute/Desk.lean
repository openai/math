module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.TowerFill

/-!
# All completions in one series object

With a nominal initial twist (positive widths), tile on every axis, and
any row of these tiles for active axes, embed all good offset completions
into a common all-active Laurent series object. Their images and kernels
are monotone under increasing the active set and effective offset.
-/


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Radial
variable {W : Coloring}

structure Nominal (I : Type) (p : Nat.Primes) where
  D : T I p
  zero : D.seam = 0
  pos (i : I) : 0 < wid D i

lemma Nominal.good (N : Nominal I p) (S : Set I) : Good S N.D :=
  ⟨fun _ => (N.pos _).le,fun _ _ => by rw [N.zero]; rfl⟩

/-- Basic interval. -/
def Nominal.band (N : Nominal I p) (i : I) (x : Tile p W) : Band :=
  ⟨0,wid N.D i / x.cost, div_pos (N.pos _) x.cost_pos⟩

structure Desk (I : Type) [Fintype I] (p : Nat.Primes) (W : Coloring)
    (C : Type u) [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C] where
  B : Ledger I p (Stop p) C
  c : ℝ
  sound : Sound B c
  N : Nominal I p
  tile : I → Tile p W
  plate : I → Event p
  event (i) : plate i = (tile i).event


open scoped FastTower FastRoll
variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Fintype I]
variable [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
variable [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]


namespace Desk
variable (G : Desk I p W C)
variable {S U : Set I} {x y : Offset I p} {t : Prop}
variable {q r : Shape I} {e f : Edge I} {a b : ℝ} {i j : I}
-- allowing uniform ambient assumptions

def basic (i : I) : Band := G.N.band i (G.tile i)

abbrev row (S : Set I) : Runs I p := ⟨S, G.plate⟩

lemma expand
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    (G : Desk I p W C) {S U : Set I}
    (h : S ⊆ U) : Expand (G.row S) (G.row U) :=
  ⟨h, fun _ => rfl⟩

lemma row_le (h : S ⊆ U) : G.row S ≤ G.row U := (G.expand h).le

abbrev pay (x : Offset I p) := G.N.D + fee x

lemma pay_le
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    (G : Desk I p W C) {x y : Offset I p}
    (h : x ≤ y) : G.pay x ≤ G.pay y :=
  add_le_add le_rfl (fee_le h)

/-- Absolute Laurent object. -/
abbrev L := (G.B.roll True).obj (G.row univ) G.N.D

lemma any_delay (x : Offset I p) : ∃ n, x ≤ delay p True univ n :=
  delay_bound trivial (by simp)

def emb (S : Set I) (x : Offset I p) :
    G.B.finish.obj (G.row S) (G.pay x) ⟶ G.L :=
  G.B.finish.tr (G.row_le (subset_univ S)) (G.pay_le (any_delay x).choose_spec) ≫
    G.B.ι True (G.row univ) G.N.D _

lemma emb_eq (S) (n) (h : G.pay x ≤ G.pay (delay p True univ n)) :
    G.emb S x =
    G.B.finish.tr (G.row_le (subset_univ S)) h ≫ G.B.ι True (G.row univ) G.N.D n := by
  rw [emb, ← G.B.step_ι _ _ _ (le_max_left _ n),
    ← G.B.step_ι _ _ _ (le_max_right (any_delay x).choose n),
    Ledger.tr_comp_assoc, Ledger.tr_comp_assoc]

lemma emb_day (n) : G.emb univ (delay p True univ n) = G.B.ι True (G.row univ) G.N.D n := by
  rw [G.emb_eq _ n le_rfl, Ledger.tr_id, Category.id_comp]

lemma tr_emb (h : S ⊆ U) (d : G.pay x ≤ G.pay y) :
    G.B.finish.tr (G.row_le h) d ≫ G.emb U y = G.emb S x := by
  obtain ⟨n,k⟩ := any_delay y
  rw [G.emb_eq _ n (G.pay_le k), G.emb_eq _ n (d.trans (G.pay_le k)), Ledger.tr_comp_assoc]

lemma mono_emb (hx : Good S (G.pay x)) : Mono (G.emb S x) := by
  obtain ⟨n,k⟩ := any_delay x
  have := G.sound.finish_expand_mono (G.expand (subset_univ S)) hx G.tile (fun i _ => G.event i)
  have := G.sound.mono_ι (P := G.row univ) (G.N.good _) True n
  let d := G.pay_le k
  have := (G.sound.solid_offset (P := G.row univ)
    (Plus.of_sub k (fun _ hi => (hi trivial).elim)) d (hx.grow (subset_univ S))).mono
  rw [G.emb_eq _ n d, ← Ledger.tr_comp_assoc G.B.finish (G.row_le (subset_univ S)) le_rfl le_rfl d]
  infer_instance

/-- Region at an offset. -/
def dom (S : Set I) (x : Offset I p) : Subobject G.L := imageSubobject (G.emb S x)

abbrev rim (S : Set I) (x : Offset I p) (e : Edge I) (a : ℝ) :=
  G.B.rim (G.row S) (G.pay x) e.i e.j (G.tile e.i) (G.tile e.j) a

def knot (S : Set I) (x : Offset I p) (e : Edge I) (a : ℝ) : Subobject G.L :=
  (G.rim S x e a).push (G.emb S x)

lemma knot_le : G.knot S x e a ≤ G.dom S x := Subobject.push_le_image ..

lemma knot_rev : G.knot S x e.rev a = G.knot S x e a := by
  rw [knot,rim,G.B.rim_swap]; rfl

lemma dom_of (h : S ⊆ U) (d : G.pay x ≤ G.pay y) :
    G.dom S x = (imageSubobject (G.B.finish.tr (G.row_le h) d)).push (G.emb U y) := by
  rw [← Subobject.image_comp, G.tr_emb h d]; rfl

lemma knot_of (h : S ⊆ U) (d : G.pay x ≤ G.pay y) :
    G.knot S x e a =
    ((G.rim S x e a).push (G.B.finish.tr (G.row_le h) d)).push (G.emb U y) := by
  rw [← Subobject.push_comp, G.tr_emb h d]; rfl

lemma dom_mono (h : S ⊆ U) (k : Below (G.row U) x y) (hy : Good U (G.pay y)) :
    G.dom S x ≤ G.dom U y := by
  let d := G.pay_le (le_sup_right (a := x) (b := y))
  rw [G.dom_of h (G.pay_le (le_sup_left (b := y))), G.dom_of Subset.rfl d]
  have := (G.sound.solid_offset k.plus d hy).iso k.free
  exact Subobject.push_mono _ (le_top.trans
    (Subobject.image_eq_top_iff.mpr inferInstance).ge)

lemma knot_mono (h : S ⊆ U) (k : Below (G.row U) x y) (hy : Good U (G.pay y))
    (hi : e.i ∈ S) (hj : e.j ∈ S) :
    G.knot S x e a ≤ G.knot U y e a := by
  let d := G.pay_le (le_sup_right (a := x) (b := y))
  rw [G.knot_of h (G.pay_le (le_sup_left (b := y))), G.knot_of Subset.rfl d]
  rw [(G.sound.solid_offset k.plus d hy).rim k.free (h hi) (h hj)]
  exact Subobject.push_mono _ (G.B.rim_forward _ _ hi hj)

/-- Insert the roll at a face. -/
def insertFace (t : Prop) (S) : (G.B.roll t).obj (G.row S) G.N.D ⟶ G.L :=
  G.B.desc (fun n => G.emb S (delay p t S n)) (fun h => G.tr_emb Subset.rfl (next_mono h))

lemma ι_insert (t S n) :
    G.B.ι t (G.row S) G.N.D n ≫ G.insertFace t S = G.emb S (delay p t S n) :=
  G.B.ι_desc ..

lemma insert_top :
    G.insertFace True univ = 𝟙 G.L := by
  apply G.B.roll_ext; intro n; rw [ι_insert,emb_day,Category.comp_id]

lemma res_insert (h : S ⊆ U) :
    (G.B.roll t).res (G.row_le h) G.N.D ≫ G.insertFace t U = G.insertFace t S := by
  apply G.B.roll_ext; intro n
  rw [G.B.ι_tr_assoc,ι_insert,ι_insert]
  exact G.tr_emb h _

lemma mono_insert (t S) : Mono (G.insertFace t S) := by
  apply Subobject.kernel_eq_bot_iff.mp
  rw [← le_bot_iff]
  apply G.B.roll_le; intro n
  rw [← Subobject.kernel_comp,ι_insert,
    Subobject.kernel_eq_bot_iff.mpr (G.mono_emb ((G.N.good S).day ..))]
  exact bot_le

lemma image_insert (t S) :
    imageSubobject (G.insertFace t S) = ⨆ n, G.dom S (delay p t S n) := by
  simp only [G.B.image_roll (G.insertFace t S),ι_insert,dom]

abbrev dust (t S) (e : Edge I) (a : ℝ) :=
  G.B.dust t (G.row S) G.N.D e.i e.j (G.tile e.i) (G.tile e.j) a

abbrev K := G.dust True univ

lemma dust_insert (t S e a) :
    (G.dust t S e a).push (G.insertFace t S) = ⨆ n, G.knot S (delay p t S n) e a := by
  simp only [dust, Ledger.dust, Subobject.push_iSup, ← Subobject.push_comp, ι_insert]
  rfl

/-! ## Offsets representing shapes -/

structure Fits (q : Shape I) (x : Offset I p) : Prop where
  fst (i : I) : (x i).1 = (-q.lo i) • (G.tile i).mark
  snd {i : I} : i ∉ q.active →
    (x i).2 = (q.lo i + (q i).width) * (G.tile i).cost - wid G.N.D i

def shift (q : Shape I) : Offset I p := fun i =>
  ((-q.lo i) • (G.tile i).mark,
   if i ∈ q.active then 0 else (q.lo i + (q i).width) * (G.tile i).cost - wid G.N.D i)

lemma fits
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    (G : Desk I p W C)
    (q) : G.Fits q (G.shift q) := ⟨fun _ => rfl,fun h => _root_.ite_eq_right h⟩

namespace Fits
variable {G}

lemma width
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    {G : Desk I p W C} {x : Offset I p} {q : Shape I} {i : I}
    (h : G.Fits q x) (hi : i ∉ q.active) :
    wid (G.pay x) i = (q i).width * (G.tile i).cost := by
  rw [pay, wid_add, wid_fee, h.fst, h.snd hi, Duration.mass_smul, Tile.cost]
  ring

lemma good (h : G.Fits q x) : Good q.active (G.pay x) :=
  ⟨fun hi => by rw [h.width hi]; exact mul_nonneg (Span.width_pos hi).le (Tile.cost_pos _).le,
    fun _ _ => by simp [pay,G.N.zero]⟩

lemma below
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    {G : Desk I p W C} {x y : Offset I p} {q r : Shape I}
    (h : G.Fits q x) (k : G.Fits r y) (l : q ≤ r) :
    Below (G.row r.active) x y := by
  refine .simple (fun i => ?_) ?_
  · rw [h.fst,k.fst]
    exact smul_le_smul_of_nonneg_right (neg_le_neg (Span.lo_anti (l i))) (Tile.mark_nonneg _)
  intro i hi
  have hn : i ∉ q.active := mt (@Shape.active_mono _ q r l i) hi
  rw [h.snd hn,k.snd hi]
  apply sub_le_sub_right; apply mul_le_mul_of_nonneg_right _ (Tile.cost_pos _).le
  obtain ⟨b₁,h₁⟩ := Span.seg_of_short hn
  obtain ⟨b₂,h₂⟩ := Span.seg_of_short hi
  have v := l i
  rw [h₁,h₂] at v
  unfold Shape.lo; rw [h₁,h₂]; exact (Span.seg_le_seg.mp v).2

lemma front
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    {G : Desk I p W C} {x : Offset I p} {q : Shape I} {a : ℝ} {i : I}
    {ha : 0 < a} (h : G.Fits (q.front i ha) x) (hi : i ∈ q.active) :
    G.Fits q x := by
  refine ⟨by simpa using h.fst,fun {k} hk => ?_⟩
  have n := (ne_of_mem_of_not_mem hi hk).symm
  simpa [n] using h.snd (i := k) (by simp [hk])

lemma back
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    {G : Desk I p W C} {x : Offset I p} {q : Shape I} {a : ℝ} {i : I}
    (h : G.Fits q x) (hi : i ∈ q.active) (ha : 0 ≤ a) :
    G.Fits (q.back i a) (x - Pi.single i (((G.tile i).stop ha).1,0)) := by
  constructor
  · intro k
    by_cases e : k=i
    · subst k
      rw [Pi.sub_apply, Prod.fst_sub, h.fst, Pi.single_eq_same]
      change _ - a • _ = _
      simp only [Shape.lo, Shape.back_here, Span.lo_ray]
      rw [neg_add, add_smul, neg_smul a, sub_eq_add_neg]
    · simpa [Shape.lo,e] using h.fst k
  · intro k hk
    rw [Shape.active_back hi] at hk
    simpa [Shape.lo,(ne_of_mem_of_not_mem hi hk).symm] using h.snd hk

end Fits

def box (q : Shape I) := G.dom q.active (G.shift q)
def J (q : Shape I) := G.knot q.active (G.shift q)

lemma box_mono : Monotone G.box :=
  fun _ _ h => G.dom_mono (Shape.active_mono h) ((G.fits _).below (G.fits _) h) (G.fits _).good

lemma J_mono (l : q.Lit e) (h : q ≤ r) : G.J q e a ≤ G.J r e a :=
  G.knot_mono (Shape.active_mono h) ((G.fits _).below (G.fits _) h) (G.fits _).good l.1 l.2

lemma J_le : G.J q e a ≤ G.box q := G.knot_le

lemma J_rev : G.J q e.rev a = G.J q e a := G.knot_rev

namespace Fits
variable {G}

lemma box_eq (h : G.Fits q x) : G.box q = G.dom q.active x :=
  le_antisymm (G.dom_mono Subset.rfl ((G.fits _).below h le_rfl) h.good)
    (G.dom_mono Subset.rfl (h.below (G.fits _) le_rfl) (G.fits _).good)

lemma J_eq (h : G.Fits q x) (l : q.Lit e) : G.J q e a = G.knot q.active x e a :=
  le_antisymm (G.knot_mono Subset.rfl ((G.fits _).below h le_rfl) h.good l.1 l.2)
    (G.knot_mono Subset.rfl (h.below (G.fits _) le_rfl) (G.fits _).good l.1 l.2)

lemma box_back (h : G.Fits q x) (hi : i ∈ q.active) (ha : 0 ≤ a) :
    G.box (q.back i a) = (G.B.finish.ideal (G.row q.active) (G.pay x)
      (pin i ((G.tile i).stop ha))).push (G.emb q.active x) := by
  let y := x - Pi.single i (((G.tile i).stop ha).1,0)
  let v := pin i ((G.tile i).stop ha)
  have he : G.pay y = G.pay x - v.1 := by simp only [pay,y,v,map_sub,fee_single_pin,add_sub_assoc]
  rw [(h.back hi ha).box_eq, Shape.active_back hi,
    G.dom_of Subset.rfl (he.le.trans (sub_le_self _ v.2)), G.B.finish.image_up _ he]

end Fits

/-! ## Local kernel and box laws -/

lemma wake
    {I : Type} {p : Nat.Primes} {W : Coloring} {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Fintype I] [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    (G : Desk I p W C) {q : Shape I} {a : ℝ} {i : I}
    (hi : i ∈ q.active) (ha : 0 < a) :
    Wake i (G.row (q.front i ha).active) (G.row q.active) := by
  rw [Shape.active_front]
  exact ⟨fun k => k.2 rfl, (insert_sdiff_singleton.trans (insert_eq_of_mem hi)).symm, fun _ => rfl⟩

lemma lit_other {I : Type} [Fintype I] {q : Shape I} {e : Edge I} {a : ℝ}
    (l : q.Lit e) (ha : 0 < a) : e.j ∈ (q.front e.i ha).active := by
  rw [Shape.active_front]
  exact ⟨l.2,e.ne.symm⟩

lemma front_width (hi : i ∈ q.active) {ha : 0 < a} (h : G.Fits (q.front i ha) x) :
    wid (G.pay x) i = a * (G.tile i).cost := by
  rw [h.width (G.wake hi ha).fresh, Shape.front_here,Span.width_seg]

private lemma parts_of_interp
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
    [Abelian C] [SubobjectComplete C] [AB5OfSize.{0,0} C]
    [LengthInf C] [LengthInf.Continuous C] [Replete C]
    [CountableAB4Star C]
    {A X Y : C} {k : A ⟶ X} {U : Subobject X}
    (v : X ⟶ Y) (mv : Mono v) (h : Interpolates k U) :
    Parts (imageSubobject v) ((imageSubobject k).push v) (U.push v) := by
  constructor
  · rw [← Subobject.push_sup,h.compl.sup_eq_top,Subobject.push_top]
  · rw [disjoint_iff,← Subobject.push_inf,h.compl.inf_eq_bot,Subobject.push_bot]

lemma split (hi : i ∈ q.active) (ha : 0 < a) :
    Parts (G.box q) (G.box (q.front i ha)) (G.box (q.back i a)) := by
  have f := G.fits (q.front i ha)
  have g := f.front hi
  have w := G.wake hi ha
  rw [g.box_back hi ha.le,f.box_eq,G.dom_of w.le.1 le_rfl,g.box_eq]
  refine parts_of_interp _ (G.mono_emb g.good) (G.sound.finish_pin w f.good ?_ ?_)
  · change On _ (G.plate i).1
    rw [G.event]
    exact Tile.stop_on ..
  · rw [Tile.mass_stop,G.front_width hi f]

lemma interp (l : q.Lit e) (ha : 0 < a) :
    Parts (G.box q) (G.box (q.front e.i ha)) (G.J q e a) := by
  have f := G.fits (q.front e.i ha)
  have g := f.front l.1
  have w := G.wake l.1 ha
  rw [g.J_eq l,f.box_eq,G.dom_of w.le.1 le_rfl,g.box_eq]
  exact parts_of_interp _ (G.mono_emb g.good) (G.sound.finish_radial w (lit_other l ha)
    f.good ha (G.event _) (G.event _) (G.front_width l.1 f))

lemma mark (l : q.Lit e) (ha : 0 < a) (hb : 0 < b) :
    G.J q e (a+b) ≤ G.box (q.back e.i a) ⊔ G.box (q.back e.j b) := by
  have h := G.fits q
  rw [h.box_back l.1 ha.le,h.box_back l.2 hb.le,← Subobject.push_sup]
  exact Subobject.push_mono _ (G.sound.rim_mark h.good l.1 l.2 e.ne ha.le hb.le)

lemma leaf (l : q.Lit e) (k : q.Lit f) (h : f.Away e.i) (ha : 0 < a) (t : ℝ) :
    G.J q f t ≤ G.J (q.front e.i ha) f t ⊔ G.J q e a := by
  have v := G.fits (q.front e.i ha)
  have g := v.front l.1
  have w := G.wake l.1 ha
  have m := k.front h ha
  rw [v.J_eq m,G.knot_of w.le.1 le_rfl,g.J_eq k, g.J_eq l, knot, knot,
    ← Subobject.push_sup]
  exact Subobject.push_mono _ (G.sound.rim_lift w (lit_other l ha)
    v.good ha (G.event _) (G.event _) (G.front_width l.1 v) m.1 m.2)

def weight := G.c * ∏ i, (G.tile i).cost

lemma size (h : q.Short) :
    esize (G.box q) = ENNReal.ofReal (G.weight * ∏ i, (q i).width) := by
  have f := G.fits q
  have := G.mono_emb f.good
  rw [box,dom,esize_imageSubobject,erk_of_mono,
    G.sound.length_empty (P := G.row q.active) f.good (eq_empty_iff_forall_notMem.mpr h)]
  simp only [show ∀ i, _ from fun i => f.width (h i),Finset.prod_mul_distrib]
  rw [weight,mul_assoc,mul_comm (∏ i, (q i).width)]

lemma fill (z : I → ℝ) :
    Subobject.Fill (fun n => ⨆ i, G.box ((Shape.rays z).back i n)) := by
  have h := G.fits (Shape.rays z)
  have := G.mono_emb h.good
  have v := (G.sound.finish_fill (P := G.row (Shape.rays z).active) h.good (fun _ => trivial) G.tile G.event).push_of_mono
    (G.emb _ _)
  refine Eq.mp (congrArg Subobject.Fill (funext fun n => ?_)) v
  rw [Subobject.push_iSup]
  exact iSup_congr fun _ => (h.box_back trivial (Nat.cast_nonneg n)).symm

end Desk
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
