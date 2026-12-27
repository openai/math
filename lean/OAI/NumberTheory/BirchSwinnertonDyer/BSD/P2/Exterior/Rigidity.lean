module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.NullKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.DualMono
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Rect SharedCat _root_.CategoryTheory CategoryTheory Limits

attribute [local instance 2000] Preorder.smallCategory

variable {I : Type} [Finite I] {C : Type*} [Category* C] [Abelian C] [Length C]

namespace Law

variable {V : T I ⥤ C} {c : ℝ}

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right

-- Variation on Rect.measured_of_meet, needing pullbacks only on unary tiles.
lemma measured (v : Law V c) {s : Row I} (n : s.Null) :
    Measured s.offset c (row V s) := by
  have m := v.volume n
  have mono {B D} (h : B ≤ D) : Mono ((row V s).go h) := @v.mono ⟨B,s⟩ ⟨D,s⟩ ⟨h,le_rfl⟩
  refine ⟨fun i B => Binary.of_linear (fun a w => ?_) ?_,m⟩
  · change IsZero ((row V s).obj (put i B a))
    rw [← len_eq_zero, m _, vol_put,posPart_eq_zero.mpr w,mul_zero,mul_zero]
  intro a b c' d t w
  let f := (row V s).go (put_mono i B t.bd)
  let g := (row V s).go (put_mono i B t.cd)
  let l := (row V s).go (put_mono i B t.ab)
  let r := (row V s).go (put_mono i B t.ac)
  have : Mono f := mono _
  have : Mono g := mono _
  have sq : IsPullback l r f g := by
    have add (a : Pole) (x : Cut Pole) {e} (h : a + x.val = e) :
        (⟨put i B a,s⟩ : T I) + (unaryCut i x).val = ⟨put i B e,s⟩ := by
      apply Twist.ext
      · funext j
        by_cases k : j = i <;> simp [k,h]
      · simp
    let x : Cut Pole := ⟨b-a,sub_nonneg.mpr t.ab⟩
    let y : Cut Pole := ⟨c'-a,sub_nonneg.mpr t.ac⟩
    have ap : apart x.val y.val := (Pole.apart_iff x.2 y.2).mpr (by
      change (b-a) ⊓ (c'-a) = 0
      rw [← inf_sub,t.inf_eq,sub_self])
    exact (v.unary i ap).at' (add a x (add_sub_cancel ..)) (add a y (add_sub_cancel ..))
      (add b y (by rw [show y.val = d-b from t.flip.diff.symm]; simp)) _ _ _ _
  have e : imageSubobject f ⊓ imageSubobject g = ⊥ := by
    rw [← push_pull, ← push_top g, ← push_pull_of_isPullback sq.flip, pull_top]
    have bot : push l ⊤ = ⊥ := by
      rw [push_top,← size_eq_zero,size_imageSubobject,
        (rk_eq_len_source_iff _).mpr (mono _),m _,vol_put,posPart_eq_zero.mpr w.le,mul_zero,mul_zero]
    rw [bot,push_bot]
  change Duo f g
  refine duo_of_isCompl inferInstance inferInstance ⟨disjoint_iff.mpr e,codisjoint_iff.mpr ?_⟩
  have p := size_inf_add_size_sup (imageSubobject f) (imageSubobject g)
  rw [e,size_bot,zero_add,size_imageSubobject,size_imageSubobject,rk_of_mono,rk_of_mono] at p
  rw [← size_eq_len_iff,p,m _,m _,m _,vol_tile B i t w,mul_add]

private lemma funded_above (s : Row I) (B : I → Pole) {i j : I} (ij : i ≠ j) (x y : Tick) :
    ∃ D, B ≤ D ∧ Trims (D i - B i) x.pole x.pole ∧ Trims (D j - B j) y.pole y.pole ∧
      Funded ⟨D,s⟩ i j x y := by
  classical
  let p := (⟨B,s⟩ : T I) - Twist.unary i x.pole - Twist.unary j y.pole
  let t (k : I) := if k = i then x else y
  choose a off w using (fun k => fresh (t k).nonneg (negPart_nonneg (p.width k)))
  refine ⟨B+a, fun k => le_add_of_nonneg_right (off k).right, ?_,?_,?_⟩
  · simpa [t] using (off i).symm.trims
  · simpa [t,ij.symm] using (off j).symm.trims
  · have eq : (⟨B+a,s⟩ : T I) - Twist.unary i x.pole - Twist.unary j y.pole =
        p + Twist.rectangle a := by
      rw [show (⟨B+a,s⟩ : T I) = (⟨B,s⟩ : T I) + Twist.rectangle a from
        Twist.ext rfl (by simp), add_sub_right_comm, add_sub_right_comm]
    unfold Funded
    rw [eq]
    intro k
    simpa [w] using neg_le_iff_add_nonneg'.mp (neg_le_negPart (p.width k))

variable {s t : Row I} {i j : I}

omit [Finite I] [Length C] in
private lemma drop_unary (D : I → Pole) (i : I) (x : Tick) :
    drop V ⟨D,s⟩ (unaryCut i ⟨x.pole,x.nonneg⟩) = cut (row V s) D i x.nonneg := by
  have e : (⟨D,s⟩ : T I) - (unaryCut i ⟨x.pole,x.nonneg⟩).val =
      ⟨lower D i x.pole,s⟩ := by
    apply Twist.ext
    · funext k; by_cases h : k = i <;> simp [h]
    · simp
  exact image_go_eq V e

omit [Finite I] in
private lemma pair_le (hs : 0 ≤ s) (i j : I) : SeamTuple.pair i j (s i j) ≤ s := by
  classical
  intro a b
  rw [SeamTuple.pair_apply]
  split
  · exact hs a b
  split
  · next h => simp [h.1,h.2]
  split
  · next h => simp [h.1,h.2]
  exact hs a b

variable [Length.Complete C]

lemma through (v : Law V c) (n : t.Null) (le : s ≤ t) :
    Through (up V le) (t-s) := by
  intro B
  refine le_seamKernel.mpr fun i j ij => le_pairKernel.mpr fun x y q => ?_
  let p : Cut Seam := ⟨(t-s) i j,(sub_nonneg.mpr le) i j⟩
  obtain ⟨D,g,tx,ty,m⟩ := funded_above t B ij x y
  rw [test_query, ← (v.measured n).box.pull_query ij g x.nonneg y.nonneg tx ty]
  rw [← push_le_iff_le_pull, ← image_comp]
  have k := v.pass (d := ⟨D,t⟩) n ij (p := p) q m
  rw [Pass, drop_unary, drop_unary] at k
  refine le_trans ?_ k
  let d : T I := ⟨D,t⟩
  have e : (⟨B,s⟩ : T I) ≤ d - (seamCut i j p).val := by
    constructor
    · simpa using g
    · exact le_sub_comm.mpr (pair_le (sub_nonneg.mpr le) i j)
  change imageSubobject (V.go _ ≫ V.go _) ≤ drop V d _
  rw [V.go_go,V.go_via _ e (sub_le_self d (seamCut i j p).2)]
  exact imageSubobject_comp_le ..

lemma shift (v : Law V c) (ns : s.Null)
    (nt : t.Null) (le : s ≤ t) :
    Shift t.offset c (up V le) (t-s) where
  nonneg := sub_nonneg.mpr le
  target := v.measured nt
  volume := by simpa using v.volume ns
  mono B := @v.mono ⟨B,s⟩ ⟨B,t⟩ ⟨le_rfl,le⟩
  through := v.through nt le

end Law


section

variable {s t : Row I}

structure Roof (s : Row I) : Prop where
  nonneg : 0 ≤ s
  n : s.Null

omit [Finite I] in
lemma roof_zero : Roof (0 : Row I) := ⟨le_rfl, .zero⟩

omit [Finite I] in
lemma Roof.add (hs : Roof s) (ht : Roof t) : Roof (s+t) :=
  ⟨add_nonneg hs.nonneg ht.nonneg, hs.n.add ht.n⟩

omit [Finite I] in
lemma above (s : Row I) : ∃ t, Roof t ∧ s ≤ t := by
  classical
  obtain ⟨u,h₀,h₁⟩ := exists_ge_ge 0 s
  obtain ⟨t,e,n⟩ := u.exists_null_ge
  exact ⟨_,⟨h₀.trans e,n⟩,h₁.trans e⟩

def bad (s : Row I) : Set (I × I) := {p | s p.1 p.2 ∉ nulls Seam}

lemma bad_lt {i j} (h : s i j ∉ nulls Seam) (ij : i ≠ j) {p : Seam}
    (k : p + s i j ∈ nulls Seam) :
    (bad (s + SeamTuple.pair i j p)).ncard < (bad s).ncard := by
  classical
  apply Set.ncard_lt_ncard
  · constructor
    · rintro ⟨a,b⟩
      change _ ∉ _ → _ ∉ _
      rw [SeamTuple.add_apply,SeamTuple.pair_apply]
      split
      · simp
      split
      · next e => rw [e.1,e.2]; exact fun _ => h
      split
      · next e =>
        rw [e.1,e.2]
        intro _ q
        exact h (by simpa only [SeamTuple.symm] using SeamSite.rev_mem_nulls q)
      simp
    · intro no
      have : (s + SeamTuple.pair i j p) i j ∉ nulls Seam := no (a := (i,j)) h
      exact this (by simpa [ij,add_comm] using k)
  · exact Set.toFinite _

lemma eliminate {s} {P : Row I → Prop}
    (base : ∀ {s : Row I}, s.Null → P s)
    (step : ∀ {s}, ∀ {i j}, i ≠ j → ∀ (p q : Cut Seam),
      Separated p.val q.val → P (s + SeamTuple.pair i j p.val) →
        P (s + SeamTuple.pair i j q.val) → P s) : P s := by
  by_cases n : s.Null
  · exact base n
  unfold SeamTuple.Null at n
  push Not at n
  obtain ⟨i,j,h⟩ := n
  have ij : i ≠ j := by rintro rfl; simp at h
  obtain ⟨p,f⟩ := SeamSite.switch (s i j)
  have le b : p.minus b ≤ p.part b := le_add_of_nonneg_left (f.plus_nonneg b)
  have go b : P (s + SeamTuple.pair i j (p.minus b)) := by
    have lt := bad_lt h ij (f.minus_packet b)
    exact eliminate base step
  exact step ij ⟨_,f.minus_nonneg _⟩ ⟨_,f.minus_nonneg _⟩
    (f.separated.mono (le false) (le true)) (go _) (go _)
termination_by (bad s).ncard

end

structure Positive (V W : T I ⥤ C) where
  f {s} : Roof s → (row V s ⟶ row W s)
  natural {s t} (hs : Roof s) (ht : Roof t) (h : s ≤ t) :
    f hs ≫ up W h = up V h ≫ f ht

variable [Length.Complete C] {V W : T I ⥤ C} {c d : ℝ}
variable {s t u : Row I}

lemma positive (v : Law V c) (w : Law W d) (r : row V 0 ⟶ row W 0) :
    ∃ p : Positive V W, p.f roof_zero = r := by
  have ext {s t} (hs : Roof s) (ht : Roof t) (l : s ≤ t) :=
    (v.shift hs.n ht.n l).extension
      (w.shift hs.n ht.n l)
  choose f e using fun {s} (h : Roof s) => (ext roof_zero h h.nonneg r).exists
  refine ⟨⟨@f,?_⟩,?_⟩
  · intro s t hs ht l
    obtain ⟨g,eg⟩ := (ext hs ht l (f hs)).exists
    have k := ext roof_zero ht ht.nonneg r
    have a : g = f ht := k.unique (by
      rw [← up_up W hs.nonneg l, ← Category.assoc, e hs,
        Category.assoc, eg, up_up_assoc]) (e ht)
    rwa [a] at eg
  · simpa [up_refl] using (e roof_zero).symm

omit [Finite I] [Length.Complete C] in
lemma Law.upMono (w : Law W d) (l : s ≤ t) : Mono (up W l) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ (fun B => @w.mono ⟨B,s⟩ ⟨B,t⟩ ⟨le_rfl,l⟩)

namespace Law

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup

variable (v : Law V c)

include v

omit [Finite I] [Length.Complete C] in
lemma mono_up (l : s ≤ t) (B) : Mono ((up V l).app B) :=
  @v.mono ⟨B,s⟩ ⟨B,t⟩ ⟨le_rfl,l⟩

omit v [Finite I] [Length C] [Length.Complete C] in
lemma from_pullback {A B C' D E : C} {a : A ⟶ B} {b : A ⟶ C'}
    {l : B ⟶ D} {r : C' ⟶ D}
    (pb : IsPullback a b l r) (k : D ⟶ E) [Mono k] :
    imageSubobject (a ≫ l ≫ k) =
      imageSubobject (l ≫ k) ⊓ imageSubobject (r ≫ k) := by
  rw [← Category.assoc, image_comp, image_comp l k, image_comp r k, ← push_inf,
    image_comp, ← push_pull, ← push_top r, ← push_pull_of_isPullback pb.flip,
    pull_top, push_top]

private def ExactAt (V : T I ⥤ C) (s : Row I) : Prop :=
  ∀ ⦃t : Row I⦄, t.Null → ∀ (l : s ≤ t), ImageLaw (up V l) (t-s)

private lemma exactAt_pb {x y z : Row I}
    (a : s ≤ x) (b : s ≤ y) (l : x ≤ z) (r : y ≤ z)
    (pb : ∀ B, IsPullback ((up V a).app B) ((up V b).app B)
      ((up V l).app B) ((up V r).app B))
    (hx : ExactAt V x) (hy : ExactAt V y) :
    ExactAt V s := by
  intro t nt st B
  refine le_antisymm (v.through nt st B) ?_
  obtain ⟨u,hu,tu,zu⟩ : ∃ u, Roof u ∧ t ≤ u ∧ z ≤ u := by
    obtain ⟨u,hu,tu⟩ := above t
    obtain ⟨w,hw,zw⟩ := above z
    exact ⟨_,hu.add hw,tu.trans (le_add_of_nonneg_right hw.nonneg),
      zw.trans (le_add_of_nonneg_left hu.nonneg)⟩
  have := v.mono_up tu B
  have := v.mono_up zu B
  rw [← push_le_push_iff ((up V tu).app B), ← image_comp, ← NatTrans.comp_app, up_up]
  refine le_trans ((v.through hu.n tu).add (v.measured nt).box
    (v.measured hu.n).box B (t-s)) ?_
  have e := from_pullback (pb B) ((up V zu).app B)
  simp only [← NatTrans.comp_app, up_up] at e
  rw [show (t-s) + (u-t) = u-s by abel, e, hx hu.n, hy hu.n]
  exact le_inf (seamKernel_anti (sub_le_sub_left a u)) (seamKernel_anti (sub_le_sub_left b u))

/-- Increasing to a null row identifies sections with the joint
vanishing kernel for the seam difference, on every rectangle. -/
public theorem impose (nt : t.Null) (st : s ≤ t) :
    ImageLaw (up V st) (t-s) := by
  suffices h : ExactAt V s from h nt st
  apply eliminate
  · intro s n t nt st
    exact (v.shift n nt st).image
  intro s i j ij x y sep ih ih'
  have le (r : Row I) (x : Cut Seam) : r ≤ r + SeamTuple.pair i j x.val :=
    le_add_of_nonneg_right (SeamTuple.pair_nonneg _ _ x.2)
  refine v.exactAt_pb
    (le _ x) (le _ y) (le _ y) (by rw [add_right_comm s (SeamTuple.pair i j x.val)]; exact le _ x)
    (fun B => ?_) ih ih'
  have e r z : (⟨B,r⟩ : T I) + (seamCut i j z).val = ⟨B, r + SeamTuple.pair i j z.val⟩ :=
    Twist.ext (by simp) rfl
  exact (v.seam ij sep).at' (e s x) (e s y) (e _ y) _ _ _ _

end Law

namespace Positive

variable (p : Positive V W) (v : Law V c) (w : Law W d)

def Moves (f : row V s ⟶ row W s) : Prop :=
  ∀ {t} (ht : Roof t) (l : s ≤ t), f ≫ up W l = up V l ≫ p.f ht

include w

omit [Finite I] [Length.Complete C] in
lemma moves_of {f : row V s ⟶ row W s} (ht : Roof t) (l : s ≤ t)
    (h : f ≫ up W l = up V l ≫ p.f ht) :
    p.Moves f := by
  intro u hu k
  have t' : t ≤ t + u := le_add_of_nonneg_right hu.nonneg
  have u' : u ≤ t + u := le_add_of_nonneg_left ht.nonneg
  have := w.upMono u'
  rw [← cancel_mono (up W u'), Category.assoc, up_up, ← up_up W l t',
    ← Category.assoc, h, Category.assoc, Category.assoc,
    p.natural ht (ht.add hu) t', p.natural hu (ht.add hu) u', up_up_assoc, up_up_assoc]

omit [Finite I] [Length.Complete C] in
lemma moves_nat {f : row V s ⟶ row W s} {g : row V t ⟶ row W t}
    (l : s ≤ t) (hf : p.Moves f) (hg : p.Moves g) :
    up V l ≫ g = f ≫ up W l := by
  obtain ⟨u,hu,k⟩ := above t
  have := w.upMono k
  rw [← cancel_mono (up W k), Category.assoc, Category.assoc, up_up, hg hu,
    up_up_assoc, hf hu]

include v

lemma moves (s : Row I) : ∃ f : row V s ⟶ row W s, p.Moves f := by
  obtain ⟨t,ht,l⟩ := above s
  obtain ⟨f,e⟩ := ((v.through ht.n l).restricts
    (w.impose ht.n l) (w.mono_up l) (p.f ht)).exists
  exact ⟨f,p.moves_of w ht l e⟩

lemma strip_surj :
    ∃ f, strip 0 f = p.f roof_zero := by
  choose g h using p.moves v w
  have nat {dd ee : T I} (l : dd ⟶ ee) :
      V.map l ≫ (g ee.seam).app ee.pole = (g dd.seam).app dd.pole ≫ W.map l := by
    rcases dd with ⟨B,s⟩; rcases ee with ⟨D,t⟩
    have k : (⟨B,s⟩ : T I) ≤ ⟨D,t⟩ := leOfHom l
    change V.go k ≫ (g t).app D = (g s).app B ≫ W.go k
    have e₁ : (up V k.2).app B ≫ (g t).app B = (g s).app B ≫ (up W k.2).app B :=
      NatTrans.congr_app (p.moves_nat w k.2 (h s) (h t)) _
    have k₁ : (⟨B,s⟩ : T I) ≤ ⟨B,t⟩ := ⟨le_rfl,k.2⟩
    have k₂ : (⟨B,t⟩ : T I) ≤ ⟨D,t⟩ := ⟨k.1,le_rfl⟩
    change V.go k₁ ≫ _ = _ ≫ W.go k₁ at e₁
    have e₂ : V.go k₂ ≫ (g t).app D = (g t).app B ≫ W.go k₂ :=
      (g t).go_naturality k.1
    erw [V.go_via _ k₁ k₂, Category.assoc,e₂,← Category.assoc,e₁,Category.assoc,W.go_go]
  refine ⟨⟨fun x => (g x.seam).app x.pole, @nat⟩,?_⟩
  change g 0 = _
  simpa only [up_refl,Category.comp_id,Category.id_comp] using
    h 0 roof_zero le_rfl

end Positive

public theorem Law.rigid (v : Law V c) (w : Law W d) :
    Function.Bijective (strip (V := V) (W := W) 0) := by
  constructor
  · intro f g e
    ext x
    rcases x with ⟨B,s⟩
    obtain ⟨t,ht,l⟩ := above s
    have et : strip t f = strip t g := by
      have ext := (v.shift .zero ht.n ht.nonneg).extension
        (w.shift .zero ht.n ht.nonneg) (strip 0 g)
      exact ext.unique (by rw [← e, strip_natural]) (by rw [strip_natural])
    have := w.upMono l
    exact NatTrans.congr_app (show strip s f = strip s g by
      rw [← cancel_mono (up W l), ← strip_natural,
        ← strip_natural, et]) B
  · intro r
    obtain ⟨p,e⟩ := positive v w r
    rw [← e]
    exact p.strip_surj v w

public theorem Law.iso (v : Law V c) (w : Law W d) (e : row V 0 ≅ row W 0) :
    ∃! i : V ≅ W, strip 0 i.hom = e.hom := by
  obtain ⟨f,hf⟩ := (v.rigid w).surjective e.hom
  obtain ⟨g,hg⟩ := (w.rigid v).surjective e.inv
  have fg : f ≫ g = 𝟙 _ := by
    apply (v.rigid v).injective
    change strip 0 f ≫ strip 0 g = 𝟙 _
    rw [hf,hg,e.hom_inv_id]
  have gf : g ≫ f = 𝟙 _ := by
    apply (w.rigid w).injective
    change strip 0 g ≫ strip 0 f = 𝟙 _
    rw [hf,hg,e.inv_hom_id]
  exact ⟨⟨f,g,fg,gf⟩,hf,fun i h => Iso.ext ((v.rigid w).injective (h.trans hf.symm))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior
