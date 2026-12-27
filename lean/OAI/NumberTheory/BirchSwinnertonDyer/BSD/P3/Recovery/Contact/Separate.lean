module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cheap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Value
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Notch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Folio.Sends.Two
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Separating the contact arcs
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Contact

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Stars Raw P2 P4 SharedCat FM

variable {C : Context} {F : Level} {v : Place ℚ} {B : Block C} {D : Sheet C} {M : FAb}
    {i j : B.J} {γ : F.G} {p q : Window}

section Band
open Wide Band Hom Subobject
variable {X Y Z : Band (Curr C)}

lemma pull_target (f : X ⟶ Y) (h : ∀ d, f.Allows d d) (k d : ℝ) :
    ((Y.depth d).pull f.mapL).pull (X.jetι k) =
      kernelSubobject (X.jetπ k d ≫ f.app (h k) (h d)) := by
  rw [← pull_comp, jetι_mapL _ (h k), pull_comp,pull_depth,← kernel_comp,mapJ_π _ _ (h d)]

lemma recombine (f : X ⟶ Y) (g : X ⟶ Z)
    (l : ∀ d, f.Allows d d) (r : ∀ d, g.Allows d d)
    (m : ∀ k d, IsIso (prod.lift (f.app (l k) (l d)) (g.app (r k) (r d))))
    (d : ℝ) :
    (Y.depth d).pull f.mapL ⊓ (Z.depth d).pull g.mapL ≤ X.depth d := by
  rw [← inf_top_eq (_ ⊓ _),← X.iSup_depth]
  apply (inf_iSup_of_monotone X.depth_anti.dual_left _).trans_le
  apply iSup_le
  intro k
  change _ ⊓ X.depth k ≤ _
  rw [inf_comm,depth_eq_image,← push_pull,push_le_iff_le_pull,pull_inf,pull_target _ l,
    pull_target _ r,pull_depth]
  rw [le_kernel_iff,← cancel_mono (prod.lift (f.app (l k) (l d)) (g.app (r k) (r d)))]
  apply prod.hom_ext
  · rw [Category.assoc,prod.lift_fst,zero_comp,zero_comp,Category.assoc,← le_kernel_iff]
    exact inf_le_left
  · rw [Category.assoc,prod.lift_snd,zero_comp,zero_comp,Category.assoc,← le_kernel_iff]
    exact inf_le_right

end Band

open Cabin

lemma peel {A : Type*} [Category* A] [Abelian A]
    {X Y Z U V W : A}
    (a : U ⟶ X) (b' : V ⟶ Y) (c : W ⟶ Z) [IsIso a] [IsIso b'] [IsIso c]
    {f : X ⟶ Y} {g : X ⟶ Z}
    {l : U ⟶ V} {r : U ⟶ W}
    (h : IsIso (prod.lift l r)) (hf : a ≫ f = l ≫ b') (hg : a ≫ g = r ≫ c) :
    IsIso (prod.lift f g) := by
  rw [← isIso_comp_left_iff a, prod.comp_lift,hf,hg,← prod.lift_map]
  infer_instance

variable {b : Cabin C}

lemma flip_split {A I T : Type*} [Category* A] [Abelian A] [Finite I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {X : Sh I T A}
    {p q r k : Cut T} {d : T}
    (f : Folio.Sends X ⟨[k,r],d⟩ ⟨[k,p],d⟩)
    (g : Folio.Sends X ⟨[k,r],d⟩ ⟨[k,q],d⟩)
    (bal : p + q = r)
    (crit : ∀ z, IsIso (QSlot.inc (QSlot X [p,k]) q z)) :
    IsIso (prod.lift f.res g.res) := by
  have s (p q) : Folio.Sends X ⟨[p,q],d⟩ ⟨[q,p],d⟩ :=
    Folio.sends _ (Folio.le_of_subset le_rfl (List.Perm.swap ..).subset)
  have good (p q) : IsIso (s p q).res := (s p q).res_iso (s q p)
  refine peel (s r k).res (s p k).res (s q k).res
    (Folio.Sends.split ((s r k).trans (f.trans (s k p))) ((s r k).trans (g.trans (s k q)))
      bal crit) ?_ ?_ <;> rw [Folio.Sends.res_comp,Folio.Sends.res_comp]

abbrev knot (b : Cabin C) (i j : B.J) (γ : F.G) (p : Window) : Cut b.T :=
  seamCut (b.axis j) (b.axis i) ⟨ink γ p,ink_nonneg⟩

abbrev nick (b : Cabin C) (i : B.J) (v : Place ℚ) (t : ℝ) :=
  unaryCut (S:=Seam) (b.axis i) (mark v t)

abbrev arc (v : Place ℚ) (i j : B.J) (γ : F.G) (p : Window) :=
  B.localArc (v:=v) i j γ p

lemma sp (b : Cabin C) (v : Place ℚ) (ij : i ≠ j) (γ : F.G) (p : Window) :
    b.spokes (arc v i j γ p).val = [knot b i j γ p] := by
  have e : (arc v i j γ p).val.face.erase (arc v i j γ p).val.root = {j.val} := by
    change ({i.val,j.val} : Finset ℝ).erase i.val = _
    simp [different ij]
  rw [spokes,e,Finset.toList_singleton]
  rfl

lemma bal (b : Cabin C) (i j : B.J) (γ : F.G) (p q : Window) :
    knot b i j γ p + knot b i j γ q = knot b i j γ (p+q) := by
  apply Subtype.ext
  change Twist.pair _ _ (ink γ p) + Twist.pair _ _ (ink γ q) = Twist.pair _ _ (ink γ (p+q))
  rw [ink_add,Twist.pair_add]

lemma away {g : Place ℚ →₀ ℝ} (z : g v = 0) (t) :
    apart (Pole.uniform g) (mark v t).val := by
  rintro (x|x)
  · simp [mark,Pole.atBase_apply]
    by_cases e : x.base = v <;> simp [e,z]
  · simp

/-- With root mark, q acts invertibly on the p-cut. -/
lemma comax (ij : i ≠ j) (hp : b.Fits (arc v i j γ p).val)
    (cheap : Cheap v 0 γ p q) (M : FAb) (t) :
    ∀ z, IsIso (QSlot.inc (QSlot (b.X M) [knot b i j γ p,nick b i v t]) (knot b i j γ q) z) := by
  have reg := hp.regular_notch M (mark v t)
  rw [sp b v ij] at reg
  apply ((b.isSheaf M).iso_qslot_iff (reg.subperm (List.Perm.swap ..).subperm)).mpr
  obtain ⟨ap,g,h,n,z⟩ := cheap
  let k : Cut Pole := ⟨Pole.uniform g, by rintro (x|x) <;> simp [n]⟩
  have ne : b.axis j ≠ b.axis i :=
    fun e => (different ij) (b.axis_inj hp.hub
      (hp (edge_leaf.mpr ⟨rfl,different ij⟩).1) e.symm)
  have r : FrameRule (knot b i j γ p) (knot b i j γ q) (unaryCut (b.axis i) k) :=
    .costEdges ne ink_compact ink_compact ap ((Seam.costEdges_pole ..).mpr h)
  exact ((b.frame M).paid r (away (z.antisymm (n _)) t)).subset (List.Perm.swap ..).subset

abbrev strip (b : Cabin C) (D : Sheet C) (i j : B.J) (γ : F.G) (p : Window)
    (v : Place ℚ) (k l : ℝ) :=
  b.slice D (arc v i j γ p).val v k l

def Splits (b : Cabin C) (M : FAb) (x y z : Folio b.T) : Prop :=
  ∀ (f : Folio.Sends (b.X M) x y) (g : Folio.Sends (b.X M) x z),
    IsIso (prod.lift f.res g.res)

lemma strip_eq (b : Cabin C) (D : Sheet C)
    (ij : i ≠ j) (γ : F.G) (p : Window) (v : Place ℚ) (k l : ℝ) :
    strip b D i j γ p v k l =
      ⟨[nick b i v (l-k),knot b i j γ p],
        b.top D (arc v i j γ 0).val (Finsupp.single v (-k))⟩ := by
  rw [strip,slice,marked,sp b v ij]
  rfl

lemma forksplit (ij : i ≠ j) (hp : b.Fits (arc v i j γ p).val)
    (cheap : Cheap v 0 γ p q) (M : FAb) (k l) :
    Splits b M (strip b D i j γ (p+q) v k l)
      (strip b D i j γ p v k l) (strip b D i j γ q v k l) := by
  simp only [strip_eq b D ij]
  intro f g
  exact flip_split f g (bal ..) (comax ij hp cheap M (l-k))

lemma separated {a p q : Wheel C (.laur v)}
    (ca : b.Covers D a.val) (cp : b.Covers D p.val) (cq : b.Covers D q.val)
    (l : a ≤ p) (r : a ≤ q) (e : a.val.root = p.val.root) (e' : a.val.root = q.val.root)
    (spl : ∀ k t, Splits b M (b.slice D a.val v k t)
      (b.slice D p.val v k t) (b.slice D q.val v k t))
    {d : ℝ} {x : Val D a M}
    (left : Deep d (step l x)) (right : Deep d (step r x)) :
    Deep d x := by
  have pl : Raw.Pass D D a.val p.val := ⟨le_rfl,l,a.valid,p.valid⟩
  have pr : Raw.Pass D D a.val q.val := ⟨le_rfl,r,a.valid,q.valid⟩
  rw [Deep,step,move_app,← asP_pull] at left right
  refine asP_le.mpr (recombine _ _ (pl.strict e M v).refl (pr.strict e' M v).refl ?_ d) ?_
  · intro k t
    exact peel (ca.tape M v k t).hom (cp.tape M v k t).hom (cq.tape M v k t).hom
      (spl _ _ _ _)
      (ca.tape_shift cp M v le_rfl l (b.reads_same M le_rfl e v le_rfl le_rfl) _ _)
      (ca.tape_shift cq M v le_rfl r (b.reads_same M le_rfl e' v le_rfl le_rfl) _ _)
  · rw [asP_inf]
    exact ⟨left,right⟩

/-- Depth separation for short-edge contacts. -/
public lemma separate (ij : i ≠ j) (cheap : Cheap v 0 γ p q)
    {d : ℝ} {x : Val D (B.localArc (v:=v) i j γ (p+q)) M}
    (l : Deep d (step (b:=B.localArc i j γ p)
      (trim (fun t => le_add_of_nonneg_right (q.nonneg t))) x))
    (r : Deep d (step (b:=B.localArc i j γ q)
      (trim (fun t => le_add_of_nonneg_left (p.nonneg t))) x)) :
    Deep d x := by
  obtain ⟨b,h,hp,hq⟩ := ((eventually_covers D (arc v i j γ (p+q)).valid).and
    ((eventually_covers D (arc v i j γ p).valid).and
      (eventually_covers D (arc v i j γ q).valid))).exists
  exact separated h hp hq _ _ rfl rfl (forksplit ij hp.fits cheap M) l r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Contact
