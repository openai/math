module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Universal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Landing.Harness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated

/-!
Exterior products of kernel images: tensoring with a spectator and
observing in sensors. We only need additive generation, not the
sensor preserving tensor products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {F : SensorSystem R C} {rk : Rank R}

variable {W : Bench r L M F d e}

namespace Bench

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable (W)
variable {B T U V Z : Twist A Pole Seam}

section

variable {C E : Type*} [Category* E] [Category* C] [Abelian C]
    {X : E} {F G : E ⥤ C}

/-- Stable under natural transformations (e.g. positive formulas
in subobjects built from images). -/
def Stable (P : ∀ F : E ⥤ C, Subobject (F.obj X)) : Prop :=
  ∀ ⦃F G : E ⥤ C⦄ (a : F ⟶ G), MapsTo (a.app X) (P F) (P G)

theorem stable_image {Y} (f : Y ⟶ X) :
    Stable (fun F : E ⥤ C => imageSubobject (F.map f)) := by
  intro F G a
  unfold MapsTo
  rw [← image_comp,a.naturality]
  exact imageSubobject_comp_le ..

theorem sums_to {Y Z : C} {f : ι → (Y ⟶ Z)} {S T}
    (h : ∀ i, MapsTo (f i) S T) (t : Finset ι) :
    MapsTo (∑ i ∈ t, f i) S T := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | insert _ _ d k => rw [Finset.sum_insert d]; exact .add (h _) k

variable {P Q : ∀ F : E ⥤ C, Subobject (F.obj X)}

theorem Stable.transfer (p : Stable P) (q : Stable Q) (gen : Generated G F)
    (h : P F ≤ Q F) : P G ≤ Q G := by
  obtain ⟨ι,_,s,t,e⟩ := Generated.iff_forall.mp gen
  rw [← push_id (P G),← e]
  refine sums_to (fun i => MapsTo.comp ((p (s i)).trans h) (q (t i))) _

theorem Stable.transfer_eq (p : Stable P) (q : Stable Q) (gen : Generated G F)
    (h : P F = Q F) : P G = Q G :=
  le_antisymm (p.transfer q gen h.le) (q.transfer p gen h.ge)

theorem iso_pushInf [SubobjectComplete C] {Y Z : C} {ι : Sort*}
    (f : Y ⟶ Z) [IsIso f] (t : ι → Subobject Y) :
    push f (⨅ i, t i) = ⨅ i, push f (t i) := by
  have q (S) : push f S = pull (inv f) S := push_iso (asIso f) S
  simp only [q,pull_iInf]

theorem push_via {Y Y' Z Z' : C} {f : Y ⟶ Z} {g : Y' ⟶ Z'} {a : Z ⟶ Z'}
    (b : Y ⟶ Y') [Epi b] (h : f ≫ a = b ≫ g) :
    push a (imageSubobject f) = imageSubobject g := by
  rw [← image_comp,h,image_comp_epi b g]

end

variable {s t w : Set A}

/-- Seam tests use axes in s. -/
def Tracks (s : Set A) (p : SeamTuple A Seam) : Prop :=
  ∀ ⦃i j⦄, p i j ≠ 0 → i ∈ s ∧ j ∈ s

theorem tracks_diff (u : (d.page A r).On s U) (b : (e.page A r).On s B) :
    Tracks s (U.seam - B.seam) := by
  intro i j n
  constructor
  · by_contra g
    exact n (by simp [Twist.seam_of_notMem_live (mt (@u.span i) g),
      Twist.seam_of_notMem_live (mt (@b.span i) g)])
  · by_contra g
    exact n (by simp [Twist.seam_of_notMem_live' (mt (@u.span j) g),
      Twist.seam_of_notMem_live' (mt (@b.span j) g)])

variable {a : SeamTuple A Seam}

section

variable (u : (d.page A r).On s U)

include u in theorem nick_on {i} (hi : i ∈ s) (x) : (d.page A r).On s (nick U i x) :=
  ⟨nick_page u.good _ _,(nick_live ..).trans
    (Set.union_subset u.span (Set.singleton_subset_iff.mpr hi))⟩

abbrev slice {i} (hi : i ∈ s) (x) :=
  W.old.hereMap (nick_on u hi x) u (nick_le ..)

variable (ha : Tracks s a) {z : D}

/-- Kernel on the given support, with arbitrary test functor. -/
def barcode (G : RawOver (M s) ⥤ C z) : Subobject (G.obj (W.old.here u)) :=
  ⨅ (i : A) (j : A) (_ : i ≠ j) (x : Tick) (y : Tick) (q : (a i j).Qual x y),
    imageSubobject (G.map (W.slice u (ha (qual_ne q)).1 x)) ⊔
    imageSubobject (G.map (W.slice u (ha (qual_ne q)).2 y))

theorem stable_barcode : Stable (W.barcode u ha (z := z)) := by
  intro G H f
  unfold barcode
  exact .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ =>
    .iInf fun _ => .iInf fun _ => .sup (stable_image _ f) (stable_image _ f)

theorem barcode_focus (G : RawOver (M s) ⥤ C z)
    (v : Page d r V) (m : G.obj (W.old.here u) ⟶ W.seen z v) [iso : IsIso m]
    (cut : ∀ i (hi : i ∈ s) x,
      push m (imageSubobject (G.map (W.slice u hi x))) = W.check z v i x) :
    push m (W.barcode u ha G) = W.focus z v a := by
  simp only [barcode,iso_pushInf,push_sup,cut,focus]

variable (z) in
include ha in theorem haul (sw : s ⊆ w)
    (K : RawOver (M s) ⥤ RawOver (M w))
    (gen : Generated K (RawOver.enlarge (M.mono sw)))
    (v : (d.page A r).On w V) (m : K.obj (W.old.here u) ⟶ W.old.here v) [iso : IsIso m]
    (cut : ∀ i (hi : i ∈ s) x, push ((F.eval z).map m.raw)
      (imageSubobject ((F.eval z).map (K.map (W.slice u hi x)).raw)) = W.check z v.good i x)
    {p : W.old.here u ⟶ W.old.here u} {q}
    (comm : m ≫ q = K.map p ≫ m)
    (im : imageSubobject ((F.eval z).map p.raw) = W.focus z u.good a) :
    imageSubobject ((F.eval z).map q.raw) = W.focus z v.good a := by
  let S := RawOver.forget (M w) ⋙ F.eval z
  have e := (stable_image p).transfer_eq (W.stable_barcode u ha)
    (gen.whiskerRight S) im
  have t := W.barcode_focus u ha (K ⋙ S) v.good (S.map m) (iso := inferInstanceAs (IsIso (S.map m))) cut
  rw [← e] at t
  have square : S.map (K.map p) ≫ S.map m = S.map m ≫ S.map q := by
    rw [← S.map_comp,← comm,S.map_comp]
  exact (push_via (S.map m) square).symm.trans t

end

variable (z : D)

theorem haul_cut (u : (d.page A r).On w U) (v : (d.page A r).On w V)
    {X Y : RawOver (M w)} (f : X ⟶ Y)
    (m : X ⟶ W.old.here u) (n : Y ⟶ W.old.here v) [IsIso m]
    {i x} (h : U ≤ V) (k : U = nick V i x)
    (comm : f ≫ n = m ≫ W.old.hereMap u v h) :
    push ((F.eval z).map n.raw) (imageSubobject ((F.eval z).map f.raw)) = W.check z v.good i x := by
  rw [W.check_via z u.good h k]
  let S := RawOver.forget (M w) ⋙ F.eval z
  have e : S.map f ≫ S.map n = S.map m ≫ S.map (W.old.hereMap u v h) := by
    rw [← S.map_comp,comm,S.map_comp]
  have t := push_via (S.map m) e
  exact t

variable (g : Forked s t w)
    (u : (d.page A r).On s U) (v : (d.page A r).On t V)
    (p : W.X.here u ⟶ W.X.here u) (q : W.X.here v ⟶ W.X.here v)

abbrev shipment :=
  (F.eval z).map (W.X.boxEnd g u v p q).raw

abbrev joinObj :=
  W.X.hereMul g u v (u.boxplus v g) le_rfl

theorem ship_left (ha : Tracks s a)
    (im : imageSubobject ((F.eval z).map p.raw) = W.focus z u.good a) :
    imageSubobject (W.shipment z g u v p (𝟙 _)) = W.focus z (u.boxplus v g).good a := by
  refine W.haul u ha z g.left _
    (RawOver.generated_right _ (M.kron g) (W.X.here v))
    (u.boxplus v g) (W.joinObj g u v) ?_ (W.X.hereMul_boxEnd g u v p (𝟙 _)) im
    (iso := inferInstanceAs (IsIso (W.joinObj g u v)))
  intro i hi x
  let u' := nick_on u hi x
  have h := Twist.boxplus_le_boxplus r (nick_le U i x) (le_refl V)
  refine W.haul_cut z (u'.boxplus v g) _ _ (W.joinObj g u' v) (W.joinObj g u v) h ?_ ?_
  · unfold Twist.boxplus nick
    abel
  · have e := W.X.laws.mul_nat g u' v (u'.boxplus v g) u v (u.boxplus v g)
      le_rfl le_rfl (nick_le ..) le_rfl h
    rw [W.X.hereMap_id v] at e
    exact e

theorem ship_right (ha : Tracks t a)
    (im : imageSubobject ((F.eval z).map q.raw) = W.focus z v.good a) :
    imageSubobject (W.shipment z g u v (𝟙 _) q) = W.focus z (u.boxplus v g).good a := by
  refine W.haul v ha z g.right _
    (RawOver.generated_left _ (M.kron g) (W.X.here u))
    (u.boxplus v g) (W.joinObj g u v) ?_ (W.X.hereMul_boxEnd g u v (𝟙 _) q) im
    (iso := inferInstanceAs (IsIso (W.joinObj g u v)))
  intro i hi x
  let v' := nick_on v hi x
  have h := Twist.boxplus_le_boxplus r (le_refl U) (nick_le V i x)
  refine W.haul_cut z (u.boxplus v' g) _ _ (W.joinObj g u v') (W.joinObj g u v) h ?_ ?_
  · unfold Twist.boxplus nick
    abel
  · have e := W.X.laws.mul_nat g u v' (u.boxplus v' g) u v (u.boxplus v g)
      le_rfl le_rfl le_rfl (nick_le ..) h
    rw [W.X.hereMap_id u] at e
    exact e

theorem box_comp (p' q') :
    W.X.boxEnd g u v p q ≫ W.X.boxEnd g u v p' q' =
      W.X.boxEnd g u v (p ≫ p') (q ≫ q') := by
  rw [← cancel_epi (W.X.hereMul g u v _ le_rfl), W.X.hereMul_boxEnd_assoc,
    W.X.hereMul_boxEnd,W.X.hereMul_boxEnd, Kronecker.map_comp, Category.assoc]

theorem ship_comp (p' q') :
    W.shipment z g u v p q ≫ W.shipment z g u v p' q' =
      W.shipment z g u v (p ≫ p') (q ≫ q') := by
  unfold shipment
  rw [← Functor.map_comp,← Proj.Hom.raw_comp, box_comp]

theorem commute_inf {C : Type*} [Category* C] [Abelian C] {X : C}
    {p q : X ⟶ X} (pi : p ≫ p = p) (qi : q ≫ q = q)
    {r} (f : p ≫ q = r) (g : q ≫ p = r) :
    imageSubobject r = imageSubobject p ⊓ imageSubobject q := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · rw [← g]; exact imageSubobject_comp_le ..
  · rw [← f]; exact imageSubobject_comp_le ..
  · let U := imageSubobject p ⊓ imageSubobject q
    have k : U.arrow ≫ r = U.arrow := by
      rw [← f,← Category.assoc, fix_less (U := U) (fix_image pi) inf_le_left,
        fix_less (U := U) (fix_image qi) inf_le_right]
    have h := imageSubobject_comp_le U.arrow r
    rw [k,imageSubobject_mono] at h
    simpa using h

theorem ship_image (pi : p ≫ p = p) (qi : q ≫ q = q) :
    imageSubobject (W.shipment z g u v p q) =
      imageSubobject (W.shipment z g u v p (𝟙 _)) ⊓ imageSubobject (W.shipment z g u v (𝟙 _) q) := by
  apply commute_inf <;> simp [ship_comp,pi,qi]

variable {m : SeamTuple A Seam}

theorem focus_factor (z' : Page d r Z) (h : ∀ i j, a i j = 0 ∨ a i j = m i j) :
    W.focus z z' m ≤ W.focus z z' a := by
  refine le_focus.mpr fun i j ij x y q => le_focus.mp (le_refl _) i j ij x y ?_
  rwa [← (h i j).resolve_left (qual_ne q)]

theorem focus_joint (z' : Page d r Z) (h : ∀ i j, a i j = 0 ∨ m i j = 0) :
    W.focus z z' a ⊓ W.focus z z' m = W.focus z z' (a+m) := by
  apply le_antisymm
  · refine le_focus.mpr fun i j ij x y q => ?_
    rcases h i j with k|k
    · exact le_focus.mp inf_le_right i j ij x y (by simpa [k] using q)
    · exact le_focus.mp inf_le_left i j ij x y (by simpa [k] using q)
  · apply le_inf <;> refine W.focus_factor z z' (fun i j => ?_) <;>
      rcases h i j with k|k <;> simp [k]

theorem ship_joint (ha : Tracks s a) (hm : Tracks t m)
    (pi : p ≫ p = p) (qi : q ≫ q = q)
    (f : imageSubobject ((F.eval z).map p.raw) = W.focus z u.good a)
    (k : imageSubobject ((F.eval z).map q.raw) = W.focus z v.good m) :
    imageSubobject (W.shipment z g u v p q) = W.focus z (u.boxplus v g).good (a+m) := by
  rw [ship_image .., W.ship_left z g u v p ha f, W.ship_right z g u v q hm k,
      focus_joint] <;> try assumption
  exact fun _ _ => or_iff_not_imp_left.mpr fun n => not_not.mp fun l =>
    Set.disjoint_left.mp g.disjoint (ha n).1 (hm l).1

theorem boxes : W.X.Boxes W.plan := by
  intro s t w g B T U V b c u v i j p q P Q
  change W.Valid .. at P Q
  have pi : p ≫ p = p := Proj.Hom.raw_ext P.idem
  have qi : q ≫ q = q := Proj.Hom.raw_ext Q.idem
  refine ⟨?_,?_,fun z => ?_⟩
  · funext a
    rw [Twist.boxplus_pole,Twist.boxplus_pole,P.pole,Q.pole]
  · rw [← Proj.Hom.raw_comp,box_comp,pi,qi]
  · rw [Twist.boxplus_seam,Twist.boxplus_seam,add_sub_add_comm]
    exact W.ship_joint z g u v p q (tracks_diff u b) (tracks_diff v c) pi qi (P.image z) (Q.image z)

theorem landing : Nonempty (Landing W) := by
  obtain ⟨_,_,l⟩ := W.X.extend W.g.bounds W.plan W.boxes
  exact landing_realizes l

end Bench

theorem grow (g : d.Grow e) (hr : 0 < mass r)
    (f : F.Sound L M rk) : CanGrow r g L M F := by
  intro X x
  let W : Bench r L M F d e := ⟨g,X,rk,f,x,hr⟩
  obtain ⟨P⟩ := W.landing
  exact ⟨_,P.lit,⟨P.link⟩⟩

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
