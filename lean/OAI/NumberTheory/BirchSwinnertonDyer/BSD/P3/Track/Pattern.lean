module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.SeamBounds

/-!
# Descent to the refined green twists

We extend `stock` along ordinary pole inclusion. The image in
any ordinary envelope is tested by the focus isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track

open P2 Refinement SharedCat Log

attribute [-instance] hasImage_comp_iso

variable {R : Realization} {c p : Nat.Primes} {z : ℝ}

private theorem range_bill {X Y Z : Raw (Silk R c)}
    (f : X ⟶ Z) (q : Y ⟶ Y) (hq : q ≫ q = q)
    (i : Y ⟶ Z) [IsSplitMono i]
    (h : ∀ n, imageSubobject ((bill R c n).map f) ≤ imageSubobject ((bill R c n).map (q ≫ i))) :
    RangeLE f (q ≫ i) := by
  obtain ⟨⟨⟨r,e⟩⟩⟩ := (inferInstance : IsSplitMono i)
  have eq : (q ≫ i) ≫ r ≫ q ≫ i = q ≫ i := by
    rw [Category.assoc,← Category.assoc i,e,Category.id_comp,← Category.assoc,hq]
  refine ⟨f ≫ r,?_⟩
  rw [Category.assoc]
  apply bill_ext R c
  intro n
  rw [Functor.map_comp,← sub_eq_zero,← Category.comp_id ((bill R c n).map f)]
  simp only [Category.id_comp,Category.assoc]
  rw [← Preadditive.comp_sub,← Subobject.image_le_kernel_iff]
  refine (h n).trans ?_
  rw [Subobject.image_le_kernel_iff,Preadditive.comp_sub,Category.comp_id,← Functor.map_comp,eq,sub_self]

private theorem localize {D E : Fine p (Axis z)} {U V W : Plain (Axis z)}
    (d : (Hi R z p).Good D) (e : (Hi R z p).Good E)
    (u : (Lo R z).Good U) (v : (Lo R z).Good V) (w : (Lo R z).Good W)
    (h : Tight D U) (k : Tight E V) (l : D ≤ E) (a : U ≤ W) (b : V ≤ W) :
    ∃ (I : Type), ∃ (_ : Finite I) (_ : LinearOrder I) (B : AxBlock (Axis z) I),
    ∃ (D' E' : Fine p I) (U' V' W' : Plain I), D'.Green ∧ E'.Green ∧ U'.Green ∧ V'.Green ∧ W'.Green ∧
      Tight D' U' ∧ Tight E' V' ∧ D' ≤ E' ∧ U' ≤ W' ∧ V' ≤ W' ∧
      sprHi R B D' = D ∧ sprHi R B E' = E ∧
      sprLo R B U' = U ∧ sprLo R B V' = V ∧ sprLo R B W' = W := by
  obtain ⟨I,fi,li,B,-,s⟩ := find_block _ ((d.1.union e.1).union ((u.1.union v.1).union w.1))
  have hd := Twist.inflate_restrict _ B.k (fun _ x => s (.inl (.inl x)))
  have he := Twist.inflate_restrict _ B.k (fun _ x => s (.inl (.inr x)))
  have hu := Twist.inflate_restrict _ B.k (fun _ x => s (.inr (.inl (.inl x))))
  have hv := Twist.inflate_restrict _ B.k (fun _ x => s (.inr (.inl (.inr x))))
  have hw := Twist.inflate_restrict _ B.k (fun _ x => s (.inr (.inr x)))
  exact ⟨I,fi,li,B,_,_,_,_,_,
    ((Firm.null_iff _).mp d).localize hd,((Firm.null_iff _).mp e).localize he,
    (loFirm u).localize hu,(loFirm v).localize hv,(loFirm w).localize hw,
    h.restrict _,k.restrict _,Twist.restrict_mono _ l,Twist.restrict_mono _ a,Twist.restrict_mono _ b,
    hd,he,hu,hv,hw⟩

variable [R.World] (M : Refinement R z c p) (σ : SeatMode p)

theorem stitch_nest {D E : Fine p (Axis z)} {U V W : Plain (Axis z)}
    (d : (Hi R z p).Good D) (e : (Hi R z p).Good E)
    (u : (Lo R z).Good U) (v : (Lo R z).Good V) (w : (Lo R z).Good W)
    (h : Tight D U) (k : Tight E V) (l : D ≤ E) (a : U ≤ W) (b : V ≤ W) :
    RangeLE ((stitch M σ d u h).coeHom ≫ (stock M).rawMap u w a)
      ((stitch M σ e v k).coeHom ≫ (stock M).rawMap v w b) := by
  apply range_bill _ _ (stitch_idem M σ e v k)
  obtain ⟨I,fi,li,B,D,E,U,V,W,gd,ge,gu,gv,gw,h',k',l',a',b',rfl,rfl,rfl,rfl,rfl⟩ :=
    localize d e u v w h k l a b
  have j := k'.le.trans (map_rel (zoom p) b')
  intro n
  rw [← Subobject.push_le_push_iff (focus M σ n B gw).hom, ← Subobject.image_comp, ← Subobject.image_comp,
    image_stitch_up M σ n B gd gu h' gw a' (l'.trans j),
    image_stitch_up M σ n B ge gv k' gw b' j]
  exact le_gap M σ n B _ _ l'

def pattern : (stock M).Prospect (route R z p) where
  Valid {D U} d u _ g := ∃ h : Tight D U, g = (stitch M σ d u h).coeHom
  idem := by rintro D U d u i g ⟨h,rfl⟩; exact stitch_idem M σ d u h
  id u := ⟨_,(stitch_self M σ u).symm⟩
  nest := by
    rintro D E U V d e u v i j g f ⟨h,rfl⟩ ⟨k,rfl⟩ l W w a b
    exact stitch_nest M σ d e u v w h k l a b
  family d := by
    have u := Tight.cap_fits R.ref_nn d
    exact ⟨_,u,fun _ => (Tight.of_cap ..).le,
      stitchFamily M σ d u (fun _ => Tight.of_cap ..),fun _ => ⟨_,rfl⟩⟩

theorem pattern_box : (pattern M σ).Boxes := by
  rintro s t w x D E U V d e u v i j l a b ⟨h,ha⟩ ⟨k,hb⟩
  exact ⟨_,box_stitch M σ x d e u v h k a b ha hb⟩

abbrev Fiber := Scalar (Hi R z p) (.any (Silk R c)) (richer M)

abbrev back (X : Fiber M) := X.rename (route R z p).toRename (route R z p).admits

/-- A realization of the refinement pattern. -/
structure Weft where
  X : Fiber M
  link : (back M X).Eqv (stock M)
  realizes : (pattern M σ).Realizes link

theorem weft : Nonempty (Weft M σ) := by
  obtain ⟨X,g,h⟩ :=
    (pattern M σ).extend (Seam.ceiling.wideNull_hasBounds R.ref_nn) (pattern_box M σ)
  exact ⟨X,g,h⟩

namespace Weft

variable {M σ} (T : Weft M σ)

/-- Easy to transport to any scalar with an equivalence. -/
theorem transfer {Y : Fiber M} (e : Y.Eqv T.X) (f : (back M Y).Eqv (stock M))
    (hf : ∀ {U} (u : (Lo R z).Good U),
      f.rawApp u = e.rawApp ((route R z p).good u) ≫ T.link.rawApp u) :
    (pattern M σ).Realizes f := by
  intro D U d u i P h
  rw [hf,← Category.assoc,e.naturality,Category.assoc]
  exact (SameRange.pre_iso ..).trans (T.realizes h)

variable (n : ℕ) {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
variable {D E : Fine p I} {U V : Plain I}

abbrev line (d : D.Green) := T.X.raw (fresh R B d)

abbrev push (d : D.Green) (e : E.Green) (l : D ≤ E) : T.line B d ⟶ T.line B e :=
  T.X.rawMap _ _ (Twist.inflate_mono _ _ l)

omit [R.World] [Finite I] [LinearOrder I] in
theorem up (R) (l : D ≤ zoom p U) :
    sprHi R B D ≤ (route R z p) (sprLo R B U) := by
  change _ ≤ ordTw _ (U.inflate _ _)
  rw [ordTw_inflate]
  exact Twist.inflate_mono _ _ l

abbrev join (d : D.Green) (u : U.Green) (l : D ≤ zoom p U) :
    T.line B d ⟶ (stock M).raw (old R B u) :=
  T.X.rawMap _ ((route R z p).good (old R B u)) (up B R l) ≫ T.link.rawApp (old R B u)

omit [LinearOrder I] in
theorem join_up (d : D.Green) (u : U.Green) (v : V.Green)
    (l : D ≤ zoom p U) (k : D ≤ zoom p V) (h : U ≤ V) :
    T.join B d u l ≫ (stock M).rawMap _ (old R B v) (Twist.inflate_mono _ _ h) = T.join B d v k := by
  rw [join,Category.assoc,← T.link.naturality,← Category.assoc]
  erw [T.X.rawMap_comp]

def J (d : D.Green) (u : U.Green) (l : D ≤ zoom p U) :
    (bill R c n).obj (T.line B d) ⟶ (panel M n B σ).V.obj (hang R.ref U) :=
  (bill R c n).map (T.join B d u l) ≫ (focus M σ n B u).hom

instance (d : D.Green) (u : U.Green) (l : D ≤ zoom p U) : Mono (T.J n B d u l) := by
  unfold J join; infer_instance

@[reassoc]
theorem push_J (d : D.Green) (e : E.Green) (u : U.Green)
    (h : D ≤ E) (k : E ≤ zoom p U) :
    (bill R c n).map (T.push B d e h) ≫ T.J n B e u k = T.J n B d u (h.trans k) := by
  rw [J,← Category.assoc,← Functor.map_comp,push,join,← Category.assoc,T.X.rawMap_comp]
  rfl

private theorem range_image {C : Type*} [Category* C] [Abelian C] {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : RangeLE f g) : imageSubobject f ≤ imageSubobject g := by
  obtain ⟨a,rfl⟩ := h
  exact imageSubobject_comp_le ..

theorem J_image (d : D.Green) (u : U.Green) (l : D ≤ zoom p U) :
    imageSubobject (T.J n B d u l) = (panel M n B σ).K (hang R.ref U) (gap l) := by
  obtain ⟨V,h,a⟩ := Tight.below l
  have v := h.green d
  have s : SameRange (T.join B d v h.le)
      (stitch M σ (fresh R B d) (old R B v) (h.inflate R.ref B.k)).coeHom :=
    T.realizes ⟨_,rfl⟩
  replace s := ((s.comp ((stock M).rawMap _ (old R B u) (Twist.inflate_mono _ _ a))).map
    (bill R c n)).comp (focus M σ n B u).hom
  rw [J,← T.join_up B d v u h.le l a,← image_stitch_up M σ n B d v h u a l]
  exact le_antisymm (range_image s.1) (range_image s.2)

end Weft
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
