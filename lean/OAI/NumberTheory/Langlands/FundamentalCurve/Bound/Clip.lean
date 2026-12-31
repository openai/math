module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Loan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Slate

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
The presentation comparisons on unary prestacks restrict to bounded
bases, including uniqueness-up-to-translation of deck alignments.
-/

variable {k l : Type} [CommRing k] [CommRing l] {e : Retag k l}
variable {D : Display k} {E : Display l}

def subview (s : Size) (F : View e D E) : View e (small s D) (small s E) where
  data X := ⟨F.data (val X), X.data.property⟩
  map' f := F.map (valMap f)
  id' _ := F.map_id _
  comp' f g := F.map_comp (valMap f) (valMap g)
  base' _ := F.base_map _

variable {s : Size}

lemma locally_small [IsSite D] {X : (small s D).Test} {P : ∀ ⦃Y⦄, (Y ⟶ val X) → Prop}
    (h : Locally (val X) P) :
    Locally X (fun _ f => P (valMap f)) :=
  Locally.of_sieve (Functor.IsCocontinuous.cover_lift (G := (send s D).functor) h)
    (fun _ _ w => Locally.holds w)

lemma all_cartesian [IsPrest D] {X Y : (small s D).Test} (f : X ⟶ Y) :
    Cartesian f :=
  Ambient.Full.cartesian (IsPrest.cartesian (valMap f))

section

variable (s) [IsPrest D] [IsPrest E] (F : View e D E) [IsDenseView F]

instance : IsDenseView (subview s F) where
  vflat h := ⟨all_cartesian _,by rw [View.base_map]; exact h.flat⟩
  cover X := by
    refine Locally.mono (locally_small (F.hit (val X))) ?_
    rintro ⟨A,y,hy⟩ f ⟨Z,g,h,w⟩
    obtain ⟨A,rfl⟩ := e.obj_bijective.2 A
    obtain ⟨z,v,_,h'⟩ := IsPrest.hasLift Z (e.pull (baseMap g))
    obtain ⟨j,c,_⟩ := (IsPrest.cartesian (F.map v)).exists_lift g (𝟙 _) (by
      rw [Category.id_comp, F.base_map, h']; rfl)
    exact ⟨⟨_,z,hy⟩,j,(show F.obj ⟨_,z⟩ ⟶ val X from F.map v ≫ h),
      ((Category.assoc j (F.map v) h).symm.trans ((congrArg (· ≫ h) c).trans w))⟩
  full {X Y} f := locally_small
    (IsDenseView.full (F := F) (show F.obj (val X) ⟶ F.obj (val Y) from f))
  faithful f g h := locally_small (IsDenseView.faithful (F := F) (valMap f) (valMap g) h)

end
lemma send_push [IsSite D] {X : (small s D).Test} (S : Sieve X) :
    S.functorPushforward (send s D).functor ∈ D.J _ ↔ S ∈ (small s D).J _ := by
  refine ⟨fun h => ?_,(CoverPreserving.of_isContinuous ..).cover_preserve⟩
  refine (small s D).J.superset_covering ?_ ((send s D).functor.cover_lift _ _ h)
  rintro Y f ⟨Z,g,h,hg,e⟩
  obtain rfl : f = (show Y ⟶ Z from h) ≫ g := e
  exact S.downward_closed hg _

section
variable (s) [IsPrest D] [IsPrest E] (F : View e D E) [IsDenseView F]

lemma push {X : (small s D).Test} (S : Sieve X) :
    S.functorPushforward (subview s F).functor ∈ (small s E).J _ ↔ S ∈ (small s D).J _ := by
  rw [← send_push, ← Sieve.functorPushforward_comp]
  change S.functorPushforward ((send s D).functor ⋙ F.functor) ∈ E.J _ ↔ _
  rw [Sieve.functorPushforward_comp,← send_push S]
  exact Functor.IsDenseSubsite.functorPushforward_mem_iff (J := D.J) (K := E.J) (G := F.functor) (S := S.functorPushforward (send s D).functor)

instance : (subview s F).functor.IsDenseSubsite (small s D).J (small s E).J where
  functorPushforward_mem_iff := push s F _
  isCoverDense' := by
    constructor; intro Y
    refine (small s E).J.superset_covering ?_ (IsDenseView.cover (F := subview s F) Y)
    intro _ _ hf
    obtain ⟨X,g,h,e⟩ := Locally.holds hf
    exact ⟨⟨X,g,h,e⟩⟩
  isLocallyFull' := by
    constructor
    intro X Y f
    apply (push s F _).mpr
    exact (small s D).J.superset_covering (fun _ _ h => Locally.holds h)
      (IsDenseView.full (F := subview s F) f)
  isLocallyFaithful' := by
    constructor
    intro X Y f g e
    apply (push s F _).mpr
    exact (small s D).J.superset_covering (fun _ _ h => Locally.holds h)
      (IsDenseView.faithful (F := subview s F) f g e)

open Opposite

lemma sections (P : (small s E).Psh) (h : Presheaf.IsSheaf (small s E).J P) :
    Function.Bijective ((subview s F).functor.op.sectionsPrecomp (P := P)) := by
  let G := (subview s F).functor
  have := Functor.IsDenseSubsite.isCoverDense (small s D).J (small s E).J G
  have := Functor.IsDenseSubsite.isLocallyFull (small s D).J (small s E).J G
  exact ((G.op ⋙ P).sectionsEquivHom PUnit).symm.bijective.comp
    ((G.whiskerLeft_obj_map_bijective_of_isCoverDense _ _ _ h).comp
      (P.sectionsEquivHom PUnit).bijective)

open TopologicalSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- As in Universal.view, but on restricted sites (not literally
IsSite). -/
lemma fixed [Refines s E] (T : TransLaw E G) (u : Universal T)
    {M : Type} [TopologicalSpace M] [MetrizableSpace M] (A : ActOn G M)
    (w : ((T.pull (send s E)).view (subview s F)).Section A) :
    ∃! m, (∀ g, A.ap g m = m) ∧ (∀ X x, w.val X x = m) := by
  let P := (send s E).functor.op ⋙ T.assoc A
  have h := sections s F P
    ((send s E).functor.op_comp_isSheaf_of_isSheaf _ _ _ (T.isSheaf_assoc A))
  let I := subview s F
  let ss : (I.functor.op ⋙ P).sections := ⟨fun X => ⟨w.val X.unop⟩, by
    intro X Y f
    refine ULift.ext _ _ (ContinuousMap.ext fun x => ?_)
    change A.ap ((T.pull (send s E)).trans (I.map f.unop) x)
      (w.val _ (locMap (D := small s E) (I.map f.unop) x)) = w.val _ x
    rw [I.locMap_map]
    exact w.natural _ _⟩
  obtain ⟨r,hr⟩ := h.2 ss
  let t : (T.pull (send s E)).Section A :=
    ⟨fun Y => (r.1 (op Y)).down, fun f x => congrArg (fun z => z.down x) (r.2 f.op)⟩
  obtain ⟨m,⟨f,v⟩,q⟩ := (universal T u).fixed A t
  have e (X) : t.val (I.obj X) = w.val X :=
    congrArg (fun z => (z.1 (op X)).down) hr
  refine ⟨m, ⟨f,fun X x => by rw [← e, v]⟩, ?_⟩
  rintro b ⟨g,d⟩
  let cb : P.sections := ⟨fun _ => ⟨.const _ b⟩,fun _ => ULift.ext _ _ (ContinuousMap.ext
    fun _ => g _)⟩
  have eq : r = cb := h.1 (hr.trans (Subtype.ext
    (funext fun X => ULift.ext _ _ (ContinuousMap.ext (d X.unop)))))
  exact q b ⟨g,fun X x => congrArg (fun z => (z.1 (op X)).down x) eq⟩

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MetrizableSpace H]

lemma conj [Refines s E] (T : TransLaw E G) (u : Universal T)
    {φ ψ : G →ₜ* H}
    (a : (((T.pull (send s E)).view (subview s F)).push φ).Hom
      (((T.pull (send s E)).view (subview s F)).push ψ)) :
    ∃! c : H, (∀ g, c * φ g = ψ g * c) ∧ (∀ X x, a.val X x = c) := by
  let S := (T.pull (send s E)).view (subview s F)
  let A : ActOn G H := {
    ap g c := ψ g * c * (φ g)⁻¹
    ap_one _ := by simp
    ap_mul _ _ _ := by simp [mul_assoc]
    continuous := ((ψ.continuous.comp continuous_fst).mul continuous_snd).mul
      (φ.continuous.comp continuous_fst).inv }
  let w : S.Section A := ⟨a.val, fun f x => by
    exact mul_inv_eq_iff_eq_mul.mpr (a.natural f x).symm⟩
  obtain ⟨c,⟨g,d⟩,q⟩ := fixed s F T u A w
  exact ⟨_,⟨fun t => (mul_inv_eq_iff_eq_mul.mp (g t)).symm,d⟩,fun b p =>
    q b ⟨fun t => mul_inv_eq_iff_eq_mul.mpr (p.1 t).symm,p.2⟩⟩

end

variable {G H : Type} [Group G] [Group H]

def deck (s : Size) (S : Deck E G) : Deck (small s E) G where
  Arr X Y := S.Arr (val X) (val Y)
  unit f := S.unit (valMap f)
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  assoc := S.assoc
  unit_comp f g := S.unit_comp (valMap f) (valMap g)
  proj := S.proj
  proj_unit f := S.proj_unit (valMap f)
  proj_comp := S.proj_comp
  tag' := S.tag'
  tag_unit' f := S.tag_unit' (valMap f)
  tag_comp' := S.tag_comp'
  injective {_ _ f g} h := show valMap f = valMap g from S.injective h
  lift := S.lift
  move g := submap s (S.move g)
  shift' g X := S.shift' g (val X)
  iso' g X := S.iso' g (val X)
  tag_shift' g X := S.tag_shift' g (val X)
  proj_shift g X := S.proj_shift g (val X)
  natural' g {_ _} f := S.natural' g (valMap f)

lemma deck_quot (S : Deck E G) : (deck s S).quot = small s S.quot := rfl

theorem deck_universal [IsSite E] (S : Deck E G) [Refines s S.quot]
    (h : S.UniversalDiscrete) : (deck s S).UniversalDiscrete := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact universal S.canonical h (s := s)

variable {l' : Type} [CommRing l'] {E' : Display l'} {e' : Retag k l'}
variable {S : Deck E G} {T : Deck E' H}
variable {F : View e D S.quot} {F' : View e' D T.quot}

abbrev SmallAlignment (s : Size) (F : View e D S.quot) (F' : View e' D T.quot) :=
  Deck.Alignment (S := deck s S) (S' := deck s T) (subview s F) (subview s F')

def clip (s : Size) (a : Deck.Alignment F F') : SmallAlignment s F F' where
  motion := a.motion
  dial X := a.dial (val X)
  lc _ := a.lc _
  natural f := a.natural (valMap f)

theorem clip_unique [IsPrest D] [IsPrest E]
    [IsDenseView F] [Refines s S.quot] (u : S.UniversalDiscrete)
    (a b : SmallAlignment s F F') :
    ∃! c : H, (∀ g, b.motion g = c⁻¹ * a.motion g * c) ∧
      ∀ X x, b.dial X x = a.dial X x * c := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology H := ⟨rfl⟩
  obtain ⟨c,⟨e,h⟩,q⟩ := conj s F S.canonical u (b.toMap.compare a.toMap)
  change ∀ g, c * b.motion g = a.motion g * c at e
  change ∀ X x, (a.dial X x)⁻¹ * b.dial X x = c at h
  refine ⟨c, ⟨fun g => by rw [mul_assoc, ← e,inv_mul_cancel_left],
    fun X x => by rw [← h X x,mul_inv_cancel_left]⟩, ?_⟩
  rintro d ⟨e',h'⟩
  refine q d ⟨fun g => ?_,fun X x => ?_⟩
  · change d * b.motion g = a.motion g * d
    rw [e',mul_assoc,mul_inv_cancel_left]
  · change (a.dial X x)⁻¹ * b.dial X x = d
    rw [h',inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
