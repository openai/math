module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical

open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Koszul slot at a twist. -/
noncomputable abbrev pile (R : ChDiagram T C) (ps : List (Cut T)) (d : T) :=
  (KSlot R ps).obj d

/-- No cohomology for this slot at this twist. -/
@[expose] def Vanish (R : ChDiagram T C) (ps : List (Cut T)) (d : T) : Prop :=
  (pile R ps d).Acyclic

variable {R : ChDiagram T C} {ps qs : List (Cut T)} {p q : Cut T} {a b d : T}

namespace Vanish

theorem of_rel (e : QRel (pile R ps a) (pile R qs b)) (h : Vanish R ps a) : Vanish R qs b :=
  e.acyclic.mp h

theorem perm (h : Vanish R ps a) (e : ps.Perm qs) : Vanish R qs a :=
  of_rel (.iso ((KSlot.perm R e).app a)) h

theorem swap (h : Vanish R (p::q::ps) d) : Vanish R (q::p::ps) d :=
  h.perm (.swap ..)

theorem nil : Vanish R [] d ↔ (R.obj d).Acyclic :=
  (QRel.iso ((KSlot.nil R).app d)).acyclic

theorem corners (h : Corners ps d (Vanish R [])) : Vanish R ps d :=
  KSlot.acyclicCorners (h.mono fun _ => nil.mp)

theorem append (h : Corners ps d (Vanish R qs)) : Vanish R (ps ++ qs) d :=
  (QRel.iso ((KSlot.append R ps qs).app d)).acyclic.mpr (KSlot.acyclicCorners h)

theorem cons (h : Vanish R ps d) (h' : Vanish R ps (d - p)) :
    Vanish R (p::ps) d :=
  append (ps := [p]) ((Corners.cons _).mpr ⟨Corners.nil.mpr h, Corners.nil.mpr h'⟩)

theorem qi_iff (f : a ⟶ b) (e : b = a + p.val) :
    Vanish R (p::ps) b ↔ QuasiIso ((KSlot R ps).map f) := by
  have : a = b - p := by rw [e,add_sub_cancel_right]
  subst a
  exact KSlot.acyclic_cons_iff p

theorem rel (h : Vanish R (p::ps) b) (e : b = a + p.val) :
    QRel (pile R ps a) (pile R ps b) :=
  .step _ ((qi_iff (homOfLE (e.ge.trans' (le_add_of_nonneg_right p.2))) e).mp h)

theorem back (h : Vanish R (p::ps) b) (e : b = a + p.val) (hx : Vanish R ps b) :
    Vanish R ps a :=
  of_rel (h.rel e).symm hx

theorem add (h : Vanish R (q::ps) b) (h' : Vanish R (p::ps) (b - q)) :
    Vanish R ((p+q)::ps) b := by
  let f := homOfLE (sub_le_self (b-q) p.2)
  let g := homOfLE (sub_le_self b q.2)
  rw [qi_iff (f ≫ g) (show b = b - q - p + (p.val + q.val) by rw [← add_assoc,
    sub_add_cancel, sub_add_cancel]), Functor.map_comp]
  have := (qi_iff f (sub_add_cancel _ _).symm).mp h'
  have := (qi_iff g (sub_add_cancel _ _).symm).mp h
  infer_instance

open _root_.HomologicalComplex HomologicalComplex

theorem guard (g : IsGuard R ps p) (h : Vanish R (p::ps) (d + p)) :
    Vanish R ps d := by
  intro n
  let f := homOfLE (show d ≤ d + p from le_add_of_nonneg_right p.2)
  have := (qi_iff f rfl).mp h
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (homologyMap ((KSlot R ps).map f) n), Category.id_comp, zero_comp]
  exact g d n

theorem bounds (K : CochainComplex C ℤ) {l h : ℤ}
    (lo : K.IsGE l) (hi : K.IsLE h) (lt : h < l) : K.Acyclic := by
  intro n
  rcases lt_or_ge n l with h'|h'
  · exact K.exactAt_of_isGE l n h'
  · exact K.exactAt_of_isLE h n (lt.trans_le h')

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem post_iff :
    Vanish (cpost F R) ps d ↔ ∀ n, IsZero (F.obj ((pile R ps d).homology n)) := by
  rw [Vanish, acyclic_iff]
  apply forall_congr'
  intro n
  rw [exactAt_iff_isZero_homology]
  exact ((slotPost F R ps n).app d).isZero_iff

theorem post (h : Vanish R ps d) : Vanish (cpost F R) ps d :=
  (post_iff F).mpr (fun i => F.map_isZero ((exactAt_iff_isZero_homology ..).mp (h i)))


theorem upper_post {n : ℤ} (h : (pile R ps d).IsLE n) :
    (pile (cpost F R) ps d).IsLE n :=
  (Kle_iff ..).mpr (fun i hi => ((slotPost ..).app d).isZero_iff.mpr
    (F.map_isZero ((Kle_iff ..).mp h i hi)))

theorem lower_post {n : ℤ} (h : (pile R ps d).IsGE n) :
    (pile (cpost F R) ps d).IsGE n :=
  (Kge_iff ..).mpr (fun i hi => ((slotPost ..).app d).isZero_iff.mpr
    (F.map_isZero ((Kge_iff ..).mp h i hi)))

variable {I : Type*} [Finite I] [LinearOrder I] {X : Sh I T C}
open QSlot

private noncomputable def qiso (h : Regular X ps) (n) :
    cohom (KSlot (cpost F (RΓ X)) ps) n ≅ cohom (RΓ (QSlot X ps)) n ⋙ F :=
  slotPost .. ≪≫ Functor.isoWhiskerRight (h.slot_rel.homologyIso n) F

theorem qslot_iff (h : Regular X ps) :
    Vanish (cpost F (RΓ X)) ps d ↔ ∀ n, IsZero (F.obj (((RΓ (QSlot X ps)).obj d).homology n)) := by
  rw [Vanish, acyclic_iff]
  apply forall_congr'
  intro n
  rw [exactAt_iff_isZero_homology]
  exact ((qiso F h n).app d).isZero_iff

variable {F}

theorem of_sections (h : Regular X ps) (hc : Concentrated (QSlot X ps) d)
    (hz : IsZero (F.obj ((Γ (QSlot X ps)).obj d))) :
    Vanish (cpost F (RΓ X)) ps d := by
  rw [qslot_iff F h]
  intro n
  rcases eq_or_ne n 0 with rfl|ne
  · exact hz.of_iso (F.mapIso (Γzero ..))
  · exact F.map_isZero (hc.isZero _ ne)

theorem iso_projH (hv : Vanish (cpost F (RΓ X)) ps (d - p))
    (h : Regular X (p::ps)) (n : ℤ) :
    IsIso (F.map (homologyMap ((RΓmap (π (QSlot X ps) [p])).app d) n)) := by
  have s := h.head.ses.mapRΓ.app d
  have z := (qslot_iff F h.tail).mp hv
  have h₁ : Mono _ := ((s.exact₂ n).map F).mono_iff.mpr ((z n).eq_of_src ..)
  have h₂ : Epi _ := ((s.exact₃ n).map F).epi_iff.mpr ((z _).eq_of_tgt ..)
  exact isIso_of_mono_of_epi _

theorem iso_proj (hv : Vanish (cpost F (RΓ X)) ps (d - p))
    (h : Regular X (p::ps)) :
    IsIso (F.map ((Γmap (π (QSlot X ps) [p])).app d)) := by
  have s := h.head.ses
  have z := (qslot_iff F h.tail).mp hv
  have z₀ := (F.mapIso (Γzero ..)).isZero_iff.mp (z 0)
  have h₁ : Mono _ := ((s.exact_Γ d).map F).mono_iff.mpr (z₀.eq_of_src ..)
  have h₂ : Epi _ := ((s.exact_Γδ d).map F).epi_iff.mpr ((z _).eq_of_tgt ..)
  exact isIso_of_mono_of_epi _

omit [AddCommGroup T] [IsOrderedAddMonoid T] [Abelian D] in
private lemma iso_map {A B : T ⥤ D} (e : A ≅ B) (f : a ⟶ b) (h : IsIso (A.map f)) :
    IsIso (B.map f) :=
  ((MorphismProperty.isomorphisms D).arrow_mk_iso_iff (Arrow.isoMk
    (e.app a) (e.app b) (e.hom.naturality f).symm)).mp h

/-- Invertibility of an increase (without requiring regularity for that extra cut). -/
theorem iso_incH (hv : Vanish (cpost F (RΓ X)) (p::ps) b)
    (h : Regular X ps) (f : a ⟶ b) (e : b = a + p.val) (n : ℤ) :
    IsIso (F.map (homologyMap ((RΓ (QSlot X ps)).map f) n)) := by
  have := (qi_iff f e).mp hv
  exact iso_map (qiso F h n) f (inferInstanceAs (IsIso (homologyMap _ _)))

end Vanish


/-! ## Following an image through projections -/

section

variable {A B G E H S : C} {f : A ⟶ B} {g : G ⟶ E} {x : S ⟶ B}

/-- Containment of images. -/
@[expose] def InImage (f : A ⟶ B) (x : S ⟶ B) : Prop :=
  ∀ ⦃T : C⦄ (z : B ⟶ T), f ≫ z = 0 → x ≫ z = 0

namespace InImage

lemma of_factor (t : S ⟶ A) (e : t ≫ f = x) : InImage f x :=
  fun _ _ h => by rw [← e, Category.assoc, h, comp_zero]

lemma forward (h : InImage f x) (t : A ⟶ G) (u : B ⟶ E)
    (e : f ≫ u = t ≫ g) : InImage g (x ≫ u) := by
  intro T z h0
  rw [Category.assoc]
  apply h
  rw [← Category.assoc,e,Category.assoc,h0,comp_zero]

lemma iff {t : B ⟶ E} (h : ExactPair f t) : InImage f x ↔ x ≫ t = 0 :=
  ⟨fun hx => hx t h.zero, fun hx _ _ h0 => h.exact.comp_eq_zero hx h0⟩

lemma backward {L : C} {a : B ⟶ H} {b : E ⟶ L} {u : B ⟶ E}
    (h : InImage g (x ≫ u)) (ha : ExactPair f a) (hb : ExactPair g b)
    (m : H ⟶ L) (hm : Mono m) (e : u ≫ b = a ≫ m) : InImage f x := by
  rw [iff ha, ← cancel_mono m, Category.assoc, ← e, zero_comp, ← Category.assoc]
  exact h b hb.zero

end InImage
end



/-- A pair of maps is jointly split epic. -/
@[expose] def Span₂ {P : Type*} [Category* P] [Preadditive P]
    {A B G : P} (f : A ⟶ G) (g : B ⟶ G) : Prop :=
  ∃ r s, r ≫ f + s ≫ g = 𝟙 G

private lemma span₂ {A B G E : C} {f : A ⟶ G} {g : B ⟶ G} {k : G ⟶ E}
    (hf : ExactPair f k) (hg : Epi (g ≫ k)) (hp : Projective G) : Span₂ f g := by
  let s := Projective.factorThru k (g ≫ k)
  have h : (𝟙 G - s ≫ g) ≫ k = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Projective.factorThru_comp, sub_self]
  exact ⟨_, s, eq_sub_iff_add_eq.mp (hf.exact.liftFromProjective_comp _ h)⟩

open _root_.HomologicalComplex HomologicalComplex QSlot

variable {I : Type*} [Finite I] [LinearOrder I] {X Y : Sh I T C}

/-- Read after cutting, into the error term. -/
noncomputable def residue (h : Reg X p) (a : T) :
    (Γ (QSlot X [p])).obj a ⟶ ((RΓ X).obj (a - p)).homology 1 :=
  let d := δΓ a h.ses
  d

namespace residue

variable (h : Reg X p)

lemma exact_read (a) : ExactPair ((Γmap (π X [p])).app a) (residue h a) :=
  h.ses.exact_Γδ _

lemma onto (hc : Concentrated X a) : Epi (residue h a) :=
  (h.ses.exact_δΓ a).epi_iff.mpr ((hc.isZero 1 one_ne_zero).eq_of_tgt ..)

private lemma square (k : Reg Y p)
    (x₁ : (RΓ X).obj (a - p) ⟶ (RΓ Y).obj (b - p))
    (x₂ : (RΓ X).obj a ⟶ (RΓ Y).obj b)
    (x₃ : (RΓ (QSlot X [p])).obj a ⟶ (RΓ (QSlot Y [p])).obj b)
    (z : (Γ (QSlot X [p])).obj a ⟶ (Γ (QSlot Y [p])).obj b)
    (hf : x₁ ≫ (RΓmap (increase Y p)).app b = (RΓmap (increase X p)).app a ≫ x₂)
    (hg : x₂ ≫ (RΓmap (π Y [p])).app b = (RΓmap (π X [p])).app a ≫ x₃)
    (hz : homologyMap x₃ 0 ≫ (Γzero _ b).hom = (Γzero _ a).hom ≫ z) :
    z ≫ residue k b = residue h a ≫ homologyMap x₁ 1 := by
  have q := (h.ses.mapRΓ.app a).δ'_natural (k.ses.mapRΓ.app b) x₁ x₂ x₃ hf hg 0 1 rfl
  unfold residue
  dsimp only [δΓ]
  erw [← cancel_epi (Γzero _ a).hom, ← Category.assoc, ← hz, Category.assoc,
    Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc]
  exact q

theorem inc (f : a ⟶ b) :
    (Γ (QSlot X [p])).map f ≫ residue h b =
      residue h a ≫ homologyMap ((RΓ X).map (homOfLE (sub_le_sub_right f.le p.val))) 1 :=
  square h h _ ((RΓ X).map f) ((RΓ (QSlot X [p])).map f) _
    ((RΓmap (increase X p)).naturality f)
    ((RΓmap (π X [p])).naturality f)
    ((ΓzeroIso _).hom.naturality f)

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
private lemma square_map {X' Y' : Sh I T C} (f : X ⟶ X') (g : Y ⟶ Y')
    (u : X ⟶ Y) (v : X' ⟶ Y') (e : f ≫ v = u ≫ g) (t) :
    (RΓmap f).app t ≫ (RΓmap v).app t = (RΓmap u).app t ≫ (RΓmap g).app t := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← RΓmap_comp, ← RΓmap_comp,e]

theorem map (k : Reg Y p) (u : X ⟶ Y) (v : QSlot X [p] ⟶ QSlot Y [p])
    (e : u ≫ π Y [p] = π X [p] ≫ v) (d) :
    (Γmap v).app d ≫ residue k d =
      residue h d ≫ homologyMap ((RΓmap u).app (d-p)) 1 := by
  refine square h k _ ((RΓmap u).app d) ((RΓmap v).app d) _ ?_
    (square_map _ _ _ _ e _) (Γzero_naturality ..)
  refine square_map (Functor.whiskerLeft (Sat.translateBack p.val) u) u
    (increase X p) (increase Y p) ?_ d
  apply NatTrans.ext
  funext t
  exact (u.naturality (homOfLE (sub_le_self t p.2))).symm

end residue

namespace Vanish

variable {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F] {S : D}

omit [Abelian C] [Abelian D] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private lemma map_square {A B G E : C}
    {u : A ⟶ B} {v : B ⟶ E} {f : A ⟶ G} {g : G ⟶ E}
    (e : u ≫ v = f ≫ g) :
    F.map u ≫ F.map v = F.map f ≫ F.map g := by
  rw [← F.map_comp,← F.map_comp,e]

theorem reflect_inc (h : Regular X (p::ps)) (f : a ⟶ b) (e : b = a + q.val)
    (hv : Vanish (cpost F (RΓ X)) (q::ps) (b - p))
    {x : S ⟶ F.obj ((Γ (QSlot X (p::ps))).obj a)}
    (hx : InImage (F.map ((Γmap (π (QSlot X ps) [p])).app b))
      (x ≫ F.map ((Γ (QSlot X (p::ps))).map f))) :
    InImage (F.map ((Γmap (π (QSlot X ps) [p])).app a)) x := by
  have w := residue.inc h.head f
  have := hv.iso_incH h.tail (homOfLE (sub_le_sub_right f.le p.val))
    (by rw [e, sub_add_eq_add_sub]) 1
  exact hx.backward ((residue.exact_read h.head _).map F) ((residue.exact_read h.head _).map F)
    _ (by infer_instance) (map_square w)


omit [Abelian C] in
private lemma epiFrom {A B G E : C} {f : A ⟶ B} {g : B ⟶ E} {k : A ⟶ G} {m : G ⟶ E}
    (e : f ≫ g = k ≫ m) (hk : Epi k) (hm : IsIso m) : Epi (f ≫ g) := by rw [e]; infer_instance

omit [Abelian C] in
private lemma m {X Y : C} {f : X ⟶ Y} (h : IsIso f) : Mono f :=
  inferInstance

section

variable (h : Regular X (p :: q :: ps)) (v : QSlot X (p::ps) ⟶ QSlot X (p::q::ps))
    (e : π (QSlot X ps) [q] ≫ π (QSlot X (q::ps)) [p] = π (QSlot X ps) [p] ≫ v)

include h

omit [Finite I] [LinearOrder I] in
private lemma short : Reg (QSlot X ps) p :=
  (h.subperm (((List.sublist_cons_of_sublist q (.refl ps)).cons_cons p).subperm)).head

include e

theorem reflect_proj (hv : Vanish (cpost F (RΓ X)) ps (d - p - q))
    {x : S ⟶ F.obj ((Γ (QSlot X (p::ps))).obj d)}
    (hx : InImage (F.map ((Γmap (π (QSlot X (q::ps)) [p])).app d))
      (x ≫ F.map ((Γmap v).app d))) :
    InImage (F.map ((Γmap (π (QSlot X ps) [p])).app d)) x := by
  have w := residue.map (short h) h.head _ v e d
  have := hv.iso_projH h.tail 1
  exact hx.backward ((residue.exact_read (short h) _).map F)
    ((residue.exact_read h.head _).map F) _ (m this) (map_square w)

/-- Sections of a double cut are generated by those with either of these cuts. -/
theorem span
    (hv : Vanish (RΓ X) ps (d - p - q))
    (hc : Concentrated (QSlot X ps) d)
    (hp : Projective ((Γ (QSlot X (p::q::ps))).obj d)) :
    Span₂ ((Γmap (π (QSlot X (q::ps)) [p])).app d) ((Γmap v).app d) := by
  have w := residue.map (short h) h.head _ v e d
  have m := (hv.post (𝟭 C)).iso_projH h.tail 1
  exact span₂ (residue.exact_read h.head d) (epiFrom w (residue.onto (short h) hc) m) hp

end
end Vanish
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical
