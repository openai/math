module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-! # Ultraproduct transfer -/

/-!
## Badge: Section diagram from K
Place every twist in one common ambient by filtered union over cofinal
plain twists. `badge` then literally records the position requested.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Finite I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

variable [LengthInf A]
variable (F : Screen p I (LengthInf.Fin A)) (ρ : Hanger I) [F.Laced]

namespace Badge

private lemma gap {U V : Plain I} (h : U ≤ V) :
    hoy ρ V - (sprout (Cut.ofLE h)).val = hoy ρ U := by
  change _ - ((hoy ρ).cut (Cut.ofLE h)).val = _
  rw [TMap.cut_ofLE]
  exact sub_sub_cancel ..

lemma mono_read {x y : Tag p I F.b} (f : x ⟶ y) (k B) :
    Mono (F.V.map ((Tag.read ρ k B).functor.map f)) := by
  have reg : QSlot.Reg F.V ((Tag.read ρ k B).cut (Cut.ofLE f.le)) := by
    obtain ⟨_, _, e⟩ := Tag.lifts ρ (Cut.ofLE f.le)
    beta_reduce at e
    rw [e k B, bundle]
    exact QSlot.Reg.add (fun d => F.mono_plain d _)
      (Finset.sum_induction _ _ (fun _ _ => QSlot.Reg.add) (QSlot.reg_zero F.V)
        (fun _ _ d => F.mono_stamp d _ _))
  exact reg.mono_map _ (by rw [TMap.cut_ofLE]; exact (add_sub_cancel ..).ge)

def field : Plain I ⥤ A := (hoy ρ).functor ⋙ F.V ⋙ Tray.fold

lemma mono_plain {U V} (f : U ⟶ V) : Mono ((field F ρ).map f) := by
  change Mono (Tray.fold.map (F.V.map ((hoy ρ).functor.map f)))
  have reg : QSlot.Reg F.V (sprout (Cut.ofLE f.le)) := fun d => F.mono_plain d _
  have := reg.mono_map ((hoy ρ).functor.map f) (sub_le_iff_le_add.mp (gap ρ f.le).le)
  infer_instance

variable [HasFilteredColimitsOfSize.{0,0} A]

def hall : A := colimit (field F ρ)

def pace (U) : Tray.fold.obj (F.V.obj (hoy ρ U)) ⟶ hall F ρ := colimit.ι (field F ρ) U

instance [AB5OfSize.{0,0} A] (U) : Mono (pace F ρ U) :=
  have : ∀ U V (f : U ⟶ V), Mono ((field F ρ).map f) := fun _ _ => mono_plain F ρ
  (colimit.isColimit (field F ρ)).mono_ι_app_of_isFiltered U

variable {U V : Plain I} {d d' : Fine p I}

omit [F.Laced] in
lemma stitch (f : U ⟶ V) :
    Tray.fold.map (F.V.map ((hoy ρ).functor.map f)) ≫ pace F ρ V = pace F ρ U :=
  colimit.w (field F ρ) f

def patch (h : d ≤ zoom p U) : Subobject (hall F ρ) :=
  Subobject.push (pace F ρ U)
    (Subobject.fmap Tray.fold (F.K (hoy ρ U) (Cut.ofLE h)))

lemma stretch (h : d ≤ zoom p U) (l : U ≤ V) :
    patch F ρ h = patch F ρ (h.trans (map_rel _ l)) := by
  have e : zoomCut p (Cut.ofLE l) + Cut.ofLE h = Cut.ofLE (h.trans (map_rel _ l)) :=
    Subtype.ext (show zoom p (V - U) + (zoom p U - d) = zoom p V - d by
      rw [map_sub, sub_add_sub_cancel])
  rw [patch, patch, ← e, ← F.push_K ((hoy ρ).monotone l) _ (gap ρ l),
    Subobject.fmap_push, ← Subobject.push_comp, ← stitch F ρ (homOfLE l)]
  rfl

def badge (d) := patch F ρ (cofinal d).choose_spec

lemma formula (h : d ≤ zoom p U) : badge F ρ d = patch F ρ h := by
  obtain ⟨V, a, b⟩ := exists_ge_ge (cofinal d).choose U
  rw [badge, stretch F ρ _ a, stretch F ρ h b]

lemma increasing : Monotone (badge F ρ) := by
  intro d d' h
  obtain ⟨U, l⟩ := cofinal d'
  rw [formula F ρ (h.trans l), formula F ρ l]
  exact Subobject.push_mono _ (Subobject.fmap_mono _ (F.K_anti (sub_le_sub_left h _)))

def diagram : Fine p I ⥤ A :=
  (increasing F ρ).functor ⋙ Subobject.underlying

def thread (d) : (diagram F ρ).obj d ⟶ hall F ρ :=
  (badge F ρ d).arrow

instance (d) : Mono (thread F ρ d) := inferInstanceAs (Mono (badge F ρ d).arrow)

lemma bind (f : d ⟶ d') : (diagram F ρ).map f ≫ thread F ρ d' = thread F ρ d :=
  Subobject.underlying_arrow ((increasing F ρ).functor.map f)

lemma image_thread (U) (q) :
    imageSubobject (thread F ρ (zoom p U - q.val)) =
      Subobject.push (pace F ρ U) (Subobject.fmap Tray.fold (F.K (hoy ρ U) q)) := by
  refine (Subobject.image_arrow _).trans ?_
  have h := sub_le_self (zoom p U) q.2
  rw [formula F ρ h, patch, show Cut.ofLE h = q from Subtype.ext (sub_sub_cancel ..)]

lemma image_plain (U) :
    imageSubobject (thread F ρ (zoom p U)) = imageSubobject (pace F ρ U) := by
  refine (Subobject.image_arrow _).trans ?_
  have h := le_refl (zoom p U)
  rw [formula F ρ h, patch, show Cut.ofLE h = 0 from Subtype.ext (sub_self _),
    F.K_zero, Subobject.fmap_top, Subobject.push_top]

end Badge
end BSD.P3.Selvage
end

/-!
## Batch: The field at a point of the mesh
Sum of event parts' chart diagrams. Cohomology of any slot likewise
splits, proving the vanishing test.
-/

noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

variable (E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A)
variable (b : ℝ) (ρ : Hanger I) (k : ℝ × ℕ)

namespace Batch

open Tag

private def one (B : PhaseBlock p k.2) : Sh (Option I) (Tag p I b) A :=
  (Tag.read ρ k B).functor ⋙ E B

def all : Sh (Option I) (Tag p I b) A :=
  ∏ᶜ (one E b ρ k)

private def parts : Parts (one E b ρ k) (all E b ρ k) :=
  Parts.pi _

section
variable [LinearOrder (Option I)]

def R : ChDiagram (Tag p I b) A := RΓ (all E b ρ k)

private lemma zero {T J : Type*} [Category* T]
    {X : J → T ⥤ A} {Y : T ⥤ A} (P : Parts X Y) {x y} (f : x ⟶ y)
    (h : ∀ j, (X j).map f = 0) : Y.map f = 0 :=
  (P.map ((evaluation _ _).obj x)).ι_ext fun j => by
    change (P.ι j).app x ≫ _ = (P.ι j).app x ≫ 0
    rw [← (P.ι j).naturality, h, zero_comp, comp_zero]

lemma slot_zero (ps) (n) {x y : Tag p I b} (f : x ⟶ y)
    (h : ∀ B,
      (cohom (KSlot (RΓ (E B)) (ps.map (Tag.read ρ k B).cut)) n).map
        ((Tag.read ρ k B).functor.map f) = 0) :
    (cohom (KSlot (R E b ρ k) ps) n).map f = 0 := by
  let P := (parts E b ρ k).map (globalComplex _ _ ⋙ slot ps ⋙
    (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.homologyFunctor _ _ n))
  refine zero P f fun B => ?_
  exact (zero_of_iso (cohomIso (KSlot.precomp (Tag.read ρ k B) (RΓ (E B)) ps) n) f).mpr (h B)

end

def sheet : Tag p I b ⥤ A :=
  Γ (all E b ρ k)

private def sectionParts :
    Parts (fun B => (Tag.read ρ k B).functor ⋙ Γ (E B)) (sheet E b ρ k) :=
  (parts E b ρ k).map (sectionsFunctor _ _ _)

variable [LengthInf A]
variable {F : Screen p I (LengthInf.Fin A)}
variable {E} {ρ}
variable (P : ∀ n, Panel F (@E n))

local notation "G" => sheet E F.b ρ k
local notation "W" => F.V ⋙ Tray.fold

private abbrev here (x : Tag p I F.b) :
    Parts (fun B => (Γ (E B)).obj (Tag.read ρ k B x)) ((G).obj x) :=
  (sectionParts E _ ρ k).map ((evaluation _ _).obj x)

private def bridge (U) : (G).obj (plain U) ⟶ (W).obj (hoy ρ U) :=
  (here k (E := E) (ρ := ρ) (F := F) (plain U)).desc (((P _).atDegree (hoy ρ U)).ι)

variable {x y : Tag p I F.b} {U V : Plain I} (f : x ⟶ plain U)

def leg : (G).obj x ⟶ (W).obj (hoy ρ U) :=
  (G).map f ≫ bridge k P U

local notation "leg₀" => leg k (ρ := ρ) P
local notation "P₀" => here k (E := E) (ρ := ρ) (F := F)

@[reassoc]
lemma pre (g : x ⟶ y) (h : y ⟶ plain U) :
    (G).map g ≫ leg₀ h = leg₀ (g ≫ h) := by
  rw [leg, leg, Functor.map_comp, Category.assoc]

private lemma spec (B) :
    (P₀ x).ι B ≫ leg₀ f =
      (Γ (E B)).map ((Tag.read ρ k B).functor.map f) ≫ ((P _).ι B).app _ := by
  have h : (Γ (E B)).map _ ≫ (P₀ (plain U)).ι B = (P₀ x).ι B ≫ (G).map f :=
    ((sectionParts E _ ρ k).ι B).naturality f
  rw [leg, ← Category.assoc, ← h, Category.assoc, bridge, Parts.ι_desc]
  rfl

lemma post (g : U ⟶ V) (h : x ⟶ plain V) :
    leg₀ f ≫ (W).map ((hoy ρ).functor.map g) = leg₀ h := by
  apply (P₀ x).ι_ext
  intro B
  erw [← Category.assoc, spec, spec, Category.assoc,
    ← ((P _).ι B).naturality ((hoy ρ).functor.map g), ← Functor.map_comp_assoc]
  rfl

lemma mixture (hm : ∀ B, Mono (F.V.map ((Tag.read ρ k B).functor.map f))) :
    Mono (leg₀ f) ∧ imageSubobject (leg₀ f) =
      Subobject.fmap Tray.fold
        (F.mix (hoy ρ U) (fun B => (Tag.read ρ k B).cut (Cut.ofLE f.le))) :=
  (P _).mixture _ (fun B => by rw [TMap.cut_ofLE]; exact sub_sub_cancel ..)
    (fun B => (Tag.read ρ k B).functor.map f) (P₀ x) hm (leg₀ f) (spec k P f)

end Batch
end BSD.P3.Selvage
end


noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat
open scoped Cut
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type*} [Category* A] [Abelian A]
variable {ι T : Type*}

section
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable (U : Ultra (fun _ : ι => A))
variable (R : ι → ChDiagram T A)

def family : ChDiagram T (ι → A) where
  obj d := {
    X n i := ((R i).obj d).X n
    d m n i := ((R i).obj d).d m n
    shape _ _ h := funext fun i => ((R i).obj d).shape _ _ h
    d_comp_d' _ _ _ _ _ := funext fun i => ((R i).obj d).d_comp_d .. }
  map f := {
    f n i := ((R i).map f).f n
    comm' _ _ h := funext fun i => ((R i).map f).comm' _ _ h }
  map_id d := by ext n i; exact HomologicalComplex.congr_hom ((R i).map_id d) n
  map_comp f g := by ext n i; exact HomologicalComplex.congr_hom ((R i).map_comp f g) n

def pack : ChDiagram T U.Raw :=
  cpost U.rawQ (family R)

lemma pack_zero (ps) (n) {x y} (f : x ⟶ y)
    (h : ∀ᶠ i in U.u, (cohom (KSlot (R i) ps) n).map f = 0) :
    (cohom (KSlot (pack U R) ps) n).map f = 0 :=
  let K := cohom (KSlot (family R) ps) n
  (slot_zero_post U.rawQ _).mpr
    (U.rawArrow_eq_zero (U.rawQ.obj (K.obj x)) (U.rawQ.obj (K.obj y)) (f := K.map f)
      (h.mono fun i => (slot_zero_post (Pi.eval _ i) (R := family R) f).mp))

def pack_h0 : H0 (pack U R) ≅ U.rawInto (fun i => H0 (R i)) :=
  cohomPost U.rawQ (family R) 0 ≪≫
    U.rawIntoIso (fun i => (cohomPost (Pi.eval _ i) (family R) 0).symm)

end

variable [LengthInf A]
open scoped Topology ERankMetric

abbrev stock (A : Type*) [Category* A] [Abelian A] [LengthInf A] (u : Ultrafilter ι) :=
  Ultra.stdInf (fun _ => A) u

variable (u : Ultrafilter ι)

abbrev steady : A ⥤ (stock A u).Raw := (stock A u).rawInto (fun _ => 𝟭 A)

lemma faithful_steady : (steady u : A ⥤ _).Faithful where
  map_injective {X Y} f g h := by
    rw [steady, Ultra.rawInto_map, Ultra.rawInto_map, Ultra.rawArrow_eq_iff] at h
    exact edist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

lemma rawCut_tendsto {X : A} {S : Subobject X} {T : ι → Subobject X}
    (h : Tendsto T u (𝓝 S)) :
    (stock A u).rawCut ((steady u).obj X) T = Subobject.fmap (steady u) S := by
  simp only [steady, Ultra.fmap_rawInto, Subobject.fmap_id]
  apply edist_eq_zero.mp
  refine tendsto_nhds_unique ((stock A u).tendsto_raw_edist ..) ?_
  exact tendsto_iff_edist_tendsto_0.mp h

end BSD.P3.Selvage
end

/-!
## Launch: Identify the section diagram and recover a sheaf

Combine Badge, Batch and Pack. Image comparisons in the ambient, and
hence identification of functors on the lower set.
-/

public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

lemma iso_mono {X Y Z : A} (f : X ⟶ Z) (g : Y ⟶ Z) [Mono f] [Mono g]
    (e : imageSubobject f = imageSubobject g) : ∃ i : X ≅ Y, i.hom ≫ g = f := by
  rw [imageSubobject_mono, imageSubobject_mono] at e
  exact ⟨Subobject.isoOfMkEqMk _ _ e, by simp⟩

variable [LengthInf A] [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]
variable (F : Screen p I (LengthInf.Fin A)) (ρ : Hanger I) [F.Laced]
variable (E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A)
variable (P : ∀ n, Panel F (@E n))

namespace Launch

open Tag Badge
local notation "u" => Ultrafilter.of mesh
local notation "S" => stock A u
local notation "s" => (steady u : A ⥤ _)
local notation "X" => diagram F ρ ⋙ s
local notation "Y" => Ultra.rawInto S (Batch.sheet E F.b ρ)

open scoped RankMetric ERankMetric
omit [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A] in
/-- UL descent step. -/
private lemma limit {D q} {R} (h : Lifts F.b q R) :
    (S).rawCut ((s).obj (Tray.fold.obj (F.V.obj D))) (fun k => (F.mix D (R k)).fmap Tray.fold) =
      ((F.K D q).fmap Tray.fold).fmap s := by
  exact rawCut_tendsto u (((LengthInf.isometry_ambient.continuous.tendsto _).comp
    (F.tendsto_K h)).mono_left (Ultrafilter.of_le _))

variable {F E}
variable {x y : Tag p I F.b} {U : Plain I}

/-- UL sheet leg into the constant ambient. -/
private def leg (f : x ⟶ plain U) : (Y).obj x ⟶ (s).obj (hall F ρ) :=
  (S).rawArrow ((Y).obj x) ((s).obj (Tray.fold.obj (F.V.obj (hoy ρ U))))
      (fun k => Batch.leg (ρ := ρ) k P f) ≫ (s).map (pace F ρ U)

private lemma leg_image (f : x ⟶ plain U) :
    Mono (leg ρ P f) ∧
      imageSubobject (leg ρ P f) = imageSubobject ((s).map (thread F ρ (drop x))) := by
  have m k := Batch.mixture k P f (mono_read F ρ f k)
  constructor
  · have : Mono ((S).rawArrow ((Y).obj x) ((s).obj (Tray.fold.obj (F.V.obj (hoy ρ U))))
      (fun k => Batch.leg (ρ := ρ) k P f)) :=
      (S).mono_rawArrow _ _ (Eventually.of_forall (fun k => (m k).1))
    unfold leg
    infer_instance
  · erw [leg, Subobject.image_comp, ← Ultra.rawCut_image,
      funext (fun k => (m k).2), limit F (lifts ρ (Cut.ofLE f.le)),
      ← Subobject.fmap_push, ← Subobject.fmap_image]
    have h : drop x ≤ zoom p U := (drop.functor.map f).le
    rw [TMap.cut_ofLE]
    congr 1
    exact ((Subobject.image_arrow _).trans (formula F ρ h)).symm

omit [F.Laced] [AB5OfSize.{0,0} A] in
private lemma leg_raw (f : x ⟶ plain U) :
    leg ρ P f = (S).rawArrow _ _ (fun k => Batch.leg k P f ≫ pace F ρ U) :=
  (S).rawArrow_comp_rawArrow _ ((s).obj (Tray.fold.obj (F.V.obj (hoy ρ U)))) _ _ _

omit [F.Laced] [AB5OfSize.{0,0} A] in
private lemma pre (f : x ⟶ y) (g : y ⟶ plain U) :
    (Y).map f ≫ leg ρ P g = leg ρ P (f ≫ g) := by
  rw [leg_raw, leg_raw, Ultra.rawInto_map, Ultra.rawArrow_comp_rawArrow]
  exact congrArg _ (funext fun k => Batch.pre_assoc ..)

omit [F.Laced] [AB5OfSize.{0,0} A] in
private lemma post {V} (f : x ⟶ plain U) (g : x ⟶ plain V) (h : U ≤ V) :
    leg ρ P f = leg ρ P g := by
  rw [leg_raw, leg_raw]
  refine congrArg _ (funext fun k => ?_)
  erw [← stitch F ρ (homOfLE h), ← Category.assoc, Batch.post k P f _ g]

include P
private lemma identify :
    Nonempty (includePred Below ⋙ Y ≅ includePred Below ⋙ drop.functor ⋙ X) := by
  have step (z : {x : Tag p I F.b // Below x}) :
      ∃ i : (Y).obj z.val ≅ (X).obj (drop z.val),
        ∀ {U} (f : z.val ⟶ plain U),
          i.hom ≫ (s).map (thread F ρ (drop z.val)) = leg ρ P f := by
    obtain ⟨U, f⟩ := z.property
    obtain ⟨m, e⟩ := leg_image ρ P (homOfLE f)
    obtain ⟨i, h⟩ := iso_mono _ _ e
    refine ⟨i, fun {V} g => h.trans ?_⟩
    obtain ⟨W, a, b⟩ := exists_ge_ge U V
    let j := homOfLE (f.trans (map_rel _ a))
    exact (post ρ P _ j a).trans (post ρ P g j b).symm
  choose i h using step
  refine ⟨NatIso.ofComponents i (fun {z z'} f => ?_)⟩
  obtain ⟨U, l⟩ := z'.property
  let j : z.val ⟶ z'.val := (includePred Below).map f
  change (Y).map j ≫ _ = _ ≫ (s).map ((diagram ..).map (drop.functor.map j))
  erw [← cancel_mono ((s).map (thread F ρ (drop z'.val))), Category.assoc, h z' (homOfLE l),
    pre, Category.assoc (i z).hom, ← Functor.map_comp, Badge.bind, h z (j ≫ homOfLE l)]

variable [LinearOrder I]
local notation "r" => Atlas.rays I Seam (ordinaryAtlas (RefinedPole p))

lemma unit (good : ∀ n B, Primed (@E n B)) :
    IsIso ((r).unit (diagram F ρ)) ∧ Liftable F.b E ((r).loc (diagram F ρ)) := by
  let R := pack S (fun k => Batch.R E F.b ρ k)
  have h : Displays E ρ R :=
    fun ps n _ _ f evt => pack_zero _ _ _ _ _
      ((evt.mono (fun k => Batch.slot_zero E F.b ρ k _ _ _)).filter_mono
        (Ultrafilter.of_le _))
  let i : H0 R ≅ Y := pack_h0 _ _ ≪≫ (S).rawIntoIso (fun k => ΓzeroIso _)
  have := faithful_steady (A := A) u
  exact h.finish good ⟨Functor.isoWhiskerLeft _ i ≪≫ (identify ρ P).some⟩

end Launch
end BSD.P3.Selvage
end

end OAI.NumberTheory.BirchSwinnertonDyer
