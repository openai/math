module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

variable {T C D : Type*} [Category* T] [Abelian T] [LengthInf T]
    [Category* C] [Abelian C] [Category* D] [Abelian D]

section
variable {X Y X' Y' : D}

def VastKernel (F : T ⥤ D) (f : X ⟶ Y) : Prop :=
  ∀ R : ℝ, ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
    ∃ q : kernel f ⟶ F.obj Q, Epi q

-- We'll use an ambient quotient, epic even on the kernel.
def Spill (F : T ⥤ D) (f : X ⟶ Y) : Prop :=
  ∀ R : ℝ, ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
    ∃ q : X ⟶ F.obj Q, Epi (kernel.ι f ≫ q)

variable {F : T ⥤ D} {f : X ⟶ Y} {g : X' ⟶ Y'}

lemma Spill.vast (h : Spill F f) : VastKernel F f := fun R =>
  let ⟨Q,fin,len,_,epi⟩ := h R
  ⟨Q,fin,len,_,epi⟩

lemma spill_epi {B H : D} {x : B ⟶ X} {q : X ⟶ H}
    (e : Epi (x ≫ q)) (z : x ≫ f = 0) :
    Epi (kernel.ι f ≫ q) :=
  epi_of_epi_fac (kernel.lift_ι_assoc _ x z q)

lemma Spill.move (h : Spill F f) (a : X ⟶ X') [IsIso a]
    (z : kernel.ι f ≫ a ≫ g = 0) : Spill F g := by
  intro R
  obtain ⟨Q,fin,len,q,e⟩ := h R
  refine ⟨Q,fin,len,inv a ≫ q, spill_epi ?_ ((Category.assoc ..).trans z)⟩
  rwa [Category.assoc, IsIso.hom_inv_id_assoc]

lemma Spill.back (h : Spill F f)
    (a : X' ⟶ X) (b : Y' ⟶ Y) (s : g ≫ b = a ≫ f)
    [IsIso a] [Mono b] : Spill F g := by
  apply h.move (inv a)
  rw [← cancel_mono b, Category.assoc, Category.assoc, s, IsIso.inv_hom_id_assoc,
    kernel.condition, zero_comp]

end

open RangeSharp
attribute [local instance] Abelian.hasFiniteBiproducts

variable {S : Finset Nat.Primes} {live : Set ℝ}
    {J : Finset ℝ} {m : Canvas J}
    {w : Fits m (.glob S) live}
    {P : Venue live C (.glob S)}
    {G : T ⥤ C} {F : C ⥤ D}

namespace Parcel

variable (p : Parcel S)
local notation "X" => Atlas.M (rational S) p.B

lemma cut_slot (g : GalS ℚ S) {u} (e : p.B.spin u = 𝟙 _)
    (ne : p.ev g ≠ 0) :
    u • p.slot g = p.slot g := by
  suffices p.slot g = p.slot (g*u) from (congrArg (u • ·) this).trans (p.slot_mul ..)
  by_contra h
  have eq : p.ev g = p.ev (g*u) := by rw [← spin_ev,e,Category.id_comp]
  apply ne
  rw [← p.cut_ev (P := (p.slot g = ·)) rfl, eq,
    p.cut_zero (P := (p.slot g = ·)) h]

lemma fix (g : GalS ℚ S) (plain : Plain X m) :
    p.mask (fun _ => p.slot g) P w.sun ≫ (P.V w.sun).map (p.ev g) =
      (P.V w.sun).map (p.ev g) := by
  by_cases z : p.ev g = 0
  · rw [z,Functor.map_zero,comp_zero]
  let σ (_ : ℝ) := p.slot g
  have i := w.sun.val.root_mem
  have l := p.label_stamp σ i
  rw [mask,P.act_map l,← P.act_const]
  refine P.act_ext _ (l.map (· ≫ p.ev g)) (.const _) (fun x hx => ?_)
  apply p.cut_ev
  intro k hk
  refine p.cut_slot g ?_ z
  rw [← p.spin_turn i hk]
  exact (plain _ x hx).turn i hk (Seat.hit_full rfl)

omit [Abelian C] in
lemma epi_ev (g : GalS ℚ S) (V : FAb ⥤ C) : Epi (V.map (p.ev g)) := by
  exact epi_of_epi_fac (show V.map (p.incl ≫ p.B.spin g⁻¹) ≫ _ = 𝟙 _ by
    rw [← V.map_comp, Category.assoc, spin_ev, mul_inv_cancel, incl_ev, V.map_id])

lemma test_ev (g : GalS ℚ S) (plain : Plain X m)
    {Q : C} {q : (P.V w.sun).obj p.M.ab ⟶ Q} (t : Test w (P.plain _) q) :
    Test w (p.original.system P) ((P.V w.sun).map (p.ev g) ≫ q) := by
  let k : P.plain p.A ⟶ P.plain p.M.ab :=
    ⟨fun a => (P.V a).map (p.ev g), fun _ _ f => (P.map_res (leOfHom f) (p.ev g)).symm⟩
  have e := plain.test P (t.comp k)
  change Test _ _ (𝟙 _ ≫ _) at e
  rw [Category.id_comp] at e
  exact e

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0, 0} D] [AB5StarOfSize.{0, 0} D]

lemma spill (g : GalS ℚ S) (ne : p.slot g ≠ p.o) (plain : Plain X m)
    (rich : P.Rich) (tests : Rich G w (P.plain p.M.ab))
    (a : Fold F (p.original.system P))
    (b : Fold F ((p.mixed (fun _ => p.o)).system P)) :
    Spill (G ⋙ F) (rimMap J (p.read a b)) := by
  let σ (_ : ℝ) := p.slot g
  obtain ⟨c⟩ := rich.fold F (p.mixed σ)
  have ep := a.epi_proj (p.original.regular P (rich.shrink _) (rich.subdivision _)) _ _ w.full
  intro R
  obtain ⟨Q,fin,len,q,t,e⟩ := tests R
  have := p.epi_ev g (P.V w.sun)
  obtain ⟨r,sq,er⟩ := (p.test_ev g plain t).win inferInstance a ep
  refine ⟨Q,fin,len,r,spill_epi (q := r) (x := p.stampFace a c J ≫ RangeSharp.stamp _ m.ne) ?_ ?_⟩
  · rw [Category.assoc,sq,← Category.assoc,p.stamp_proj a c _ w.full,
      Category.assoc, ← F.map_comp, ← Category.assoc (p.mask ..), p.fix g plain,
      ← sq]
    infer_instance
  · obtain ⟨i,hi⟩ := m.ne
    rw [Category.assoc, stamp_map, stampFace, Category.assoc, ← Category.assoc (p.write ..),
      write_disjoint _ _ _ _ (fun h => ne (h i hi)), zero_comp, comp_zero]

end Parcel

lemma Spill.post {X Y Z : D} {H : T ⥤ D} {f : X ⟶ Y}
    (h : Spill H f) (g : Y ⟶ Z) : Spill H (f ≫ g) :=
  h.move (𝟙 _) (by rw [Category.id_comp, kernel.condition_assoc, zero_comp])

namespace geographic

variable {K : Type} [Field K] [NumberField K] [Places K]
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (foreign : Module.finrank ℚ K ≠ 1)

local notation "B" => FRep.coindRam i h M
local notation "src" => Atlas.M (rational S) B
local notation "dst" => Atlas.M (geographic i h r) M

local notation "pkg" => parcel i h M

include foreign

lemma away : ∃ g, (pkg).slot g ≠ (pkg).o := by
  by_contra! e
  have : (pkg).φ.range = ⊤ := top_unique fun g _ => ((pkg).slot_o g).mp (e g)
  apply foreign
  rw [← GalRam.index_range_restrict i h, this, Subgroup.index_top]

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0, 0} D] [AB5StarOfSize.{0, 0} D]

lemma spill (rich : P.Rich) (plain : Plain src m)
    (tests : Rich G w (P.plain M.ab))
    (a : Fold F ((src).transport.system P))
    (b : Fold F ((dst).transport.system P)) :
    Spill (G ⋙ F) (rimMap J (a.go b ((globRoute i h r M).transport.send P))) := by
  obtain ⟨c⟩ := rich.fold F ((pkg).mixed (fun _ => (pkg).o))
  obtain ⟨g, ne⟩ := away i h M foreign
  rw [← selected_comp, Fold.go_comp a c b, rimMap, Functor.map_comp,
    HomologicalComplex.homologyMap_comp]
  exact ((pkg).spill g ne plain rich tests a c).post _

end geographic

section

variable {I L : Type} [Finite L]

/-- Collect a family over a fiber. -/
def gatherMap (X : I → D) (k : L → I) {Y : L → D} (g : ∀ j, X (k j) ⟶ Y j) (i) :=
  Pi.lift (fun j : {j // k j = i} =>
    eqToHom (congrArg X j.property.symm) ≫ g j.val)

variable {X Z W : I → D} {Y : L → D} {k : L → I}
    {g : ∀ j, X (k j) ⟶ Y j} {i : I}

lemma ProjectsOver.gather {low : Prop} (h : ProjectsOver low X k g) :
    Epi (gatherMap X k g i) ∧ (low → IsIso (gatherMap X k g i)) := by
  obtain ⟨Z,e,f,ep,iso,s,eq⟩ := h
  have : gatherMap X k g i = e i ≫ gatherMap Z k f i := by
    refine Pi.hom_ext _ _ fun j => ?_
    rcases j with ⟨j,rfl⟩
    simp [gatherMap, eq]
  rw [this]
  have : IsIso (gatherMap Z k f i) := (s i).isIso_lift
  exact ⟨by have := ep i; infer_instance, fun hl => by have := iso hl i; infer_instance⟩

lemma spill_gather {H : T ⥤ D} (f : ∀ i, Z i ⟶ W i) (a : ∀ i, Z i ⟶ X i)
    (b : ∀ j, W (k j) ⟶ Y j) (sq : ∀ j, f (k j) ≫ b j = a (k j) ≫ g j)
    (hi : IsIso (a i)) (s : Spill H (f i)) : Spill H (gatherMap X k g i) := by
  refine s.move (a i) (Pi.hom_ext _ _ fun j => ?_)
  rcases j with ⟨j,rfl⟩
  simp [gatherMap, ← sq]

end

namespace geographic

variable {K : Type} [Field K] [NumberField K] [Places K]
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (foreign : Module.finrank ℚ K ≠ 1)

local notation "B" => FRep.coindRam i h M
local notation "src" => Atlas.M (rational S) B
local notation "dst" => Atlas.M (geographic i h r) M

include foreign

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0, 0} D] [AB5StarOfSize.{0, 0} D]

variable (Q : ∀ v : Place ℚ, Venue live C (.laur v))

variable {U : Finset Nat.Primes}
local notation "k" => SPlace.below (K := K) (S := U) ℚ

lemma spill_local
    (a : ∀ v : SPlace ℚ U, Fold F (leftSystem i h M Q v))
    (b : ∀ w : SPlace K U, Fold F (rightSystem i h r M Q w))
    (rich : ∀ v, (Q v).Rich) (plain : Plain src m) (v : SPlace ℚ U)
    (tests : Rich G w (((Q v.val).narrowTo (Node.toLaur ..)).plain M.ab)) :
    Spill (G ⋙ F) (gatherMap (fun v => rim J (a v).faces) k
      (fun j => rimMap J ((a _).go (b j) (locArrow i h r M Q j))) v) := by
  have rr v := (rich v).narrow (Node.toLaur S _)
  let A := geographic i h r
  let c (v : SPlace ℚ U) : Fold F ((rational S).dock Q B v.val) :=
    Classical.choice ((rr _).fold F _)
  let d (v : SPlace ℚ U) : Fold F (A.dock Q M v.val) :=
    Classical.choice ((rr _).fold F _)
  let H := collect (D := D) J (highest J)
  refine spill_gather (Z := fun v => rim J (c v).faces) (W := fun v => rim J (d v).faces)
    (fun v => H.map ((c v).go (d v) (dockArrow i h r M Q v)))
    (fun v => H.map ((c v).go ((a v).narrowTo (Node.toLaur ..)) ((rational S).pick Q B v.val)))
    (fun j => H.map ((d _).go ((b j).narrowTo (Node.toLaur ..)) (A.pick Q M j.val)))
    ?_ ?_ (spill i h r M foreign (rr _) plain tests (c v) (d v))
  · exact fun j => (H.map_comp _ _).symm.trans ((congrArg _
      (pick_faces i h r M Q a b j (c _) (d _))).trans (H.map_comp _ _))
  · have := pick_faces_iso i h M Q a v (c v)
    exact H.map_isIso _

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
