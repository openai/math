module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFrac
import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerFinite


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}}


open Adic

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
/-- A p-compact group. -/
structure PCompact (p : ℕ) (X : P.RAb) : Prop where
  complete : Complete p X
  reductions (n : ℕ) : LCFinite (Red (p^n) X)

/-- A chart on a p-Banach object X. -/
structure PChart (p : ℕ) {U X : P.RAb} (i : U ⟶ X) : Prop where
  pc : PCompact p U
  hull : Frac.Hull (some p) i
  mono : Mono i

def PBan (p : ℕ) : ObjectProperty P.RAb :=
  fun X => ∃ (U : P.RAb) (i : U ⟶ X), PChart p i

variable {p : ℕ} {X Y Z : P.RAb} {f : X ⟶ Y}

namespace PCompact

lemma separated (hX : PCompact p X) : Separated p X :=
  hX.complete.separated

lemma red (hX : PCompact p X) : LCFinite (Red p X) := by
  have h := hX.reductions 1
  rw [pow_one] at h; exact h

variable [P.Saturated]

omit [P.Saturated] in
lemma iso (hX : PCompact p X) (e : X ≅ Y) : PCompact p Y :=
  ⟨hX.complete.transport e,
    fun n => (hX.reductions n).iso ((Red.functor _).mapIso e)⟩

lemma compact (hX : PCompact p X) : LCCompact X := by
  have hy : LCCompact (Hat p X) :=
    LCCompact.limit (D := tower p X) (fun n => (hX.reductions n).compact)
  have := hX.complete.isIso
  exact hy.iso (asIso (ι p X)).symm

lemma of_compact (hc : LCCompact X) (hs : Separated p X)
    (hf : ∀ n : ℕ, LCFinite (Red (p^n) X)) : PCompact p X := by
  have := hs.mono
  have : Epi (ι p X) := by
    refine hc.epi_limit (D := tower p X) (fun n => (hf n).compact.lc) _ ?_
    intro n
    change Epi (ι p X ≫ Hat.π p X n)
    rw [Hat.ι_π]
    infer_instance
  exact ⟨isIso_of_mono_of_epi _,hf⟩

lemma hat (hf : ∀ n : ℕ, LCFinite (Red (p^n) X)) : PCompact p (Hat p X) :=
  ⟨Hat.complete .., fun n => (hf n).iso (Hat.redIso ..).symm⟩

lemma of_epi (hX : PCompact p X) (f : X ⟶ Y) [Epi f]
    (hs : Separated p Y) : PCompact p Y :=
  ⟨hX.complete.of_epi hs f, fun n => (hX.reductions n).of_epi (Red.map _ f)⟩

/-- A saturated subgroup with compact source
and its quotient both remain p-compact. -/
lemma cut {g : Y ⟶ Z} (hY : PCompact p Y) (s : IsSES f g)
    (hX : LCCompact X) (ht : TF p Z) : PCompact p X ∧ PCompact p Z := by
  have := s.mono
  let e := (cokernelIsCokernel f).coconePointUniqueUpToIso s.isCokernel
  have hm (n : ℕ) : Mono (Red.map (p^n) f) :=
    mono_red_map_of_tf_cokernel f ((ht.pow n).of_mono e.hom)
  have px := of_compact hX (hY.separated.of_mono f) (fun n =>
    (hY.reductions n).of_mono (Red.map _ f))
  exact ⟨px, (hY.of_epi (cokernel.π f)
    (separated_cokernel f px.complete hY.separated hm)).iso e⟩

lemma kernel_bound (hX : PCompact p X) :
    (kernel (p • 𝟙 X)).entropy ≤ (Red p X).entropy := by
  let i := kernel.ι (p • 𝟙 X)
  have := hX.complete.isIso
  change elen (kernel (p • 𝟙 X)) ≤ elen (Red p X)
  erw [← erk_of_mono (i ≫ ι p X), erk_iSup_comp_of_isLimit (limit.isLimit (tower p X))]
  refine iSup_le ?_
  rintro ⟨n⟩
  let Y := Red (p^n) X
  change erk ((i ≫ ι p X) ≫ Hat.π p X n) ≤ _
  rw [Category.assoc, Hat.ι_π]
  let f := Adic.mk (p^n) X
  have z : (i ≫ f) ≫ (p • 𝟙 Y) = 0 := by
    rw [Category.assoc, show f ≫ (p • 𝟙 Y) = (p • 𝟙 X) ≫ f by simp [Y],
      kernel.condition_assoc, zero_comp]
  rw [← kernel.lift_ι _ _ z]
  have e : elen (kernel (p • 𝟙 Y)) = elen (Red p Y) := by
    have nf : erk (p • 𝟙 Y) ≠ ⊤ :=
      ne_top_of_le_ne_top (hX.reductions n) (erk_le_elen_source (p • 𝟙 Y))
    exact (elen_kernel _ nf).trans (elen_cokernel _ nf).symm
  exact (erk_comp_le_right _ _).trans ((erk_of_mono _).le.trans
    (e.le.trans (elen_le_of_epi (Red.map p f))))

lemma kernel_finite (hX : PCompact p X) : LCFinite (kernel (p • 𝟙 X)) :=
  ne_top_of_le_ne_top hX.red hX.kernel_bound

lemma biprod (hX : PCompact p X) (hY : PCompact p Y) : PCompact p (X ⊞ Y) where
  complete := Complete.of_isLimit (BinaryBiproduct.isBilimit X Y).isLimit (by
    rintro ⟨_ | _⟩
    · exact hX.complete
    · exact hY.complete)
  reductions n := (LCFinite.prop_biprod (hX.reductions n) (hY.reductions n)).iso
    ((Red.functor (p^n)).mapBiprod X Y).symm

omit [P.Saturated] in
lemma chart (hX : PCompact p X) (ht : TF p X) :
    PChart p (Frac.ι (some p) X) :=
  ⟨hX, Frac.hull_ι .., Frac.mono_ι (fun _ => ht.mono)⟩

end PCompact

namespace PChart

variable {i : X ⟶ Y}

lemma pban (h : PChart p i) : PBan p Y := ⟨_,_,h⟩

lemma tf (h : PChart p i) : TF p X := by
  have := h.mono
  have := (Frac.isLocal_some_iff ..).mp h.hull.loc
  exact TF.of_mono (inferInstanceAs (Mono _)) i

lemma iso (h : PChart p i) (e : Y ≅ Z) : PChart p (i ≫ e.hom) := by
  have := h.mono
  exact ⟨h.pc, h.hull.post _, inferInstance⟩

variable [P.Saturated]

lemma lc (h : PChart p i) : LC Y := by
  have := h.tf.mono
  exact (h.pc.compact.lc_frac h.pc.red).of_iso h.hull.iso.inv

lemma discrete (h : PChart p i) : LCDiscrete (cokernel i) :=
  (h.pc.compact.extend_frac (p := some p) (fun _ => h.pc.red)
    (fun _ => h.tf.mono)).2.iso
      (cokernel.mapIso _ _ (Iso.refl _) h.hull.iso (by simp))

lemma biprod {X' Y' : P.RAb} {j : X' ⟶ Y'} (h : PChart p i) (k : PChart p j) :
    PChart p (biprod.map i j) := by
  have := h.mono
  have := k.mono
  refine ⟨h.pc.biprod k.pc, ⟨fun n => ?_, ?_⟩, inferInstance⟩
  · have := h.hull.loc n
    have := k.hull.loc n
    let m := Frac.mult (some p) n
    have e : m • 𝟙 (Y ⊞ Y') = biprod.map (m • 𝟙 Y) (m • 𝟙 Y') := by
      apply biprod.hom_ext <;> simp
    rw [e]
    exact inferInstanceAs (IsIso (biprod.mapIso (asIso _) (asIso _)).hom)
  · let F := Frac.functor (C := P.RAb) (some p)
    have := h.hull.isIso
    have := k.hull.isIso
    have e : F.map (biprod.map i j) ≫ (F.mapBiprod Y Y').hom =
        (F.mapBiprod X X').hom ≫ biprod.map (F.map i) (F.map j) := by
      rw [Functor.mapBiprod_hom,Functor.mapBiprod_hom]
      apply biprod.hom_ext
      · erw [Category.assoc, biprod.lift_fst, ← F.map_comp, biprod.map_fst,
          F.map_comp, Category.assoc, biprod.map_fst,biprod.lift_fst_assoc]
      · erw [Category.assoc, biprod.lift_snd, ← F.map_comp, biprod.map_snd,
          F.map_comp, Category.assoc, biprod.map_snd,biprod.lift_snd_assoc]
    have : IsIso (F.map (biprod.map i j) ≫ (F.mapBiprod Y Y').hom) := by
      rw [e]
      have : IsIso (biprod.map (F.map i) (F.map j)) :=
        inferInstanceAs (IsIso (biprod.mapIso (asIso (F.map i)) (asIso (F.map j))).hom)
      infer_instance
    exact IsIso.of_isIso_comp_right _ (F.mapBiprod Y Y').hom

open Category Preadditive

private lemma left_iso {C : Type*} [Category* C] [Abelian C]
    {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (s : IsSES f g) (s' : IsSES f' g')
    (a : A ⟶ A') (b : B ⟶ B') (c : D ⟶ D')
    (e : a ≫ f' = f ≫ b) (e' : b ≫ g' = g ≫ c)
    [IsIso b] [Mono c] : IsIso a := by
  have := s.mono
  have := s'.mono
  refine ⟨s.lift (f' ≫ inv b) ?z, ?_, ?_⟩
  case z => rw [← cancel_mono c, assoc, ← e', assoc, IsIso.inv_hom_id_assoc, s'.zero, zero_comp]
  · rw [← cancel_mono f, assoc, s.lift_f, ← assoc, e, assoc,
      IsIso.hom_inv_id, comp_id, id_comp]
  · rw [← cancel_mono f', assoc, e, ← assoc, s.lift_f, assoc,
      IsIso.inv_hom_id, comp_id, id_comp]

attribute [local irreducible] Frac.functor

lemma cut_of_square {U V W : P.RAb} {f : U ⟶ V} {g : V ⟶ W} (s : IsSES f g)
    {f' : X ⟶ Y} {g' : Y ⟶ Z} (s' : IsSES f' g')
    (a : U ⟶ X) (b : V ⟶ Y) (c : W ⟶ Z)
    (e : a ≫ f' = f ≫ b) (e' : b ≫ g' = g ≫ c)
    (hb : PChart p b) [Mono c] (hz : LC Z) (loc : Frac.IsLocal (some p) Z)
    : PChart p a ∧ PChart p c := by
  have := s.mono
  have := s'.epi
  have := hb.mono
  have ex := (exactPair_comp_mono_iff c).mpr s.toExactPair
  have hc : LCCompact U := (hb.pc.compact.kernel hz (g ≫ c)).iso
    ((kernelIsKernel _).conePointUniqueUpToIso ex.isKernel)
  have tu : TF p Z := by
    have := (Frac.isLocal_some_iff ..).mp loc
    exact inferInstanceAs (Mono _)
  obtain ⟨pu,pw⟩ := hb.pc.cut s hc (tu.of_mono c)
  let F := Frac.functor (C := P.RAb) (some p)
  have : IsIso (F.map b) := hb.hull.isIso
  have e'' : F.map b ≫ F.map g' = F.map g ≫ F.map c := by
    rw [← F.map_comp,e',F.map_comp]
  have := epi_of_epi_fac e''.symm
  refine ⟨⟨pu,⟨?_,?_⟩,mono_of_mono_fac e⟩,⟨pw,⟨loc, isIso_of_mono_of_epi (F.map c)⟩,inferInstance⟩⟩
  · intro n
    have := hb.hull.loc n
    have := loc n
    exact left_iso s' s' _ (Frac.mult (some p) n • 𝟙 _) (Frac.mult (some p) n • 𝟙 _)
      (by simp) (by simp)
  · exact left_iso (s.map F) (s'.map F) _ (F.map b) (F.map c)
      (by rw [← F.map_comp,e,F.map_comp]) e''

lemma cut {V : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
    {b : V ⟶ Y} (hb : PChart p b)
    (hz : LC Z) (loc : Frac.IsLocal (some p) Z) :
    ∃ (U W : P.RAb) (f' : U ⟶ V) (g' : V ⟶ W)
      (a : U ⟶ X) (c : W ⟶ Z), IsSES f' g' ∧
      a ≫ f = f' ≫ b ∧ b ≫ g = g' ≫ c ∧ PChart p a ∧ PChart p c := by
  let g' := factorThruImage (b ≫ g)
  let f' := kernel.ι g'
  let c := image.ι (b ≫ g)
  have e : b ≫ g = g' ≫ c := (image.fac _).symm
  have z : (f' ≫ b) ≫ g = 0 := by
    rw [assoc, f' ≫= e, ← assoc,kernel.condition,zero_comp]
  exact ⟨_,_,f',g',s.lift _ z,c,.kernel _,s.lift_f ..,e,
    cut_of_square (.kernel _) s _ _ _ (s.lift_f ..) e hb hz loc⟩

end PChart

variable [P.Saturated]

lemma PBan.lc (h : PBan p X) : LC X := by
  obtain ⟨_,_,h⟩ := h; exact h.lc

lemma PBan.cut {g : Y ⟶ Z} (s : IsSES f g) (h : PBan p Y)
    (hz : LC Z) (loc : Frac.IsLocal (some p) Z) : PBan p X ∧ PBan p Z := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,hx,hz⟩ := h.cut s hz loc
  exact ⟨hx.pban,hz.pban⟩

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
