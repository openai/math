module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Packet.Resolution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tunnel
public import Mathlib.Algebra.Category.Grp.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Separation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BSD.SharedCat StdD
open scoped ZeroObject

namespace BSD.P4.Env.Packet

universe u v

section Towers
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]

omit [Abelian C] in
lemma tower_zero {F G H : Tunnel C D} (f : F ⟶ G) (g : G ⟶ H)
    (hz : f.base ≫ g.base = 0) : f.pip ≫ g.pip = 0 := by
  let z : F ⟶ H :=
    { base := 0
      pro := 0
      ip := 0
      pip := 0
      basePro := by constructor; intro; simp
      proIP := by constructor; intro; simp
      ipPIP := by constructor; intro; simp }
  have : f ≫ g = z := Tunnel.Hom.ext hz
  exact congrArg Tunnel.Hom.pip this

variable (t : Trial C D)

def Trial.tower : Trial (PIP C) (PIP D) where
  F := (Tunnel.std t.F).pip
  G := (Tunnel.std t.G).pip
  H := (Tunnel.std t.H).pip
  f := (Tunnel.stdHom t.f).pip
  g := (Tunnel.stdHom t.g).pip
  zero := tower_zero _ _ t.zero

omit [Abelian C] [Abelian D] in
private lemma over {F G : Tunnel C D} (f : F ⟶ G) (x : C) :
    (F.basePIP.app x).inv ≫ f.pip.app (PIP.const.obj x) =
      PIP.const.map (f.base.app x) ≫ (G.basePIP.app x).inv := by
  rw [Iso.eq_comp_inv, assoc, f.basePIP.w, Iso.inv_hom_id_assoc]

lemma Trial.of_tower {Y : CochainComplex C ℤ} {n : ℤ}
    (h : t.tower.Pass ((cm PIP.const).obj Y) n) : t.Pass Y n :=
  t.descend t.tower PIP.const PIP.const
    (Tunnel.std t.F).basePIP.iso.symm
    (Tunnel.std t.G).basePIP.iso.symm
    (Tunnel.std t.H).basePIP.iso.symm
    (over (Tunnel.stdHom t.f)) (over (Tunnel.stdHom t.g)) h

end Towers

section Lift
variable {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms B]
  (J : A ⥤ B) [J.PreservesZeroMorphisms] [J.Full] [J.Faithful]
  {X : CochainComplex B ℤ}

lemma lift_terms (P : ℤ → A → Prop) (h : ∀ n, ∃ Y, P n Y ∧ Nonempty (J.obj Y ≅ X.X n)) :
    ∃ Z, (∀ i : ℤ, P i (Z.X i)) ∧ Nonempty ((cm J).obj Z ≅ X) := by
  choose Y hy e using h
  let a (i) := (e i).some
  let d (i j) := J.preimage ((a i).hom ≫ X.d i j ≫ (a j).inv)
  let Z : CochainComplex A ℤ := {
    X := Y
    d := d
    shape := by
      intro i j h
      apply J.map_injective
      simp [d, X.shape i j h]
    d_comp_d' := by
      intros
      apply J.map_injective
      simp [d]
  }

  refine ⟨Z, hy, ⟨HomologicalComplex.Hom.isoOfComponents a ?_⟩⟩
  intro i j _
  change (a i).hom ≫ X.d i j = J.map (d i j) ≫ (a j).hom
  simp [d]

lemma lifts (h : ∀ n, J.essImage (X.X n)) : (cm J).essImage X := by
  obtain ⟨Z,_,e⟩ := lift_terms J (fun _ _ => True) (X := X) (by
    intro n
    obtain ⟨Y,e⟩ := h n
    exact ⟨Y,trivial,e⟩)
  exact ⟨Z,e⟩

omit [J.Full] in
private lemma lift_zero {Z : CochainComplex A ℤ}
    (e : (cm J).obj Z ≅ X) (i : ℤ) (h : IsZero (X.X i)) : IsZero (Z.X i) :=
  have z := h.of_iso ((eval _ _ i).mapIso e)
  (IsZero.iff_id_eq_zero _).mpr (J.map_injective (z.eq_of_src _ _))

end Lift

/-! ## Supply from envelope -/

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  (σ : ExactData E)
local notation "𝒜" => Envelope σ

def Eligible (t : Trial 𝒜 AddCommGrpCat.{max u v}) : Prop :=
  ∀ e, t.Good ((inc σ).obj e)

def Pass (X : CochainComplex (PIP 𝒜) ℤ) (n : ℤ) : Prop :=
  ∀ t : Trial 𝒜 AddCommGrpCat.{max u v}, Eligible σ t → t.tower.Pass X n

/-- Every member of E embeds (in the envelope) in a balanced one. -/
def Reach (P : E → Prop) : Prop :=
  ∀ e, ∃ d, P d ∧ ∃ i : e ⟶ d, Mono ((inc σ).map i)

variable {σ}

private lemma separate_eligible (D : 𝒜)
    (h : ∀ t : Trial 𝒜 AddCommGrpCat.{max u v}, Eligible σ t → Mono (t.f.app D)) :
    ∃ (e : E) (k : D ⟶ (inc σ).obj e), Mono k := by
  apply separate σ _ (inc_effaces σ) (inc_mapsSES σ)
  intro F G _ _ _ _ _ _ f hf
  obtain ⟨H, g, _, _, _, hz, ht⟩ := completeTest σ f hf
  exact h (.mk F G H f g hz) ht

namespace Reach
variable {P : E → Prop} (r : Reach σ P)

private def supply (r : Reach σ P) : Supply 𝒜 AddCommGrpCat.{max u v} where
  bal X := ∃ e, P e ∧ Nonempty ((inc σ).obj e ≅ X)
  goodZero ht _ z := (ht 0).iso (((inc σ).map_isZero (isZero_zero _)).iso z)
  iso i := by
    rintro ⟨e,he,⟨j⟩⟩
    exact ⟨e,he,⟨j ≪≫ i.symm⟩⟩
  useTest := Eligible σ
  good ht := by
    rintro _ ⟨e,_,⟨i⟩⟩
    exact (ht e).iso i
  find {D Y} i _ h := by
    obtain ⟨e,k,_⟩ := separate_eligible D h
    -- Extend k after inflation.
    obtain ⟨e',a,ha,g,hg⟩ := inc_effaces σ i k
    have := (inc_mapsSES σ).mono ha
    -- Finally embed in balanced one.
    obtain ⟨d,hd,j,_⟩ := r e'
    refine ⟨_, ⟨d,hd,⟨Iso.refl _⟩⟩, g ≫ (inc σ).map j, ?_⟩
    rw [← assoc, ← hg]
    infer_instance

private lemma tests {X : CochainComplex (PIP 𝒜) ℤ} {n : ℤ}
    (hc : ∀ i ≤ n, PIP.const.essImage (X.homology i))
    (hp : Pass σ X n) : Tests r.supply PIP.const X n where
  coh := hc
  pass hx t ht := t.of_tower ((t.tower.pass_iff hx).mpr (hp t ht))

end Reach

theorem exists_packet {X : CochainComplex (PIP 𝒜) ℤ} {b n : ℤ}
    (hb : X.IsGE b) (hn : b-1 ≤ n)
    (hc : ∀ i ≤ n, PIP.const.essImage (X.homology i)) (hp : Pass σ X n)
    {P : E → Prop} (r : Reach σ P) :
    ∃ K : CochainComplex E ℤ, Cut P b n K ∧
      ∃ x : locD.obj (X.truncLE n) ⟶
          locD.obj ((cm PIP.const).obj ((cm (inc σ)).obj K)),
        Accurate n x := by
  obtain ⟨J,hj,x,hx⟩ := packet (r.tests hc hp) pipFF hb hn
  -- Return to E.
  obtain ⟨K,hk,⟨e⟩⟩ := lift_terms (inc σ) (fun i y => b ≤ i → i ≤ n → P y) (X := J)
    (by
      intro i
      by_cases hi : b ≤ i ∧ i ≤ n
      · obtain ⟨y,hy,j⟩ := hj.terms i hi.1 hi.2
        exact ⟨y,fun _ _ => hy,j⟩
      exact ⟨0,fun _ _ => by omega,
        ⟨((inc σ).map_isZero (isZero_zero _)).iso (hj.out i hi)⟩⟩)
  exact ⟨K,⟨hk,fun i hi => lift_zero _ e i (hj.lo i hi),
      fun i hi => lift_zero _ e i (hj.hi i hi)⟩,
    _, hx.comp (Through.of_iso (locD.map ((cm PIP.const).map e.inv))).accurate⟩

/-! ## Arbitrarily high -/
/-- Matrix terms are injective even with two pro-levels. -/
theorem injective_propro (e : E) :
    Injective (Pro.const.obj (Pro.const.obj ((free E).obj e))) where
  factors g f _ := by
    let U := (free E ⋙ Pro.const) ⋙ Pro.const
    obtain ⟨e', i, hi, h, hh⟩ := (inc_effaces (empty E)).pro.pro f g
    have : IsIso i := hi
    change _ ⟶ U.obj e at g
    change _ ⟶ U.obj _ at h
    change g ≫ U.map i = f ≫ h at hh
    change ∃ k : _ ⟶ U.obj e, f ≫ k = g
    exact ⟨h ≫ inv (U.map i), by rw [← Category.assoc, ← hh, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]⟩

section Change

variable {A B D D' : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* D] [Abelian D] [Category* D'] [Abelian D']
  {s : Supply A B} {U : A ⥤ D} {U' : A ⥤ D'} [U.Additive] [U'.Additive]
  {X : CochainComplex D ℤ} {X' : CochainComplex D' ℤ}
  {F : D ⥤ D'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.Full] [F.Faithful]
  (k : U ⋙ F ≅ U') (e : (cm F).obj X ≅ X')

include k e in
private lemma tests_pull {n : ℤ} (h : Tests s U' X' n) : Tests s U X n where
  coh i hi := by
    obtain ⟨Y,⟨d⟩⟩ := h.coh i hi
    exact ⟨Y,⟨F.preimageIso ((k.app Y) ≪≫ d ≪≫
      ((homologyFunctor _ _ i).mapIso e).symm ≪≫ X.mapHomologyIso F i)⟩⟩
  pass {Y} _ hx :=
    have d : (cm F).obj ((cm U).obj Y) ≅ (cm U').obj Y :=
      (NatIso.mapHomologicalComplex k _).app Y
    h.pass <| (Through.of_iso (locD.map d.inv)).comp <|
      (hx.pushed F).comp (Through.of_iso (locD.map e.hom))

include k in
private lemma higher
    [U.Full] [U.Faithful] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (inj : ∀ ⦃Z⦄, s.bal Z → Injective (U.obj Z))
    (hr : BddFF U) (hb : X'.IsGE 0)
    (hX : ∀ i, F.essImage (X'.X i))
    (h : ∀ n, Tests s U' X' n) :
    ∃ K : CochainComplex D' ℤ, (∀ i, 0 ≤ i → ∃ Z, s.bal Z ∧ Nonempty (U'.obj Z ≅ K.X i)) ∧
      (∀ i, i < 0 → IsZero (K.X i)) ∧ ∃ f : X' ⟶ K, QuasiIso f := by
  obtain ⟨Y,⟨e⟩⟩ := lifts F hX
  have hz := Blank.pull F ((Through.of_iso (locD.map e.hom)).blank.mpr (ge_blank hb))
  have hb' : CochainComplex.IsGE Y 0 := (isGE_iff ..).mpr fun i hi =>
    (exactAt_iff_isZero_homology ..).mpr (hz i (by omega))
  obtain ⟨J,hj,hz,f,_⟩ := resolution inj hr hb' (fun n => tests_pull k e (h n))
  refine ⟨(cm F).obj J, ?_, fun i hi => F.map_isZero (hz i hi),
    e.inv ≫ (cm F).map f, by infer_instance⟩
  intro i hi
  obtain ⟨Z,hz,⟨a⟩⟩ := hj i hi
  exact ⟨Z,hz,⟨(k.app Z).symm ≪≫ F.mapIso a⟩⟩

end Change

section Free

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Free envelope. Take X with terms in the image of Pro Pro (PP).
Injectivity for the extension and gluing steps is in PP, not PIP.
So build the resolution there.

`J` selects the allowed terms. -/
theorem free_resolution {X : CochainComplex (PIP (FreeAb E)) ℤ}
    (hb : X.IsGE 0) (hX : ∀ i, (Pro.map Ind.yoneda).essImage (X.X i))
    (hc : ∀ i, PIP.const.essImage (X.homology i))
    (hp : ∀ n, Pass (empty E) X n)
    {A : Type*} [Category* A] [HasZeroMorphisms A]
    [HasZeroObject A]
    (J : A ⥤ E) [J.PreservesZeroMorphisms] [J.Full] [J.Faithful]
    (r : Reach (empty E) J.essImage) :
    ∃ K : CochainComplex A ℤ, (∀ i, i < 0 → IsZero (K.X i)) ∧
      ∃ f : X ⟶ (cm PIP.const).obj ((cm (free E)).obj ((cm J).obj K)),
        QuasiIso f := by
  let U := Pro.const (C := FreeAb E) ⋙ Pro.const
  let k : U ⋙ Pro.map Ind.yoneda ≅ PIP.const :=
    Functor.isoWhiskerLeft Pro.const (Pro.constCompMapIso Ind.yoneda)
  have inj : ∀ ⦃Z⦄, r.supply.bal Z → Injective (U.obj Z) := by
    rintro Z ⟨e,_,⟨d⟩⟩
    exact Injective.of_iso (U.mapIso d) (injective_propro e)
  obtain ⟨K,hk,hz,f,_⟩ := higher k inj (proFF.comp proFF) hb hX
    (fun n => r.tests (fun i _ => hc i) (hp n))
  obtain ⟨L,⟨d⟩⟩ := lifts (J ⋙ free E ⋙ PIP.const) (X := K) (by
    intro i
    obtain hi|hi := lt_or_ge i 0
    · exact ⟨0,⟨((J ⋙ free E ⋙ PIP.const).map_isZero (isZero_zero _)).iso (hz i hi)⟩⟩
    obtain ⟨_,⟨_,⟨a,⟨w⟩⟩,⟨v⟩⟩,⟨t⟩⟩ := hk i hi
    exact ⟨a,⟨PIP.const.mapIso ((free E).mapIso w ≪≫ v) ≪≫ t⟩⟩)
  have qi : QuasiIso (f ≫ d.inv) := by infer_instance
  exact ⟨L,fun i hi => lift_zero _ d i (hz i hi),f ≫ d.inv,qi⟩

end Free

end BSD.P4.Env.Packet

end OAI.NumberTheory.BirchSwinnertonDyer
