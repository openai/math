module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsComponent
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheafify
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ViewGeometry

/-!
# Clock components by sheafification
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Sites CategoryTheory Opposite

namespace MakeComponent

variable {k : Type} [Field k]

section
variable {A : Type} [CommRing A] {x y : Clock A}

lemma locus_le (h : x.Transfers y) (p : ℕ) :
    PrimeSpectrum.basicOpen (y.r p) ≤ PrimeSpectrum.basicOpen (x.r p) := by
  obtain ⟨a, b, _, hb, _⟩ := h.dvd p
  rw [PrimeSpectrum.basicOpen_le_basicOpen_iff]
  exact ⟨a, Ideal.mem_span_singleton.mpr ⟨b, hb⟩⟩

lemma locus_eq (h : x.Path y) (p : ℕ) :
    PrimeSpectrum.basicOpen (x.r p) = PrimeSpectrum.basicOpen (y.r p) := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (le_antisymm (locus_le e.2 p) (locus_le e.1 p))

lemma select_transfer (h : x.Transfers y) (e : ℕ ↪ ℕ) : (x.select e).Transfers (y.select e) where
  dvd p := h.dvd (e p)
  detects hpq := h.detects (e.injective.ne hpq)

lemma select_path (h : x.Path y) (e : ℕ ↪ ℕ) : (x.select e).Path (y.select e) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨select_transfer h.1 _, select_transfer h.2 _⟩

end

abbrev D (k : Type) [Field k] := terminal k

variable {X Y : (D k).Test}

def rel (X : (D k).Test) : Setoid (Clock X.base.unop) where
  r := Clock.Path
  iseqv := ⟨fun _ => .refl, Clock.Path.symm, Relation.ReflTransGen.trans⟩

abbrev Cells (X : (D k).Test) := ULift.{1} (Quotient (rel X))

def mk (X : (D k).Test) (x : Clock X.base.unop) : Cells X :=
  ⟨Quotient.mk _ x⟩

lemma onto (X : (D k).Test) : Function.Surjective (mk X) :=
  ULift.up_surjective.comp Quotient.mk_surjective

lemma equal (x y : Clock X.base.unop) : mk X x = mk X y ↔ x.Path y := by
  rw [mk, mk, ULift.up.injEq, Quotient.eq]
  rfl

def eliminate {B : Sort*} (f : Clock X.base.unop → B)
    (h : ∀ x y, x.Path y → f x = f y) (c : Cells X) : B :=
  Quotient.lift f h c.down

abbrev pull (f : Y ⟶ X) (x : Clock X.base.unop) : Clock Y.base.unop :=
  x.map (baseMap f).unop.hom.toRingHom

def down (f : Y ⟶ X) : Cells X → Cells Y :=
  eliminate (fun x => mk Y (pull f x)) (fun _ _ h => (equal ..).mpr (h.map _))

variable (k)

def raw : (D k).Psh where
  obj X := Cells X.unop
  map f := ↾(down f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := onto X.unop c
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := onto _ c
    rfl

def select (e : ℕ ↪ ℕ) : raw k ⟶ raw k where
  app X := ↾(eliminate (X := X.unop) (fun x => mk X.unop (x.select e))
    (fun _ _ h => (equal ..).mpr (select_path h e)))
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := onto X.unop c
    rfl

abbrev opens : (D k).Psh := (D k).pullBase (opensBase k) ⋙ uliftFunctor

lemma sheaf : Presheaf.IsSheaf (D k).J (opens k) :=
  GrothendieckTopology.HasSheafCompose.isSheaf _ (D k).isSheaf_opens

def locus (p : ℕ) : raw k ⟶ opens k where
  app X := ↾(eliminate (X := X.unop) (fun x => ⟨PrimeSpectrum.basicOpen (x.r p)⟩)
    (fun _ _ h => congrArg ULift.up (locus_eq h p)))
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro c
    obtain ⟨x, rfl⟩ := onto X.unop c
    exact congrArg ULift.up (PrimeSpectrum.comap_basicOpen
      (baseMap f.unop).unop.hom.toRingHom _).symm

abbrev sheafRaw := sheafify (D k).J (raw k)

def branch (e : ℕ ↪ ℕ) : sheafRaw k ⟶ sheafRaw k :=
  sheafifyMap _ (select k e)

def view (p : ℕ) : sheafRaw k ⟶ opens k :=
  sheafifyLift _ (locus k p) (sheaf k)

lemma view_branch (e : ℕ ↪ ℕ) (p : ℕ) : branch k e ≫ view k p = view k (e p) := by
  apply ext_ηsec (sheaf k)
  intro X c
  obtain ⟨x, rfl⟩ := onto X c
  change asec (view k p) X (asec (branch k e) X _) = _
  erw [branch, sheafifyMap_ηsec, view, sheafifyLift_ηsec, view, sheafifyLift_ηsec]
  rfl

abbrev test (R : CommAlgCat.{0} k) := terminalTest (op R)

def candidate : ComponentData k where
  F := {
    obj R := SAt (sheafRaw k) (test k R)
    map f := (sheafRaw k).map (terminalArrow f.op).op
    map_id _ := (sheafRaw k).map_id _
    map_comp f g := (sheafRaw k).map_comp (terminalArrow f.op).op (terminalArrow g.op).op }
  send {R} x := ηsec (raw k) _ (mk (test k R) x)
  natural f _ := rsec_ηsec (terminalArrow f.op) _
  locus c p := (asec (view k p) _ c).down
  select e c := asec (branch k e) _ c

lemma good : (candidate k).Good where
  locus {R} x n :=
    congrArg ULift.down (sheafifyLift_ηsec (locus k n) (sheaf k) (mk (test k R) x))
  locus_map f c n :=
    congrArg ULift.down (rsec_asec (view k n) (terminalArrow f.op) c).symm
  select {R} x e := sheafifyMap_ηsec (select k e) (mk (test k R) x)
  select_map f c e := (rsec_asec (branch k e) (terminalArrow f.op) c).symm
  locus_select {R} c e n :=
    congrArg ULift.down (congrArg (fun t => asec t (test k R) c) (view_branch k e n))
  sheaf D _ := D.toTerminal.isSheaf (sheafy (raw k))
  equal {R} x y := by
    change ηsec (raw k) _ (mk (test k R) x) = ηsec (raw k) _ (mk (test k R) y) ↔ _
    erw [ηsec_eq_iff]
    constructor
    · intro h
      refine h.mono fun Y f h => (equal (pull f x) (pull f y)).mp h
    · intro h
      refine h.mono fun Y f h => (equal (pull f x) (pull f y)).mpr h
  hits {R} c := by
    refine (locally_ηsec (F := raw k) (X := test k R) c).mono ?_
    rintro Y f ⟨d, h⟩
    obtain ⟨x, rfl⟩ := onto Y d
    exact ⟨x, h⟩

end MakeComponent

public theorem haveComponent (k : Type) [Field k] : HaveComponent k :=
  ⟨_, MakeComponent.good k⟩
