module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Banner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface

/-!
# Table layers on banners and periodic replacement

A `Dial` for our scene gives finite map modules and quotient for the
entire diagram. For the two-element dial, we also build the exact
periodic replacement to use for removing the tails at real places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay


open BSD.Common

variable {J : Type*} [Category* J] {F : Scene J} {R : Type} [CommRing R]
  {S : Finset Nat.Primes}

abbrev Short (F : Scene J) (R : Type) [CommRing R] (S : Finset Nat.Primes) :=
  Banner F R (some S)

lemma strict {s : Option (Finset Nat.Primes)} {M N T : Banner F R s}
    (u : M ⟶ N) (v : N ⟶ T)
    (h : ∀ i, CRep.StrictSES (u.app i) (v.app i)) :
    IsSES ((F.C R s).F.map u) ((F.C R s).F.map v) :=
  .of_f (fun n ↦ .of_app (fun i ↦ (h i).cochains.f n))


/-- Change to finite table coefficients. -/
structure Dial (F : Scene J) where
  D : J → Type
  [group (i) : Group (D i)]
  [top (i) : TopologicalSpace (D i)]
  [disc (i) : DiscreteTopology (D i)]
  [fin (i) : Finite (D i)]
  χ (i) : F.grp i →ₜ* D i
  α {i j} (f : i ⟶ j) : D j →* D i
  sq {i j} (f : i ⟶ j) (g) : α f (χ j g) = χ i (F.φ f g)
  one (i x) : α (𝟙 i) x = x
  mul {i j k} (f : i ⟶ j) (g : j ⟶ k) (x) : α (f ≫ g) x = α f (α g x)


namespace Dial

attribute [instance] group top disc fin
variable (d : Dial F)

def b (M : Short F R S) : Short F R S where
  obj i := (M.obj i).table (d.χ i)
  map {i j} f := (M.map f).tableMap ((d.χ i).comp (F.φ f)) (d.χ j) (d.α f) (d.sq f)
  map_id i x := funext fun t ↦ by
    change M.map (𝟙 i) (x (d.α _ t)) = _
    rw [d.one, M.map_id]
  map_comp f g x := funext fun t ↦ by
    change M.map (f ≫ g) (x (d.α _ t)) = _
    rw [d.mul, M.map_comp]
    rfl
  good' _ h i := by
    cases h
    exact ⟨inferInstance, CRep.admissible_table _ _ (M.adm i)⟩


def q (M : Short F R S) : Short F R S where
  obj i := (M.obj i).tableQ (d.χ i)
  map {i j} f := (M.map f).tableQMap ((d.χ i).comp (F.φ f)) (d.χ j) (d.α f) (d.sq f)
  map_id i x := Subtype.ext <| funext fun t ↦ by
    change M.map (𝟙 i) (x.1 (d.α _ t)) = _
    rw [d.one, M.map_id]
  map_comp f g x := Subtype.ext <| funext fun t ↦ by
    change M.map (f ≫ g) (x.1 (d.α _ t)) = _
    rw [d.mul, M.map_comp]
    rfl
  good' _ h i := by
    cases h
    exact ⟨inferInstance, CRep.admissible_tableQ _ _ (M.adm i)⟩

variable (R S)

def B : Short F R S ⥤ Short F R S where
  obj := d.b
  map u := ⟨fun i ↦ (u.app i).table (d.χ i), fun _ _ f _ ↦ funext fun _ ↦ u.comm f _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def Q : Short F R S ⥤ Short F R S where
  obj := d.q
  map u := ⟨fun i ↦ (u.app i).tableQ (d.χ i), fun _ _ f _ ↦
    Subtype.ext <| funext fun _ ↦ u.comm f _⟩
  map_id _ := rfl
  map_comp _ _ := rfl


instance : (d.B R S).Additive := ⟨by intros; rfl⟩
instance : (d.Q R S).Additive := ⟨by intros; rfl⟩

def η : 𝟭 (Short F R S) ⟶ d.B R S where
  app M := ⟨fun i ↦ (M.obj i).tableUnit (d.χ i), fun _ _ _ _ ↦ rfl⟩
  naturality _ _ _ := rfl

def π : d.B R S ⟶ d.Q R S where
  app M := ⟨fun i ↦ (M.obj i).tableπ (d.χ i), fun i j f x ↦ congrArg (fun u ↦ u.hom x)
    (CRep.tableπ_map ((d.χ i).comp (F.φ f)) (d.χ j) (M.map f) (d.α f) (d.sq f)).symm⟩
  naturality _ _ u := Banner.ext fun i ↦
    (CRep.tableπ_map (d.χ i) (d.χ i) (u.app i) (.id _) (fun _ ↦ rfl)).symm

def layer : Layer (Short F R S) where
  B := d.B R S
  Q := d.Q R S
  addB := inferInstance
  addQ := inferInstance
  η := d.η R S
  π := d.π R S
  zero M := Banner.ext fun i ↦ ((M.obj i).tableSES (d.χ i)).zero


lemma good : (F.C R (some S)).Good (d.layer R S) :=
  fun M ↦ strict _ _ (fun i ↦ (M.obj i).tableSES (d.χ i))

lemma quiet (j : J) : (d.layer R S).Holds (Quiet j) := by
  intro M h
  change Subsingleton (M.obj j) at h
  exact ⟨inferInstanceAs (Subsingleton ((M.obj j).table (d.χ j))),
    inferInstanceAs (Subsingleton ((M.obj j).tableQ (d.χ j)))⟩

end Dial


/-! A general exact periodic resolution. -/

structure Duo (E : Type*) [Category* E] [Preadditive E] extends Layer E where
  σ : Q ⟶ B
  ε : B ⟶ 𝟭 E
  zero' (M : E) : σ.app M ≫ ε.app M = 0

namespace Duo
variable {E : Type*} [Category* E] [Preadditive E] (d : Duo E)

def δ (i : ℕ) : d.B ⟶ d.B :=
  if i % 2 = 0 then d.π ≫ d.σ else d.ε ≫ d.η

lemma pair (i : ℕ) :
    d.δ i = d.π ≫ d.σ ∧ d.δ (i+1) = d.ε ≫ d.η ∨
    d.δ i = d.ε ≫ d.η ∧ d.δ (i+1) = d.π ≫ d.σ := by
  unfold δ
  split_ifs <;> first | omega | simp

lemma sq (M : E) (i : ℕ) : (d.δ i).app M ≫ (d.δ (i+1)).app M = 0 := by
  rcases d.pair i with ⟨h,k⟩|⟨h,k⟩ <;>
    rw [h,k,NatTrans.comp_app,NatTrans.comp_app,Category.assoc]
  · rw [← Category.assoc (d.σ.app _), d.zero', zero_comp, comp_zero]
  · rw [← Category.assoc (d.η.app _), d.zero, zero_comp, comp_zero]

variable [HasZeroObject E]

abbrev obj (M : E) : CochainComplex E ℤ :=
  Nonneg.complex (fun _ ↦ d.B.obj M) (fun i ↦ (d.δ i).app M) (d.sq M)


lemma neg (M : E) {i : ℤ} (h : i < 0) : IsZero ((d.obj M).X i) := Nonneg.isZero_neg (h := d.sq M) h

lemma obj_d (M : E) (i : ℕ) :
    (d.obj M).d i ↑(i+1) = (d.δ i).app M := Nonneg.d (h := d.sq M) ..

def map {M N : E} (f : M ⟶ N) : d.obj M ⟶ d.obj N :=
  Nonneg.mkHom (d.neg M) (fun _ ↦ d.B.map f) (by
    intro i
    rw [d.obj_d, d.obj_d]
    exact (d.δ i).naturality f)

def engine : Engine E E where
  F := {
    obj := d.obj
    map := d.map
    map_id M := Nonneg.hom_ext (d.neg M) (fun _ ↦ d.B.map_id M)
    map_comp f g := Nonneg.hom_ext (d.neg _) (fun _ ↦ d.B.map_comp f g)
  }
  add := ⟨fun {_ _ f g} ↦ Nonneg.hom_ext (d.neg _) (fun _ ↦ d.B.map_add (f := f) (g := g))⟩
  ge M := (isStrictlyGE_iff _ _).mpr (fun _ ↦ d.neg M)

lemma obj_d_zero (M : E) :
    (d.obj M).d 0 1 = d.π.app M ≫ d.σ.app M := d.obj_d M 0

def aug : Aug d.engine where
  ι := d.η
  zero M := by
    change d.η.app M ≫ (d.obj M).d 0 1 = 0
    rw [obj_d_zero, ← Category.assoc, d.zero, zero_comp]


lemma resolved {D : Type*} [Category* D] [Abelian D] (C : Engine E D) (M : E)
    (h : IsSES (C.F.map (d.η.app M)) (C.F.map (d.π.app M)))
    (g : IsSES (C.F.map (d.σ.app M)) (C.F.map (d.ε.app M))) :
    C.Resolved d.aug M := by
  have := h.mono
  have := h.epi
  have := g.mono
  have := g.epi
  refine ⟨h.mono, ?_, ?_⟩
  · change ExactPair (C.F.map (d.η.app M)) (C.F.map ((d.obj M).d 0 1))
    rw [d.obj_d_zero, C.F.map_comp, exactPair_comp_mono_iff]
    exact h.toExactPair
  intro i hi
  lift i to ℕ using hi
  change ExactPair (C.F.map ((d.obj M).d i ↑(i+1)))
    (C.F.map ((d.obj M).d ↑(i+1) ↑(i+1+1)))
  rw [d.obj_d, d.obj_d]
  rcases d.pair i with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b,NatTrans.comp_app,NatTrans.comp_app,C.F.map_comp,C.F.map_comp,
        exactPair_epi_comp_iff, exactPair_comp_mono_iff]
  · exact g.toExactPair
  · exact h.toExactPair

end Duo


/-- Two-element character used for a periodic resolution. -/
structure Key (F : Scene J) where
  D : Type
  [group : Group D]
  [top : TopologicalSpace D]
  [disc : DiscreteTopology D]
  [fin : Finite D]
  a : D
  double : CRep.Double a
  χ (i : J) : F.grp i →ₜ* D
  sq {i j} (f : i ⟶ j) (g) : χ j g = χ i (F.φ f g)

namespace Key

attribute [instance] group top disc fin
variable (k : Key F)

abbrev dial : Dial F where
  D _ := k.D
  χ := k.χ
  α _ := .id _
  sq := k.sq
  one _ _ := rfl
  mul _ _ _ := rfl

variable (R S)

def σ : k.dial.Q R S ⟶ k.dial.B R S where
  app M := ⟨fun i ↦ (M.obj i).tableDiff (k.χ i) k.a, fun _ _ f x ↦
    funext fun t ↦ ((M.map f).hom.map_sub (x.1 t) (x.1 (k.a * t))).symm⟩
  naturality _ _ u := Banner.ext fun i ↦ (CRep.tableDiff_map _ (u.app i) _).symm


def ε : k.dial.B R S ⟶ 𝟭 (Short F R S) where
  app M := ⟨fun i ↦ (M.obj i).tableSum (k.χ i) k.double, fun _ _ f x ↦
    ((M.map f).hom.map_add (x 1) (x k.a)).symm⟩
  naturality _ _ u := Banner.ext fun i ↦ (CRep.tableSum_map _ k.double (u.app i)).symm

def duo : Duo (Short F R S) where
  toLayer := k.dial.layer R S
  σ := k.σ R S
  ε := k.ε R S
  zero' M := Banner.ext fun i ↦ ((M.obj i).tablePeriodSES (k.χ i) k.double).zero

/-- Periodic coefficient replacement: table in nonnegative degrees,
differentials alternately difference and sum. -/
def period : Engine (Short F R S) (Short F R S) :=
  (k.duo R S).engine

def aug : Aug (k.period R S) := (k.duo R S).aug

lemma resolved (M : Short F R S) : (F.C R (some S)).Resolved (k.aug R S) M :=
  (k.duo R S).resolved _ _ (k.dial.good R S M)
    (strict _ _ (fun i ↦ (M.obj i).tablePeriodSES (k.χ i) k.double))

lemma quiet (j : J) : (k.period R S).Holds (Quiet j) (Quiet j) := by
  intro M h n
  rcases lt_or_ge n 0 with hn|hn
  · exact quiet_of_isZero ((k.period R S).geX M n hn) _
  · lift n to ℕ using hn
    exact (k.dial.quiet R S j M h).1


lemma period_cases (M : Short F R S) (n : ℤ) :
    IsZero (((k.period R S).F.obj M).X n) ∨
    ((k.period R S).F.obj M).X n = k.dial.b M := by
  rcases lt_or_ge n 0 with hn|hn
  · exact .inl ((k.period R S).geX M n hn)
  · lift n to ℕ using hn; exact .inr rfl

variable {R S}

abbrev reindex {I : Type*} [Category* I] (p : I ⥤ J) :
    Key (F.reindex p) where
  D := k.D
  a := k.a
  double := k.double
  χ i := k.χ (p.obj i)
  sq f := k.sq (p.map f)

end Key


/-- Level choices/refinements along the diagram. -/
structure Tuner (F : Scene J) where
  N (j : J) : OpenNormalSubgroup (F.grp j)
  le {i j} (f : i ⟶ j) {g : F.grp j} (h : g ∈ N j) : F.φ f g ∈ N i

namespace Tuner

instance : Preorder (Tuner F) := Preorder.lift N

instance : Nonempty (Tuner F) :=
  ⟨⟨(fun _ ↦ ⟨⊤, show (⊤ : Subgroup _).Normal by infer_instance⟩), fun _ _ _ ↦ trivial⟩⟩

instance : IsCodirectedOrder (Tuner F) := ⟨fun x y ↦
  ⟨⟨fun j ↦ x.N j ⊓ y.N j, fun f _ h ↦ ⟨x.le f h.1, y.le f h.2⟩⟩,
    (fun _ ↦ inf_le_left), (fun _ ↦ inf_le_right)⟩⟩


open Filter

section meet
variable [FinitePast J] (N : ∀ j, OpenNormalSubgroup (F.grp j))

def meet (j : J) : OpenNormalSubgroup (F.grp j) where
  toSubgroup := ⨅ i : Above j, ((N i.1).pull (F.φ i.2.some)).toSubgroup
  isOpen' := by
    change IsOpen (↑(⨅ i : Above j, _ : Subgroup (F.grp j)) : Set (F.grp j))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite (fun _ ↦ OpenSubgroup.isOpen' _)
  isNormal' := Subgroup.normal_iInf_normal (fun _ ↦ inferInstance)

lemma mem_meet (j : J) (g : F.grp j) :
    g ∈ meet N j ↔ ∀ (i : J) (f : i ⟶ j), F.φ f g ∈ N i := by
  constructor
  · intro h i f
    let v : Above j := ⟨i, ⟨f⟩⟩
    rw [F.thin f v.2.some]
    exact Subgroup.mem_iInf.mp h v
  · intro h
    exact Subgroup.mem_iInf.mpr (fun _ ↦ h _ _)


lemma exists_le : ∃ t : Tuner F, ∀ j, t.N j ≤ N j := by
  refine ⟨⟨meet N, ?_⟩, ?_⟩
  · intro i j f g h
    refine (mem_meet ..).mpr (fun k u ↦ ?_)
    have w := (mem_meet ..).mp h k (u ≫ f)
    rw [F.comp] at w
    exact w
  intro j g h
  have w := (mem_meet ..).mp h j (𝟙 _)
  rw [F.id] at w
  exact w

end meet

lemma eventually_all_levels [FinitePast J] {P : ∀ j, OpenNormalSubgroup (F.grp j) → Prop}
    (h : ∀ j, ∀ᶠ n in atBot, P j n) :
    ∀ᶠ t : Tuner F in atBot, ∀ j, P j (t.N j) := by
  choose N hN using fun j ↦ eventually_atBot.mp (h j)
  obtain ⟨s,hs⟩ := exists_le N
  exact eventually_atBot.mpr ⟨s, fun t ht j ↦ hN j _ ((ht j).trans (hs j))⟩

variable (t : Tuner F)


abbrev dial : Dial F where
  D j := F.grp j ⧸ (t.N j).toSubgroup
  χ j := (t.N j).quotient
  α f := QuotientGroup.map _ _ (F.φ f).toMonoidHom (fun _ h ↦ t.le f h)
  sq _ _ := rfl
  one i x := by
    obtain ⟨x,rfl⟩ := (t.N i).quotient_surjective x
    change (t.N i).quotient (F.φ (𝟙 i) x) = _
    rw [F.id]
    rfl
  mul {i j k} f g x := by
    obtain ⟨x,rfl⟩ := (t.N k).quotient_surjective x
    change (t.N i).quotient (F.φ (f ≫ g) x) = _
    rw [F.comp]
    rfl

variable (R S)

def layer : Layer (Short F R S) := t.dial.layer R S

lemma good : (F.C R (some S)).Good (t.layer R S) := t.dial.good R S

lemma quiet (j : J) : (t.layer R S).Holds (Quiet j) := t.dial.quiet R S j

end Tuner
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
