module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Realization of a wide system: core objects

Over an abelian category with small limits and colimits we construct
`Band.J` (local tail), `Band.L` (Laurent object), `Wide.M` (meromorphic)
and `Wide.Y` (principal parts modulo global), the last two with
respect to a set of places.

Later API will assume AB5 and repleteness (lifting along epic towers);
we don't need these for the definitions.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.SharedCat
namespace BSD.P4.Wide

variable {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfSize.{0,0} C]

namespace Band

variable (X : Band C)

/-- Bands starting at depth d. -/
@[expose] def jetSystem (d : ℝ) : ℝᵒᵖ ⥤ C where
  obj i := X.B d i.unop
  map f := X.tr le_rfl (leOfHom f.unop)
  map_id _ := X.tr_refl ..
  map_comp _ _ := (X.tr_tr ..).symm

/-- Complete local tail at depth d. -/
def J (d : ℝ) : C := limit (X.jetSystem d)

def jetπ (d e : ℝ) : X.J d ⟶ X.B d e :=
  limit.π (X.jetSystem d) (op e)

@[reassoc (attr := simp)] lemma jetπ_tr (d : ℝ) {e e' : ℝ} (h : e' ≤ e) :
    X.jetπ d e ≫ X.tr le_rfl h = X.jetπ d e' :=
  limit.w (X.jetSystem d) (homOfLE h).op

lemma jet_ext {Z : C} {d : ℝ} {f g : Z ⟶ X.J d}
    (h : ∀ e, f ≫ X.jetπ d e = g ≫ X.jetπ d e) : f = g :=
  limit.hom_ext (F := X.jetSystem d) (fun i => h i.unop)

@[expose] def jetTowerCone (d : ℝ) : Cone (X.jetSystem d) where
  pt := X.J d
  π := {
    app i := X.jetπ d i.unop
    naturality _ _ α :=
      (Category.id_comp _).trans (X.jetπ_tr d (leOfHom α.unop)).symm
  }

def jetIsLimit (d : ℝ) : IsLimit (X.jetTowerCone d) := limit.isLimit (X.jetSystem d)

private def jetCone {d : ℝ} {Z : C} (f : ∀ e, Z ⟶ X.B d e)
    (h : ∀ {i j} (hij : i ≤ j), f j ≫ X.tr le_rfl hij = f i) : Cone (X.jetSystem d) where
  pt := Z
  π := {
    app i := f i.unop
    naturality _ _ α := (Category.id_comp _).trans (h (leOfHom α.unop)).symm
  }

def jetLift {d : ℝ} {Z : C} (f : ∀ e, Z ⟶ X.B d e)
    (h : ∀ {i j} (hij : i ≤ j), f j ≫ X.tr le_rfl hij = f i) : Z ⟶ X.J d :=
  limit.lift _ (X.jetCone f h)

@[reassoc (attr := simp)] lemma jetLift_π {d : ℝ} {Z : C} (f : ∀ e, Z ⟶ X.B d e)
    (h : ∀ {i j} (hij : i ≤ j), f j ≫ X.tr le_rfl hij = f i) (e : ℝ) :
    X.jetLift f (@h) ≫ X.jetπ d e = f e :=
  limit.lift_π (X.jetCone f h) (op e)

def jetInc {d d' : ℝ} (h : d' ≤ d) : X.J d ⟶ X.J d' :=
  X.jetLift (fun e => X.jetπ d e ≫ X.tr h le_rfl) (by
    intro i j hij
    rw [← X.jetπ_tr d hij]
    simp only [Category.assoc, BandData.tr_tr])

@[reassoc (attr := simp)] lemma jetInc_π {d d' : ℝ} (h : d' ≤ d) (e : ℝ) :
    X.jetInc h ≫ X.jetπ d' e = X.jetπ d e ≫ X.tr h le_rfl := by simp only [jetInc, jetLift_π]

@[simp] lemma jetInc_refl (d : ℝ) : X.jetInc (le_refl d) = 𝟙 _ := by
  apply X.jet_ext; simp

@[reassoc (attr := simp)] lemma jetInc_jetInc {d d' d'' : ℝ}
    (h : d' ≤ d) (h' : d'' ≤ d') :
    X.jetInc h ≫ X.jetInc h' = X.jetInc (h'.trans h) := by
  apply X.jet_ext; simp

@[expose] def laurSystem : ℝᵒᵖ ⥤ C where
  obj i := X.J i.unop
  map f := X.jetInc (leOfHom f.unop)
  map_id _ := X.jetInc_refl _
  map_comp _ _ := (X.jetInc_jetInc ..).symm

variable [HasColimitsOfSize.{0,0} C]

/-- Laurent object for a local band. -/
def L : C := colimit X.laurSystem

def jetι (d : ℝ) : X.J d ⟶ X.L := colimit.ι X.laurSystem (op d)

@[reassoc (attr := simp)] lemma jetInc_ι {d d' : ℝ} (h : d' ≤ d) :
    X.jetInc h ≫ X.jetι d' = X.jetι d := colimit.w X.laurSystem (homOfLE h).op

lemma laur_ext {Z : C} {f g : X.L ⟶ Z}
    (h : ∀ d, X.jetι d ≫ f = X.jetι d ≫ g) : f = g :=
  colimit.hom_ext (F := X.laurSystem) (fun i => h i.unop)

@[expose] def laurCocone : Cocone X.laurSystem where
  pt := X.L
  ι := {
    app i := X.jetι i.unop
    naturality _ _ α :=
      (X.jetInc_ι (leOfHom α.unop)).trans (Category.comp_id _).symm
  }

def laurIsColimit : IsColimit X.laurCocone := colimit.isColimit X.laurSystem

private def laurCocone' {Z : C} (f : ∀ d, X.J d ⟶ Z)
    (h : ∀ {d d'} (h : d' ≤ d), X.jetInc h ≫ f d' = f d) : Cocone X.laurSystem where
  pt := Z
  ι := {
    app i := f i.unop
    naturality _ _ α := (h (leOfHom α.unop)).trans (Category.comp_id _).symm
  }

def laurDesc {Z : C} (f : ∀ d, X.J d ⟶ Z)
    (h : ∀ {d d'} (h : d' ≤ d), X.jetInc h ≫ f d' = f d) : X.L ⟶ Z :=
  colimit.desc _ (X.laurCocone' f h)

@[reassoc (attr := simp)] lemma jetι_laurDesc {Z : C} (f : ∀ d, X.J d ⟶ Z)
    (h : ∀ {d d'} (h : d' ≤ d), X.jetInc h ≫ f d' = f d) (d : ℝ) :
    X.jetι d ≫ X.laurDesc f (@h) = f d :=
  colimit.ι_desc (X.laurCocone' f h) (op d)

@[expose] def depth (d : ℝ) : Subobject X.L := imageSubobject (X.jetι d)

end Band

variable {V : Type} (X : Wide V C)

/-- Pole bounds allowed if poles are permitted at places in S. -/
@[expose] def Allowed (S : Set V) (a : Pole V) := ∀ v ∉ S, a v ≤ 0

/-- Poles supported on S. -/
@[expose] def Supported (S : Set V) (a : Pole V) := ∀ v ∉ S, a v = 0

omit [HasLimitsOfSize.{0,0} C] in
lemma Supported.allowed {S : Set V} {a : Pole V} (h : Supported S a) : Allowed S a :=
  fun v hv => (h v hv).le

def jetRead (v : V) {a : Pole V} (ha : X.High a) {d : ℝ} (hd : d ≤ -a v) :
    X.E a ⟶ (X.band v).J d :=
  (X.band v).jetLift (fun e => X.read v e ha hd)
    (fun h => X.read_tr v ha hd le_rfl h)

@[reassoc (attr := simp)] lemma jetRead_π (v : V) {a : Pole V}
    (ha : X.High a) {d : ℝ} (hd : d ≤ -a v) (e : ℝ) :
    X.jetRead v ha hd ≫ (X.band v).jetπ d e = X.read v e ha hd := by
  simp only [jetRead, Band.jetLift_π]

@[reassoc (attr := simp)] lemma jetRead_inc (v : V) {a : Pole V}
    (ha : X.High a) {d d' : ℝ} (hd : d ≤ -a v) (h : d' ≤ d) :
    X.jetRead v ha hd ≫ (X.band v).jetInc h = X.jetRead v ha (h.trans hd) := by
  apply Band.jet_ext
  intro e
  rw [Category.assoc, Band.jetInc_π, jetRead_π_assoc, jetRead_π]
  exact X.read_tr ..

@[reassoc (attr := simp)] lemma inc_jetRead (v : V) {a b : Pole V}
    (ha : X.High a) (hab : a ≤ b) {d : ℝ} (hd : d ≤ -b v) :
    X.inc ha hab ≫ X.jetRead v (ha.mono hab) hd =
      X.jetRead v ha (hd.trans (neg_le_neg (hab v))) := by
  apply Band.jet_ext; simp

abbrev HighPole := {a : Pole V // X.High a}

@[expose] def totalSystem : X.HighPole ⥤ C where
  obj a := X.E a
  map {a _} f := X.inc a.property (leOfHom f)
  map_id a := X.inc_refl a.property
  map_comp {a _ _} _ _ := (X.inc_inc a.property ..).symm

variable [HasColimitsOfSize.{0,0} C]

/-- All meromorphic sections (arbitrary finite pole support). -/
def total : C := colimit X.totalSystem

section Total
omit [HasLimitsOfSize.{0,0} C]

def intoTotal {a : Pole V} (ha : X.High a) : X.E a ⟶ X.total :=
  colimit.ι X.totalSystem ⟨a, ha⟩

@[reassoc (attr := simp)] lemma inc_intoTotal {a b : Pole V}
    (ha : X.High a) (hab : a ≤ b) :
    X.inc ha hab ≫ X.intoTotal (ha.mono hab) = X.intoTotal ha :=
  colimit.w X.totalSystem
    (homOfLE (show (⟨a,ha⟩ : X.HighPole) ≤ ⟨b,ha.mono hab⟩ from hab))

lemma total_ext {Z : C} {f g : X.total ⟶ Z}
    (h : ∀ a (ha : X.High a), X.intoTotal ha ≫ f = X.intoTotal ha ≫ g) :
    f = g := colimit.hom_ext (F := X.totalSystem) fun a => h a.val a.property

@[expose] def totalCocone : Cocone X.totalSystem where
  pt := X.total
  ι := {
    app a := X.intoTotal a.property
    naturality a _ f :=
      (X.inc_intoTotal a.property (leOfHom f)).trans (Category.comp_id _).symm
  }

def totalIsColimit : IsColimit X.totalCocone := colimit.isColimit _

private def totalCocone' {Z : C} (f : ∀ {a}, X.High a → (X.E a ⟶ Z))
    (h : ∀ {a b} (ha : X.High a) (hab : a ≤ b), X.inc ha hab ≫ f (ha.mono hab) = f ha) :
    Cocone X.totalSystem where
  pt := Z
  ι := {
    app a := f a.property
    naturality a _ g := (h a.property (leOfHom g)).trans (Category.comp_id _).symm
  }

def totalDesc {Z : C} (f : ∀ {a}, X.High a → (X.E a ⟶ Z))
    (h : ∀ {a b} (ha : X.High a) (hab : a ≤ b), X.inc ha hab ≫ f (ha.mono hab) = f ha) :
    X.total ⟶ Z := colimit.desc _ (X.totalCocone' f h)

@[reassoc (attr := simp)] lemma intoTotal_desc {Z : C}
    (f : ∀ {a}, X.High a → (X.E a ⟶ Z))
    (h : ∀ {a b} (ha : X.High a) (hab : a ≤ b), X.inc ha hab ≫ f (ha.mono hab) = f ha)
    {a} (ha : X.High a) :
    X.intoTotal ha ≫ X.totalDesc (@f) (@h) = f ha :=
  colimit.ι_desc (X.totalCocone' f h) ⟨a, ha⟩

end Total

def expand (v : V) : X.total ⟶ (X.band v).L :=
  X.totalDesc (fun ha => X.jetRead v ha le_rfl ≫ (X.band v).jetι _) (by
    intro a b ha hab
    rw [inc_jetRead_assoc,
      ← Band.jetInc_ι (X.band v) (neg_le_neg (hab v)),
      ← Category.assoc, jetRead_inc])

lemma intoTotal_expand (v : V) {a : Pole V} (ha : X.High a)
    {d : ℝ} (hd : d ≤ -a v) :
    X.intoTotal ha ≫ X.expand v = X.jetRead v ha hd ≫ (X.band v).jetι d := by
  rw [expand, intoTotal_desc, ← Band.jetInc_ι _ hd, ← Category.assoc, jetRead_inc]

variable [SubobjectComplete C]

@[expose] def cap (a : Pole V) : Subobject X.total :=
  ⨅ v, ((X.band v).depth (-a v)).pull (X.expand v)

@[expose] def mero (S : Set V) : Subobject X.total :=
  ⨅ v, ⨅ (_ : v ∉ S), ((X.band v).depth 0).pull (X.expand v)

/-- Meromorphic with poles in S. -/
abbrev M (S : Set V) : C := X.mero S

@[expose] def loc (S : Set V) (v : V) : X.M S ⟶ (X.band v).L :=
  (X.mero S).arrow ≫ X.expand v

open FM

omit [SubobjectComplete C] in
lemma intoTotal_le_depth (v : V) {a : Pole V} (ha : X.High a)
    {d : ℝ} (hd : d ≤ -a v) :
    imageSubobject (X.intoTotal ha) ≤ ((X.band v).depth d).pull (X.expand v) := by
  rw [le_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_imageSubobject ..).mp hx
  rw [mem_pull, ← ap_comp, intoTotal_expand _ _ _ hd, ap_comp,
    Band.depth, mem_imageSubobject]
  exact ⟨_, rfl⟩

lemma intoTotal_le_cap {a : Pole V} (ha : X.High a) :
    imageSubobject (X.intoTotal ha) ≤ X.cap a :=
  le_iInf fun v => X.intoTotal_le_depth v ha le_rfl

lemma intoTotal_le_mero {a : Pole V} (ha : X.High a) {S : Set V} (hs : Allowed S a) :
    imageSubobject (X.intoTotal ha) ≤ X.mero S :=
  le_iInf fun v => le_iInf fun hv =>
    X.intoTotal_le_depth v ha (neg_nonneg.mpr (hs v hv))

def ofE (S : Set V) {a : Pole V} (ha : X.High a) (hs : Allowed S a) :
    X.E a ⟶ X.M S :=
  (X.mero S).factorThru (X.intoTotal ha)
    ((factors_iff ..).mpr fun x => mem_of_le (X.intoTotal_le_mero ha hs)
      ((mem_imageSubobject ..).mpr ⟨x, rfl⟩))

@[reassoc (attr := simp)] lemma ofE_arrow (S : Set V) {a : Pole V}
    (ha : X.High a) (hs : Allowed S a) :
    X.ofE S ha hs ≫ (X.mero S).arrow = X.intoTotal ha :=
  Subobject.factorThru_arrow ..

lemma ofE_loc (S : Set V) {a : Pole V}
    (ha : X.High a) (hs : Allowed S a) (v : V)
    {d : ℝ} (hd : d ≤ -a v) :
    X.ofE S ha hs ≫ X.loc S v = X.jetRead v ha hd ≫ (X.band v).jetι d := by
  rw [loc, ofE_arrow_assoc, intoTotal_expand _ _ _ hd]

lemma mero_mono {S T : Set V} (h : S ⊆ T) : X.mero S ≤ X.mero T :=
  le_iInf fun v => le_iInf fun hv =>
    iInf₂_le v (show v ∉ S from fun hv' => hv (h hv'))

def enlarge {S T : Set V} (h : S ⊆ T) : X.M S ⟶ X.M T :=
  (X.mero S).ofLE _ (X.mero_mono h)

@[reassoc (attr := simp)] lemma enlarge_arrow {S T : Set V} (h : S ⊆ T) :
    X.enlarge h ≫ (X.mero T).arrow = (X.mero S).arrow :=
  Subobject.ofLE_arrow ..

@[reassoc (attr := simp)] lemma enlarge_loc {S T : Set V} (h : S ⊆ T) (v : V) :
    X.enlarge h ≫ X.loc T v = X.loc S v := by rw [loc, enlarge_arrow_assoc, loc]

/-- Laurent places in S. -/
abbrev adeles (S : Set V) : C := ∏ᶜ fun v : S => (X.band v.val).L

def diag (S : Set V) : X.M S ⟶ X.adeles S :=
  Pi.lift fun v => X.loc S v.val

@[reassoc (attr := simp)] lemma diag_π (S : Set V) (v : S) :
    X.diag S ≫ Pi.π _ v = X.loc S v.val := Pi.lift_comp_π ..

/-- Principal parts modulo meromorphic. -/
abbrev Y (S : Set V) : C := cokernel (X.diag S)

/-- Adelic tail in depths d. -/
abbrev tails (S : Set V) (d : S → ℝ) : C :=
  ∏ᶜ fun v : S => (X.band v.val).J (d v)

def tailsIn (S : Set V) (d : S → ℝ) : X.tails S d ⟶ X.adeles S :=
  Pi.lift fun v => Pi.π _ v ≫ (X.band v.val).jetι (d v)

omit [SubobjectComplete C] in
@[reassoc (attr := simp)] lemma tailsIn_π (S : Set V) (d : S → ℝ) (v : S) :
    X.tailsIn S d ≫ Pi.π _ v = Pi.π (fun w : S => (X.band w.val).J (d w)) v ≫
      (X.band v.val).jetι (d v) := Pi.lift_comp_π ..

@[expose] def tailsY (S : Set V) (d : S → ℝ) : X.tails S d ⟶ X.Y S :=
  X.tailsIn S d ≫ cokernel.π _

@[expose] def stage (S : Set V) (d : S → ℝ) : Subobject (X.Y S) :=
  imageSubobject (X.tailsY S d)

/-- Depth corresponding to a pole bound. -/
abbrev depths (S : Set V) (a : Pole V) (v : S) := -a v.val

def tailsRead (S : Set V) {a : Pole V} (ha : X.High a) :
    X.E a ⟶ X.tails S (depths S a) :=
  Pi.lift fun v => X.jetRead v.val ha le_rfl

omit [HasColimitsOfSize.{0,0} C] [SubobjectComplete C] in
@[reassoc (attr := simp)] lemma tailsRead_π (S : Set V) {a : Pole V}
    (ha : X.High a) (v : S) :
    X.tailsRead S ha ≫ Pi.π _ v = X.jetRead v.val ha le_rfl :=
  Pi.lift_comp_π ..

lemma tailsRead_in (S : Set V) {a : Pole V}
    (ha : X.High a) (hs : Allowed S a) :
    X.tailsRead S ha ≫ X.tailsIn S (depths S a) = X.ofE S ha hs ≫ X.diag S := by
  apply Pi.hom_ext; intro v
  rw [Category.assoc, tailsIn_π, tailsRead_π_assoc, Category.assoc, diag_π, ofE_loc _ _ _ _ _ le_rfl]

lemma tailsRead_Y (S : Set V) {a : Pole V}
    (ha : X.High a) (hs : Allowed S a) :
    X.tailsRead S ha ≫ X.tailsY S (depths S a) = 0 := by
  rw [tailsY, ← Category.assoc, tailsRead_in _ _ _ hs, Category.assoc,
    cokernel.condition, comp_zero]

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
