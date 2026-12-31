module

public import OAI.AlgebraicGeometry.Langlands.Betti.AntiPull
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LinCx

/-!
# Smooth forms complex

Pack (homogeneous pieces of) smooth forms as a linear complex, with
cup pairing. Also true after restricting to the Hodge filtration.
The unfiltered complex is just `filCx` at 0.

Use `val` to work with the underlying form; `val_injective` to show
equality. `ofForm` turns a form of appropriate degree & filtration
into a term of the complex; `ofGrade` for the unfiltered complex.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Form

open EtaleTheory

variable (X Y : Type) [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {p q i j k : ℕ}

abbrev gradedFil (p i : ℕ) := grade X i ⊓ fil X p

abbrev Term (p i : ℕ) := ULift.{1} (gradedFil X p i)


def abFilCx (p : ℕ) : Cx where
  X i := Ab.of (Term X p i)
  d _ := AddMonoidHom.mk'
    (fun x => ⟨⟨d x.down.val, d_mem_grade x.down.property.1, d_mem_fil x.down.property.2⟩⟩)
    (fun x y => ULift.ext _ _ (Subtype.ext (map_add d x.down.val y.down.val)))
  d_d _ x := ULift.ext _ _ (Subtype.ext (d_d x.down.val))

def smulFilCx (p : ℕ) (c : ℂ) : (abFilCx X p).Hom (abFilCx X p) where
  f i := AddMonoidHom.mk' (fun x : Term X p i => c • x) (fun x y : Term X p i => smul_add c x y)
  comm _ x := ULift.ext _ _ (Subtype.ext (map_smul d c x.down.val))

def filCx (p : ℕ) : LinCx ℂ where
  cx := abFilCx X p
  mul := smulFilCx X p
  add_mul a b := Cx.Hom.inj (funext fun i =>
    AddMonoidHom.ext fun x : Term X p i => add_smul a b x)
  one_mul := Cx.Hom.inj (funext fun i =>
    AddMonoidHom.ext fun x : Term X p i => one_smul ℂ x)
  mul_mul a b := Cx.Hom.inj (funext fun i =>
    AddMonoidHom.ext fun x : Term X p i => mul_smul a b x)

abbrev cx := filCx X 0

variable {X Y}

def val : (filCx X p).cx.X i →+ Form X :=
  .mk' (fun x => x.down.val) (fun _ _ => rfl)

lemma val_injective : Function.Injective (val (X := X) (p := p) (i := i)) :=
  fun _ _ e => ULift.ext _ _ (Subtype.ext e)


lemma val_grade (x : (filCx X p).cx.X i) : val x ∈ grade X i := x.down.property.1

lemma val_fil (x : (filCx X p).cx.X i) : val x ∈ fil X p := x.down.property.2

@[simp] lemma val_d (x : (filCx X p).cx.X i) :
    val ((filCx X p).cx.d i x) = d (val x) := rfl

@[simp] lemma val_smul (c : ℂ) (x : (filCx X p).cx.X i) :
    val (((filCx X p).mul c).f i x) = c • val x := rfl

def ofForm (a : Form X) (ha : a ∈ grade X i) (hp : a ∈ fil X p) :
    (filCx X p).cx.X i := ⟨⟨a,ha,hp⟩⟩

def ofGrade (a : Form X) (ha : a ∈ grade X i) : (cx X).cx.X i :=
  ofForm a ha (mem_fil_zero _)

@[simp] lemma val_ofForm (a : Form X) (ha : a ∈ grade X i) (hp : a ∈ fil X p) :
    val (ofForm a ha hp) = a := rfl

@[simp] lemma val_ofGrade (a : Form X) (ha : a ∈ grade X i) :
    val (ofGrade a ha) = a := rfl

lemma isCycle (x : (filCx X p).cx.X i) : (filCx X p).cx.d i x = 0 ↔ d (val x) = 0 :=
  val_injective.eq_iff.symm


variable (X)

lemma sign_smul (n : ℕ) (a : Form X) :
    (-1 : ℂ)^n • a = sgn n • a := by
  rw [← Int.cast_smul_eq_zsmul ℂ, sgn, Int.cast_pow, Int.cast_neg, Int.cast_one]

def pairFilCx (p q : ℕ) :
    (filCx X p).Pair (filCx X q) (filCx X (p+q)) where
  p := {
    cup := fun e => bi
      (fun x y => ofForm (val x * val y)
        (e ▸ mul_mem_grade (val_grade x) (val_grade y))
        (mul_mem_fil (val_fil x) (val_fil y)))
      (fun x y z => val_injective (add_mul (val x) (val y) (val z)))
      (fun x y z => val_injective (mul_add (val x) (val y) (val z)))
    d_cup := fun {i} _ _ e x y => val_injective (by
      rw [map_add, map_zsmul]
      change d (val x * val y) = _
      rw [d_mul_grade (val_grade x), sign_smul]
      rfl)
  }
  left := fun c _ _ _ _ x y => val_injective (smul_mul_assoc c (val x) (val y)).symm
  right := fun c _ _ _ _ x y => val_injective (mul_smul_comm c (val x) (val y)).symm

abbrev pairCx : (cx X).Pair (cx X) (cx X) := pairFilCx X 0 0

variable {X}

@[simp] lemma val_pairFilCx (e : i+j=k) (x : (filCx X p).cx.X i)
    (y : (filCx X q).cx.X j) :
    val ((pairFilCx X p q).p.cup e x y) = val x * val y := rfl


def mapFilCx {σ : ℂ →+* ℂ} (f : Form X →+ Form Y)
    (hg : ∀ ⦃i a⦄, a ∈ grade X i → f a ∈ grade Y i)
    (hf : ∀ ⦃a⦄, a ∈ fil X p → f a ∈ fil Y q)
    (hd : ∀ a, d (f a) = f (d a))
    (hs : ∀ c a, f (c • a) = σ c • f a) :
    (filCx X p).Map (filCx Y q) σ where
  f := {
    f _ := AddMonoidHom.mk'
      (fun x => ofForm (f (val x)) (hg (val_grade x)) (hf (val_fil x)))
      (fun x y => val_injective (map_add f (val x) (val y)))
    comm _ x := val_injective (hd (val x))
  }
  comm c := Cx.Hom.inj (funext fun _ =>
    AddMonoidHom.ext fun x => val_injective (hs c (val x)))

def inclFilCx (X : Type) [TopologicalSpace X] [PlotSpace X] (h : q ≤ p) :
    (filCx X p).Hom (filCx X q) :=
  mapFilCx (AddMonoidHom.id _) (fun _ _ ha => ha) (fun _ ha => fil_anti h ha)
    (fun _ => rfl) (fun _ _ => rfl)

abbrev inclCx (X : Type) [TopologicalSpace X] [PlotSpace X] (p : ℕ) :
    (filCx X p).Hom (cx X) :=
  inclFilCx X (Nat.zero_le p)

@[simp] lemma val_inclFilCx (h : q ≤ p) (x : (filCx X p).cx.X i) :
    val ((inclFilCx X h).f.f i x) = val x := rfl

variable {f : X → Y}


def pullFilCx (hf : Holo f) (p : ℕ) : (filCx Y p).Hom (filCx X p) :=
  mapFilCx (pull hf).toAddMonoidHom
    (fun _ _ => pull_mem_grade hf) (fun _ => pull_mem_fil hf)
    (fun _ => (pull_d hf _).symm) (fun c a => map_smul (pull hf) c a)

abbrev pullCx (hf : Holo f) : (cx Y).Hom (cx X) := pullFilCx hf 0

def antiPullCx (hf : Anti f) : (cx Y).Hom (cx X) :=
  mapFilCx (antiPull hf).toAddMonoidHom
    (fun _ _ => antiPull_mem_grade hf) (fun _ _ => mem_fil_zero _)
    (fun _ => (antiPull_d hf _).symm) (fun c a => map_smul (antiPull hf) c a)

def ccCx (X : Type) [TopologicalSpace X] [PlotSpace X] :
    (cx X).Map (cx X) (starRingEnd ℂ) :=
  mapFilCx cc.toAddMonoidHom
    (fun _ _ => cc_mem_grade) (fun _ _ => mem_fil_zero _) d_cc cc_smul

@[simp] lemma val_pullFilCx (hf : Holo f) (x : (filCx Y p).cx.X i) :
    val ((pullFilCx hf p).f.f i x) = pull hf (val x) := rfl

@[simp] lemma val_antiPullCx (hf : Anti f) (x : (cx Y).cx.X i) :
    val ((antiPullCx hf).f.f i x) = antiPull hf (val x) := rfl

@[simp] lemma val_ccCx (x : (cx X).cx.X i) :
    val ((ccCx X).f.f i x) = cc (val x) := rfl


variable {Z : Type} [TopologicalSpace Z] [PlotSpace Z] {g : Y → Z}

lemma pullFilCx_id (X : Type) [TopologicalSpace X] [PlotSpace X] (p : ℕ) :
    (pullFilCx holo_id p).f = (filCx X p).cx.id :=
  Cx.Hom.inj (funext fun _ => AddMonoidHom.ext fun x => val_injective (pull_id (val x)))

lemma pullFilCx_comp (hg : Holo g) (hf : Holo f) (p : ℕ) :
    (pullFilCx (hg.comp hf) p).f = (pullFilCx hf p).f.comp (pullFilCx hg p).f :=
  Cx.Hom.inj (funext fun _ => AddMonoidHom.ext fun x => val_injective (pull_comp hg hf (val x)))

lemma antiPullCx_comp_holo (hg : Anti g) (hf : Holo f) :
    (antiPullCx (hg.comp_holo hf)).f = (pullCx hf).f.comp (antiPullCx hg).f :=
  Cx.Hom.inj (funext fun _ => AddMonoidHom.ext fun x =>
    val_injective (antiPull_comp_holo hg hf (val x)))

lemma antiPullCx_holo_comp (hg : Holo g) (hf : Anti f) :
    (antiPullCx (hg.comp_anti hf)).f = (antiPullCx hf).f.comp (pullCx hg).f :=
  Cx.Hom.inj (funext fun _ => AddMonoidHom.ext fun x =>
    val_injective (antiPull_holo_comp hg hf (val x)))

lemma pullCx_comp_anti (hg : Anti g) (hf : Anti f) :
    (pullCx (hg.comp hf)).f = (antiPullCx hf).f.comp (antiPullCx hg).f :=
  Cx.Hom.inj (funext fun _ => AddMonoidHom.ext fun x =>
    val_injective (pull_comp_anti hg hf (val x)))


lemma pullFilCx_incl (hf : Holo f) (h : q ≤ p) :
    (pullFilCx hf q).f.comp (inclFilCx Y h).f =
      (inclFilCx X h).f.comp (pullFilCx hf p).f :=
  Cx.Hom.inj (funext fun _ => AddMonoidHom.ext fun _ => val_injective rfl)

lemma pullFilCx_pair (hf : Holo f) (p q : ℕ) :
    (pairFilCx Y p q).p.Comm (pairFilCx X p q).p (pullFilCx hf p).f
      (pullFilCx hf q).f (pullFilCx hf (p+q)).f :=
  fun _ _ _ _ x y => val_injective (map_mul (pull hf) (val x) (val y))

lemma antiPullCx_pair (hf : Anti f) :
    (pairCx Y).p.Comm (pairCx X).p (antiPullCx hf).f (antiPullCx hf).f (antiPullCx hf).f :=
  fun _ _ _ _ x y => val_injective (map_mul (antiPull hf) (val x) (val y))

lemma ccCx_pair (X : Type) [TopologicalSpace X] [PlotSpace X] :
    (pairCx X).p.Comm (pairCx X).p (ccCx X).f (ccCx X).f (ccCx X).f :=
  fun _ _ _ _ x y => val_injective (map_mul cc (val x) (val y))

variable (X)

def unitCx : (cx X).cx.X 0 := ofGrade 1 one_mem_grade

@[simp] lemma val_unitCx : val (unitCx X) = 1 := rfl

lemma d_unitCx : (cx X).cx.d 0 (unitCx X) = 0 := val_injective d_one


def constMap : ℂ →+ (cx X).cx.X 0 :=
  AddMonoidHom.mk'
    (fun c => (((cx X).mul c).f 0 (unitCx X)))
    (fun a b => val_injective (add_smul a b (1 : Form X)))

lemma val_constMap (c) : val (constMap X c) = c • 1 := rfl

lemma d_constMap (c) : (cx X).cx.d 0 (constMap X c) = 0 :=
  val_injective (by rw [val_d, val_constMap, map_smul, d_one, smul_zero, map_zero])

def constCx : (Cx.one (Ab.of (ULift ℂ))).Hom (cx X).cx :=
  Cx.augment (.mk' (fun x => constMap X x.down) (fun x y => map_add _ x.down y.down))
    (fun _ => d_constMap X _)

variable {X}

lemma pullCx_unit (hf : Holo f) : (pullCx hf).f.f 0 (unitCx Y) = unitCx X :=
  val_injective (map_one (pull hf))

lemma antiPullCx_unit (hf : Anti f) : (antiPullCx hf).f.f 0 (unitCx Y) = unitCx X :=
  val_injective (map_one (antiPull hf))

lemma ccCx_unit : (ccCx X).f.f 0 (unitCx X) = unitCx X :=
  val_injective (map_one cc)

lemma pullCx_constMap (hf : Holo f) (z) :
    (pullCx hf).f.f 0 (constMap Y z) = constMap X z :=
  val_injective (show pull hf (z • 1) = z • 1 by rw [map_smul, map_one])

lemma antiPullCx_constMap (hf : Anti f) (z) :
    (antiPullCx hf).f.f 0 (constMap Y z) = constMap X z :=
  val_injective (show antiPull hf (z • 1) = z • 1 by rw [map_smul, map_one])

@[simp] lemma val_pairCx (e : i+j=k) (x : (cx X).cx.X i)
    (y : (cx X).cx.X j) :
    val ((pairCx X).p.cup e x y) = val x * val y := rfl

end OAI.AlgebraicGeometry.Langlands.Betti.Form
