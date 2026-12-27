module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Quotient

/-!
# Subcomplexes

Constructions pointwise as in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG`; lattice operations
mirror the API in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box
namespace Sub

variable {X Y : Land} {A B : Box X} (S : A.Sub) {i : ℤ}

theorem realize (f : Y ⟶ X) (P : ∀ y, A.stalk (f y) → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ s, A.Gl (g ≫ f) s →
      (∀ z, s z ∈ S (f (g z))) → ∀ z, P (g z) (s z)) :
    ∀ y a, a ∈ S (f y) → P y a :=
  A.realize f (fun y a ↦ a ∈ S (f y) → P y a) fun _ g eg s hs ↦
    S.persist hs (fun z ↦ P (g z) (s z)) fun _ l el ↦
      k (l ≫ g) (el.comp eg) _ (hs.res l)

/-- The subobject. -/
@[instance_reducible]
def sub : Box X where
  stalk x := (S x).dg
  Gl _ f s := A.Gl f (fun y ↦ (s y).val)
  law := {
    bdd := A.bdd.imp fun _ h x ↦ (S x).ge (h x)
    gl_zero _ f := A.gl_zero f
    gl_add _ _ _ _ hs ht := hs.add ht
    gl_neg _ _ _ hs := hs.neg
    gl_d _ _ _ hs := hs.d
    gl_part _ _ _ hs := hs.part
    gl_res _ _ _ hs _ g := hs.res g
    descent _ f _ h := A.descent f h
    sep _ _ _ hs P k y e := hs.sep P
      (fun _ g eg ez ↦ k g eg (fun z ↦ Subtype.ext (ez z))) y (congrArg Subtype.val e)
    realize := by
      rintro _ f P k y ⟨a, ha⟩
      refine S.realize f (fun y a ↦ ∀ h, P y ⟨a, h⟩) ?_ y a ha ha
      intro Z g eg s hs m z _
      exact k g eg (fun z ↦ ⟨s z, m z⟩) hs z
  }

theorem sub_stalk (x) : S.sub.stalk x = (S x).dg := rfl

theorem pull_sub (f : Y ⟶ X) : S.sub.pull f = (S.pull f).sub := rfl

variable {f : Y ⟶ X}

theorem sub_gl {s} :
    S.sub.Gl f s ↔ A.Gl f (fun y ↦ (s y).val) := Iff.rfl

/-- Inclusion. -/
def ι : S.sub.raw A :=
  raw.ofHom (fun x ↦ (S x).ι) (fun _ _ _ h ↦ h)

@[simp] theorem ι_apply (x a) : S.ι x a = a.val := rfl

theorem monic_ι : S.ι.Monic := fun x ↦ (S x).injective_ι
theorem closed_ι : S.ι.Closed 0 := raw.closed_ofHom ..

theorem rp_ι (g : Y ⟶ X) : rp g S.ι = (S.pull g).ι := rfl

section
variable (u : B.raw A) (h : ∀ x b, u x b ∈ S x)

/-- Lift along the inclusion. -/
def lift : B.raw S.sub :=
  raw.ofFits (fun x b ↦ ⟨u x b, h x b⟩)
    (fun x b c ↦ Subtype.ext (map_add (u x) b c))
    (fun x _ n _ _ d ↦ Subtype.ext (raw.fits u x n d))
    (fun _ _ _ hs ↦ u.gl hs)

@[simp] theorem lift_apply (x b) : (S.lift u h x b).val = u x b := rfl

@[simp] theorem ι_comp_lift : S.ι.comp (S.lift u h) = u := rfl

theorem deg_lift (d : (B.raw A).Deg i u) :
    (B.raw S.sub).Deg i (S.lift u h) :=
  S.monic_ι.deg₀ S.closed_ι.deg d

theorem closed_lift (d : u.Closed i) : (S.lift u h).Closed i :=
  S.monic_ι.closed₀ S.closed_ι d

end

section
variable {S T : A.Sub} (h : S ≤ T)

/-- Inclusion between subobjects. -/
def inclusion : S.sub.raw T.sub :=
  T.lift S.ι fun x a ↦ h x a.prop

@[simp] theorem inclusion_apply (x a) : (inclusion h x a).val = a.val := rfl
@[simp] theorem ι_comp_inclusion : T.ι.comp (inclusion h) = S.ι := rfl

theorem monic_inclusion : (inclusion h).Monic :=
  fun x ↦ DG.Sub.injective_inclusion (h x)

theorem closed_inclusion : (inclusion h).Closed 0 :=
  T.closed_lift _ _ S.closed_ι

end

/-! ## Quotient -/

theorem quotGen :
    Gen (fun x ↦ (S x).Quot)
      (fun _ f s ↦ ∃ a, A.Gl f a ∧ ∀ y, (S (f y)).mkQ (a y) = s y) := by
  suffices g : Gen (fun x ↦ (S x).Quot)
      (fun _ f s ↦ ∃ a : (A.pull f).sec, ∀ y, (S (f y)).mkQ (a y) = s y) by
    convert g using 1
    funext _ _ _
    apply propext
    exact ⟨fun ⟨a,h,e⟩ ↦ ⟨⟨a,h⟩,e⟩, fun ⟨a,e⟩ ↦ ⟨_,a.glPull,e⟩⟩
  refine Gen.of_eval _ (fun _ f ↦ (A.pull f).sec)
    (fun _ f y ↦ (S (f y)).mkQ.comp ((A.pull f).eval y))
    (A.bdd.imp fun _ h x ↦ (S x).ge_quot (h x))
    (fun _ f a _ g ↦ ⟨(A.pull f).res g a, fun _ ↦ rfl⟩)
    ?_ ?_
  · intro _ f P k y m
    obtain ⟨a, rfl⟩ := (S _).surjective_mkQ m
    refine A.realize f (fun y a ↦ P y ((S (f y)).mkQ a)) ?_ y a
    exact fun _ g eg s hs ↦ k g eg ⟨s, hs⟩
  · intro _ f a P k y e
    refine S.persist a.glPull P ?_ y ((S _).mkQ_eq_zero.mp e)
    exact fun _ g eg h ↦ k g eg (fun z ↦ (S _).mkQ_eq_zero.mpr (h z))

/-- Quotient by a subobject. -/
@[instance_reducible]
def quot : Box X := S.quotGen.box

theorem quot_stalk (x) : S.quot.stalk x = (S x).Quot := rfl

theorem pull_quot (g : Y ⟶ X) : S.quot.pull g = (S.pull g).quot := rfl

/-- Quotient map. -/
def π : A.raw S.quot :=
  raw.ofHom (fun x ↦ (S x).mkQ)
    (fun _ _ s hs ↦ S.quotGen.gl ⟨s, hs, fun _ ↦ rfl⟩)

theorem π_apply (x a) : S.π x a = (S x).mkQ a := rfl

@[simp] theorem π_eq_zero (x a) : S.π x a = 0 ↔ a ∈ S x := (S x).mkQ_eq_zero

theorem closed_π : S.π.Closed 0 := raw.closed_ofHom ..
theorem epic_π : S.π.Epic := fun x ↦ (S x).surjective_mkQ

theorem rp_π (g : Y ⟶ X) : rp g S.π = (S.pull g).π := rfl

theorem ses : S.ι.SES S.π :=
  ⟨S.closed_ι, S.closed_π, S.monic_ι,
    fun x a ↦ (S.π_eq_zero x a).trans
      ⟨fun h ↦ ⟨⟨a,h⟩, rfl⟩, by rintro ⟨b,rfl⟩; exact b.prop⟩,
    S.epic_π⟩

@[simp] theorem π_comp_ι : S.π.comp S.ι = 0 := S.ses.zero

theorem π_comp_eq_zero (u : B.raw A) :
    S.π.comp u = 0 ↔ ∀ x b, u x b ∈ S x :=
  ⟨fun e x b ↦ (S.π_eq_zero _ _).mp (congrArg (fun t : B.raw S.quot ↦ t x b) e),
    fun h ↦ raw.ext' fun x b ↦ (S.π_eq_zero _ _).mpr (h x b)⟩

theorem comp_ι_eq_zero (u : A.raw B) :
    u.comp S.ι = 0 ↔ ∀ x a, a ∈ S x → u x a = 0 :=
  ⟨fun e x a m ↦ congrArg (fun t : S.sub.raw B ↦ t x ⟨a,m⟩) e,
    fun h ↦ raw.ext' fun x a ↦ h x _ a.prop⟩

section
variable (u : A.raw B) (h : ∀ x a, a ∈ S x → u x a = 0)

/-- Descend to the quotient. -/
def desc : S.quot.raw B :=
  let m (x) : (S x).Quot →+ B.stalk x :=
    QuotientAddGroup.lift (S x).toAddSubgroup (.mk' _ (map_add (u x))) (fun a ↦ h x a)
  raw.ofFits (s := (A.raw B).supp u) (fun x ↦ m x) (fun x ↦ map_add (m x))
    (by
      intro x k n j b d
      obtain ⟨a, da, rfl⟩ := S.epic_π.lift_deg S.closed_π.deg x d
      exact raw.fits u x n (da.cast (sub_zero _)))
    (S.epic_π.passes u.gl)

@[simp] theorem desc_π (x a) : S.desc u h x (S.π x a) = u x a := rfl

@[simp] theorem desc_comp_π : (S.desc u h).comp S.π = u := rfl

theorem deg_desc (d : (A.raw B).Deg i u) :
    (S.quot.raw B).Deg i (S.desc u h) :=
  S.epic_π.deg₀ S.closed_π.deg d

theorem closed_desc (d : u.Closed i) : (S.desc u h).Closed i :=
  S.epic_π.closed₀ S.closed_π d

end

section
variable (T : B.Sub) (u : A.raw B) (h : ∀ x a, a ∈ S x → u x a ∈ T x)

/-- Restrict a map. -/
def restrict : S.sub.raw T.sub :=
  T.lift (u.comp S.ι) fun x a ↦ h x _ a.prop

/-- Map of quotients. -/
def mapQ : S.quot.raw T.quot :=
  S.desc (T.π.comp u) fun x a m ↦ (T.π_eq_zero _ _).mpr (h x a m)

@[simp] theorem restrict_apply (x a) :
    (S.restrict T u h x a).val = u x a.val := rfl

@[simp] theorem mapQ_π (x a) :
    S.mapQ T u h x (S.π x a) = T.π x (u x a) := rfl

theorem ι_comp_restrict : T.ι.comp (S.restrict T u h) = u.comp S.ι := rfl

theorem mapQ_comp_π : (S.mapQ T u h).comp S.π = T.π.comp u := rfl

theorem closed_restrict (d : u.Closed i) : (S.restrict T u h).Closed i :=
  T.closed_lift _ _ (d.comp_right S.closed_ι)

theorem closed_mapQ (d : u.Closed i) : (S.mapQ T u h).Closed i :=
  S.closed_desc _ _ (T.closed_π.comp_left d)

end

/-! ## Kernels and ranges -/

end Sub

namespace RawMap.Closed

variable {X Y : Land} {A B C : Box X} {u : A.raw B} {i : ℤ} (d : u.Closed i)

/-- Kernel. -/
def ker : A.Sub where
  fn x := (d.hom x).ker
  persist' _ _ _ hs := (u.gl hs).sep

/-- Range. -/
def range : B.Sub where
  fn x := (d.hom x).range
  persist' _ _ _ hs P k := hs.lift u P fun _ g eg t _ e ↦
    k g eg (fun z ↦ ⟨t z, e z⟩)

variable {x : X.Pt}

@[simp] theorem mem_ker {a} : a ∈ d.ker x ↔ u x a = 0 := Iff.rfl

theorem mem_range {b} : b ∈ d.range x ↔ ∃ a, u x a = b := Iff.rfl

@[simp] theorem mem_range_apply (a) : u x a ∈ d.range x := ⟨a, rfl⟩

theorem pull_ker (f : Y ⟶ X) : d.ker.pull f = (d.rp f).ker := rfl
theorem pull_range (f : Y ⟶ X) : d.range.pull f = (d.rp f).range := rfl

theorem exact_ker : d.ker.ι.Exact u :=
  fun _ a ↦ ⟨fun e ↦ ⟨⟨a,e⟩, rfl⟩, by rintro ⟨x,rfl⟩; exact x.prop⟩

theorem exact_range : u.Exact d.range.π :=
  fun _ _ ↦ d.range.π_eq_zero _ _

@[simp] theorem comp_ker : u.comp d.ker.ι = 0 := d.exact_ker.zero

@[simp] theorem range_comp : d.range.π.comp u = 0 := d.exact_range.zero

theorem ses_ker (c : u.Closed 0) (e : u.Epic) : c.ker.ι.SES u :=
  ⟨c.ker.closed_ι, c, c.ker.monic_ι, c.exact_ker, e⟩

theorem ses_range (c : u.Closed 0) (m : u.Monic) : u.SES c.range.π :=
  ⟨c, c.range.closed_π, m, c.exact_range, c.range.epic_π⟩

theorem le_ker {S : A.Sub} :
    S ≤ d.ker ↔ ∀ x a, a ∈ S x → u x a = 0 :=
  ⟨fun h x _ m ↦ h x m, fun h x a ↦ h x a⟩

theorem range_le {T : B.Sub} :
    d.range ≤ T ↔ ∀ x a, u x a ∈ T x :=
  ⟨fun h x a ↦ h x (d.mem_range_apply a), by rintro h x _ ⟨a,rfl⟩; exact h x a⟩

theorem exact_iff {v : B.raw C} {j} (d' : v.Closed j) :
    u.Exact v ↔ d.range = d'.ker :=
  ⟨fun h ↦ Sub.ext fun x ↦ DG.Sub.ext fun _ ↦ (h x _).symm,
    fun e x b ↦ show b ∈ d'.ker x ↔ b ∈ d.range x by rw [e]⟩

/-- Map to the range. -/
def rangeRestrict : A.raw d.range.sub :=
  d.range.lift u fun _ ↦ d.mem_range_apply

@[simp] theorem rangeRestrict_apply (a) : (d.rangeRestrict x a).val = u x a := rfl

@[simp] theorem ι_comp_rangeRestrict : d.range.ι.comp d.rangeRestrict = u := rfl

theorem closed_rangeRestrict : d.rangeRestrict.Closed i :=
  d.range.closed_lift _ _ d

theorem epic_rangeRestrict : d.rangeRestrict.Epic := by
  rintro _ ⟨_,a,rfl⟩
  exact ⟨a, rfl⟩

end RawMap.Closed

namespace Sub

variable {X : Land} {A : Box X} (S : A.Sub)

@[simp] theorem range_ι : S.closed_ι.range = S :=
  ext fun x ↦ (S x).range_ι

@[simp] theorem ker_π : S.closed_π.ker = S :=
  ext fun x ↦ (S x).ker_mkQ

end Sub
end Box
end BSD.Moon

/-! ## Lattice and more subcomplex operations -/

namespace BSD.Moon

open Plate

namespace Box
namespace Sub

variable {X Y : Land} {A : Box X}

instance : OrderTop A.Sub where
  top := ⟨fun _ ↦ ⊤, fun _ _ _ _ _ k y _ ↦ k (𝟙 _) (.id _) (fun _ ↦ trivial) y⟩
  le_top _ _ := le_top

instance : OrderBot A.Sub where
  bot := ⟨fun _ ↦ ⊥, fun _ _ _ hs ↦ hs.sep⟩
  bot_le _ _ := bot_le

instance : SemilatticeInf A.Sub where
  inf S T := ⟨fun x ↦ S x ⊓ T x, by
    intro Y f s hs P k y h
    refine S.persist hs (fun y ↦ s y ∈ T (f y) → P y) ?_ y h.1 h.2
    intro Z g eg m
    exact T.persist (hs.res g) (fun z ↦ P (g z)) fun _ d ed n ↦
      k (d ≫ g) (ed.comp eg) (fun w ↦ ⟨m (d w), n w⟩)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k x := le_inf (h x) (k x)

instance : SemilatticeSup A.Sub where
  sup S T := ⟨fun x ↦ S x ⊔ T x, by
    intro Y f s hs P k y h
    obtain ⟨a, ma, b, mb, e⟩ := DG.Sub.mem_sup.mp h
    have : s y - a ∈ T (f y) := by rwa [← e, add_sub_cancel_left]
    refine S.realize f (fun y a ↦ s y - a ∈ T (f y) → P y) ?_ y a ma this
    intro Z g eg t ht m
    refine T.persist ((hs.res g).sub ht) (fun z ↦ P (g z)) ?_
    intro W d ed n
    exact k (d ≫ g) (ed.comp eg) (fun w ↦
      DG.Sub.mem_sup.mpr ⟨_, m (d w), _, n w, add_sub_cancel ..⟩)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k x := sup_le (h x) (k x)

variable {S T : A.Sub}

@[simp] theorem top_apply (x) : (⊤ : A.Sub) x = ⊤ := rfl
@[simp] theorem bot_apply (x) : (⊥ : A.Sub) x = ⊥ := rfl
@[simp] theorem inf_apply (x) : (S ⊓ T) x = S x ⊓ T x := rfl
@[simp] theorem sup_apply (x) : (S ⊔ T) x = S x ⊔ T x := rfl

theorem finset_sup_apply {I : Type*} (t : Finset I) (F : I → A.Sub) (x) :
    (t.sup F) x = t.sup (fun i ↦ F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [ih]

def totalSup {I : Type*} (F : I → A.Sub) : A.Sub where
  fn x := ⨆ i, F i x
  persist' := by
    classical
    intro Y f s hs P k y h
    have e (x) : (⨆ i, F i x) = ⨆ t : Finset I, (t.sup F) x := by
      rw [iSup_eq_iSup_finset]
      exact iSup_congr fun t ↦ by rw [finset_sup_apply, Finset.sup_eq_iSup]
    rw [e] at h
    have m : Monotone (fun t : Finset I ↦ (t.sup F) (f y)) :=
      fun _ _ h ↦ Finset.sup_mono (f := F) h (f y)
    obtain ⟨t, h⟩ := (DG.Sub.mem_iSup_of_directed m.directed_le).mp h
    refine (t.sup F).persist hs P ?_ y h
    intro Z g eg ht
    exact k g eg fun z ↦ by
      rw [e]
      exact (le_iSup (fun t : Finset I ↦ (t.sup F) (f (g z))) t) (ht z)

instance : SupSet A.Sub :=
  ⟨fun R ↦ totalSup (fun S : R ↦ S.1)⟩

theorem sSup_apply (R : Set A.Sub) (x) :
    sSup R x = ⨆ S ∈ R, S x :=
  iSup_subtype ..

instance : CompleteLattice A.Sub where
  __ := (inferInstance : OrderTop A.Sub)
  __ := (inferInstance : OrderBot A.Sub)
  __ := (inferInstance : SemilatticeSup A.Sub)
  __ := (inferInstance : SemilatticeInf A.Sub)
  __ := completeLatticeOfSup A.Sub fun R ↦
    ⟨fun S h x ↦ by rw [sSup_apply]; exact le_iSup₂_of_le S h le_rfl,
      fun _ h x ↦ by rw [sSup_apply]; exact iSup₂_le fun _ m ↦ h m x⟩

@[simp] theorem iSup_apply {I : Sort*} (F : I → A.Sub) (x) :
    (⨆ i, F i) x = ⨆ i, F i x :=
  (sSup_apply ..).trans iSup_range

theorem mem_iSup_of_directed {I : Sort*} [Nonempty I] {F : I → A.Sub}
    (d : Directed (· ≤ ·) F) {x a} :
    a ∈ (⨆ i, F i) x ↔ ∃ i, a ∈ F i x := by
  rw [iSup_apply]
  apply DG.Sub.mem_iSup_of_directed
  intro i j
  obtain ⟨k, p, q⟩ := d i j
  exact ⟨k, p x, q x⟩

instance : IsModularLattice A.Sub where
  sup_inf_le_assoc_of_le T _ h x :=
    (sup_inf_assoc_of_le (T x) (h x)).le

section
variable (f : Y ⟶ X)

theorem pull_mono (h : S ≤ T) : S.pull f ≤ T.pull f := fun y ↦ h (f y)

@[simp] theorem pull_bot : (⊥ : A.Sub).pull f = ⊥ := rfl
@[simp] theorem pull_top : (⊤ : A.Sub).pull f = ⊤ := rfl
theorem pull_inf : (S ⊓ T).pull f = S.pull f ⊓ T.pull f := rfl
theorem pull_sup : (S ⊔ T).pull f = S.pull f ⊔ T.pull f := rfl
theorem pull_iSup {I : Sort*} (F : I → A.Sub) :
    (⨆ i, F i).pull f = ⨆ i, (F i).pull f :=
  ext fun _ ↦ by rw [pull_apply, iSup_apply, iSup_apply]; rfl

end

/-! ## Image and inverse image -/

variable {B : Box X} {u : A.raw B} {i : ℤ}

/-- Inverse image. -/
def comap (d : u.Closed i) (V : B.Sub) : A.Sub where
  fn x := (V x).comap (d.hom x)
  persist' _ _ _ hs := V.persist (u.gl hs)

/-- Image. -/
def map (d : u.Closed i) (R : A.Sub) : B.Sub where
  fn x := (R x).map (d.hom x)
  persist' := by
    intro _ f s hs P k y h
    obtain ⟨a, m, e⟩ := h
    refine hs.lift (u.comp R.ι) P ?_ y ⟨⟨a, m⟩, e⟩
    exact fun _ g eg t _ eq ↦ k g eg (fun z ↦ ⟨_, (t z).prop, eq z⟩)

variable {d : u.Closed i} {U V : B.Sub} {x : X.Pt}

@[simp] theorem mem_comap {a} :
    a ∈ U.comap d x ↔ u x a ∈ U x := Iff.rfl

theorem mem_map {b} :
    b ∈ S.map d x ↔ ∃ a ∈ S x, u x a = b := Iff.rfl

theorem map_mem {a} (m : a ∈ S x) : u x a ∈ S.map d x := ⟨a, m, rfl⟩

theorem map_apply : S.map d x = (S x).map (d.hom x) := rfl
theorem comap_apply : U.comap d x = (U x).comap (d.hom x) := rfl

theorem pull_map (f : Y ⟶ X) :
    (S.map d).pull f = (S.pull f).map (d.rp f) := rfl
theorem pull_comap (f : Y ⟶ X) :
    (U.comap d).pull f = (U.pull f).comap (d.rp f) := rfl

theorem map_le :
    S.map d ≤ U ↔ ∀ x a, a ∈ S x → u x a ∈ U x :=
  forall_congr' fun _ ↦ DG.Sub.map_le

theorem map_le_iff_le_comap : S.map d ≤ U ↔ S ≤ U.comap d :=
  forall_congr' fun _ ↦ DG.Sub.map_le_iff_le_comap

variable (d)

theorem gc : GaloisConnection (map d) (comap d) :=
  fun _ _ ↦ map_le_iff_le_comap

theorem map_mono (h : S ≤ T) : S.map d ≤ T.map d :=
  (gc d).monotone_l h

theorem comap_mono (h : U ≤ V) : U.comap d ≤ V.comap d :=
  (gc d).monotone_u h

@[simp] theorem map_top : map d ⊤ = d.range := ext fun _ ↦ DG.Sub.map_top
@[simp] theorem comap_bot : comap d ⊥ = d.ker := rfl

theorem map_comap : (U.comap d).map d = d.range ⊓ U :=
  ext fun _ ↦ DG.Sub.map_comap

theorem comap_map : (S.map d).comap d = d.ker ⊔ S :=
  ext fun _ ↦ DG.Sub.comap_map

theorem map_comap_of_epic (h : u.Epic) : (U.comap d).map d = U :=
  ext fun x ↦ DG.Sub.map_comap_of_surjective (h x)

theorem comap_map_of_monic (h : u.Monic) : (S.map d).comap d = S :=
  ext fun x ↦ DG.Sub.comap_map_of_injective (h x)

end Sub

namespace RawMap.Closed

variable {X : Land} {A B : Box X} {u : A.raw B} {i} (d : u.Closed i)

theorem ker_eq_bot : d.ker = ⊥ ↔ u.Monic :=
  Sub.ext_iff.trans (forall_congr' fun _ ↦ DG.Hom.ker_eq_bot)

theorem range_eq_top : d.range = ⊤ ↔ u.Epic :=
  Sub.ext_iff.trans (forall_congr' fun _ ↦ DG.Hom.range_eq_top)

end RawMap.Closed

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
