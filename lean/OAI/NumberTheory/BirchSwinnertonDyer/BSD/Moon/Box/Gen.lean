module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps

/-!
# Generating boxes

A general construction from a separated section predicate, and the
constant box as a first application.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land}

namespace Gen

variable {S : X.Pt → DG} {G : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, S (f y)) → Prop}

/-- Generate a box by imposing descent. -/
@[instance_reducible]
def box (h : Gen S G) : Box X where
  stalk := S
  Gl _ f s := Loc _ (fun _ g ↦ G (g ≫ f) (fun z ↦ s (g z)))
  law := {
    bdd := h.bdd
    gl_zero _ _ := .pure (fun _ _ ↦ h.gl_zero _)
    gl_add _ _ _ _ hs ht := hs.bind fun _ g hp ↦
      (ht.res g).mono fun _ k ↦ h.gl_add _ (h.gl_res _ hp k)
    gl_neg _ _ _ hs := hs.mono (fun _ _ hp ↦ h.gl_neg _ hp)
    gl_d _ _ _ hs := hs.mono (fun _ _ hp ↦ h.gl_d _ hp)
    gl_part _ _ _ hs i := hs.mono (fun _ _ hp ↦ h.gl_part _ hp i)
    gl_res _ _ _ hs _ g := hs.res g
    descent _ _ _ l := .join l
    realize _ f P k := h.realize f P fun _ g eg s hs ↦ k g eg s (.pure (h.gl_res _ hs))
    sep _ f s hs P k :=
      hs.here (fun y ↦ s y = 0 → P y) fun _ g eg t ↦
        h.sep (g ≫ f) t (fun z ↦ P (g z)) fun _ l el ↦ k (l ≫ g) (el.comp eg)
  }

theorem gl (h : Gen S G) {f : Y ⟶ X} {s} (hs : G f s) : h.box.Gl f s :=
  Loc.pure (h.gl_res f hs)

theorem loc (h : Gen S G) {f : Y ⟶ X} {s} (hs : h.box.Gl f s) :
    Loc Y (fun _ g ↦ G (g ≫ f) (fun z ↦ s (g z))) :=
  hs

theorem passes (h : Gen S G) {B : Box X} {m : ∀ x, S x → B.stalk x}
    (k : ∀ ⦃Y⦄ ⦃f : Y ⟶ X⦄ ⦃s⦄, G f s → B.Gl f (fun y ↦ m (f y) (s y))) :
    Passes h.box B m :=
  fun _ _ _ hs ↦ B.descent _ ((h.loc hs).mono fun _ _ hg ↦ k hg)

/-- Construction when generating sections go through an evaluation map. -/
theorem of_eval (S : X.Pt → DG) (E : ∀ ⦃Y⦄, (Y ⟶ X) → DG)
    (ev : ∀ ⦃Y⦄ (f : Y ⟶ X) y, (E f).Hom (S (f y)))
    (hb : ∃ i, ∀ x, (S x).GE i)
    (he : ∀ ⦃Y⦄ (f : Y ⟶ X) (a : E f) ⦃Z⦄ (g : Z ⟶ Y),
      ∃ b, ∀ z, ev (g ≫ f) z b = ev f (g z) a)
    (hr : ∀ ⦃Y⦄ (f : Y ⟶ X) (P : ∀ y, S (f y) → Prop),
      (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ b z, P (g z) (ev (g ≫ f) z b)) → ∀ y m, P y m)
    (hs : ∀ ⦃Y⦄ (f : Y ⟶ X) (a : E f) (P : Y.Pt → Prop),
      (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, ev f (g z) a = 0) → ∀ z, P (g z)) →
        ∀ y, ev f y a = 0 → P y) :
    Gen S (fun _ f s ↦ ∃ a, ∀ y, ev f y a = s y) where
  bdd := hb
  gl_zero _ _ := ⟨0, fun _ ↦ map_zero _⟩
  gl_add := by
    rintro _ _ _ _ ⟨a,e⟩ ⟨b,g⟩
    exact ⟨a+b, fun _ ↦ by rw [map_add,e,g]⟩
  gl_neg := by
    rintro _ _ _ ⟨a,e⟩
    exact ⟨-a, fun _ ↦ by rw [map_neg,e]⟩
  gl_d := by
    rintro _ f _ ⟨a,e⟩
    exact ⟨(E f).d a, fun y ↦ by rw [← (ev f y).d_apply₀,e]⟩
  gl_part := by
    rintro _ f _ ⟨a,e⟩ i
    exact ⟨(E f).part i a, fun y ↦ by rw [← (ev f y).graded.part,e]⟩
  gl_res := by
    rintro _ f _ ⟨a,e⟩ _ g
    obtain ⟨b,d⟩ := he f a g
    exact ⟨b, fun z ↦ (d z).trans (e _)⟩
  realize _ f P k := hr f P fun _ g eg b ↦
    k g eg (fun z ↦ ev _ z b) ⟨b, fun _ ↦ rfl⟩
  sep := by
    rintro _ f s ⟨a,e⟩
    obtain rfl : s = _ := (funext e).symm
    exact hs f a

end Gen

/-! ## Constant boxes -/

theorem constGen (X : Land) (M : DG) (b : M.BddBelow) :
    Gen (fun _ : X.Pt ↦ M) (fun _ _ s ↦ ∃ a, ∀ y, a = s y) :=
  Gen.of_eval _ (fun _ _ ↦ M) (fun _ _ _ ↦ M.id)
    (b.imp fun _ h _ ↦ h)
    (fun _ _ a _ _ ↦ ⟨a, fun _ ↦ rfl⟩)
    (fun _ _ _ k y m ↦ k (𝟙 _) (.id _) m y)
    (fun _ _ _ _ k y e ↦ k (𝟙 _) (.id _) (fun _ ↦ e) y)

/-- Constant box. -/
@[instance_reducible]
def const (X : Land) (M : DG) (b : M.BddBelow) : Box X :=
  (constGen X M b).box

/-- Constant abelian group in degree zero. -/
@[instance_reducible]
def constant (X : Land) (T : Type) [AddCommGroup T] : Box X :=
  const X (DG.single T) ⟨0, (DG.single_single T 0).ge⟩

theorem constant_rawSingle (X : Land) (T : Type) [AddCommGroup T] :
    (constant X T).RawSingle 0 :=
  fun _ ↦ DG.single_single T 0

namespace const

variable {M : DG} {b : M.BddBelow}

theorem pull (f : Y ⟶ X) : (const X M b).pull f = const Y M b := rfl
theorem stalk (x : X.Pt) : (const X M b).stalk x = M := rfl

theorem gl (b : M.BddBelow) (f : Y ⟶ X) (m : M) :
    (const X M b).Gl f (fun _ ↦ m) :=
  (constGen X M b).gl ⟨m, fun _ ↦ rfl⟩

theorem loc {f : Y ⟶ X} {s : Y.Pt → M}
    (hs : (const X M b).Gl f s) :
    Loc Y (fun _ g ↦ ∃ m, ∀ z, m = s (g z)) :=
  (constGen X M b).loc hs

variable {A : Box X}

theorem passes {u : ∀ x, M → A.stalk x}
    (h : ∀ m, A.Gl (𝟙 X) (fun x ↦ u x m)) :
    Passes (const X M b) A u :=
  (constGen X M b).passes <| by
    rintro _ f s ⟨m, e⟩
    exact ((h m).res f).congr fun y ↦ congrArg (u (f y)) (e y)

/-- Unit. -/
def η (X : Land) (b : M.BddBelow) : M.Hom (const X M b).sec where
  toFun m := ⟨_, gl b _ m⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun _ _ h ↦ sec.deg_iff.mpr fun _ ↦ h
  d_map _ := rfl

@[simp] theorem η_apply (m : M) (x : X.Pt) : η X b m x = m := rfl

/-- Restrict along the unit. -/
def restrict : ((const X M b).raw A).Hom (M.iHom A.sec) :=
  (rsPair.comp (DG.id _) (η X b)).curry

@[simp] theorem restrict_apply (u : (const X M b).raw A) (m : M) (x) :
    restrict u m x = u x m := rfl

/-- Extend from the unit. -/
def lift (b : M.BddBelow) : (M.iHom A.sec).Hom ((const X M b).raw A) :=
  raw.assemble
    (fun x ↦ ((DG.iHom.eval M A.sec).post (A.eval x)).curry)
    (fun u ↦ passes fun m ↦ (u m).gl)

@[simp] theorem lift_apply (u : M.iHom A.sec) (x m) :
    lift b u x m = u m x := rfl

@[simp] theorem lift_restrict (u : (const X M b).raw A) :
    lift b (restrict u) = u := rfl
@[simp] theorem restrict_lift (u : M.iHom A.sec) :
    restrict (lift b u) = u := rfl

variable {N : DG}

/-- Between constant boxes. -/
def map (X : Land) (b : M.BddBelow) (c : N.BddBelow) :
    (M.iHom N).Hom ((const X M b).raw (const X N c)) :=
  raw.assemble (fun _ ↦ DG.id _) fun u ↦
    passes fun m ↦ gl c _ (u m)

@[simp] theorem map_apply (c : N.BddBelow) (u : M.iHom N) (x) :
    map X b c u x = u := rfl

end const

variable {A : Box X}

/-- Raw maps out of the constant integers are sections. -/
def atOne : ((constant X ℤ).raw A).Hom A.sec where
  toFun u := const.restrict u (1 : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_deg := DG.ofDeg_zero.mpr fun i u d ↦
    ((const.restrict.deg₀ d).ofDeg (DG.single_deg (1 : ℤ))).cast (zero_add _)
  d_map u := by
    change A.sec.d (const.restrict u (1 : ℤ)) = _
    rw [DG.iHom.d_map, DG.single_d, map_zero, add_zero, const.restrict.d_apply₀]
    rfl

@[simp] theorem atOne_apply (u : (constant X ℤ).raw A) (x) :
    atOne u x = u x (1 : ℤ) := rfl

/-- Inverse to `atOne`. -/
def fromInt : A.sec.Hom ((constant X ℤ).raw A) :=
  (const.lift _).comp (A.sec.smulPair ℤ).flip.curry

@[simp] theorem fromInt_apply (s : A.sec) (x) (n : ℤ) :
    fromInt s x n = n • s x := by
  change (A.sec.smulPair ℤ).flip s n x = _
  rw [DG.Pair.flip_right _ (DG.single_deg _), DG.par_zero]
  rfl

@[simp] theorem atOne_fromInt (s : A.sec) : atOne (fromInt s) = s :=
  sec.ext fun x ↦ (fromInt_apply s x 1).trans (one_smul _ _)

@[simp] theorem fromInt_atOne (u : (constant X ℤ).raw A) : fromInt (atOne u) = u := by
  refine raw.ext' fun x (n : ℤ) ↦ ?_
  rw [fromInt_apply, atOne_apply, ← map_zsmul, smul_eq_mul, mul_one]

theorem bijective_atOne :
    Function.Bijective (atOne (A := A)) :=
  ⟨Function.LeftInverse.injective fromInt_atOne,
    Function.RightInverse.surjective atOne_fromInt⟩

@[simp] theorem atOne_comp {B : Box X} (u : A.raw B) (v : (constant X ℤ).raw A) :
    atOne (u.comp v) = rs u (atOne v) := rfl

theorem atOne_rp (u : (constant X ℤ).raw A) (f : Y ⟶ X) :
    atOne (rp f u) = A.res f (atOne u) := rfl

namespace constant

variable {T U : Type} [AddCommGroup T] [AddCommGroup U]

theorem pull (f : Y ⟶ X) : (constant X T).pull f = constant Y T := rfl
theorem stalk (x : X.Pt) : (constant X T).stalk x = DG.single T := rfl

theorem gl (f : Y ⟶ X) (m : T) :
    (constant X T).Gl f (fun _ ↦ m) :=
  const.gl (M := DG.single T) ⟨0, (DG.single_single T 0).ge⟩ f m

theorem loc {f : Y ⟶ X} {s : Y.Pt → T}
    (hs : (constant X T).Gl f s) :
    Loc Y (fun _ g ↦ ∃ m, ∀ z, m = s (g z)) :=
  const.loc hs

def η (X : Land) : (DG.single T).Hom (constant X T).sec :=
  const.η X _

@[simp] theorem η_apply (m : T) (x : X.Pt) : η X m x = m := rfl

def map (X : Land) (u : T →+ U) : (constant X T).raw (constant X U) :=
  const.map X _ _ (DG.iHom.ofHom (DG.singleMap 0 u))

@[simp] theorem map_apply (u : T →+ U) (x m) :
    map X u x m = u m := rfl

theorem closed_map (X : Land) (u : T →+ U) : (map X u).Closed 0 :=
  ⟨raw.deg_iff.mpr fun _ ↦ DG.iHom.deg_ofHom (DG.singleMap 0 u),
    raw.cycle_iff.mpr fun _ ↦ DG.iHom.cycle_ofHom (DG.singleMap 0 u)⟩

end constant
end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
