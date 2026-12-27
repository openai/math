module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Implicit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ctx.Planks

/-! Slot calculations for writing down polynomial equations with values in sections. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx

variable {R S I J : Type} [CommRing R] [CommRing S]
variable {X : Sch R} {C : Ctx X}
variable {w z : C.Code}
variable {f : R →+* S} {B : Type 1} [CommRing B]

/-- Specialization of the palette, compatible with a choice of scalar extension. -/
structure Screen (C : Ctx X) (B : Type 1) [CommRing B] (f : R →+* S) where
  salt : S →+* B
  glaze : C.Palette →+* B
  compat : ∀ r, glaze (algebraMap R _ r) = salt (f r)

namespace Screen

def home (C : Ctx X) : Screen C C.Palette (.id R) :=
  ⟨algebraMap _ _, .id _, fun _ => rfl⟩

def bc (C : Ctx X) (f : R →+* S) : Screen C (C.bc f).Palette f :=
  ⟨algebraMap _ _, C.steep f, steep_algebraMap C f⟩

def lay (u : Screen C B f) [Fintype J] (v : J → C.Palette) (x : J → S) : B :=
  ∑ i, u.salt (x i) * u.glaze (v i)

lemma home_lay [Fintype J] (v : J → C.Palette) (x : J → R) :
    (home C).lay v x = ∑ i, x i • v i := by simp [lay,home,Algebra.smul_def]

lemma bc_lay [Fintype J] (v : J → C.Palette) (x : J → S) :
    (bc C f).lay v x = ∑ i, x i • C.steep f (v i) := by simp [lay,bc,Algebra.smul_def]

end Screen

abbrev Twin (A : Type*) := TrivSqZeroExt A A

def jet {A : Type*} (x y : A) : Twin A := ⟨x,y⟩

@[simp] lemma fst_jet {A : Type*} (x y : A) : (jet x y).fst = x := rfl
@[simp] lemma snd_jet {A : Type*} (x y : A) : (jet x y).snd = y := rfl

def twinMap (l : S →+* B) : Twin S →+* Twin B where
  toFun x := jet (l x.fst) (l x.snd)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

abbrev inc (B : Type*) [CommRing B] := TrivSqZeroExt.inlHom B B

def Screen.duo (u : Screen C B f) :
    Screen C (Twin B) ((inc S).comp f) where
  salt := twinMap u.salt
  glaze := (inc B).comp u.glaze
  compat r := by ext <;> simp [inc,twinMap,u.compat]

def dab (x y : I → S) : I → Twin S := fun i => jet (x i) (y i)

lemma page_duo {k : Type} [Field k] (g : R →+* k) (F : pageMap R I J) (x y : I → k) :
    F.app ((inc k).comp g) (dab x y) = dab (F.app g x) (slope g F x y) := by
  funext j
  refine TrivSqZeroExt.ext ?_ rfl
  exact congrFun (F.naturality (SplitSq.proj k k) (f := (inc k).comp g) rfl
    (dab x y)).symm j

lemma Screen.duo_lay [Fintype J] (u : Screen C B f) (v : J → C.Palette) (x y : J → S) :
    u.duo.lay v (dab x y) = jet (u.lay v x) (u.lay v y) := by
  classical
  unfold lay
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Finset.sum_insert h,ih]
    ext <;> simp [dab,duo,inc,twinMap]

/-- Polynomial parameterization, presented as a finite sum. -/
structure Stroke (C : Ctx X) (I : Type) where
  J : Type
  [small : Fintype J]
  v : J → C.Palette
  p : pageMap R I J

namespace Stroke

attribute [instance] Stroke.small

def Mono (w : C.Code) (s : Stroke C I) : Prop := ∀ j, Tone w (s.v j)

def tint (s : Stroke C I) (u : Screen C B f) (x : I → S) : B :=
  u.lay s.v (s.p.app f x)

instance : Sub (Stroke C I) where
  sub s t := ⟨s.J ⊕ t.J, Sum.elim s.v (- t.v), cap s.p t.p⟩

instance : Mul (Stroke C I) where
  mul s t := ⟨s.J × t.J, fun j => s.v j.1 * t.v j.2, {
    app a x j := s.p.app a x j.1 * t.p.app a x j.2
    naturality := by
      intros
      rw [s.p.naturality,t.p.naturality]
      exact funext fun _ => (map_mul ..).symm }⟩

instance : One (Stroke C I) where
  one := ⟨Unit, fun _ => 1, {
    app _ _ _ := 1
    naturality _ _ _ := funext fun _ => (map_one _).symm }⟩

def many (s : Stroke C I) : ℕ → Stroke C I
  | 0 => 1
  | n+1 => s.many n * s

variable {s t : Stroke C I}

lemma Mono.change (h : Mono w s) (e : w = z) : Mono z s := e ▸ h
lemma Mono.mul (h : Mono w s) (k : Mono z t) : Mono (w*z) (s*t) :=
  fun j => (h j.1).mul (k j.2)
lemma Mono.sub (h : Mono w s) (k : Mono w t) : Mono w (s-t) :=
  fun | .inl j => h j | .inr j => (k j).neg
lemma Mono.many (h : Mono w s) (n : ℕ) : Mono (w^n) (s.many n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => .one C
  | succ n ih => rw [pow_succ]; exact ih.mul h

variable (s t) (u : Screen C B f) (x : I → S)

@[simp] lemma tint_sub : (s-t).tint u x = s.tint u x - t.tint u x := by
  change u.lay (Sum.elim s.v (- t.v)) (Sum.elim (s.p.app f x) (t.p.app f x)) = _
  simp [tint,Screen.lay,Fintype.sum_sum_type,sub_eq_add_neg]

@[simp] lemma tint_mul : (s*t).tint u x = s.tint u x * t.tint u x := by
  change u.lay (fun j : s.J × t.J => s.v j.1 * t.v j.2)
    (fun j => s.p.app f x j.1 * t.p.app f x j.2) = _
  simp only [Screen.lay,tint,Fintype.sum_prod_type,map_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

@[simp] lemma tint_one : (1 : Stroke C I).tint u x = 1 := by
  change u.lay (fun _ : Unit => 1) (fun _ => 1) = _
  simp [Screen.lay]

@[simp] lemma tint_many (n : ℕ) : (s.many n).tint u x = (s.tint u x)^n := by
  induction n with
  | zero => simp [many]
  | succ n ih => rw [many,tint_mul,ih,pow_succ]

end Stroke

structure Cloth (C : Ctx X) where
  I : Type
  [small : Fintype I]
  v : I → C.Palette

namespace Cloth

attribute [instance] Cloth.small

def band (A : Cloth C) (p : A.I → I) : Stroke C I :=
  ⟨_, A.v, Sch.affineCoord p⟩

def Mono (w : C.Code) (A : Cloth C) : Prop := ∀ i, Tone w (A.v i)

def showAt (A : Cloth C) (u : Screen C B f) (x : A.I → S) : B := u.lay A.v x

def showHome (A : Cloth C) := A.showAt (Screen.home C)


variable {A : Cloth C}

@[simp] lemma showHome_eq (x : A.I → R) : A.showHome x = ∑ i, x i • A.v i :=
  Screen.home_lay ..

@[simp] lemma tint_band (p : A.I → I) (u : Screen C B f) (x : I → S) :
    (A.band p).tint u x = A.showAt u (x ∘ p) := rfl

lemma Mono.band (h : Mono w A) (p : A.I → I) : Stroke.Mono w (A.band p) := h

lemma Mono.tone (h : Mono w A) (x : A.I → R) : Tone w (A.showHome x) := by
  rw [showHome_eq]
  exact .sum fun _ _ => (h _).smul _

lemma Mono.bc (h : Mono w A) (f : R →+* S) (x : A.I → S) :
    Tone (Code.bc f w) (A.showAt (.bc C f) x) := by
  rw [showAt,Screen.bc_lay]
  exact .sum fun _ _ => ((h _).steep f).smul _

@[simp] lemma showAt_zero (u : Screen C B f) : A.showAt u 0 = 0 := by simp [showAt, Screen.lay]

lemma jet_show (u : Screen C B f) (x y : A.I → S) :
    A.showAt u.duo (dab x y) = jet (A.showAt u x) (A.showAt u y) := Screen.duo_lay ..

def Covers (w : C.Code) (d : R) (A : Cloth C) : Prop :=
  ∀ x, Tone w x → ∃ c, A.showHome c = d • x

structure Basis (w : C.Code) (A : Cloth C) : Prop where
  mono : Mono w A
  inj : Function.Injective A.showHome
  onto x : Tone w x → ∃ c, A.showHome c = x

lemma Basis.covers (h : Basis w A) : Covers w 1 A := by intro x t; rw [one_smul]; exact h.onto x t

/-- Matrix action, used with a matrix expressing the rows of a stroke in the output cloth. -/
def mix [Fintype I] (c : I → J → R) : pageMap R I J where
  app f x j := ∑ i, x i * f (c i j)
  naturality := by
    rintro S T _ _ a _ g rfl x
    funext j
    change (∑ i, g (x i) * g (a (c i j))) = g _
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => (map_mul ..).symm

lemma Covers.plot {d : R} (h : Covers w d A) {s : Stroke C I} (hs : Stroke.Mono w s) :
    ∃ F : pageMap R I A.I,
    ∀ {S : Type} [CommRing S] {f : R →+* S} {B : Type 1} [CommRing B]
      (u : Screen C B f) (x : I → S),
      A.showAt u (F.app f x) = u.salt (f d) * s.tint u x := by
  choose c hc using fun i => h _ (hs i)
  refine ⟨s.p ≫ mix c, fun {S} _ {f} _ _ u x => ?_⟩
  let p := s.p.app f x
  change (∑ j, u.salt (∑ i, p i * f (c i j)) * u.glaze (A.v j)) =
    u.salt (f d) * ∑ i, u.salt (p i) * u.glaze (s.v i)
  simp_rw [map_sum,Finset.sum_mul,map_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg u.glaze (hc i)
  simp only [showHome_eq,Algebra.smul_def,map_sum,map_mul,u.compat] at e
  simp_rw [mul_assoc, ← Finset.mul_sum,e,mul_left_comm (u.salt (p i))]

lemma Basis.plot (h : Basis w A) {s : Stroke C I} (hs : Stroke.Mono w s) :
    ∃ F : pageMap R I A.I,
    ∀ {S : Type} [CommRing S] {f : R →+* S} {B : Type 1} [CommRing B]
      (u : Screen C B f) (x : I → S),
      A.showAt u (F.app f x) = s.tint u x := by
  obtain ⟨F,hF⟩ := h.covers.plot hs
  exact ⟨F,fun u x => by simpa using hF u x⟩

lemma basis_of [Fintype I] (b : Module.Basis I R (wt w)) :
    Basis w ⟨I, fun i => b i⟩ where
  mono i := tone_of (b i)
  inj := by
    intro x y h
    rw [showHome_eq,showHome_eq] at h
    exact b.equivFun.symm.injective (by
      rw [b.equivFun_symm_apply,b.equivFun_symm_apply]; exact Subtype.ext (by simpa using h))
  onto x ht := by
    refine ⟨b.equivFun ⟨x,ht⟩, ?_⟩
    rw [showHome_eq]
    simpa only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul] using
      congrArg Subtype.val (b.sum_equivFun ⟨x,ht⟩)

end Cloth

variable {k : Type} [Field k]

lemma has_basis {Y : Sch k} {D : Ctx Y} (w : D.Code) [Module.Finite k (wt w)] :
    ∃ A, Cloth.Basis w A :=
  ⟨_, Cloth.basis_of (Module.finBasis k (wt w))⟩

variable {g : R →+* k} {D : Ctx (X.bc g)}
variable (i : D ⟶ C.bc g)

def dawn : Screen C D.Palette g where
  salt := algebraMap k _
  glaze := (retouch i).toRingHom.comp (C.steep g)
  compat _ := by simp

def sun : C.Code →* D.Code := (Code.restrict i).comp (Code.bc g)

def Cloth.dawned (A : Cloth C) : Cloth D :=
  ⟨A.I, fun j => (dawn i).glaze (A.v j)⟩

lemma show_dawn (A : Cloth C) (x : A.I → k) :
    A.showAt (dawn i) x = (A.dawned i).showHome x := rfl

structure Roll (w : C.Code) (A : Cloth C) : Prop where
  mono : Cloth.Mono w A
  cover : ∃ d, g d ≠ 0 ∧ Cloth.Covers w d A
  optimal : Cloth.Basis (sun i w) (A.dawned i)

section
variable [Algebra R k] {D : Ctx (X.bc (algebraMap R k))}
variable (i : D ⟶ C.bc (algebraMap R k))

def refineWt (w : (C.bc (algebraMap R k)).Code) : wt w ≃ₗ[k] wt (Code.restrict i w) :=
  let e := retouch_bijective i w
  LinearEquiv.ofBijective ((retouch i).toLinearMap.restrict e.mapsTo)
    ⟨fun x y h => Subtype.ext (e.injOn x.2 y.2 (congrArg Subtype.val h)), fun x =>
      let ⟨y,hy,h⟩ := e.surjOn x.2
      ⟨⟨y,hy⟩,Subtype.ext h⟩⟩

lemma has_roll [Module.Finite R (wt w)] [Module.Finite k (wt (sun i w))]
    (h : Transfer (liftWt w (algebraMap R k))) : ∃ A, Roll i w A := by
  let L : wt w →ₛₗ[algebraMap R k] wt (sun i w) := (refineWt i _).toLinearMap.comp (liftWt w (algebraMap R k))
  have hd : Transfer L := h.transport (.refl ..) (refineWt i _).symm fun _ =>
    ((refineWt i _).symm_apply_apply _).symm
  obtain ⟨n,v,b,hv⟩ := hd.lift_basis

  obtain ⟨d,dd,p⟩ := hd.denominator v (by rw [show L ∘ v = b from funext hv]; exact b.span_eq)
  let A : Cloth C := ⟨_, fun j => (v j).val⟩
  refine ⟨A,fun j => tone_of (v j),⟨d,dd,?_⟩,?_⟩
  · intro x hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp (p ⟨x,hx⟩)
    refine ⟨c,?_⟩
    rw [Cloth.showHome_eq]
    simpa using congrArg Subtype.val hc
  · change Cloth.Basis _ ⟨_, fun j => (L (v j)).val⟩
    simp_rw [hv]
    exact Cloth.basis_of b

end

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
