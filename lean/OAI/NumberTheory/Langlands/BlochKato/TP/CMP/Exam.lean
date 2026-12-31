module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# The finite-coefficient degree-one test (P9 compact comparison)

`exam` is a kernel on principal parts and nominal input, detected on firm tests.
It is the finite-coefficient object we count before passing to a limit in FIN.
It uses *raw* short edges only, not any long-edge or formal extension.

We totalize all spaces and maps. Good usage requires `Scene`, `Dye.Good`,
`Lens.Good` as appropriate.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

structure Scene (S : Finset VPlace) (h : ℝ) : Prop where
  pos : 0 < h
  arch (v) : Place.infinite v ∈ S
  avoids (q : FinPlace ℚ) : q.toPlace ∉ S → h ≤ Real.log (q.p.val : ℝ)

variable {R : Type} [Ring R] {W : Nominal R}
variable {M M' T T' : Coef}

def Dye.Unram (a : Dye M) (q : FinPlace ℚ) :=
  ∀ τ ∈ AbsGal.inertia q.Comp, ∀ x, a (q.loc.galMap τ) x = x

structure Dye.Good (a : Dye M) (S : Finset VPlace) : Prop extends a.Action where
  unram (q : FinPlace ℚ) : q.toPlace ∉ S → a.Unram q

/-- Coefficient intertwining. -/
def Dye.Maps (a : Dye M) (a' : Dye M') (f : M →+ M') :=
  ∀ g x, f (a g x) = a' g (f x)

/-- For a local connecting function T→M in homogeneous coordinates. -/
abbrev Lens (T M : Coef) := AbsGal ℚ → AbsGal ℚ → (T →+ M)

structure Lens.Good (l : Lens T M) (a : Dye M) (v : VPlace) : Prop where
  locallyConstant : IsLocallyConstant (Function.uncurry l)
  equiv (g h : AbsGal ℚ) (k : AbsGal v.Comp) (x) :
    l (g * v.loc.galMap k) (h * v.loc.galMap k) x =
      a (v.loc.galMap k)⁻¹ (l g h x)
  cocycle (g h k x) : l g k x = l g h x + l h k x

/-- Intertwining at T and M. -/
def Lens.Maps (l : Lens T M) (l' : Lens T' M') (e : T →+ T') (f : M →+ M') :=
  ∀ g h x, l' g h (e x) = f (l g h x)

namespace Curve.Fil

variable {C D : Curve R} (F : C.Fil) (G : D.Fil) (S : Finset VPlace)

def proj (f : C.Hom D) : F.P S →ₗ[R] G.P S :=
  if h : F.mer S ≤ (G.mer S).comap f.glob then f.onP S h else 0

lemma proj_mk (f : C.Hom D) (h : F.mer S ≤ (G.mer S).comap f.glob) (x) :
    F.proj G S f (C.mkP S _ x) = D.mkP S _ (fun v => f.loc v (x v)) := by
  rw [proj, dite_eq_left h]
  rfl

/-- Include and project one local component. -/
def light (v : ↥S) : C.L v →ₗ[R] F.P S :=
  C.mkP S (F.mer S) ∘ₗ LinearMap.single R (fun i : ↥S => C.L i) v

end Curve.Fil

namespace Album

variable (B : Album W)

/-- A local evaluation over each tuple of colors. -/
def Illuminates (X : Test) (v : VPlace) (f : Labels → T →+ M)
    (r : W.val T →ₗ[R] (B.curve M X).L v) :=
  ∀ g t, r t - B.nomL M X v (W.map (f g) t) ∈ B.shade M X v g

def beam (X : Test) (v : VPlace) (f : Labels → T →+ M) :
    W.val T →ₗ[R] (B.curve M X).L v :=
  if h : ∃ r, B.Illuminates X v f r then h.choose else 0

/-- The evaluation for a lens, in root coordinates. -/
def flash (a : Dye M) (v : VPlace) (l : Lens T M) (X : Test) (i j : ℕ) :=
  B.beam X v (fun g => (a (g X.root)).comp (l (g i) (g j)))

abbrev p (S) (M) (X : Fan) := (B.fil M X.test).P S

/-- Switched restriction on principal parts. -/
def send (S) (a : Dye M) {X Y} (k : X ≤ Y) :
    B.p S M Y →ₗ[R] B.p S M X :=
  (B.fil M Y.test).proj (B.fil M X.test) S (B.switch a (Fan.test_mono k))

def mapP (S) (f : M →+ M') (X) : B.p S M X →ₗ[R] B.p S M' X :=
  (B.fil M X.test).proj (B.fil M' X.test) S (B.map f _)

abbrev Paper (S) (M T : Coef) (J : Finset ℕ) :=
  W.val T × (∀ i : ↥J, B.p S M (Fan.vertex i))

section
variable (S : Finset VPlace) (h : ℝ) (a : Dye M) (v : ↥S) (l : Lens T M)
  (J : Finset ℕ)

def score (X : Fan) (i j : ↥J) (ki : X ≤ Fan.vertex i) (kj : X ≤ Fan.vertex j) :
    B.Paper S M T J →ₗ[R] B.p S M X :=
  B.send S a kj ∘ₗ LinearMap.proj j ∘ₗ LinearMap.snd _ _ _ -
    B.send S a ki ∘ₗ LinearMap.proj i ∘ₗ LinearMap.snd _ _ _ -
    (B.fil M X.test).light S v ∘ₗ B.flash a v l X.test i j ∘ₗ LinearMap.fst _ _ _

lemma score_apply (X : Fan) (i j : ↥J) (ki kj) (x) :
    B.score S a v l J X i j ki kj x =
      B.send S a kj (x.2 j) - B.send S a ki (x.2 i) -
      (B.fil M X.test).light S v (B.flash a v l X.test i j x.1) := rfl

def exam : Submodule R (B.Paper S M T J) :=
  ⨅ X, ⨅ (_ : Fan.Short X h), ⨅ (i : ↥J), ⨅ (j : ↥J),
      ⨅ (_ : X.face = {i.val, j.val}), ⨅ ki, ⨅ kj,
    LinearMap.ker (B.score S a v l J X i j ki kj)

lemma mem_exam (x : B.Paper S M T J) :
    x ∈ B.exam S h a v l J ↔
      ∀ X, Fan.Short X h → ∀ (i j : ↥J), X.face = {i.val, j.val} →
        ∀ ki kj, B.score S a v l J X i j ki kj x = 0 := by
  simp only [exam, Submodule.mem_iInf, LinearMap.mem_ker]

def mapPaper (e : T →+ T') (f : M →+ M') :
    B.Paper S M T J →ₗ[R] B.Paper S M' T' J :=
  (W.map e).prodMap (LinearMap.pi fun i => B.mapP S f _ ∘ₗ LinearMap.proj i)
end

/-- Compounded API for operating on principal parts. -/
structure Operates : Prop extends Basic B where
  exact : W.Exact
  mapP_id (S) (M : Coef) (X) (x : B.p S M X) : B.mapP S (AddMonoidHom.id M) X x = x
  mapP_add {M N : Coef} (f g : M →+ N) S X x :
    B.mapP S (f + g) X x = B.mapP S f X x + B.mapP S g X x
  mapP_comp {M N K : Coef} (g : N →+ K) (f : M →+ N) S X x :
    B.mapP S (g.comp f) X x = B.mapP S g X (B.mapP S f X x)
  mapP_exact {M N K : Coef} (f : M →+ N) (g : N →+ K) S X :
    Function.Exact f g → Function.Exact (B.mapP S f X) (B.mapP S g X)
  send_mk {M : Coef} {a : Dye M} {S h} {X Y : Fan} : Scene S h → a.Good S → X.Short h →
    ∀ k : X ≤ Y, ∀ x, B.send S a k ((B.curve M Y.test).mkP S _ x) =
      (B.curve M X.test).mkP S _ (fun v => (B.switch a (Fan.test_mono k)).loc v (x v))
  flash_ok {M T : Coef} {a : Dye M} {l : Lens T M} {v} :
    a.Action → l.Good a v →
    ∀ (X : Test) i j, i ∈ X.face → j ∈ X.face → B.Illuminates X v
      (fun g => (a (g X.root)).comp (l (g i) (g j))) (B.flash a v l X i j)

  mapP_score {M M' T T' : Coef} {a : Dye M} {a' : Dye M'} {l : Lens T M} {l' : Lens T' M'}
      {S h} {v : ↥(S : Finset VPlace)} :
    Scene S h → a.Good S → a'.Good S → l.Good a v → l'.Good a' v →
    ∀ (e : T →+ T') (f : M →+ M'), a.Maps a' f → l.Maps l' e f →
      ∀ J (X : Fan), X.Short h → ∀ i j ki kj x,
        B.mapP S f X (B.score S a v l J X i j ki kj x) =
          B.score S a' v l' J X i j ki kj (B.mapPaper S J e f x)

end Album

/-- Condition for testing only one star per pair of axes. -/
def TiledEdges (b : ℕ → ℝ) (J : Finset ℕ) (h : ℝ)
    (P : (X : Fan) → (i j : ↥J) → X ≤ Fan.vertex i → X ≤ Fan.vertex j → Prop) :=
  ∃ lo hi height : ℕ → ℝ,
    (∀ i ∈ J, lo i < hi i ∧ hi i - lo i < h / 2 ∧
      0 < height i ∧ b i < (hi i - lo i) * height i) ∧
    ∀ i j : ↥J, i < j → ∃ (X : Fan) (ki : X ≤ Fan.vertex i) (kj : X ≤ Fan.vertex j),
      X.face = {i.val, j.val} ∧ X.Short h ∧ P X i j ki kj ∧
      ∀ x : Box, (∀ k ∈ X.face, lo k ≤ x.t k ∧ x.t k ≤ hi k ∧ x.a k ≤ height k) →
        x ∈ X.mask

/-- Detection by selected edges. -/
def Album.Detects (B : Album W) (b : ℕ → ℝ) :=
  ∀ {M T : Coef} {a : Dye M} {l : Lens T M} {S h} {v : ↥(S : Finset VPlace)}
    {J : Finset ℕ},
    Scene S h → a.Good S → l.Good a v → 4 ≤ J.card →
      ∀ x : B.Paper S M T J,
      TiledEdges b J h (fun X i j ki kj => B.score S a v l J X i j ki kj x = 0) →
      x ∈ B.exam S h a v l J

/-! ## Amplification and some elementary consequences of the axioms -/

namespace Nominal.Exact
variable (e : W.Exact)
include e

lemma zero (x : W.val M) : W.map (0 : M →+ M') x = 0 := by
  simpa using e.add 0 (0 : M →+ M') x

lemma neg (f : M →+ M') (x) : W.map (-f) x = -(W.map f x) :=
  eq_neg_of_add_eq_zero_left (by rw [←e.add, neg_add_cancel, e.zero])

lemma nsmul (n : ℕ) (f : M →+ M') (x) : W.map (n • f) x = n • W.map f x := by
  induction n with
  | zero => rw [zero_smul, e.zero, zero_smul]
  | succ n ih => rw [succ_nsmul, e.add, ih, succ_nsmul]

lemma inj {f : M →+ M'} (h : Function.Injective f) : Function.Injective (W.map f) := by
  have hf : Function.Exact (0 : M →+ M) f := by
    intro y
    exact (map_eq_zero_iff f h).trans (by simp [eq_comm])
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := (e.exact _ _ hf y).mp hy
  exact e.zero x

lemma surj {f : M →+ M'} (h : Function.Surjective f) : Function.Surjective (W.map f) := by
  have hf : Function.Exact f (0 : M' →+ M') := fun y => iff_of_true rfl (h y)
  exact fun y => (e.exact _ _ hf y).mp (e.zero y)

end Nominal.Exact

namespace Album

abbrev pp (B : Album W) (S : Finset VPlace) (X : Fan) : Nominal R where
  val M := Ob.of R (B.p S M X)
  map f := B.mapP S f X

abbrev ll (B : Album W) (v : VPlace) (X : Test) : Nominal R where
  val M := (B.curve M X).L v
  map f := (B.map f X).loc v

variable {B : Album W}

lemma Operates.pp_exact (o : B.Operates) (S X) : (B.pp S X).Exact where
  id M := o.mapP_id S M X
  add f g := o.mapP_add f g S X
  comp g f := o.mapP_comp g f S X
  exact f g := o.mapP_exact f g S X

namespace Basic
variable (o : B.Basic)
include o

lemma loc_id (X v x) : (B.map (AddMonoidHom.id M) X).loc v x = x := by
  rw [o.map_id]; rfl

lemma loc_comp (X v) (g : M →+ M') (f : T →+ M) (x) :
    (B.map (g.comp f) X).loc v x = (B.map g X).loc v ((B.map f X).loc v x) := by
  rw [o.map_comp]; rfl

lemma ll_exact (v X) : (B.ll v X).Exact where
  id _ := o.loc_id X v
  add f g := o.map_add f g X v
  comp := o.loc_comp X v
  exact f g := o.loc_exact f g X v

lemma map_mer (f : M →+ M') (X S) :
    (B.fil M X).mer S ≤ ((B.fil M' X).mer S).comap (B.map f X).glob :=
  fun _ h => Curve.Fil.mem_mer _ |>.mpr fun v hv => by
    rw [← Curve.Hom.comm]
    exact o.map_tail _ _ _ _ ((Curve.Fil.mem_mer _).mp h v hv)

lemma mapP_mk (f : M →+ M') (X : Fan) (S x) :
    B.mapP S f X ((B.curve M X.test).mkP S _ x) =
    (B.curve M' X.test).mkP S _ (fun v => (B.map f _).loc v (x v)) :=
  Curve.Fil.proj_mk _ _ _ _ (o.map_mer ..) _

lemma map_nomL (f : M →+ M') (X v t) :
    (B.map f X).loc v (B.nomL M X v t) = B.nomL M' X v (W.map f t) := by
  unfold nomL
  rw [LinearMap.comp_apply, Curve.Hom.comm, o.map_nom]
  rfl

lemma plain_nomL {X Y : Test} (k : X ≤ Y) (v t) :
    (B.plain M k).loc v (B.nomL M Y v t) = B.nomL M X v t := by
  unfold nomL
  rw [LinearMap.comp_apply, Curve.Hom.comm, o.plain_nom]
  rfl

end Basic

variable {X Y Z : Test} {v : VPlace} {g : Labels} {a : Dye M}

/-- Agreement at a label (in Laurent sections). -/
def At (B : Album W) (g : Labels) (x y : (B.curve M X).L v) :=
  x - y ∈ B.shade M X v g

variable {x y z : (B.curve M X).L v}

lemma at_refl (x : (B.curve M X).L v) : B.At g x x := by simp [At]

lemma At.trans (h : B.At g x y) (k : B.At g y z) : B.At g x z := by
  simpa [At] using Submodule.add_mem _ h k

lemma At.symm (h : B.At g x y) : B.At g y x := by simpa [At] using Submodule.neg_mem _ h

lemma At.add {w} (h : B.At g x y) (k : B.At g z w) : B.At g (x+z) (y+w) := by
  unfold At
  rw [add_sub_add_comm]
  exact Submodule.add_mem _ h k

lemma At.sub {w} (h : B.At g x y) (k : B.At g z w) : B.At g (x-z) (y-w) := by
  unfold At
  rw [sub_sub_sub_comm]
  exact Submodule.sub_mem _ h k

namespace Basic

variable (o : B.Basic)
include o

lemma at_ext (h : ∀ g, B.At g x y) : x = y := sub_eq_zero.mp (o.detect h)

lemma at_off (h : g ∉ X.labels) : B.At g x y := by simp [At, o.off _ _ _ _ h]

lemma at_map (f : M →+ M') (h : B.At g x y) :
    B.At g ((B.map f X).loc v x) ((B.map f X).loc v y) := by
  unfold At
  rw [← map_sub]
  exact o.shade_map _ _ _ _ h

lemma at_plain (k : Y ≤ X) (h : B.At g x y) :
    B.At g ((B.plain M k).loc v x) ((B.plain M k).loc v y) := by
  unfold At
  rw [← map_sub]
  exact o.shade_plain _ _ _ _ h

lemma switch_at (ha : a.Action) (k : Y ≤ X) (g v x) :
    B.At g ((B.switch a k).loc v x)
      ((B.map (a (g Y.root * (g X.root)⁻¹)) Y).loc v ((B.plain M k).loc v x)) :=
  o.switches ha k v g x

lemma at_switch (ha : a.Action) (k : Y ≤ X) (h : B.At g x y) :
    B.At g ((B.switch a k).loc v x) ((B.switch a k).loc v y) :=
  (o.switch_at ha k g v x).trans
    ((o.at_map _ (o.at_plain k h)).trans (o.switch_at ha k g v y).symm)

lemma loc_ext {C : Curve R} {f₁ f₂ : C.Hom (B.curve M X)}
    (h : ∀ v x, f₁.loc v x = f₂.loc v x) : f₁ = f₂ := by
  obtain ⟨v⟩ := (inferInstance : Nonempty VPlace)
  have h₁ : f₁.glob = f₂.glob := LinearMap.ext fun x => (o.good ..).inj v (by
      rw [← Curve.Hom.comm, ← Curve.Hom.comm, h])
  have h₂ : f₁.loc = f₂.loc := funext fun w => LinearMap.ext (h w)
  cases f₁; cases f₂; congr

lemma switch_same (ha : a.Action) (k : X ≤ Y) (eq : X.root = Y.root) :
    B.switch a k = B.plain M k :=
  o.loc_ext fun v x => o.at_ext fun g => by
    have : a 1 = AddMonoidHom.id M := AddMonoidHom.ext ha.one
    simpa [eq, this, o.loc_id] using o.switch_at ha k g v x

lemma switch_id (ha : a.Action) (X) : B.switch a (le_refl X) = .id _ := by
  rw [o.switch_same ha _ rfl, o.plain_id]

lemma loc_cross (f : M →+ M') (k : X ≤ Y) (v y) :
    (B.plain M' k).loc v ((B.map f Y).loc v y) =
      (B.map f X).loc v ((B.plain M k).loc v y) :=
  congrArg (fun d => Curve.Hom.loc d v y) (o.cross f k)

lemma switch_comp (ha : a.Action) (k : X ≤ Y) (m : Y ≤ Z) :
    B.switch a (k.trans m) = (B.switch a k).comp (B.switch a m) := by
  refine Eq.symm (o.loc_ext fun v z => o.at_ext fun g => ?_)
  refine (o.switch_at ha k g v _).trans ((o.at_map _ (o.at_plain k (o.switch_at ha m g v z))).trans ?_)
  rw [o.loc_cross, ← o.loc_comp,
    show (a _).comp (a _) = a (g X.root * (g Z.root)⁻¹) from
      AddMonoidHom.ext fun x => by rw [AddMonoidHom.comp_apply, ← ha.mul]; simp [mul_assoc]]
  have j := (o.switch_at ha (k.trans m) g v z).symm
  rw [o.plain_comp M k m] at j
  exact j

lemma switch_cross {a' : Dye M'} (ha : a.Action) (ha' : a'.Action) (k : X ≤ Y)
    {f : M →+ M'} (hf : a.Maps a' f) :
    (B.switch a' k).comp (B.map f Y) = (B.map f X).comp (B.switch a k) :=
  o.loc_ext fun v y => o.at_ext fun g => by
    refine (o.switch_at ha' k g v _).trans ?_
    have j := (o.at_map f (o.switch_at ha k g v y)).symm
    have e t : f.comp (a t) = (a' t).comp f := AddMonoidHom.ext (hf t)
    rw [← o.loc_comp, e, o.loc_comp, ← o.loc_cross] at j
    exact j

end Basic

end Album

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
