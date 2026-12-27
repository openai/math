module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Cast

/-!
# Bridges

Actions on underlying rational sheaves on a slice, together with
compatible actions on p-adic realizations. We stay throughout in
matrices touching projectors (i.e. Raw). The extension of an integral
slice action is such a bridge. Besides the adic realized equations,
we need equations of actual bridges, e.g. to see descent of moving
leg actions to the Lie quotient. These are detected on faces since
rational embeds in adic. Here this is used for a basic factorization
rule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

open Log
attribute [-simp] End.one_def End.mul_def

variable {r : Realization} (U : r.sat.C) {p : Nat.Primes}

def hereQ : r.AQ →+* End ((r.W.generic).over U) :=
  ((r.sat.over U).mapEndRingHom _).comp (spin r)

abbrev nearQ := Raw.baseChange (hereQ U)

abbrev faceFunctor (p : Nat.Primes) := Raw.baseChange (r.af p) ⋙ nearFunctor r U p

abbrev line (p : Nat.Primes) := (r.sat.over U).map (r.W.toAdic p)

section
variable {U} {i j k : Type}

def Agrees (m : Matrix i j (End (r.W.generic.over U))) (n : Matrix i j (Operators r U p)) :=
  ∀ a b, (m a b).coeHom ≫ line U p = line U p ≫ (n a b).val.coeHom

lemma Agrees.ext {m m' : Matrix i j (End (r.W.generic.over U))}
    {n : Matrix i j (Operators r U p)}
    (h : Agrees m n) (h' : Agrees m' n) :
    m = m' :=
  Matrix.ext fun _ _ => End.coeHom_injective (by rw [← cancel_mono (line U p), h, h'])

lemma Agrees.mul [Fintype j] {m : Matrix i j (End (r.W.generic.over U))}
    {n : Matrix i j (Operators r U p)}
    {m' : Matrix j k (End (r.W.generic.over U))}
    {n' : Matrix j k (Operators r U p)}
    (h : Agrees m n) (h' : Agrees m' n') :
    Agrees (m * m') (n * n') := by
  intro a b
  rw [Matrix.mul_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
    End.coeHom_sum, End.coeHom_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Subring.coe_mul, End.coeHom_mul, End.coeHom_mul,
    Category.assoc, h, ← Category.assoc, h', Category.assoc]

end

structure Bridge (X Y : Raw r.AQ) where
  bare : (nearQ U).obj X ⟶ (nearQ U).obj Y
  face (p : Nat.Primes) : (faceFunctor U p).obj X ⟶ (faceFunctor U p).obj Y
  agrees p : Agrees bare.matrix (face p).matrix

namespace Bridge

variable {U} {X Y Z : Raw r.AQ}

lemma ext {f g : Bridge U X Y} (h : ∀ p, f.face p = g.face p) : f = g := by
  obtain ⟨x, u, xu⟩ := f
  obtain ⟨y, v, yv⟩ := g
  have e : u = v := funext h
  cases e
  have e : x = y := Proj.Hom.ext_matrix ((xu default).ext (yv default))
  cases e
  rfl

def comp (f : Bridge U X Y) (g : Bridge U Y Z) : Bridge U X Z where
  bare := f.bare ≫ g.bare
  face p := f.face p ≫ g.face p
  agrees p := (g.agrees p).mul (f.agrees p)

lemma face_comp (f : Bridge U X Y) (g : Bridge U Y Z) (p) :
    (f.comp g).face p = f.face p ≫ g.face p := rfl

variable (U)

/-- Any arithmetic arrow gives a bridge. -/
def send (x : X ⟶ Y) : Bridge U X Y where
  bare := (nearQ U).map x
  face p := (faceFunctor U p).map x
  agrees p i j := by
    change (r.sat.over U).map ((spin r) (x.matrix i j)).coeHom ≫ _ =
      _ ≫ (r.sat.over U).map _
    rw [line, ← Functor.map_comp, ← Functor.map_comp, spin_ad]
    rfl

lemma face_send (x : X ⟶ Y) (p) :
    (send U x).face p = (faceFunctor U p).map x := rfl

private lemma agrees_proj (p) (X : Raw r.AQ) :
    Agrees ((nearQ U).obj X).proj ((faceFunctor U p).obj X).proj :=
  (send U (𝟙 X)).agrees p

variable {U}

def make (x : Matrix Y.shape X.shape (End (r.W.generic.over U)))
    (g : ∀ p, (faceFunctor U p).obj X ⟶ (faceFunctor U p).obj Y)
    (h : ∀ p, Agrees x (g p).matrix) : Bridge U X Y where
  bare := Raw.hom x (by
    have m := (h default).mul (agrees_proj U default X)
    erw [(g default).right_matrix] at m
    exact m.ext (h default)) (by
    have m := (agrees_proj U default Y).mul (h default)
    erw [(g default).left_matrix] at m
    exact m.ext (h default))
  face := g
  agrees := h

open SliceR

lemma extend_agree (x : BaseOp r U) (p) :
    (frac none).map x.coeHom ≫ line U p =
      line U p ≫ (enter r U p x).val.coeHom := by
  apply Fracs.hom_ext (Frac.isLocal_of_field (sliceScale r U p))
  erw [Fracs.ι_map_assoc]
  have t := (enter_disc r U p x).symm
  erw [Functor.map_comp, Category.assoc] at t
  exact t

/-- Extension of an integral slice operator. -/
def play {X Y : Raw r.A} (f : r.Cast U X Y) : Bridge U X.rational Y.rational :=
  make ((sliceMatrix f).map ((frac none).mapEndRingHom _)) (fun p => perform p f)
    (fun p _ _ => extend_agree _ p)

lemma face_play {X Y : Raw r.A} (f : r.Cast U X Y) (p) :
    (play f).face p = perform p f := rfl

lemma keeps (b : Bridge U X Y) (p i j)
    {x} (hx : x ∈ rationalInputs r U p) :
    sectionAction r U p ((b.face p).matrix i j) x ∈ rationalInputs r U p := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, SliceR.congr_apply (b.agrees p i j) (𝟙 U) y⟩

/-- Factor a bridge through a split quotient when it factors at every face. -/
lemma desc (a : X ⟶ Y) (s : Y ⟶ X) (e : s ≫ a = 𝟙 _)
    (f : Bridge U X Z)
    (t : ∀ p, (faceFunctor U p).obj Y ⟶ (faceFunctor U p).obj Z)
    (h : ∀ p, f.face p = (faceFunctor U p).map a ≫ t p) :
    ∃ g : Bridge U Y Z, f = (send U a).comp g ∧ ∀ p, g.face p = t p := by
  have cut : f = (send U a).comp ((send U s).comp f) := by
    refine ext fun p => ?_
    rw [face_comp, face_comp, h, face_send, face_send,
      ← Category.assoc _ _ (t p), ← Functor.map_comp, e, (faceFunctor U p).map_id, Category.id_comp]
  obtain ⟨g, eg⟩ : ∃ g, f = (send U a).comp g := ⟨_, cut⟩
  refine ⟨g, eg, fun p => ?_⟩
  have b := congrArg (face · p) eg
  rw [h, face_comp, face_send] at b
  have d := congrArg ((faceFunctor U p).map s ≫ ·) b.symm
  rwa [← Category.assoc, ← Category.assoc _ _ (t p), ← Functor.map_comp, e,
    (faceFunctor U p).map_id, Category.id_comp, Category.id_comp] at d

/-- Factor a bridge through a split sub when it factors at every face. -/
lemma lift (a : Y ⟶ Z) (s : Z ⟶ Y) (e : a ≫ s = 𝟙 _)
    (f : Bridge U X Z)
    (t : ∀ p, (faceFunctor U p).obj X ⟶ (faceFunctor U p).obj Y)
    (h : ∀ p, f.face p = t p ≫ (faceFunctor U p).map a) :
    ∃ g : Bridge U X Y, f = g.comp (send U a) ∧ ∀ p, g.face p = t p := by
  have cut : f = (f.comp (send U s)).comp (send U a) := by
    refine ext fun p => ?_
    rw [face_comp, face_comp, h, face_send, face_send,
      Category.assoc (t p), ← Functor.map_comp, e, (faceFunctor U p).map_id, Category.comp_id]
  obtain ⟨g, eg⟩ : ∃ g : Bridge U X Y, f = g.comp (send U a) := ⟨_, cut⟩
  refine ⟨g, eg, fun p => ?_⟩
  have b := congrArg (face · p) eg
  rw [h, face_comp, face_send] at b
  have d := congrArg (· ≫ (faceFunctor U p).map s) b.symm
  rwa [Category.assoc, Category.assoc (t p), ← Functor.map_comp, e,
    (faceFunctor U p).map_id, Category.comp_id, Category.comp_id] at d

end Bridge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
