module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel

/-!
# Radices on tapes and their quotients; two-prime complex

The complex only needs radices (monic, commuting, spanning in pairs).
Both the tapes and profile quotients, with rational kernels, have this structure
(`Rhythm`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Tape
open H SharedCat

/-- Structure for the two-prime complex. -/
structure Rhythm (A : Arith) where
  obj : ℝ → A.C
  bundle (w : ℝ) : Bundle (obj w)
  radix : Nat.Primes → (w v : ℝ) → (obj w ⟶ obj v)
  radix_self (p : Nat.Primes) (w) : radix p w w = 𝟙 _
  radix_comp (p : Nat.Primes) {w v u} : w ≤ v → v ≤ u →
    radix p w v ≫ radix p v u = radix p w u
  radix_comm (p q : Nat.Primes) {w v u v'} : w ≤ v → v ≤ u → v - w = u - v' →
    radix p w v ≫ radix q v u = radix q w v' ≫ radix p v' u
  mono_radix (p : Nat.Primes) {w v} : w ≤ v → Mono (radix p w v)
  epi_desc_radix {p q : Nat.Primes} {w v u} : p ≠ q → w ≤ u → v ≤ u → u = w + v →
    Epi (biprod.desc (radix p w u) (radix q v u))

attribute [instance] Rhythm.bundle

attribute [reassoc] Rhythm.radix_comp Rhythm.radix_comm

/-- Choice of primes and step. -/
structure Beat where
  r : Nat.Primes
  t : Nat.Primes
  ne : r ≠ t
  a : ℝ
  nonneg : 0 ≤ a

lemma Beat.le (D : Beat) (w : ℝ) : w ≤ w + D.a := le_add_of_nonneg_right D.nonneg

variable {A : Arith}

namespace Rhythm

variable (R : Rhythm A) (w : ℝ) (D : Beat)

/-- The two-prime complex. -/
def koszul : ShortComplex A.C :=
  .mk (biprod.lift (R.radix D.r w (w+D.a)) (R.radix D.t w (w+D.a)))
    (biprod.desc (R.radix D.t _ (w+D.a+D.a)) (-R.radix D.r _ _)) (by
      rw [biprod.lift_desc, Preadditive.comp_neg, R.radix_comm D.r D.t
        (v' := w+D.a) (D.le _) (D.le _) (by ring), add_neg_cancel])

instance : Mono (R.koszul w D).f := by
  dsimp [koszul]
  refine @mono_of_mono _ _ _ _ _ _ biprod.fst ?_
  rw [biprod.lift_fst]
  exact R.mono_radix D.r (D.le _)

lemma map_desc {X Y X' Y' Z : A.C} (f : X ⟶ X') (g : Y ⟶ Y') (a : X' ⟶ Z) (b : Y' ⟶ Z) :
    biprod.map f g ≫ biprod.desc a b = biprod.desc (f ≫ a) (g ≫ b) := by
  ext <;> simp

lemma desc_comp {X Y Z W : A.C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    biprod.desc f g ≫ h = biprod.desc (f ≫ h) (g ≫ h) := by
  ext <;> simp

lemma epi_g (hw : 0 ≤ w) : Epi (R.koszul w D).g := by
  dsimp [koszul]
  refine @epi_of_epi _ _ _ _ _ (biprod.map (𝟙 _) (-R.radix D.r D.a _)) _ ?_
  rw [map_desc, Category.id_comp, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    R.radix_comp D.r (by linarith) (D.le _)]
  exact R.epi_desc_radix D.ne.symm (D.le _) (by linarith [D.nonneg]) rfl

/-- Kernel of the second arrow. -/
def V : A.C := (R.koszul w D).cycles

def unit : R.obj w ⟶ R.V w D := (R.koszul w D).toCycles

instance : Mono (R.unit w D) := by
  change Mono (R.koszul w D).toCycles
  refine @mono_of_mono _ _ _ _ _ _ (R.koszul w D).iCycles ?_
  rw [ShortComplex.toCycles_i]
  infer_instance

def ι : R.V w D ⟶ R.obj (w+D.a) ⊞ R.obj (w+D.a) := (R.koszul w D).iCycles

instance : Mono (R.ι w D) := by change Mono (R.koszul w D).iCycles; infer_instance

@[reassoc] lemma unit_ι :
    R.unit w D ≫ R.ι w D = biprod.lift (R.radix D.r w _) (R.radix D.t w _) :=
  (R.koszul w D).toCycles_i

def fst : R.V w D ⟶ R.obj (w+D.a) := R.ι w D ≫ biprod.fst
def snd : R.V w D ⟶ R.obj (w+D.a) := R.ι w D ≫ biprod.snd

@[reassoc] lemma unit_fst : R.unit w D ≫ R.fst w D = R.radix D.r _ _ := by
  rw [fst, unit_ι_assoc, biprod.lift_fst]

@[reassoc] lemma unit_snd : R.unit w D ≫ R.snd w D = R.radix D.t _ _ := by
  rw [snd, unit_ι_assoc, biprod.lift_snd]

@[reassoc] lemma condition :
    R.fst w D ≫ R.radix D.t _ (w+D.a+D.a) = R.snd w D ≫ R.radix D.r _ _ := by
  have e : R.ι w D = biprod.lift (R.fst w D) (R.snd w D) := by
    ext <;> simp [fst,snd]
  have z : R.ι w D ≫ biprod.desc (R.radix D.t _ (w+D.a+D.a)) (-R.radix D.r _ _) = 0 :=
    (R.koszul w D).iCycles_g
  rwa [e, biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero] at z

variable {X : A.C} (x y : X ⟶ R.obj (w+D.a))
  (h : x ≫ R.radix D.t _ (w+D.a+D.a) = y ≫ R.radix D.r _ _)

include h in
def lift : X ⟶ R.V w D :=
  (R.koszul w D).liftCycles (biprod.lift x y) (by
    dsimp [koszul]
    rw [biprod.lift_desc, Preadditive.comp_neg, h, add_neg_cancel])

@[reassoc] lemma lift_ι : R.lift w D x y h ≫ R.ι w D = biprod.lift x y :=
  (R.koszul w D).liftCycles_i _ _

@[reassoc] lemma lift_fst : R.lift w D x y h ≫ R.fst w D = x := by
  rw [fst, lift_ι_assoc, biprod.lift_fst]

@[reassoc] lemma lift_snd : R.lift w D x y h ≫ R.snd w D = y := by
  rw [snd, lift_ι_assoc, biprod.lift_snd]

lemma isPullback :
    IsPullback (R.fst w D) (R.snd w D) (R.radix D.t _ (w+D.a+D.a)) (R.radix D.r _ _) := by
  refine .mk' (R.condition w D) ?_ fun _ a b e => ⟨_,R.lift_fst w D a b e, R.lift_snd ..⟩
  intro Y l r h₁ h₂
  rw [← cancel_mono (R.ι w D)]
  ext <;> rw [Category.assoc, Category.assoc]
  · exact h₁
  · exact h₂

instance : Mono (R.fst w D) :=
  (R.isPullback w D).mono_fst_of_mono (R.mono_radix _ (D.le _))
instance : Mono (R.snd w D) :=
  (R.isPullback w D).mono_snd_of_mono (R.mono_radix _ (D.le _))

variable {w} {v : ℝ}

def shift (p : Nat.Primes) (h : w ≤ v) : R.V w D ⟶ R.V v D :=
  R.lift v D (R.fst w D ≫ R.radix p _ _) (R.snd w D ≫ R.radix p _ _) (by
    have h' : w+D.a ≤ v+D.a := by gcongr
    have e : (v+D.a) - (w+D.a) = (v+D.a+D.a) - (w+D.a+D.a) := by ring
    rw [Category.assoc, Category.assoc, R.radix_comm p D.t h' (D.le _) e,
      R.radix_comm p D.r h' (D.le _) e, R.condition_assoc])

@[reassoc] lemma shift_fst (p : Nat.Primes) (h : w ≤ v) :
    R.shift D p h ≫ R.fst v D = R.fst w D ≫ R.radix p _ _ :=
  R.lift_fst ..

@[reassoc] lemma shift_snd (p : Nat.Primes) (h : w ≤ v) :
    R.shift D p h ≫ R.snd v D = R.snd w D ≫ R.radix p _ _ :=
  R.lift_snd ..

@[reassoc] lemma unit_shift (p : Nat.Primes) (h : w ≤ v) :
    R.unit w D ≫ R.shift D p h = R.radix p _ _ ≫ R.unit v D := by
  rw [← cancel_mono (R.fst v D), Category.assoc, Category.assoc,
    shift_fst, unit_fst_assoc, unit_fst]
  exact (R.radix_comm p D.r h (D.le _) (by ring)).symm

instance : Bundle (R.V w D) := Bundle.of_mono (R.fst w D) inferInstance

lemma vShortExact (hw : 0 ≤ w) :
    (ShortComplex.mk (R.ι w D) (R.koszul w D).g
      (R.koszul w D).iCycles_g).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (R.koszul w D).cyclesIsKernel
    mono_f := inferInstanceAs (Mono (R.ι w D))
    epi_g := R.epi_g _ _ hw }

lemma mass_V (hw : 0 ≤ w) :
    mass (R.V w D) = 2 * mass (R.obj (w+D.a)) - mass (R.obj (w+D.a+D.a)) := by
  rw [two_mul, ← mass_biprod, eq_sub_iff_add_eq]
  exact (mass_shortExact (R.vShortExact D hw)).symm

lemma deg_V (hw : 0 ≤ w) :
    deg (R.V w D) = 2 * deg (R.obj (w+D.a)) - deg (R.obj (w+D.a+D.a)) := by
  rw [two_mul, ← deg_biprod, eq_sub_iff_add_eq]
  exact (deg_shortExact (R.vShortExact D hw)).symm

end Rhythm

variable (T : Tape A) [T.Base]

def rhythm : Rhythm A where
  obj := T.obj
  bundle _ := by infer_instance
  radix := T.radix
  radix_self := by exact T.radix_self
  radix_comp r _ _ _ := by exact T.radix_comp r
  radix_comm p q _ _ _ _ := by exact T.radix_comm p q
  mono_radix r _ _ := by exact T.mono_radix r
  epi_desc_radix n l l' e := by
    have := T.iso_desc_radix n (by linarith) (by linarith) e
    infer_instance

structure Tuned (p : Profile) : Prop where
  nonneg : 0 ≤ p
  rational (w : ℝ) : Rational (T.kernel w p)

namespace Tuned

variable {T} {p : Profile} (h : T.Tuned p) {w v : ℝ}

include h in
@[reassoc] private lemma sq (r : Nat.Primes) (l : w ≤ v) :
    faceπ (T.kernel w p) ≫ faceMap (T.radix r w v) _ _ =
      T.radix r w v ≫ faceπ (T.kernel v p) :=
  faceπ_faceMap (h.rational _) (pushCut_le_iff.mpr (T.pull_radix_kernel r l h.nonneg).ge)

def rhythm : Rhythm A where
  obj w := face (T.kernel w p)
  bundle w := by exact (h.rational w).bundle_face
  radix r w v := faceMap (T.radix r w v) _ _
  radix_self r w := by rw [radix_self, faceMap_id]
  radix_comp r _ _ _ l l' := by
    rw [← cancel_epi (faceπ _), sq_assoc h r l, sq h r l',
      sq h r (l.trans l'), ← Category.assoc, T.radix_comp r l l']
  radix_comm r t _ _ _ _ l l' e := by
    rw [← cancel_epi (faceπ _), sq_assoc h r l, sq h t l',
      sq_assoc h t, sq h r, ← Category.assoc, ← Category.assoc,
      T.radix_comm r t l l' e] <;> linarith
  mono_radix r _ _ l := by exact mono_faceMap (h.rational _) (T.pull_radix_kernel r l h.nonneg)
  epi_desc_radix {r t w v u} n l l' e := by
    refine @epi_of_epi _ _ _ _ _ (biprod.map (faceπ _) (faceπ _)) _ ?_
    rw [Rhythm.map_desc, sq h r l, sq h t l', ← Rhythm.desc_comp]
    have := T.iso_desc_radix n (by linarith) (by linarith) e
    infer_instance

lemma mass (hw : p.mu ≤ w) : mass (h.rhythm.obj w) = p.mu := by
  dsimp [rhythm]
  rw [(h.rational w).mass_face, T.mass_obj, T.size_kernel w h.nonneg,
    posPart_of_nonneg ((Profile.mu_nonneg h.nonneg).trans hw),
    posPart_of_nonneg (sub_nonneg.mpr hw)]
  ring

def π (w : ℝ) : T.obj w ⟶ h.rhythm.obj w := faceπ (T.kernel w p)

instance : Epi (h.π w) := by change Epi (faceπ (T.kernel w p)); infer_instance

@[reassoc] lemma faceπ_radix (r : Nat.Primes) (l : w ≤ v) :
    h.π w ≫ h.rhythm.radix r w v = T.radix r w v ≫ h.π v :=
  sq h r l

end Tuned

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
