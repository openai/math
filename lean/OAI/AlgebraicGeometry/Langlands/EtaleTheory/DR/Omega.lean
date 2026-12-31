module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Complex
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Unramified
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff

/-! # Affine coefficients of forms -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open Forms

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {f : R →+* A} {g : S →+* B} {I J L : Band} {i j k : ℕ}

lemma allows_r (f : R →+* A) (σ : A →+* B) : Allows f (σ.comp f) σ :=
  .of_comm (RingHom.id _) _ (fun _ => rfl)

variable {T C : Type} [CommRing T] [CommRing C] {p : T →+* C}

lemma transition_comp {σ : A →+* B} {φ : B →+* C}
    (l : J ≤ I) (m : L ≤ J)
    (h : Allows f g σ) (h' : Allows g p φ)
    (x : piece I f i) :
    (transition m h').f i ((transition l h).f i x) =
      (transition (m.trans l) (h'.comp h)).f i x :=
  val_ext fun w => by
    rw [val_transition _ _ _ w, val_transition _ _ _ w,
      val_transition _ _ _ (m.2 _ w), Forms.map_comp _ h _ h']

/-- Relative forms as an affine coefficient. -/
abbrev omega (I : Band) (R : Type) [CommRing R] : AffCoeff R where
  val := complex I
  r f σ := transition le_rfl (allows_r f σ)
  r_id f _ x := val_ext fun w =>
    (val_transition le_rfl (.id f) x w).trans (Forms.map_id _ _)
  r_r f σ φ _ x := transition_comp le_rfl le_rfl
    (allows_r f σ) (allows_r _ φ) x

lemma val_r (σ : A →+* B) (x : piece I f i) :
    val (((omega I R).r f σ).f i x) = map σ (allows_r f σ) (val x) := by
  by_cases hx : x = 0
  · simp [hx]
  exact val_transition le_rfl (allows_r f σ) x (active hx).2

lemma val_res (σ : A →+* B) {z : R →+* B} (h : σ.comp f = z)
    (x : piece I f i) :
    val (((omega I R).res σ h).f i x) = map σ (h ▸ allows_r f σ) (val x) := by
  subst z; exact val_r ..

def pair (R : Type) [CommRing R] (s : Sends I J L) :
    (omega I R).Pair (omega J R) (omega L R) where
  app := prod s
  natural _ _ _ _ _ _ _ _ := val_ext fun w => by
    rw [val_r, val_prod _ _ _ _ w, map_mul, val_prod _ _ _ _ w, val_r, val_r]

lemma val_pair (s : Sends I J L) (e : i+j=k) (x : piece I f i) (y : piece J f j)
    (w : L.sees k) :
    val (((pair R s).app f).cup e x y) = val x * val y := val_prod s e x y w

def drop (R : Type) [CommRing R] (l : J ≤ I) : (omega I R).Hom (omega J R) where
  app f := transition l (.id f)
  natural f σ _ x :=
    (transition_comp l le_rfl (.id f) (allows_r f σ) x).trans
      (transition_comp le_rfl l (allows_r f σ) (.id _) x).symm

lemma val_drop (l : J ≤ I) (x : piece I f i) (w : J.sees i) :
    val (((drop R l).app f).f i x) = val x :=
  (val_transition l (.id f) _ w).trans (Forms.map_id _ _)

lemma allows_change (σ : R →+* S) (g : S →+* A) :
    Allows (g.comp σ) g (RingHom.id _) :=
  .of_comm σ _ (fun _ => rfl)

/-- Change of base. -/
def change (I) (σ : R →+* S) : (omega I R).Along (omega I S) σ (.id S) where
  app g := transition le_rfl (allows_change σ g)
  natural g φ _ x :=
    (transition_comp le_rfl le_rfl (allows_change σ g) (allows_r g φ) x).trans
      (transition_comp le_rfl le_rfl (allows_r (g.comp σ) φ)
        (allows_change σ (φ.comp g)) x).symm

lemma val_change (σ : R →+* S) (g : S →+* B) (x : piece I (g.comp σ) i) :
    val (((change I σ).app g).f i x) =
      map (RingHom.id _) (allows_change σ g) (val x) := by
  by_cases hx : x = 0
  · subst x; erw [map_zero, map_zero]
  exact val_transition le_rfl (allows_change σ g) x (active hx).2

lemma transition_id (x : piece I f i) :
    (transition le_rfl (.id f)).f i x = x := (omega I R).r_id f i x

lemma change_bijective {σ : R →+* S} (hσ : σ.FormallyUnramified)
    (g : S →+* A) (i) :
    Function.Bijective (((change I σ).app g).f i) := by
  let a : Allows g (g.comp σ) (RingHom.id _) := .of_unramified hσ
  refine ⟨Function.LeftInverse.injective (g := (transition le_rfl a).f i) ?_,
    fun y => ⟨(transition le_rfl a).f i y, ?_⟩⟩
  · exact fun x =>
      (transition_comp le_rfl le_rfl (allows_change σ g) a x).trans (transition_id x)
  · exact (transition_comp le_rfl le_rfl a (allows_change σ g) y).trans (transition_id y)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
