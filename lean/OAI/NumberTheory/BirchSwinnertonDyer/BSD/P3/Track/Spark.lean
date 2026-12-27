module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Ribbon

/-!
# The refining operators

Indexed by unary projection data, and (if c=p) absolute constants
and clock events.
We transport both at once.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Common.Hodge
open scoped Cut RootOrder

variable {c p : Nat.Primes} {I J : Type}

/-- Labels for the operators which will contribute to the refined support. -/
inductive Lamp (c p : Nat.Primes) (I : Type) where
  | unary (mode : SeatMode p) (i : I) (f : Cut (Duration p)) (r : ℝ)
  | witt (h : c = p) (x : SeatTone p)

def Lamp.map (e : I ↪ J) : Lamp c p I → Lamp c p J
  | .unary s i f r => .unary s (e i) f r
  | .witt h x => .witt h x

@[simp] theorem Lamp.map_refl (k : Lamp c p I) : k.map (.refl I) = k := by
  cases k <;> rfl

/-- Independent labels. -/
def ApartLamp : Lamp c p I → Lamp c p I → Prop
  | .unary _ i _ _, .unary _ j _ _ => i ≠ j
  | _, _ => True

/-- Operator defined at the given shape. -/
def Lit (s : Shape I) : Lamp c p I → Prop
  | .unary _ i f r => Ticket s i f r
  | .witt .. => Fits s

theorem Lit.fits {s : Shape I} {k : Lamp c p I} (h : Lit s k) : Fits s := by
  cases k with
  | unary => exact Ticket.fits h
  | witt => exact h

theorem Lit.map {s : Shape I} {t : Shape J} {k : Lamp c p I} (h : Lit s k)
    (e : I ↪ J) (ht : Fits t) (hw : ∀ i, t.1 (e i) = s.1 i) :
    Lit t (k.map e) := by
  cases k with
  | unary m i f r =>
    have u : Ticket s i f r := h
    exact ⟨ht, u.eq.trans (hw i).symm, u.nn⟩
  | witt => exact ht

variable [Finite I]

structure On (r : Pole) (D : Root I) (k : Lamp c p I) : Prop where
  passive : ∃ d, D = hang r d
  lit : Lit (shapeZ D) k

theorem Lit.on {d : Plain I} {k : Lamp c p I} (h : Lit (shape d) k) (r : Pole) :
    On r (hang r d) k :=
  ⟨⟨d,rfl⟩,by simpa using h⟩

variable (R : Realization) [R.World] [LinearOrder I]

abbrev wall (c : Nat.Primes) (n : ℕ) {K : Type} [Finite K] (B : AxBlock ℝ K) :=
  (R.framem (c.val ^ n)).mat B

abbrev poolTest (c : Nat.Primes) (n : ℕ) {K : Type} (B : AxBlock ℝ K) :=
  R.apply (c.val ^ n) (R.paletteMod (c.val ^ n) B.s)

def plate (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I))
    (m : SeatMode p) :
    Tray p I (poolTest R c n B) :=
  (ribbon R c p n B m).tray R.ref (Real.log (c.val ^ n : ℕ) / R.b ^ Nat.card I) _ (plays R _ p B).finite

attribute [local irreducible] QSlot

instance (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I))
    (m : SeatMode p) :
    (plate R c p n B m).Clean :=
  (plays R _ p B).clean _

abbrev film (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I)) :=
  Rows p R.b (wall R c n B)

abbrev filmπ (c p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ (Option I)) :
    Γ (wall R c n B) ⟶ film R c p n B :=
  seatπ p _ _

variable (n : ℕ) (B : AxBlock ℝ (Option I))
variable {D : Root I} {k : Lamp c p I}

omit [LinearOrder I] in
theorem filmIso (h : On R.ref D k) :
    IsIso ((filmπ R c p n B).app D) := by
  obtain ⟨d,rfl⟩ := h.passive
  exact (plays R _ p B).passive (by simpa using h.lit.fits)

def tone (h : c = p) : SeatTone p →+* End (film R c p n B) :=
  h.symm ▸ wave R p n B

def spark (h : On R.ref D k) : End ((film R c p n B).obj D) :=
  match k with
  | .unary m _ _ _ => (plate R c p n B m).flash h.passive h.lit
  | .witt e x => (tone R n B e x).app D

variable {m : SeatMode p} {i : I} {f : Cut (Duration p)} {r : ℝ}

theorem spark_unary (h : On R.ref D (Lamp.unary (c := c) m i f r)) :
    spark R n B h = (plate R c p n B m).flash h.passive h.lit :=
  rfl

theorem spark_witt {e : c = p} {x} (h : On R.ref D (.witt e x)) :
    spark R n B h = (tone R n B e x).app D :=
  rfl

/-- Action on the original sections, at a passive twist. -/
def glow (h : On R.ref D k) : End ((Γ (wall R c n B)).obj D) :=
  letI := filmIso R n B h
  (asIso ((filmπ R c p n B).app D)).symm.conj (spark R n B h)

@[reassoc]
theorem glow_π (h : On R.ref D k) :
    glow R n B h ≫ (filmπ R c p n B).app D =
      (filmπ R c p n B).app D ≫ spark R n B h := by
  let := filmIso R n B h
  simp [glow,Iso.conj_apply]

theorem glow_idem (h : On R.ref D (Lamp.unary (c := c) m i f r)) :
    IsIdempotentElem (glow R n B h) :=
  ((plate R c p n B m).flash_idem h.passive h.lit).map _

theorem wave_commute (x : SeatTone p) (k : Lamp p p I) (h : On R.ref D k) :
    Commute (spark R n B h) (End.coeEnd ((wave R p n B x).app D)) := by
  cases k with
  | witt _ y =>
    exact congrArg (fun f : End (film R p p n B) => f.app D)
      ((Commute.all y x).map (wave R p n B)).eq
  | unary m i f r =>
    symm
    exact (plate R p p n B m).flash_naturality (plate R p p n B m) (𝟭 _) id monotone_id
      (wave R p n B x).app (fun _ => (wave R p n B x).naturality _)
      rfl (fun _ _ => ⟨1,fun _ => (one_smul _ _).ge⟩) (fun _ => rfl)
      h.passive h.passive h.lit h.lit (Tray.Clean.rep (F := plate R p p n B m) h.passive h.lit.fits)
      (fun _ e => wave_read R p n B m x D e)

theorem spark_commute {k' : Lamp c p I} (h : On R.ref D k) (h' : On R.ref D k') (a : ApartLamp k k') :
    Commute (spark R n B h) (spark R n B h') := by
  cases k with
  | witt e x => subst c; exact (wave_commute R n B x _ h').symm
  | unary m _ _ _ =>
    cases k' with
    | witt e x => subst c; exact wave_commute R n B x _ h
    | unary t _ _ _ =>
      let rd := (plate R c p n B t).read
      let : ((plate R c p n B m).reset rd).Clean :=
        inferInstanceAs ((plate R c p n B t).Clean)
      exact (plate R c p n B m).flash_commute rd h.passive h.lit h'.lit a
        (fun _ _ => ribbon_cross R c p n B m t D)

theorem glow_commute {k' : Lamp c p I} (h : On R.ref D k) (h' : On R.ref D k') (a : ApartLamp k k') :
    Commute (glow R n B h) (glow R n B h') :=
  (spark_commute R n B h h' a).map _

def byConj {C : Type*} [Category* C] [Preadditive C] {X Y : C} (e : X ≅ Y) :
    End X →+* End Y where
  toMonoidHom := e.conj
  map_zero' := by change e.inv ≫ 0 ≫ e.hom = 0; simp
  map_add' f g := by
    change e.inv ≫ (End.coeHom f + End.coeHom g) ≫ e.hom = _
    rw [Preadditive.add_comp,Preadditive.comp_add]
    rfl

theorem glow_witt (h : ∀ x, On R.ref D (Lamp.witt (p := p) rfl x)) :
    ∃ φ : SeatTone p →+* End ((Γ (wall R p n B)).obj D), ∀ x, glow R n B (h x) = φ x := by
  let := filmIso R n B (h 0)
  let ψ : End (film R p p n B) →+* End ((film R p p n B).obj D) :=
    { toFun f := f.app D
      map_one' := rfl
      map_zero' := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  exact ⟨(byConj (asIso ((filmπ R p p n B).app D)).symm).comp (ψ.comp (wave R p n B)), fun _ => rfl⟩

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
