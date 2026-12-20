module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Deck
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Const
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle

/-!
Basic input properties for the deck argument:
dense field points, cardinality of multiplication fibers, descent on sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F]

def Detect (X : Space F) : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m]
    (V : Bundle X m) {s t}, s ∈ V.sects → t ∈ V.sects →
      (∀ x : X (.self F), s.map (Fn.eval x) = t.map (Fn.eval x)) → s = t

variable {X : Space F} {m : Type} [Fintype m] [DecidableEq m]

lemma Detect.line (hx : Detect X) {L : Line X} {s t : X.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ L.sects) (he : ∀ x : X (.self F), s x = t x) :
    s = t := by
  have e := hx L.bundle (L.sectsEquiv ⟨s,hs⟩).property (L.sectsEquiv ⟨t,ht⟩).property
    (fun x => Matrix.ext fun _ _ => he x)
  exact congrArg (fun v => v () ()) e

variable [X.Group]

/-- Well-behaved multiplication fibers. -/
def Fibers (X : Space F) [X.Group] (r : ℕ) (n : ℤ) : Prop :=
  ∀ y : X (.self F), (Nat.card {x // n • x = y} : ℤ) = (n^2)^r

variable {n : ℤ} {r : ℕ}

lemma Fibers.card_ne (h : Fibers X r n) (hn : (n:F) ≠ 0) (y : X (.self F)) :
    (Nat.card {x // n • x = y} : F) ≠ 0 := by
  rw [← Int.cast_natCast, h, Int.cast_pow, Int.cast_pow]
  exact pow_ne_zero _ (pow_ne_zero _ hn)

lemma Fibers.card_pos (h : Fibers X r n) (hn : (n:F) ≠ 0) (y : X (.self F)) :
    0 < Nat.card {x // n • x = y} :=
  Nat.pos_of_ne_zero fun e => h.card_ne hn y (by rw [e,Nat.cast_zero])

lemma Fibers.finite (h : Fibers X r n) (hn : (n:F) ≠ 0) (y : X (.self F)) :
    Finite {x // n • x = y} :=
  Nat.finite_of_card_ne_zero (h.card_pos hn y).ne'

lemma Fibers.surjective (h : Fibers X r n) (hn : (n:F) ≠ 0) :
    Surjective ((n • ·) : X (.self F) → X (.self F)) := by
  intro y
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (h.card_pos hn y)).1
  exact ⟨x.val,x.property⟩

def Descends (n : ℤ) (L : Line X) : Prop :=
  ∀ {s : X.Fn}, s ∈ (L.pull (n • 𝟙 _)).sects →
  (∀ x y : X (.self F), n • x = n • y → s x = s y) →
  ∃ t ∈ L.sects, (n • 𝟙 X).comap t = s

def BDescends (n : ℤ) (V : Bundle X m) : Prop :=
  ∀ {s}, s ∈ (V.pull (n • 𝟙 _)).sects →
  (∀ x y : X (.self F), n • x = n • y → s.map (Fn.eval x) = s.map (Fn.eval y)) →
  ∃ t ∈ V.sects, t.map (n • 𝟙 X).comap = s

lemma BDescends.line {L : Line X} (h : BDescends n L.bundle) : Descends n L := by
  intro s hs hi
  obtain ⟨t,ht,e⟩ := h (((L.pull _).sectsEquiv ⟨s,hs⟩).property)
    (fun _ _ e => Matrix.ext fun _ _ => hi _ _ e)
  exact ⟨t () (), (L.mem_bundle_sects).mp ht, congrArg (fun v => v () ()) e⟩

omit [X.Group] in
lemma sumCopies_sects (L : Line X) (s : Matrix m Unit X.Fn) :
    s ∈ ((Bundle.free X m).twist L).sects ↔ ∀ i, s i () ∈ L.sects := by
  simp [Bundle.mem_sects, Line.mem_sects, Matrix.smul_mul, ← Matrix.ext_iff]
  exact ⟨fun h i _ t => h t i (), fun h _ t i _ => h i t⟩

lemma Descends.sumCopies {L : Line X} (h : Descends n L) :
    BDescends n ((Bundle.free X m).twist L) := by
  intro s hs hi
  rw [Bundle.pull_twist, Bundle.pull_free, sumCopies_sects] at hs
  choose t ht e using fun i => h (hs i) (fun x y he => congrArg (fun v => v i ()) (hi x y he))
  exact ⟨Matrix.of (fun i _ => t i), (sumCopies_sects ..).mpr ht, Matrix.ext fun i _ => e i⟩

lemma Detect.pull_injective (hx : Detect X)
    (h : Fibers X r n) (hn : (n:F) ≠ 0) (V : Bundle X m) :
    Injective (V.Γpull (n • 𝟙 X)) := by
  intro s t e
  apply Subtype.ext
  apply hx V s.property t.property
  intro x
  obtain ⟨y,rfl⟩ := h.surjective hn x
  exact congrArg (fun v => v.val.map (Fn.eval y)) e

variable {m' m'' : Type} [Fintype m'] [DecidableEq m'] [Fintype m''] [DecidableEq m'']

omit [X.Group] in
lemma pull_Γmap {V : Bundle X m} {U : Bundle X m'} {f}
    (hf : f ∈ V.hom U) (u : X ⟶ X) (s : V.sects) :
    U.Γpull u (Bundle.Γmap hf s) =
      Bundle.Γmap (Bundle.comap_mem u hf) (V.Γpull u s) :=
  Subtype.ext Matrix.map_mul

/-- Descent for V from that for U, given a short exact sequence V→U→Q. -/
lemma BDescends.of_exact (hx : Detect X)
    (h : Fibers X r n) (hn : (n:F) ≠ 0)
    {V : Bundle X m} {U : Bundle X m'} {Q : Bundle X m''} {f g}
    (hu : BDescends n U)
    (hf : f ∈ V.hom U) (hg : g ∈ U.hom Q)
    (he : Exact (Bundle.Γmap hf) (Bundle.Γmap hg))
    (hc : g*f = 0)
    (hi : Injective (Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hf))) :
    BDescends n V := by
  intro s hs hs'
  obtain ⟨t,ht,e⟩ := hu (Bundle.mul_mem (Bundle.comap_mem (n • 𝟙 X) hf) hs)
    (by
      intro x y e
      rw [Matrix.map_mul,Matrix.map_mul,hs' x y e]
      exact congrArg (fun p => f.map (Fn.eval p) * s.map (Fn.eval y)) e)
  have e' : U.Γpull (n • 𝟙 X) ⟨t,ht⟩ =
      Bundle.Γmap (Bundle.comap_mem (n • 𝟙 X) hf) ⟨s,hs⟩ := Subtype.ext e
  have hz : Bundle.Γmap hg ⟨t,ht⟩ = 0 := by
    apply hx.pull_injective h hn Q
    rw [pull_Γmap, e', map_zero]
    apply Subtype.ext
    rw [Bundle.Γmap_val, Bundle.Γmap_val, ← Matrix.mul_assoc, ← Matrix.map_mul,
      hc, Mat.map_zero, Matrix.zero_mul]
    rfl
  obtain ⟨u,hu⟩ := (he _).mp hz
  have : V.Γpull (n • 𝟙 X) u = ⟨s,hs⟩ := by
    apply hi
    rw [← pull_Γmap hf, hu, e']
  exact ⟨_,u.property,congrArg Subtype.val this⟩

end OAI.NumberTheory.BSD.RADCOM.UnaryAux
