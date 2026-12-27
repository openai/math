module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational

/-!
# Signals and seeds

Between fixed raw presentations, a *signal* consists of an arrow at every
prime-power sensor. It may or may not be *coherent* (commuting with
lowering the exponent). We want to show it is *receivable*, i.e. lifted
from an arithmetic arrow.

An important intermediate property is *seeded* at q: in the q-adic
test category, it's the image of a Λ-arrow. We'll only need one fixed
ultrafilter for testing (and to get the seed we won't need ultrafilter
dependence). *Seed* further asks for support control of that arrow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log P3 P3.Vol Viewport

variable {R : Realization} {X Y Z : Raw R.A}

/-- Reduction functor. -/
abbrev red (R : Realization) (p : Nat.Primes) (n : ℕ) :=
  compress R (p.val ^ n)

abbrev Signal (R : Realization) (X Y : Raw R.A) :=
  ∀ p : Nat.Primes, Band p X Y

def Receivable (x : Signal R X Y) :=
  ∃ f, ∀ p n, (red R p n).map f = x p n

def Coherent (x : Signal R X Y) :=
  ∀ p, Synced p (x p)

abbrev post (x : Signal R X Y) (f : Y ⟶ Z) : Signal R X Z :=
  fun p n => x p n ≫ (red R p n).map f

lemma Coherent.post {x : Signal R X Y} (h : Coherent x) (f : Y ⟶ Z) :
    Coherent (post x f) := by
  have e p n : sound _ (Fax.post x f p n) = sound _ (x p n) ≫ (R.eye p n).map f :=
    (Raw.evaluate _).map_comp ..
  intro p m n l
  rw [e,e,Category.assoc,NatTrans.naturality, ← Category.assoc,h,Category.assoc]

lemma Coherent.add {x y : Signal R X Y} (h : Coherent x) (k : Coherent y) :
    Coherent (x+y) := by
  have e p n : sound _ ((x+y) p n) = sound _ (x p n) + sound _ (y p n) :=
    (Raw.evaluate _).map_add
  intro p m n l
  rw [e,e,Preadditive.add_comp,h,k,Preadditive.comp_add]

/-! ## Λ extension and evaluation -/

abbrev full (R : Realization) := Raw.baseChange R.W.toΛ

abbrev FullHom (X Y : Raw R.A) :=
  (full R).obj X ⟶ (full R).obj Y

def audition (g : FullHom X Y) :
    R.evalLat.obj X ⟶ R.evalLat.obj Y :=
  let t := R.W.eval.map g
  t

lemma audition_inj : Function.Injective (audition : FullHom X Y → _) :=
  R.W.eval.map_injective

lemma audition_tame (g : FullHom X Y) : (audition g).IsTame :=
  R.W.isTame_eval g

lemma audition_comp (g : FullHom X Y) (h : FullHom Y Z) :
    audition (g ≫ h) = audition g ≫ audition h :=
  R.W.eval.map_comp g h

lemma audition_add (g h : FullHom X Y) :
    audition (g+h) = audition g + audition h :=
  R.W.eval.map_add

lemma audition_nsmul (g : FullHom X Y) (k : ℕ) :
    audition (k • g) = k • audition g :=
  R.W.eval.map_nsmul ..

lemma audition_full (g : X ⟶ Y) :
    audition ((full R).map g) = R.evalLat.map g := rfl

/-! ## Seeds -/

abbrev tuner (p : Nat.Primes) := (standard.power p).eval

abbrev SeedEquation (q : Nat.Primes) (x : Signal R X Y) (g : FullHom X Y) :=
  (tuner q _).map (audition g) = standard.transmit q (x q)

def Seeded (q : Nat.Primes) (x : Signal R X Y) :=
  ∃ g, SeedEquation q x g

def Seed (S : Set ℝ) (q : Nat.Primes) (x : Signal R X Y) :=
  ∃ g, SeedEquation q x g ∧ g.over (R.paletteΛ S)

variable {S : Set ℝ} {q : Nat.Primes} {x y : Signal R X Y}

lemma Seeded.post (hx : Seeded q x) (f : Y ⟶ Z) : Seeded q (post x f) := by
  obtain ⟨g,e⟩ := hx
  refine ⟨g ≫ (full R).map f,?_⟩
  rw [SeedEquation,audition_comp,audition_full,Functor.map_comp,e,
    ← standard.transmit_compress q,← standard.transmit_comp]

lemma Seeded.add (hx : Seeded q x) (hy : Seeded q y) : Seeded q (x+y) := by
  obtain ⟨g,e⟩ := hx
  obtain ⟨h,d⟩ := hy
  refine ⟨g+h,?_⟩
  rw [SeedEquation,audition_add,Functor.map_add,e,d,← standard.transmit_add]
  rfl

lemma Seed.seeded (h : Seed S q x) : Seeded q x :=
  let ⟨_,e,_⟩ := h; ⟨_,e⟩

lemma over_full (f : X ⟶ Y) (S : Set ℝ) :
    ((full R).map f).over (R.paletteΛ S) ↔ f.over (R.palette S) :=
  ⟨fun o i j => R.toΛ_mem_Λsupport.mp (o i j), fun o i j => R.toΛ_mem_Λsupport.mpr (o i j)⟩

/-- Once received, the arrow agrees with any seed (and in particular,
the seed controls support). -/
lemma Seed.over (h : Seed S q x)
    (a : X ⟶ Y) (e : ∀ p n, (red R p n).map a = x p n) :
    a.over (R.palette S) := by
  obtain ⟨g,d,o⟩ := h
  obtain rfl : g = (full R).map a := by
    apply audition_inj
    apply (tuner q _).map_injective
    rw [audition_full,d,← standard.transmit_compress q,funext (e q)]
  exact (over_full a S).mp o

lemma tuner_cancel {P : Probe} [P.Saturated] {p : Nat.Primes} {A B : Lat P}
    {x y : (tuner p P).obj A ⟶ (tuner p P).obj B} {k : ℕ}
    (pos : k ≠ 0) (e : k • x = k • y) : x = y := by
  have := SharedCat.isIso_nsmul_id k pos B
  apply (cancel_mono ((tuner p P).map (k • 𝟙 B))).mp
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,Preadditive.comp_nsmul,
    Preadditive.comp_nsmul,Category.comp_id,Category.comp_id]
  exact e

lemma over_qsmul {g : FullHom X Y} (h : g.over (R.paletteΛ S)) (u : ℚ) :
    (u • g).over (R.paletteΛ S) :=
  fun i j => (R.Λsupport S).smul_mem (h i j) u

lemma Seed.unscale {k : ℕ} (pos : k ≠ 0) (h : Seed S q (k • x)) : Seed S q x := by
  obtain ⟨g,e,o⟩ := h
  refine ⟨(k : ℚ)⁻¹ • g,tuner_cancel pos ?_,over_qsmul o _⟩
  rw [← Functor.map_nsmul, ← audition_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr pos), one_smul,
    e, ← standard.transmit_nsmul]
  rfl

lemma Seed.of_red (f : X ⟶ Y) (o : f.over (R.palette S))
    (e : ∀ n, (red R q n).map f = x q n) :
    Seed S q x :=
  ⟨(full R).map f,by rw [SeedEquation,audition_full, ← standard.transmit_compress q,funext e],
    (over_full f S).mpr o⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
