module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Recovery

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample

open _root_.CategoryTheory CategoryTheory Opposite Common Replay

variable {D : Type*} [Category* D]

/-- The lattice as a coefficient. -/
def lattice : Lattices ℚ S p :=
  LRep.of T

section
variable (r : Ref ℚ)

/-- The two pieces and their sum. -/
abbrev dyadic (n : ℕ) := ModuleCat.of R (M n)
abbrev tail (n : ℕ) := RealCharacters r n
abbrev parts (n : ℕ) := ModuleCat.of R (M n × tail r n)

def start (n : ℕ) : dyadic n ⟶ parts r n :=
  ModuleCat.ofHom (LinearMap.inl ..)

def play (n : ℕ) : parts r n ⟶ (M n).Hc r 2 :=
  ModuleCat.ofHom ((trivM n).pair r)

/-- The transition: reduce and zero. -/
def step (n : ℕ) : parts r (n+1) ⟶ parts r n :=
  ModuleCat.ofHom (LinearMap.prodMap (T.modPowDesc (Nat.le_succ n)).hom 0)

def floorMap (n : ℕ) : dyadic n ⟶ ModuleCat.of R (ModPow p n (L r 2)) :=
  ModuleCat.ofHom (left r n)

instance (n : ℕ) : IsIso (play r n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (basis r n)

instance (n : ℕ) : IsIso (floorMap r n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (left_bijective r n)

lemma play_step (n : ℕ) :
    play r (n+1) ≫ (T.modPowDesc (Nat.le_succ n)).Hc r 2 = step r n ≫ play r n :=
  ModuleCat.hom_ext <| LinearMap.ext fun ⟨x,y⟩ => drop_pair r n x y

lemma floor_play (n : ℕ) :
    floorMap r n ≫ ModuleCat.ofHom ((T.compact_reduction r n).incl 2)
      = start r n ≫ play r n :=
  ModuleCat.hom_ext <| LinearMap.ext <| left_incl r n

end

variable {r : Ref ℚ} {W : ModuleCat.{0} ℤ ⥤ D} {H : Observables ℚ S D}
  (α : ∀ i, Precision.source S r i W ⟶ H i)

/-- Degree-two decomposition, mapped into compact section cohomology:
wire of dyadic unramified and real characters into the Galois compact cohomology
via the local arrows; then comparison. -/
def echo (n : ℕ) : (through R W).obj (parts r n) ⟶ sample H lattice 2 n :=
  (through R W).map (play r n) ≫ ((Precision.bridge p (α 2)).app lattice).app (op n)

/-- Decomposition effect of coefficient reduction. -/
lemma echo_step (n : ℕ) :
    echo α (n+1) ≫ ((Precision.observe S p (H 2)).obj lattice).map
      (homOfLE (Nat.le_succ n)).op
      = (through R W).map (step r n) ≫ echo α n := by
  have h := ((Precision.bridge p (α 2)).app lattice).naturality
    (homOfLE (Nat.le_succ n)).op
  change (through R W).map ((T.modPowDesc (Nat.le_succ n)).Hc r 2) ≫ _ = _ at h
  rw [echo, echo, Category.assoc]
  refine (congrArg ((through R W).map (play r (n+1)) ≫ ·) h.symm).trans ?_
  rw [← Functor.map_comp_assoc, play_step, Functor.map_comp_assoc]

/-- Identification of the left-hand component with UCT image. -/
lemma echo_floor (n : ℕ) :
    (through R W).map (floorMap r n) ≫
      ((Precision.arrow p (α 2)).app lattice).app (op n)
    = (through R W).map (start r n) ≫ echo α n := by
  rw [echo, ← Functor.map_comp_assoc, ← floor_play, Functor.map_comp_assoc]
  rfl

/-- The normalized lengths, finite in either of our conventions. -/
structure Display (len : D → ℝ) (fin : D → Prop) (H : Observables ℚ S D) : Prop where
  one (n : ℕ) : fin (sample H lattice 1 n) ∧
    len (sample H lattice 1 n) = n * Real.log 2
  two (n : ℕ) : fin (sample H lattice 2 n) ∧
    len (sample H lattice 2 n) = extra n * Real.log 2

/-- Display with attribution of the extra length to the real character. -/
structure Demonstrates (α : ∀ i, Precision.source S r i W ⟶ H i)
    (len : D → ℝ) (fin : D → Prop) : Prop extends Display len fin H where
  split (n : ℕ) : IsIso (echo α n)
  primary (n : ℕ) : fin ((through R W).obj (dyadic n)) ∧
    len ((through R W).obj (dyadic n)) = n * Real.log 2
  transient (n : ℕ) : fin ((through R W).obj (tail r (n+1))) ∧
    len ((through R W).obj (tail r (n+1))) = Real.log 2

variable {len : D → ℝ} {fin : D → Prop}

private lemma digest (n : ℕ) : digit p (n * Real.log 2) = n := by
  rw [digit, pval, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne',
    Nat.floor_natCast]

lemma Display.profile_eq (d : Display len fin H) :
    lengths len H lattice = profile := by
  unfold lengths profile
  exact congrArg₂ CompactLengths.mk
    (funext fun n => (congrArg (digit p) (d.one n).2).trans (digest n))
    (funext fun n => (congrArg (digit p) (d.two n).2).trans (digest _))

private lemma read (m : Measures W len fin) (X : ModuleCat.{0} R) (n : ℕ)
    (c : Nat.card X = 2 ^ n) (z : D) (e : (through R W).obj X ≅ z) :
    fin z ∧ len z = n * Real.log 2 := by
  have f : Finite X := Nat.finite_of_card_ne_zero (by rw [c]; positivity)
  obtain ⟨a,b⟩ := m.reads ((SharedCat.forgetAb R).obj X) f z e
  change len z = Real.log (Nat.card X) at b
  exact ⟨a, by rw [b,c,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]⟩

lemma demonstrate (m : Measures W len fin)
    (h : ∀ i : ℤ, i < 3 → ∀ N, Admissible S N.obj → IsIso ((α i).app N)) :
    Demonstrates α len fin := by
  let e (i : ℤ) (hi : i < 3) (n) :
      (through R W).obj ((M n).Hc r i) ≅ sample H lattice i n :=
    ((@asIso _ _ _ _ _ (Precision.bridge_iso p mem (α i) (h i hi))).app lattice).app (op n)
  exact {
    one n := read m _ _ (card_one r n) _ (e 1 (by decide) n)
    two n := read m _ _ (card_two r n) _ (e 2 (by decide) n)
    split n := by
      change IsIso ((through R W).map (play r n) ≫ (e 2 (by decide) n).hom)
      infer_instance
    primary n := read m _ _ (card_M n) _ (.refl _)
    transient n := by
      simpa using read m (tail r (n+1)) 1 ((card_real r _).trans (by simp)) _ (.refl _)
  }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample
