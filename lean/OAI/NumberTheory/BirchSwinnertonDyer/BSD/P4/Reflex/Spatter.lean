module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Raincoat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Sweep

/-!
# Reading out the probe class through edges

Pass to arithmetic star complex on the two vertices 0, 1 and its
projection to paired terms. Hypothesis on the probe cycle from
the Galois/splicing side: `Sprinkled`, the ambient edge column
formula at both edges.

We get a formula for correction of the probe cycle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex
open _root_.CategoryTheory CategoryTheory Limits Opposite
open Common BSD.Bound P3.Paired Shore Rope Spiral Splice

variable (B : Basin) (Y : Primary) (p : Nat.Primes)

/-- Wave functor at level n. -/
abbrev squall (R : P2.Realization) (p : Nat.Primes) (n : ℕ) :=
  waves R p (.finite p) ⋙ (evaluation _ _).obj (op n)

/-- Wave functor at limit. -/
abbrev gale (R : P2.Realization) (p : Nat.Primes) :=
  waves R p (.finite p) ⋙ lim

abbrev gust (n : ℕ) :=
  (B.pair Y).map (squall B.R p n)

abbrev cords (n : ℕ) :=
  (B.lines Y).map (squall B.R p n)

abbrev gustInf :=
  (B.pair Y).map (gale B.R p)

abbrev cordsInf :=
  (B.lines Y).map (gale B.R p)

/-- Ordinary complex (before downshift), limit gust. -/
abbrev airInf :=
  (gustInf B Y p).complex

variable {R : P2.Realization}

abbrev scat (n : ℕ) (X : Shore R) :
    (gale R p).obj X ⟶ (squall R p n).obj X :=
  limit.π (X.wave p (.finite p)) (op n)

@[reassoc] lemma map_scat {X Y : Shore R} (n : ℕ) (f : X ⟶ Y) :
    (gale R p).map f ≫ scat p n Y = scat p n X ≫ (squall R p n).map f :=
  limMap_π _ _

abbrev gustTower :=
  (B.pair Y).map (waves B.R p (.finite p))

def scatter (n : ℕ) : airInf B Y p ⟶ (gust B Y p n).complex :=
  (Pair.complexFunctor _ _).map ((Sweep.leg (op n)).app (gustTower B Y p))

lemma scatter_sweep (n : ℕ) (i : ℤ) :
    (scatter B Y p n).f (i+1) = (Sweep.π (op n) (gustTower B Y p)).f i := rfl

lemma scatter_f (n : ℕ) (i : ℤ) :
    (scatter B Y p n).f i =
      biprod.map (scat p n (B.lane Y (i-1))) (scat p n (B.lane Y i)) :=
  Pair.complexFunctor_map_f _ _

abbrev shoreTip := B.land (tip P₀)

abbrev shoreOther := B.land (other P₀)

abbrev shoreEdge (i : Center 2) := B.land (edge P₀ i)

lemma shoreTip_face :
    (shoreTip B).val.face = {B.axis 0} := by
  change (tip P₀).val.face.map B.axis = _
  rw [tip_face, Finset.map_singleton]

lemma shoreOther_face :
    (shoreOther B).val.face = {B.axis 1} := by
  change (other P₀).val.face.map B.axis = _
  rw [other_face, Finset.map_singleton]

lemma shoreEdge_face (i : Center 2) :
    (shoreEdge B i).val.face = {B.axis 0, B.axis 1} := by
  change (edge P₀ i).val.face.map B.axis = _
  rw [edge_face, Finset.map_insert, Finset.map_singleton]

lemma shoreTip_le (i : Center 2) : shoreTip B ≤ shoreEdge B i :=
  vertex_le (shoreTip_face B) (by rw [shoreEdge_face]; simp)

lemma shoreOther_le (i : Center 2) : shoreOther B ≤ shoreEdge B i :=
  vertex_le (shoreOther_face B) (by rw [shoreEdge_face]; simp)

/-- Singleton read-arrow at limit. -/
abbrev tipInf :
    limit (Rain Y p (shoreTip B)) ⟶ (airInf B Y p).X 1 :=
  tipTo (cordsInf B Y p)

abbrev float : Boat Y (shoreTip B) ⟶ B.lane Y 1 :=
  (B.lines Y).give 1 first

@[reassoc] lemma tipInf_scatter (n : ℕ) :
    tipInf B Y p ≫ (scatter B Y p n).f 1 =
      scat p n (Boat Y (shoreTip B)) ≫ tipTo (cords B Y p n) := by
  rw [scatter_f]
  change ((gale _ p).map (float B Y) ≫ biprod.inr) ≫ biprod.map _ _ = _
  rw [Category.assoc, biprod.inr_map, ← Category.assoc, map_scat, Category.assoc]
  rfl

variable {p} (s : Springlet (Y.obj.localRep p))

/-- Probe edge column. -/
abbrev drizzle (n : ℕ) (i : Center 2) :=
  spritz Y s (shoreEdge B i) (B.axis 0) (B.axis 1) n

lemma sends (n : ℕ) : SendsBoundaries (gust B Y p n) (cords B Y p n) :=
  Spiral.sends ((B.realizes Y).map _) ((B.pulse Y).map _)

/-- Input on the raw probe column. -/
structure Sprinkled (u : Torch B.toContext p ⟶ (airInf B Y p).X 2) : Prop where
  edge (n : ℕ) :
    u ≫ (scatter B Y p n).f 2 =
      ∑ i, drizzle B Y s n i ≫ edgeTo (cords B Y p n) i

/-- Scaled+corrected probe edge column. -/
def changeEdge (n P : ℕ)
    (a : Torch B.toContext p ⟶ (Rain Y p (shoreTip B)).obj (op n))
    (b : Torch B.toContext p ⟶ (Rain Y p (shoreOther B)).obj (op n)) (i : Center 2) :
    Torch B.toContext p ⟶ (Rain Y p (shoreEdge B i)).obj (op n) :=
  p.val ^ P • drizzle B Y s n i +
    (a ≫ send (shoreTip_le B i) Y p n - b ≫ send (shoreOther_le B i) Y p n)

variable {s} {u : Torch B.toContext p ⟶ (airInf B Y p).X 2}

variable {B Y}

namespace Sprinkled

open Preadditive

private lemma sum_two {A ι : Type*} [AddCommMonoid A] [Fintype ι]
    {x y : A} {f g h : ι → A} {k : ℕ}
    (e : x = ∑ i, f i) (e' : (∑ i, g i) = y) (t : ∀ i, h i = k • f i + g i) :
    ∑ i, h i = k • x + y := by
  rw [e, ← e', Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => t i

private lemma edge_sum (h : Sprinkled B Y s u)
    (n P : ℕ) (a b) :
    (∑ i, changeEdge B Y s n P a b i ≫ edgeTo (cords B Y p n) i) =
      p.val ^ P • (u ≫ (scatter B Y p n).f 2) +
        a ≫ tipTo (cords B Y p n) ≫ (gust B Y p n).complex.d 1 2 := by
  refine sum_two (h.edge n) (sends B Y n a b) fun i => ?_
  rw [changeEdge, add_comp, nsmul_comp]
  rfl

lemma change_scatter (h : Sprinkled B Y s u)
    (n P : ℕ) (x : Torch B.toContext p ⟶ limit (Rain Y p (shoreTip B)))
    (b : Torch B.toContext p ⟶ (Rain Y p (shoreOther B)).obj (op n)) :
    (p.val ^ P • u + x ≫ tipInf B Y p ≫ (airInf B Y p).d 1 2) ≫
        (scatter B Y p n).f 2 =
      ∑ i, changeEdge B Y s n P (x ≫ scat p n _) b i ≫ edgeTo (cords B Y p n) i := by
  rw [h.edge_sum, add_comp, nsmul_comp, Category.assoc, Category.assoc,
    ← (scatter B Y p n).comm, tipInf_scatter_assoc, Category.assoc]

end Sprinkled

/-! ### Depth crossing -/

variable (B Y p)
open Filter

/-- Coordinatewise depth for a column at the limit. -/
def Ice (i : ℤ) {A : B.R.sat.RAb} (c d : ℝ)
    (z : A ⟶ (airInf B Y p).X i) : Prop :=
  (∀ n : ℕ, ((B.lane Y (i-1)).shingle p (.finite p) c d (op n)).Factors
    ((z ≫ biprod.fst) ≫ scat p n (B.lane Y (i-1)))) ∧
  (∀ n : ℕ, ((B.lane Y i).shingle p (.finite p) c d (op n)).Factors
    ((z ≫ biprod.snd) ≫ scat p n (B.lane Y i)))

/-- Required reachability through finitely many hear maps. -/
def Swept (c c' : ℝ) : Prop :=
  ∀ i, (hearOld (B.lines Y) 2 i).Reaches c c' ∧
    (hearNew (B.lines Y) 2 i).Reaches c c'

lemma eventually_swept (c : ℝ) :
    ∀ᶠ c' in atTop, Swept B Y c c' := by
  unfold Swept; rw [eventually_all]
  intro i
  obtain ⟨_, h⟩ := (hearOld (B.lines Y) 2 i).reaches c
  obtain ⟨_, g⟩ := (hearNew (B.lines Y) 2 i).reaches c
  exact (eventually_atTop.mpr ⟨_, fun _ => h.post⟩).and
    (eventually_atTop.mpr ⟨_, fun _ => g.post⟩)

/-- Condition on depths through those maps, independent of cutoff. -/
def Frost (d d' : ℝ) : Prop :=
  ∀ i, (hearOld (B.lines Y) 2 i).Allows p d d' ∧
    (hearNew (B.lines Y) 2 i).Allows p d d'

lemma frost_low (d : ℝ) : ∃ d', Frost B Y p d d' := by
  apply Eventually.exists (f := atBot)
  unfold Frost
  rw [eventually_all]
  intro i
  obtain ⟨_, h⟩ := (hearOld (B.lines Y) 2 i).low p d
  obtain ⟨_, g⟩ := (hearNew (B.lines Y) 2 i).low p d
  exact (eventually_atBot.mpr ⟨_, fun _ => h.mono le_rfl⟩).and
    (eventually_atBot.mpr ⟨_, fun _ => g.mono le_rfl⟩)

lemma frost_high (d' : ℝ) : ∃ d, Frost B Y p d d' := by
  apply Eventually.exists (f := atTop)
  unfold Frost
  rw [eventually_all]
  intro i
  obtain ⟨_, h⟩ := (hearOld (B.lines Y) 2 i).high p d'
  obtain ⟨_, g⟩ := (hearNew (B.lines Y) 2 i).high p d'
  exact (eventually_atTop.mpr ⟨_, fun _ h' => h.mono h' le_rfl⟩).and
    (eventually_atTop.mpr ⟨_, fun _ g' => g.mono g' le_rfl⟩)

variable {B Y p} {c c' d d' : ℝ}

lemma factors_sum {C : Type*} [Category* C] [Abelian C] {X Y : C} {S : Subobject Y}
    {ι : Type*} [Fintype ι] {f : ι → (X ⟶ Y)} (h : ∀ i, S.Factors (f i)) :
    S.Factors (∑ i, f i) :=
  Finset.sum_induction _ _ Subobject.factors_add S.factors_zero fun i _ => h i

lemma ice_of_edge {A : B.R.sat.RAb} (z : A ⟶ (airInf B Y p).X 2)
    (hc : Swept B Y c c') (hd : Frost B Y p d d')
    (h : ∀ n : ℕ, ∃ v : ∀ i, A ⟶ (Rain Y p (shoreEdge B i)).obj (op n),
      (z ≫ (scatter B Y p n).f 2 = ∑ i, v i ≫ edgeTo (cords B Y p n) i) ∧
      ∀ i, ((Boat Y (shoreEdge B i)).shingle p (.finite p) c d (op n)).Factors (v i)) :
    Ice B Y p 2 c' d' z := by
  constructor
  · intro n
    obtain ⟨v, e, hv⟩ := h n
    erw [Category.assoc, ← biprod.map_fst _ (scat p n (B.lane Y 2)), ← scatter_f,
      ← Category.assoc, e, Preadditive.sum_comp]
    refine factors_sum fun i => ?_
    erw [cords, edgeTo_map, Category.assoc, biprod.lift_fst]
    exact factors_out (hv i) ((hc i).1.shingle p (hd i).1 _)

  · intro n
    obtain ⟨v, e, hv⟩ := h n
    erw [Category.assoc, ← biprod.map_snd (scat p n (B.lane Y (2-1))), ← scatter_f,
      ← Category.assoc, e, Preadditive.sum_comp]
    refine factors_sum fun i => ?_
    erw [cords, edgeTo_map, Category.assoc, biprod.lift_snd]
    exact factors_out (hv i) ((hc i).2.shingle p (hd i).2 _)

lemma Sprinkled.change_ice (h : Sprinkled B Y s u)
    (P : ℕ) (x : Torch B.toContext p ⟶ limit (Rain Y p (shoreTip B)))
    (hc : Swept B Y c c') (hd : Frost B Y p d d')
    (hδ : ∀ n : ℕ, ∃ b, ∀ i, ((Boat Y (shoreEdge B i)).shingle p (.finite p) c d (op n)).Factors
      (changeEdge B Y s n P (x ≫ scat p n _) b i)) :
    Ice B Y p 2 c' d'
      (p.val ^ P • u + x ≫ tipInf B Y p ≫ (airInf B Y p).d 1 2) := by
  refine ice_of_edge _ hc hd fun n => ?_
  obtain ⟨b, hb⟩ := hδ n
  exact ⟨_, h.change_scatter n P x b, hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex
