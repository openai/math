module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Ships
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Lite: spikes through Air and Incl
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory
open LatticeModifications Supply Emission Filter Topology
open scoped Ac

variable {Λ : Type}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {c : Seal.Mode}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {g : Face} {m : S.Records} {n : T.Records} {r : ℝ}

abbrev Room (x : Years K S) (U : UFrame I) (c : Seal.Mode) (g : Face) (m : S.Records) :=
  (bareDepot K c).Venue U x g m

abbrev Dish (Λ : Type) (x : Years K S) (U : UFrame I) (c : Seal.Mode) (g : Face) (m : S.Records) :=
  Spokes Λ (C := ((bareDepot K c).Venue U x g m).C.triCat) (Arch.W x U c g m)

variable {X : Dish Λ x U c g m} {Y : Dish Λ y V c g n}

abbrev airMap (k : Shift x b y) (c : Seal.Mode) (g : Face) (m : S.Records) (n : T.Records) :
    (Room x U c g m).C ⟶ (Room y V c g n).C :=
  (bareDepot K c).emit k g m n

def Air (X : Dish Λ x U c g m) (Y : Dish Λ y V c g n) (k : Shift x b y) : Prop :=
  ∀ peg : Arch.AirPeg k c g m n, X.Follows Y (airMap k c g m n).h peg.iso

def Incl {j} (X : Dish Λ x U c g m) (Y : Dish Λ x U c g j) : Prop :=
  ∀ peg : Arch.InclPeg x U c g m j, X.Follows Y ((bareDepot K c).incl U x g m j).h peg.iso

variable [Finite Λ]

def today (X : Dish Λ x U c g m) (a : Λ → Arch.Note x) :
    ((bareDepot K c).Venue U x g m).C.Obj :=
  X.spike (Arch.chant x U c g m ∘ a)

variable [Arch.ServiceAPI]

lemma Air.ships (u : Air X Y k) (h : k.Air p q s g m n r)
    {a : Λ → Arch.Note x} {d : Λ → Arch.Note y}
    (t : ∀ l, Arch.Tune k g m n (a l) (d l)) :
    Ships (airMap k c g m n) (today X a) (today Y d) := by
  have s := Arch.ServiceAPI.works c h.src
  obtain ⟨peg⟩ := s.air h
  exact (u peg).spike (DG.DMap.exact _) (fun l =>
    peg.tuned (Arch.ServiceAPI.works c h.tgt).unit (t l))

lemma Incl.ships {j} {Y : Dish Λ x U c g j} (u : Incl X Y)
    (h : x.Incl U p s g m j r) (a : Λ → Arch.Note x) :
    Ships ((bareDepot K c).incl U x g m j) (today X a) (today Y a) := by
  have s := Arch.ServiceAPI.works c h.src
  obtain ⟨peg⟩ := s.incl h
  exact (u peg).spike (DG.DMap.exact _) (fun l => s.change h peg (a l))

variable {L : Type} {S' : Theme L} {W : UFrame L} {z : Years K S'}
    {d : V.Branch W} {l : Shift y d z} {j : Shift x (b.trans d) z}
    {q' : z.Buttons} {o : S'.Records} {Z : Dish Λ z W c g o}

/-- The Year at y needn't have sensors. As long as sensors cross on
the direct leg, the final spike is a shipment through y provided the
play comes from y. -/
lemma Air.picked (u : Air X Z j) (ch : k.Chains l j)
    (h : k.Air p q s g m n 1) (i : l.Air q q' s g n o 1)
    (e : j.Air p q' s g m o 1)
    {a : Λ → Arch.Note y} {a' : Λ → Arch.Note z}
    (t : ∀ v, Arch.Tune l g n o (a v) (a' v)) :
    ∃ Y, Ships (airMap l c g n o) Y (today Z a') := by
  have s := Arch.ServiceAPI.works c h.src
  obtain ⟨pk⟩ := s.air h
  obtain ⟨pj⟩ := s.air e
  obtain ⟨pl⟩ := (Arch.ServiceAPI.works c i.src).air i
  obtain ⟨f, co⟩ := s.chain ch h i e pk pl pj
  let Y : Dish Λ y V c g n := X.push _ pk.iso
  refine ⟨today Y a, ?_⟩
  have v := (u pj).relay
    (B := (Room y V c g n).C.triCat)
    (F := (airMap k c g m n).h) (G := (airMap l c g n o).h)
    (i := pk.iso) (j := pl.iso) f.symm (by
    erw [← co, Iso.inv_hom_id_assoc (f.app _)])
  exact v.spike (DG.DMap.exact _) (fun v =>
    pl.tuned (Arch.ServiceAPI.works c i.tgt).unit (t v))

lemma step {j k} {Y : Dish Λ x U c g j} {Z : Dish Λ x U c g k}
    {f} (t : (bareDepot K c).Step U x p s g m j k f)
    (u : Incl X Z) (v : Incl Y Z) (a : Λ → Arch.Note x) :
    Ships f (today X a) (today Y a) := by
  have := t.iso
  have w := congrArg (fun u => u ≫ inv ((bareDepot K c).incl U x g j k)) t.eq
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at w
  rw [w]
  exact (u.ships t.left a).trans (v.ships t.right a).inv

/-! Walk through two full-palette tiles. A sensor dish at each
single-card pad; the tile attests that both dishes lead to a common
one at the tile station. -/

open Travel

variable {β : TempoBand U} {A : S.Patch} {F : Face}

def Joint (β : TempoBand U) (A : S.Patch) (F : Face)
    (X : ∀ i : S.Pad U, Dish Λ x U c g i.data) : Prop :=
  ∀ ⦃i j w⦄, ((A.sector U g F).zone β).Tile i j w →
    i.pal = F → j.pal = F →
    ∃ Z : Dish Λ x U c g w, Incl (X i) Z ∧ Incl (X j) Z

lemma Joint.walk [Theme.GrowLaw]
    {X : ∀ i : S.Pad U, Dish Λ x U c g i.data}
    (u : Joint β A F X) (l : (bareDepot K c).BasicLaw) (h : x.Ground β p s A g F)
    {i j : S.Pad U} (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (t : i.tempo ≤ j.tempo) (wi : i.pal = F) (wj : j.pal = F) (a : Λ → Arch.Note x) :
    Ships ((bareDepot K c).walk x A g F i j)
      (today (X i) a) (today (X j) a) := by
  obtain ⟨_, _, _, e, d⟩ := (h.proud (bareDepot K c)).valid.via_hybrid hi hj t
    ⟨h.sub, subset_rfl⟩ wi.le wj.ge
    (k := i.name + j.name + 1) (by omega) (by omega)
  rw [← (h.tracks l).comp hi e.tgt hj e.step.1 d.step.1]
  obtain ⟨_, e₁, e₂⟩ := u e wi rfl
  obtain ⟨_, d₁, d₂⟩ := u d rfl wj
  exact (step (h.step l e) e₁ e₂ _).trans (step (h.step l d) d₁ d₂ _)
