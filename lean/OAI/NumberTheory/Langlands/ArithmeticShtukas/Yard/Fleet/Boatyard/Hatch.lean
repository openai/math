module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-!
# Boarding

Split onto the high cut. Making gear coins with literal ambient
representatives.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
open LatticeModifications Coat PIT
open scoped Ac

variable {B : Bench} {R : Graded B.N Grade}
variable (c : Coat R) (g : Grade)

local notation "𝟙" => tUnit B.N

abbrev Deck := 𝟙 ⊗ₒ c.B.v g

abbrev inc := 𝟙 ◁ₐ c.i.app g
abbrev ret := 𝟙 ◁ₐ c.ρ g
abbrev proj := 𝟙 ◁ₐ c.π.app g
abbrev sec := 𝟙 ◁ₐ c.σ g

private lemma inc_ret : inc c g ≫ₐ ret c g = aid _ := by
  rw [inc, ret, ← wl_seq, c.iρ, tMap_aid]

private lemma sec_proj : sec c g ≫ₐ proj c g = aid _ := by
  rw [sec, proj, ← wl_seq, c.σπ, tMap_aid]

def enter : Mor (R.v g) (Deck c g) :=
  (tLUnit _).inv ≫ₐ inc c g ≫ₐ sec c g

def exit : Mor (Deck c g) (R.v g) :=
  proj c g ≫ₐ ret c g ≫ₐ (tLUnit _).hom

def upper : Mor (Deck c g) (Deck c g) :=
  aid _ - proj c g ≫ₐ (aid _ - ret c g ≫ₐ inc c g) ≫ₐ sec c g

private lemma enter_proj :
    enter c g ≫ₐ proj c g = (tLUnit _).inv ≫ₐ inc c g := by
  rw [enter, Mor.seq_assoc, Mor.seq_assoc, sec_proj, Mor.seq_aid]

private lemma upper_proj :
    upper c g ≫ₐ proj c g = exit c g ≫ₐ (tLUnit _).inv ≫ₐ inc c g := by
  rw [upper, Mor.sub_seq, Mor.aid_seq, Mor.seq_assoc, Mor.seq_assoc, sec_proj,
    Mor.seq_aid, Mor.seq_sub, Mor.seq_aid, sub_sub_cancel, exit, Mor.seq_assoc,
    Mor.seq_assoc, ← Mor.seq_assoc (IsoA.hom _), IsoA.hom_inv, Mor.aid_seq]

section
variable {H : Heart} (e : B.Eye H)

private lemma land {X : B.N} {s : Mor X (R.v g)} {u : Mor X (Deck c g)}
    (h : u ≫ₐ proj c g = s ≫ₐ (tLUnit _).inv ≫ₐ inc c g) :
    (e.eval.map u).range ≤ (c.plate e 𝟙 g).q.hi := by
  rintro _ ⟨x,rfl⟩
  refine (Sq.mem_hi _).mpr ⟨e.eval.map (s ≫ₐ (tLUnit _).inv) x, chart_has.mpr ?_⟩
  rw [← Mor.seq_apply, ← Mor.seq_apply, ← AF.map_seq, ← AF.map_seq, h, Mor.seq_assoc]

lemma enter_range :
    (e.map (B.F.map (enter c g))).range ≤ (c.plate e 𝟙 g).q.hi :=
  land c g e (s := aid _) ((enter_proj c g).trans (Mor.aid_seq _).symm)

lemma upper_range :
    (e.map (B.F.map (upper c g))).range = (c.plate e 𝟙 g).q.hi := by
  refine le_antisymm (land c g e (upper_proj ..)) ?_
  intro x hx
  obtain ⟨y,h⟩ := (Sq.mem_hi _).mp hx
  have k := chart_has.mp h
  refine ⟨x, ?_⟩
  have err : inc c g ≫ₐ (aid _ - ret c g ≫ₐ inc c g) = 0 := by
    rw [Mor.seq_sub, Mor.seq_aid, ← Mor.seq_assoc, inc_ret, Mor.aid_seq, sub_self]
  rw [e.map_passive, upper, AF.map_sub, Mor.sub_apply, AF.map_aid, Mor.aid_apply,
    AF.map_seq, Mor.seq_apply, ← k, ← Mor.seq_apply, ← AF.map_seq, ← Mor.seq_assoc,
    err, Mor.zero_seq, AF.map_zero, Mor.zero_apply, sub_zero]

end

/-- A local payment coin and its literal through-arrow representative. -/
structure Pay where
  coin : Coin B (R.v g)
  note : Coin B (Deck c g)
  rep : c.Rep (a := B.A) (.mk (coin ≫ₐ B.F.map (tLUnit _).inv)) (.mk note)

def board (a : Coin B (R.v g)) : Pay c g where
  coin := a
  note := a ≫ₐ B.F.map (enter c g)
  rep := by
    apply Car.ext
    rw [Car.arr_push, Car.arr_push, Car.arr_mk, Car.arr_mk, Mor.seq_assoc, Mor.seq_assoc,
      ← AF.map_seq, ← AF.map_seq, enter_proj]

def issue (b : Coin B (Deck c g)) : Pay c g where
  coin := b ≫ₐ B.F.map (exit c g)
  note := b ≫ₐ B.F.map (upper c g)
  rep := by
    apply Car.ext
    simp only [Car.arr_push, Car.arr_mk, Mor.seq_assoc, ← AF.map_seq]
    rw [upper_proj]

instance : Nonempty (Pay c g) := ⟨board c g 0⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
