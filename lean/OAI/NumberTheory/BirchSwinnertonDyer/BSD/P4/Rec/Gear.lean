module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


open _root_.HomologicalComplex HomologicalComplex SharedCat P3.Paired

section
variable {X Y : CochainComplex C ℤ}

abbrev Back (X Y : CochainComplex C ℤ) := ∀ i, X.X (i+1) ⟶ Y.X i

namespace Back
variable (g : Back X Y)

def atRel : ∀ i j, (ComplexShape.up ℤ).Rel j i → (X.X i ⟶ Y.X j)
  | _, j, (rfl : j+1 = _) => g j

def edge : X ⟶ Y := Homotopy.nullHomotopicMap' g.atRel

def homotopy : Homotopy g.edge 0 := Homotopy.nullHomotopy' _

lemma homotopy_hom (i) : g.homotopy.hom (i+1) i = g i := by
  simp [homotopy,Homotopy.nullHomotopy',atRel]

lemma edge_f (i) :
    g.edge.f (i+1) =
    X.d (i+1) (i+1+1) ≫ g (i+1) + g i ≫ Y.d i (i+1) := by
  rw [g.homotopy.comm, dNext_eq _ (i' := i+1+1) rfl, prevD_eq _ (j' := i) rfl,
    homotopy_hom,homotopy_hom,zero_f_apply,add_zero]

variable (x : Back X X)

def turn : X ⟶ X := 𝟙 _ - x.edge

lemma turn_f (i) :
    x.turn.f (i+1) =
      𝟙 _ - (X.d (i+1) (i+1+1) ≫ x (i+1) + x i ≫ X.d i (i+1)) := by
  simp [turn,edge_f]

def spin : Homotopy (𝟙 _) x.turn where
  hom := x.homotopy.hom
  zero := x.homotopy.zero
  comm i := by
    rw [turn, sub_f_apply, x.homotopy.comm, zero_f_apply, add_zero, add_sub_cancel]

lemma turn_comm (y : Back Y Y) (f : X ⟶ Y)
    (eq : ∀ i, x i ≫ f.f i = f.f (i+1) ≫ y i) :
    x.turn ≫ f = f ≫ y.turn := by
  ext i
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  rw [comp_f, comp_f, turn_f,turn_f]
  simp only [sub_comp,comp_sub, add_comp,comp_add,assoc,eq, ← f.comm,
    reassoc_of% eq,id_comp,comp_id, ← f.comm_assoc]

end Back
end

namespace Deck
variable {r : Radii} {X K : CochainComplex C ℤ} (D : Deck r X K)

abbrev Bare := ∀ i, D.A i ⟶ D.A (i+1)

/-- Perturbation raises frequency by at least eight units. -/
def Gap (b : D.Bare) : Prop :=
  ∀ i a (_ha : r.ν ≤ a) (W) (x : W ⟶ D.A i), (D.s i).From a x →
    (D.s _).From (a+8) (x ≫ (D.m i - b i))

abbrev GearArrow := ∀ i, D.A (i+1) ⟶ D.A i

structure Mesh (b : D.Bare) (g : D.GearArrow) : Prop where
  gap : D.Gap b
  move i t : g i ≫ (D.s _).tail t = (D.s _).tail t ≫ g i
  total i : b (i+1) ≫ g (i+1) + g i ≫ b i = 𝟙 _

def prior (g : D.GearArrow) : Back D.Y D.Y :=
  fun i => (D.high _).map (D.high _) (g i)

namespace Mesh
variable {D} {b : D.Bare} {g : D.GearArrow} (h : D.Mesh b g)
include h

@[reassoc]
lemma prior_ι (i) :
    D.prior g i ≫ (D.high _).ι = (D.high _).ι ≫ g i := by
  simp [prior,IdemSplit.map, IdemSplit.π_ι,h.move,(D.ι_from _).tail_assoc]

lemma ride (i a W) (x : W ⟶ D.A (i+1)) (hx : (D.s _).From a x) :
    (D.s _).From a (x ≫ g i) := by
  rw [Trim.From,assoc,h.move,hx.tail_assoc]

lemma turn_ι (i) :
    (D.prior g).turn.f (i+1) ≫ (D.high _).ι =
    - ((D.high _).ι ≫
      ((D.m (i+1) - b (i+1)) ≫ g (i+1) + g i ≫ (D.m i - b i))) := by
  rw [Back.turn_f, sub_comp,id_comp,add_comp,assoc,h.prior_ι,Y_d,d_ι_assoc,
    assoc (D.prior g i),Y_d,d_ι,h.prior_ι_assoc,
    sub_comp,comp_sub,sub_add_sub_comm,h.total,comp_sub,comp_add,comp_id,neg_sub]

lemma raise (i a W) (t : W ⟶ D.Y.X i)
    (ht : (D.s i).From a (t ≫ (D.high i).ι)) :
    (D.s i).From (a+8) (t ≫ (D.prior g).turn.f i ≫ (D.high i).ι) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  let x := t ≫ (D.high _).ι
  have hx : (D.s _).From (max r.ν a) x := by
    rcases le_total r.ν a with e|e
    · rwa [max_eq_right e]
    · rw [max_eq_left e]; exact (D.ι_from _).pre _
  have p := h.ride _ _ _ _ (h.gap _ _ (le_max_left ..) _ x hx)
  have q := h.gap _ _ (le_max_left ..) _ _ (h.ride _ _ _ _ hx)
  have m := (p.add q).mono (add_le_add (le_max_right ..) le_rfl)
  rw [h.turn_ι,comp_neg, Trim.From, neg_comp]
  exact congrArg Neg.neg (by simpa only [x, assoc, comp_add] using m.tail)

lemma commute (k : Back K K)
    (hk : ∀ i, k i ≫ (D.s _).germ.j = (D.s _).germ.j ≫ g i) :
    k.turn ≫ D.includeK = D.includeK ≫ (D.prior g).turn :=
  Back.turn_comm _ _ _ (fun i => by
    change k i ≫ D.ins _ = D.ins _ ≫ _
    rw [← cancel_mono (D.high _).ι,assoc,ins_ι,assoc,h.prior_ι,ins_ι_assoc,hk])

end Mesh

lemma gap_of_gain (b : D.Bare) (d : ∀ i, X.X i ⟶ X.X (i+1))
    (dia : ∀ i, d i ≫ (D.s _).p = (D.s _).p ≫ b i)
    (tail : ∀ i t, b i ≫ (D.s _).tail t = (D.s _).tail t ≫ b i)
    (gain : ∀ i, (D.s i).Gain (D.s _) (X.d i (i+1) - d i) r.o 8 (7*r.T)) :
    D.Gap b := by
  intro i a ha W x hx
  have e : (D.s i).matrix (D.s _) (d i) r.o = (D.s _).tail r.o ≫ b i := by
    rw [Scan.matrix, reassoc_of% dia,Scan.lift_p_assoc,tail]
  have k := (gain i).flight.high hx
  rw [Scan.matrix_sub,e,comp_sub,(hx.mono (by radii r)).tail_assoc,← comp_sub] at k
  exact k

end Deck

namespace Slots
variable (X Y : Slots C)

def back (i) : X.term (i+1) ⟶ X.term i := πecho X.sum i ≫ (X.sum i).inr

@[reassoc]
lemma back_dia (f : ∀ i, X.lane i ⟶ Y.lane i) (i) :
    X.dia Y f (i+1) ≫ Y.back i = X.back i ≫ X.dia Y f i := by
  simp [back]

lemma back_total (i) : X.d0 (i+1) ≫ X.back (i+1) + X.back i ≫ X.d0 i = 𝟙 _ := by
  refine (add_comm ..).trans ?_
  simpa [back,d0_eq] using echo_total X.sum i

end Slots

@[inline] abbrev slots {V : ℤ → C} (s : Sums V) : Slots C := ⟨V,s⟩

/-- Deck data for a pair. -/
structure Gear (r : Radii) (X K : Pair C ℤ) (x : Sums X.R) (k : Sums K.R) where
  lane (i) : Scan (X.R i) (K.R i)
  a : Sums (fun i => (lane i).A)
  high i : IdemSplit ((Scan.term lane x a k i).tail r.ν)
  gain i : (Scan.term lane x a k i).Gain (Scan.term lane x a k _)
    (X.blocks.d x i - (Blocks.basic _).d x i) r.o 8 (7*r.T)
  link i : (Scan.term lane x a k i).Link (Scan.term lane x a k _)
    (X.blocks.d x i) (K.blocks.d k i)

namespace Gear

variable {r : Radii} {X K : Pair C ℤ} {x : Sums X.R} {k : Sums K.R}
  (G : Gear r X K x k)

@[instance_reducible]
def deck : Deck r (X.complex' x) (K.complex' k) where
  s i := Scan.term G.lane x G.a k i
  high := G.high
  gain i := by
    rw [Pair.complex'_d, ← sub_add_cancel (X.blocks.d x i) ((Blocks.basic _).d x i)]
    exact ((G.gain i).relax le_rfl (by norm_num) le_rfl).add
      ((Scan.term_d0 ..).relax le_rfl le_rfl (by linarith [r.large]))
  germ i := by rw [Pair.complex'_d,Pair.complex'_d]; exact G.link i

abbrev slot : Slots C := slots G.a

lemma gap : G.deck.Gap G.slot.d0 :=
  G.deck.gap_of_gain _ (slots x).d0
    (fun i => (Slots.d0_dia (slots x) G.slot (fun j => (G.lane j).p) i).symm)
    (fun i t => (Slots.d0_dia G.slot G.slot (fun j => (G.lane j).tail t) i).symm)
    (fun i => by rw [Pair.complex'_d]; exact G.gain i)

lemma mesh : G.deck.Mesh G.slot.d0 G.slot.back where
  gap := G.gap
  move i t := (G.slot.back_dia G.slot (fun j => (G.lane j).tail t) i).symm
  total := G.slot.back_total

end Gear

lemma Gear.quasi
    {E : Type*} [Category E] [Abelian E]
    [HasLimitsOfShape ℕᵒᵖ E] [HasExactLimitsOfShape ℕᵒᵖ E]
    {r : Radii} {X K : Pair E ℤ} {x : Sums X.R} {k : Sums K.R}
    (G : Gear r X K x k) : QuasiIso G.deck.includeK := by
  let b : Back (K.complex' k) (K.complex' k) := (slots k).back
  refine G.deck.include_quasi b.spin (G.deck.prior G.slot.back).spin
    (G.mesh.commute b fun i => ?_) G.mesh.raise
  exact ((slots k).back_dia G.slot (fun j => (G.lane j).germ.j) i).symm

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
