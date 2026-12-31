module

public import OAI.NumberTheory.Langlands.PairHeart
public import OAI.NumberTheory.Langlands.FockTrio
public import OAI.NumberTheory.Langlands.BankAPI
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceRay

/-!
# Centering prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory

variable {C D E : TriCat.{0}}

abbrev middle : ℝ := -(1/2)

abbrev ch (P : Price C) : Ac := P.heart middle
abbrev rank (P : Price C) : Length (ch P) ℝ := P.sine middle
abbrev meter (P : Price C) : Belt (ch P) := P.belt middle

variable {P : Price C} {Q : Price D} {R : Price E}

lemma rank_re (X : ch P) : rank P X = (P.Z X.1).re := by
  rw [Price.sine_apply, turnIm, show -middle = 1/2 by simp [middle], ray_half]
  simp

lemma deg_im (X : ch P) : (meter P).deg X = (P.Z X.1).im := by
  change -turnRe middle (P.Z X.1) = _
  rw [turnRe, show -middle = 1/2 by simp [middle], ray_half]
  simp

/-- An exact functor preserving center and scaling real part. -/
structure Focus (P : Price C) (Q : Price D) (F : AF C.ac D.ac) (k : ℝ) : Prop where
  tri : F.Tri
  center : ∀ ⦃X⦄, P.Center X → Q.Center (F.trio.obj X)
  real (X) : (Q.Z (F.trio.obj X)).re = k * (P.Z X).re

variable {F : AF C.ac D.ac} {k : ℝ}

namespace Focus

@[instance_reducible] def atCenter (h : Focus P Q F k) : AF (ch P) (ch Q) :=
  Cuts.heartAF F.trio h.center

lemma exact (h : Focus P Q F k) : h.atCenter.Exact :=
  fun _ _ _ _ _ t => Cuts.shortExact_iff.mpr (h.tri (Cuts.shortExact_iff.mp t))

lemma value (h : Focus P Q F k) (X) : rank Q (h.atCenter X) = k * rank P X := by
  rw [rank_re, rank_re]
  exact h.real X.1

lemma value_one (h : Focus P Q F 1) (X) : rank Q (h.atCenter X) = rank P X :=
  (h.value X).trans (one_mul _)

end Focus

/-- Display with nonnegative scale (zero allowed). -/
structure Lens (P : Price C) (Q : Price D) (G : C ⥤ D) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  exact : TriCat.Exact G
  charge (X) : Q.Z (G.obj X) = (k : ℂ) * P.Z X
  mass (X) : Q.mass (G.obj X) = k * P.mass X
  high {c X} : P.High c X → Q.High c (G.obj X)
  low {c X} : P.Low c X → Q.Low c (G.obj X)

namespace Lens

lemma display {G : C ⥤ D} (h : P.Display Q G) : Lens P Q G 1 :=
  ⟨zero_le_one,h.exact,by simp [h.charge],by simp [h.mass],fun e => h.high e,fun e => h.low e⟩

lemma focus (h : Lens P Q F.trio k) : Focus P Q F k :=
  ⟨h.exact, fun _ x => ⟨h.high x.1,h.low x.2⟩,
    fun X => by rw [h.charge]; simp⟩

lemma scales (h : Lens P Q F.trio k) :
    (meter P).Scales (meter Q) h.focus.atCenter k where
  deg X := by
    rw [deg_im, deg_im]
    change (Q.Z (F.trio.obj X.1)).im = _
    rw [h.charge]
    simp
  mass_le X := (h.mass X.1).le
  hi x := fun _ t => h.high (x t)
  lo x := h.low x

end Lens

/-- Passive product behaves correctly at center. -/
structure Roll (P : Price C) (Q : Price D) (R : Price E) (m : BiAF C.ac D.ac E.ac) : Prop where
  tri : m.Tri
  left (X : ch P) : Lens Q R (m.left (C.pack X.1)).trio (rank P X)

namespace Roll

variable {m : BiAF C.ac D.ac E.ac} (h : Roll P Q R m)

@[instance_reducible] def atCenter : BiAF (ch P) (ch Q) (ch R) where
  obj X := (h.left X).focus.atCenter.obj
  map f g := .heart (m.map (C.packMor f.unheart) (D.packMor g.unheart)).untri
  map_aid X Y := m.map_aid (C.pack X.1) (D.pack Y.1)
  map_seq f f' g g' := m.map_seq (C.packMor f.unheart) (C.packMor f'.unheart)
    (D.packMor g.unheart) (D.packMor g'.unheart)
  add_map f f' g := m.add_map (C.packMor f.unheart) (C.packMor f'.unheart) (D.packMor g.unheart)
  map_add f g g' := m.map_add (C.packMor f.unheart) (D.packMor g.unheart) (D.packMor g'.unheart)

lemma exact : h.atCenter.Exact :=
  ⟨fun X => (h.left X).focus.exact,
    fun Y _ _ _ _ _ t => Cuts.shortExact_iff.mpr
      (h.tri.right (D.pack Y.1) (Cuts.shortExact_iff.mp t))⟩

lemma value (X Y) : rank R (h.atCenter X Y) = rank P X * rank Q Y :=
  (h.left X).focus.value Y

lemma scales (X) : (meter Q).Scales (meter R) (h.atCenter.left X) (rank P X) :=
  (h.left X).scales

end Roll

/-- Price lemma for the assembly step. -/
class LobbyLaw : Prop where
  roll {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
    {m : BiAF C.ac D.ac E.ac} :
    P.IsIntegral → Q.Complete → P.Product Q R m.trio → Roll P Q R m

variable {Λ : Type}

/-- The duo at base prices, for a family of products. -/
@[instance_reducible]
def lobby (a : Λ → BiAF C.ac D.ac D.ac) (l : Λ) (h : Roll P Q Q (a l)) :
    Duo (ch P) (ch Q) D where
  op := h.atCenter
  rankE := rank P
  rankT := rank Q
  belt := meter Q
  mark X := X.1
  Good W k := Q.Reading W k ∧ ∀ j, P.ScalesRight (a j).trio W W

end OAI.NumberTheory.Langlands.Fock
