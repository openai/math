module

public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
public import OAI.NumberTheory.Langlands.SpreeWhisk

/-!
# Dye over a cloud

At each width, use the medium of arrows printable in given trials
(sprees). Paid arrows are moreover robust in all these trials.

Later applied on `Rig.actor.op`, using endpoints as trials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open LatticeModifications Coat
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]

abbrev Height := {w : ℝ // 0 < w}

/-- Trials for a cloud. -/
structure Dye (A : Cloud) where
  B : Cloud
  F : AF A.N B.N
  idx : Type
  test : idx → A.Spree B F
  whisk (i) (Z : A.N) : ∃ T : B.N, ∃ e : AI (F.seq (tRight T)) ((tRight Z).seq F),
    (test i).Whisk Z T e.app
  shake (i) (m : A.S.Move) : ∃ n : B.S.Move, (test i).Move m n

namespace Dye

variable {A : Cloud} (D : Dye A)

def ok (w : ℝ) {X Y : A.N} (f : A.W.Mat X Y) : Prop :=
  ∀ i, (D.test i).Print w (A.W.coeff f w)

def pays (w : ℝ) {X Y : A.N} (f : A.W.Mat X Y) : Prop :=
  ∀ i, (D.test i).Covers w (A.W.coeff f w)

lemma inner (w : ℝ) {X Y : A.N} (f : Mor X Y) :
    D.ok w (A.W.wire.map f) := by
  intro i
  rw [A.W.coeff_wire]
  exact ((D.test i).rel_map ..).print

variable {D} {w : ℝ} {X Y Z : A.N} {f g : A.W.Mat X Y}

lemma pays.ok (h : D.pays w f) : D.ok w f :=
  fun i => (h i).print

lemma ok.add (h : D.ok w f) (k : D.ok w g) : D.ok w (f + g) :=
  fun i =>
    let ⟨_,h⟩ := h i; let ⟨_,k⟩ := k i
    (h.add k).print

lemma ok.neg (h : D.ok w f) : D.ok w (-f) := by
  intro i
  obtain ⟨_,h⟩ := h i
  exact h.neg.print

lemma ok.seq {l : A.W.Mat Y Z} (h : D.ok w f) (k : D.ok w l) : D.ok w (f ≫ₐ l) :=
  fun i =>
    let ⟨_,h⟩ := h i; let ⟨_,k⟩ := k i
    (h.seq k).print

lemma ok.wr (h : D.ok w f) (Z : A.N) : D.ok w (A.R.active.wr f Z) := by
  intro i
  rw [A.R.coeff_wr]
  obtain ⟨_,e,b⟩ := D.whisk i Z
  exact (h i).wr (e := e) b

lemma ok.move (h : D.ok w f) (m : A.S.Move) : D.ok w (A.R.stored.move m f) := by
  intro i
  rw [A.R.coeff_move]
  obtain ⟨_,b⟩ := D.shake i m
  exact (h i).move b

lemma pays.wr (h : D.pays w f) (Z : A.N) : D.pays w (A.R.active.wr f Z) := by
  intro i
  rw [A.R.coeff_wr]
  obtain ⟨_,e,b⟩ := D.whisk i Z
  exact (h i).wr (e := e) b

lemma pays.move (h : D.pays w f) (m : A.S.Move) : D.pays w (A.R.stored.move m f) := by
  intro i
  rw [A.R.coeff_move]
  obtain ⟨_,b⟩ := D.shake i m
  exact (h i).move b

lemma ok.res {d : ℝ} (h : D.ok w f) (k : d ≤ w) : D.ok d f := by
  intro i; simpa using (h i).res k

variable (D) [QLinear A.C]

def medium (w : ℝ) : Medium A.bench.A where
  ok f := D.ok w f
  zero i := ((D.test i).rel_zero w).print
  add := ok.add
  neg := ok.neg
  seq := ok.seq
  wr := ok.wr
  id X i := ((D.test i).rel_aid w X).print
  runit X := D.inner w (@tRUnit A.N _ X).hom
  runit_inv X := D.inner w (@tRUnit A.N _ X).inv
  lunit X := D.inner w (@tLUnit A.N _ X).hom
  lunit_inv X := D.inner w (@tLUnit A.N _ X).inv
  assoc X Y Z := D.inner w (@tAssoc A.N _ X Y Z).hom
  assoc_inv X Y Z := D.inner w (@tAssoc A.N _ X Y Z).inv
  braid X Y := D.inner w (@tBraid A.N _ X Y).hom
  braid_inv X Y := D.inner w (@tBraid A.N _ X Y).inv

def stock (w : Height) : Stock (A.armor.eye w) (D.medium w) where
  paid f := D.pays w f

lemma deep (w : Height) : (D.medium w).Deep (A.armor.eye w) := by
  intro X Y f g e h i
  change A.W.coeff (X:=X) (Y:=Y) f w = A.W.coeff g w at e
  exact e ▸ h i

end Dye
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
