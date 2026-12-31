module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef.Peg

/-!
# Rectangle towers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

def bellCast {m n : ℕ} (h : m ∣ n) : ZMod n →+ ZMod m :=
  (ZMod.castHom h _).toAddMonoidHom

def bellPair {m n : ℕ} (h : m ∣ n) : J n →+ J m :=
  (bellCast h).prodMap (bellCast h)

@[simp] theorem bellCast_self (n) : bellCast (dvd_refl n) = AddMonoidHom.id _ := by
  rw [bellCast, ZMod.castHom_self]; rfl

@[simp] theorem bellCast_comp {m n l : ℕ} (h : m ∣ n) (k : n ∣ l) :
    (bellCast h).comp (bellCast k) = bellCast (h.trans k) := by
  unfold bellCast
  rw [← ZMod.castHom_comp h k]
  rfl

@[simp] theorem bellPair_self (n) : bellPair (dvd_refl n) = AddMonoidHom.id _ := by
  rw [bellPair, bellCast_self]; rfl

@[simp] theorem bellPair_comp {m n l : ℕ} (h : m ∣ n) (k : n ∣ l) :
    (bellPair h).comp (bellPair k) = bellPair (h.trans k) := by
  unfold bellPair
  rw [← bellCast_comp h k]
  rfl

namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (D : Cadre K)

/-- Coefficient systems. -/
structure Chords where
  atM (m : ℕ) [NeZero m] : Coef
  red {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) : atM n →+ atM m
  self (m : ℕ) [NeZero m] : red (dvd_refl m) = AddMonoidHom.id _
  comp {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] (h : m ∣ n) (k : n ∣ l) :
    (red h).comp (red k) = red (h.trans k)

abbrev Chords.elliptic : Chords where
  atM m _ := .pair m
  red h := bellPair h
  self m := bellPair_self m
  comp h k := bellPair_comp h k

abbrev Chords.simple : Chords where
  atM m _ := .of (ZMod m)
  red h := bellCast h
  self m := bellCast_self m
  comp h k := bellCast_comp h k

abbrev chordTower (C : Chords) (d : ℕ →₀ Pole K) : BellTower D.E where
  V m _ := Ob.of _ (D.X (C.atM m) d)
  red h := D.xmap (C.red h) d
  red_self {m} _ x := Subtype.ext <| by
    change D.map _ x.val = _
    rw [C.self, D.map_id]; rfl
  red_red h k x := Subtype.ext <| by
    change D.map _ (D.map _ x.val) = D.map (C.red _) x.val
    rw [← C.comp h k, D.map_comp]; rfl

abbrev tower := D.chordTower .elliptic

abbrev piano := D.chordTower .simple

end Studio.Cadre

end OAI.NumberTheory.Langlands.BlochKato.TP
