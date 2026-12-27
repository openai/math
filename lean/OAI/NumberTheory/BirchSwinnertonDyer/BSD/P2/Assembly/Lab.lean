module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line

/-! # The register at fixed width, after recovering jets and anchors -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}

/-- Setting for our fixed-width station. -/
structure Lab (p : Problem ι) (r : Option Level → ℝ) where
  j : ι
  line : Pencil.line = p.P j
  reg : ℕ → Register p
  tests (n) : (reg n).world.Local r (reg n).coords
  u : Ultrafilter ℕ
  grows : Tendsto (fun n => (reg n).F) ↑u atTop
  Y : Type
  [lat : CompleteLattice Y]
  [met : MetricSpace Y]
  [ll : LengthLattice Y]
  [cp : CompleteSpace Y]
  tr : Transport u (fun n => (reg n).L) Y
  receives : tr.Receives (fun n => (reg n).loc)
  jet (i x) : tr.Rec (fun n => (reg n).jet i x)
  anchor {d : Pole} (h : d.IsAnchor) (hd : 0 < d) : tr.Rec (fun n => (reg n).depth d)

attribute [instance] Lab.lat Lab.met Lab.ll Lab.cp

lemma splitCut (R : Register p) {A B : Pole} (ha : A.IsPin) (hb : B.IsAnchor) :
    R.cut (A+B) = R.cut A ⊓ R.cut B := by
  simp [Register.cut,World.cut,ha.pin_eq,hb.anchor_eq,ha.anchor_eq,hb.pin_eq,
    World.anchor_zero,World.pin_zero]

namespace Lab
variable (l : Lab p r)

open Classical in
/-- Candidate predicates on the receiving rank lattice.
-/
def sheet : Table p.P l.Y where
  cut A := if A = 0 then ⊤ else (l.tr.send (fun n => (l.reg n).depth A)).level 1
  jet i x := (l.tr.send (fun n => (l.reg n).jet i x)).level

lemma sheet_zero : l.sheet.cut 0 = ⊤ := by simp [sheet]

lemma growsPole (A : Pole) : ∀ᶠ n in l.u, A.AtLevel (l.reg n).F :=
  l.grows.eventually A.eventually_atLevel

lemma growsMarker [∀ i, (p.P i).IsArith] (m : Marker p.P) :
    ∀ᶠ n in l.u, m.AtLevel (l.reg n).F := by
  cases m with
  | pin d => exact (l.growsPole d).mono fun _ h _ => h
  | jet i x => exact l.grows.eventually ((p.P i).eventually_goodPoint x)

variable {A : Pole}

lemma split_depth (ha : 0 < A) :
    ∀ᶠ n in l.u, ((l.reg n).depth A).Split :=
  (l.growsPole A).mono fun _ h => Register.depth_split _ ha h

lemma uniform_depth (ha : 0 < A) :
    Uniform l.u (fun n => (l.reg n).depth A) :=
  ⟨0,_, (l.growsPole A).mono fun _ h =>
    ⟨Register.depth_nonneg _ ha h,Register.depth_le _ ha h⟩⟩

lemma lever_depth (ha : 0 < A) (hr : l.tr.Rec (fun n => (l.reg n).depth A)) (a : ℝ) :
    l.tr.Lever (fun n => (l.reg n).cut (a⁺ • A))
      ((l.tr.send (fun n => (l.reg n).depth A)).level a) := by
  refine hr.lever (l.split_depth ha) (fun t => (p.W - (t⁺ • A).width)⁺) ?_ ?_
  · filter_upwards [l.growsPole A] with n hn t
    rw [(l.reg n).depth_level ha hn]
    exact Register.size_cut _ (smul_nonneg (posPart_nonneg _) ha.le) (hn.smul _)
  · exact (l.growsPole A).mono fun _ h => Register.depth_level _ ha h _

end Lab
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
