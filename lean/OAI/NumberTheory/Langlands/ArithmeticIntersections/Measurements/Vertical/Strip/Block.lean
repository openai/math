module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip.Switch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene.ScalarTag

/-!
# Residues and blocks, the factored packet
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip

open Oscillator Literal Bose Scalar
open scoped NNRat

namespace Block

@[expose] public section

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)
variable (r : Port) (t d : ℝ) (q : ℚ≥0) (n k : ℕ)

abbrev cost (c : ℝ) (i : Range n) := c * q * i.val

abbrev tag (N : Type) (r : Port) (t d : ℝ) (q : ℚ≥0) (n k : ℕ) : Tag N :=
  (.single (0,r.lo) (cost q n (slopeIn r)) ⊗ₜₛ Raw.tag N t d q k) ⊗ₜₛ
    (.single (0,r.hi) (cost q n (slopeOut r)))

abbrev Ind := (Range n × Range k) × Range n

abbrev matchUp (j : Ind n k) : Prop :=
  (pick r j.1.1 j.2).val = (pick r j.2 j.1.1).val + j.1.2.val

variable {q} (hq : 0 < q)
abbrev A := resWire c.frame hq r.lo (slopeIn r)
abbrev B := resWire c.frame hq r.hi (slopeOut r)

def entries : Entries (QpBar p) Unit (A c r hq) (B c r hq) (tag N r t d q n k) :=
  fun _ j _ y x => if x = y ∧ matchUp r n k j then 1 else 0

end

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)
variable (a : Apt N) (r : Port) (t d : ℝ) (q : ℚ≥0) (n k : ℕ)

private def f (j : Ind n k) : Index Unit n k :=
  ((pick r j.1.1 j.2, fun _ => pick r j.2 j.1.1), j.1.2)

private lemma scalar [Tensor.ScoreAPI] :
    c.reader.read .one .one (tag N r t d q n k)
      (fun (_ : Unit) j _ _ _ => if matchUp r n k j then 1 else 0) =
      Probe.scalar (block c a r t d q n k) := by
  rw [c.read_indicator]
  unfold block model
  congr 2
  have lo : r.lo = pick r r.row r.power := by simp [Port.lo,pick,Port.rowFirst,min_def]
  have hi : r.hi = pick r r.power r.row := by simp [Port.hi,pick,Port.rowFirst,max_def]
  refine c.ordinary_law.score.pad (f r n k) ?_ (Tags.ok _) (local_score ..) ?_
  · constructor
    · intro x i j
      cases h : r.rowFirst <;>
        simp [tag, fmt, Raw.tag, Apt.site, Tags.pair, Tags.single,
          f, lo, hi, pick, h] <;> tauto
    · intro i
      simp [entry,f,matchUp]
    · rintro ⟨⟨u,v⟩,w⟩ h
      exfalso
      refine h ⟨((pick r u (v ()),w),pick r (v ()) u),?_⟩
      cases h : r.rowFirst <;> simp [f,pick,h]
  · intro i _
    cases h : r.rowFirst <;>
      simp [Raw.tag,Tags.pair,Tags.single,cost,slopeIn,slopeOut,score, f,pick,h] <;> ring

variable {q}
variable (hq : 0 < q)

private theorem clock : ∀ i j, (A c r hq).time i ≤ (B c r hq).time j :=
  fun _ _ => (min_le_left ..).trans (le_max_left ..)

public theorem valid :
    Valid c.budget (A c r hq) (B c r hq) (tag N r t d q n k) (entries c r t d n k hq) :=
  valid_bool (by simp [A,B,resWire]) (clock c r hq) (by
    intros; unfold entries; split <;> simp)

private def identity : Entries (QpBar p) Unit (A c r hq) (B c r hq) (Tags.one (X := Book N)) :=
  fun _ _ _ y x => if x = y then 1 else 0

public def residue : Probe c.D.data Unit :=
  c.reader.read (A c r hq) (B c r hq) .one (identity c r hq)

public theorem read [Tensor.ScoreAPI] :
    c.reader.read (A c r hq) (B c r hq) (tag N r t d q n k) (entries c r t d n k hq) =
      (residue c r hq).shift (block c a r t d q n k) := by
  rw [Probe.shift_eq, residue, ← scalar]
  refine Eq.trans ?_ (c.readerLaw.tensor
    (valid_bool (by simp [A,B,resWire]) (clock c r hq) (by intros; unfold identity; split <;> simp))
    (valid_bool rfl (fun i => nomatch i) (by intros; split <;> simp)))
  symm
  refine (c.readerLaw.iso (valid ..) (.right _) (.right _)
    (U := Tags.one ⊗ₜₛ tag N r t d q n k) (Equiv.uniqueProd _ Unit) ?_ ?_ ?_).2
  · exact fun _ _ _ => iff_of_eq (true_and _)
  · exact fun _ => zero_add _
  · intro l j
    refine .of_forall fun i y x => ?_
    change (if x.1 = y.1 then 1 else 0) * _ = if x.1 = y.1 ∧ matchUp r n k j.2 then 1 else 0
    split <;> simp [*]

end Block

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
