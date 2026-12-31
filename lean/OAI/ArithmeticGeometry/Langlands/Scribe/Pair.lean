module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Slate
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.ArithmeticGeometry.Langlands.Scribe.Balance
import OAI.NumberTheory.Langlands.PiAbel
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Amalgamation via the diagonal in a product category
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands LatticeModifications

open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

def blank (E F : Ac.{0}) : AF E F where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero _).symm
  map_seq _ _ := (Mor.zero_seq ..).symm
  map_add _ _ := (zero_add _).symm

variable {C : Ac.{0}} (A : Bool → Ac.{0})

def axis : ∀ i, AF (A i) (Ac.pi A)
  | false => AF.pi fun | false => .id _ | true => blank _ _
  | true  => AF.pi fun | false => blank _ _ | true => .id _

variable {A}

/-- Project product to one axis. -/
def project (F : ∀ i, AF C (A i)) : ∀ i, AT (AF.pi F) ((F i).seq (axis A i))
  | false => {
    app _ := Ac.piMor fun | false => aid _ | true => 0
    natural _ := Mor.pi_ext fun
      | false => (Mor.seq_aid _).trans (Mor.aid_seq _).symm
      | true => (Mor.seq_zero ..).trans (Mor.zero_seq ..).symm
  }
  | true => {
    app _ := Ac.piMor fun | false => 0 | true => aid _
    natural _ := Mor.pi_ext fun
      | false => (Mor.seq_zero ..).trans (Mor.zero_seq ..).symm
      | true => (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  }

section

variable (A) [∀ i, Abel (A i)] [∀ i, Measured (A i)]

def ribbon (i) := (len (A i)).precomp (Ac.eval_exact A i)

def total : Length (Ac.pi A) ℝ where
  toFun X := ribbon A false X + ribbon A true X
  zero := by rw [Length.zero, Length.zero, zero_add]
  add h := by rw [(ribbon A false).add h, (ribbon A true).add h, add_add_add_comm]
  nonneg _ := add_nonneg ((ribbon A false).nonneg _) ((ribbon A true).nonneg _)

local instance : Measured (Ac.pi A) where
  len := total A
  faithful X h := by
    change len (A false) (X false) + len (A true) (X true) = 0 at h
    obtain ⟨h,g⟩ := (add_eq_zero_iff_of_nonneg ((len _).nonneg _) ((len _).nonneg _)).mp h
    exact Mor.pi_ext fun
      | false => len_faithful (A false) _ h
      | true => len_faithful (A true) _ g

variable {A}

lemma weave (i : Bool) (X : Ac.pi A) :
    len (Ac.pi A) X = ribbon A i X + ribbon A (!i) X := by
  cases i
  · rfl
  · exact add_comm _ _

lemma ribbon_rank (i : Bool) {X Y : Ac.pi A} (f : Mor X Y) :
    (ribbon A i).rk f = (len (A i)).rk (f.coord i) :=
  (len _).precomp_rk (Ac.eval_exact A i) f

lemma axis_scale (A : Bool → Ac.{0}) [∀ i, Abel (A i)] [∀ i, Measured (A i)]
    (i : Bool) : (axis A i).Scales 1 := by
  rw [AF.scales_one_iff_rk]
  intro X Y f
  let g := (axis A i).map f
  have h : (len (Ac.pi A)).rk g = (ribbon A i).rk g + (ribbon A (!i)).rk g :=
    weave i _
  rw [ribbon_rank, ribbon_rank] at h
  have e : (len (A i)).rk (g.coord i) = (len (A i)).rk f := by cases i <;> rfl
  have z : g.coord (!i) = 0 := by cases i <;> rfl
  rwa [z, Length.rk_zero, add_zero, e] at h

variable (F : ∀ i, AF C (A i)) (rank : ∀ {X Y} (f : Mor X Y),
    (len (A false)).rk ((F false).map f) = (len (A true)).rk ((F true).map f))

def balance (i : Bool) : Balance (AF.pi F) (project F i) where
  α := ribbon A i
  β := ribbon A (!i)
  sum X := (weave i X).symm
  rank f := by
    rw [ribbon_rank, ribbon_rank]
    cases i
    · exact rank f
    · exact (rank f).symm
  level W := (axis_scale A i).len_eq _
  onto W := by
    rw [ribbon_rank]
    cases i <;> exact (len _).rk_aid _

include rank in
theorem paired [HasRealizations.{0}] [RankQuotients.{0}] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (L : AF (A false) D) (R : AF (A true) D),
      L.Scales 1 ∧ R.Scales 1 ∧ Nonempty (AI ((F false).seq L) ((F true).seq R)) := by
  obtain ⟨D,_,_,L,⟨d⟩⟩ := diagonal (AF.pi F)
  exact ⟨D,_,_,_,_,(axis_scale A false).seq_one d.scale,(axis_scale A true).seq_one d.scale,
    ⟨d.compare (balance F rank false) (balance F rank true)⟩⟩

end

public theorem slate [HasRealizations.{0}] [RankQuotients.{0}] : Pair.Slate where
  amalg {C A B} a va b vb F G h := by
    let X : Bool → Ac.{0} := fun | false => A | true => B
    let : ∀ i, Abel (X i) := fun | false => a | true => b
    let : ∀ i, Measured (X i) := fun | false => va | true => vb
    let H : ∀ i, AF C (X i) := fun | false => F | true => G
    exact paired H h

end OAI.ArithmeticGeometry.Langlands.Scribe
