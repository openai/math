module
public import OAI.NumberTheory.EllipticRank.Apex.Hoist.Bool
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Spray
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Book

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

namespace Cabin
open Sheet

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}
variable {M : Model.{1} S (Cp two)} {x : M.Symbol α}
variable {c : Config S K α} {ts : Multiset (ATest S (Cp two) α)}

local notation "F" => frame a
local notation "e" => M.act.e (frame a)
local notation "L" => Real.log 2

lemma drop_tests (R : Arena H v) (ok : Valid c ts) {us} (ok' : Valid c (ts+us)) :
    R.cost c ts ≤ R.cost c (ts+us) := by
  simpa using R.mono ok (d := 0) (us := us) (by simpa)

omit [NumberField K] [Finite α] [Nonempty α] in
lemma valid_add {z : ATest S (Cp two) α} (ok : Valid c ts) (tz : z.Held c) :
    Valid c (ts + {z}) := by
  refine ⟨ok.config,?_⟩
  simpa [or_imp,forall_and] using And.intro ok.held tz

variable (g) (hd : 0 < d) (i : A.Wire)

/-- Λ-integral of target valuation minus base threshold, over window. -/
def fee (g : B.Good) (d : ℝ) (i : A.Wire) :=
  (F).mass (g.area d i) * (-(2*beat)) + (F).moment (g.area d i) * B.depth i

def tilt (P : Cabin C α) : ATest S (Cp two) α :=
  { full (g.desk hd) P.pin i with h := 0, d := B.depth i }

lemma room : B.depth i * (g.band i).b ≤ L := by
  rw [g.depth_end]
  unfold beat
  linarith [show 0 < L by positivity]

variable (R)

/-- Upgrade test, given base test already present. -/
lemma cost_tilt (ok : Valid c ts) (h : P.Shield d c)
    (mem : full (g.desk hd) P.pin i ∈ ts) :
    R.cost c (ts + {P.tilt g hd i}) ≤ R.cost c ts + fee g d i := by
  refine R.add_test ok (t := P.tilt g hd i) (h.pin i) (-(2*beat)) (B.depth i) ?_ ?_
  · intro t ht
    rw [add_comm, ← sub_eq_add_neg, sub_nonneg, ← g.depth_start i]
    exact mul_le_mul_of_nonneg_left ht.1.1.le (g.depth_pos i).le
  · simpa [tilt,full,Good.desk] using R.test ok mem

/-- Gives valuation target on whole band by halo confinement. -/
lemma invoiced (ok : Valid c ts) (h : P.Shield d c) (mem : P.tilt g hd i ∈ ts) :
    Meets (R.N c ts 0) (.leaf (P.pin i)) F ((F).slab (g.band i)) (B.depth i * ·) := by
  obtain ⟨M,x,acc⟩ := receiver R ok
  intro U sub u b low
  refine (acc.cut (w := .leaf (P.pin i)) (h.pin i) u).mpr ?_
  rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · rw [M.act.empty]
    exact .zero
  rw [Model.Symbol.eval]
  have mono : b ≤ L := (low q hq).trans
    ((mul_le_mul_of_nonneg_left (sub hq).2.le (g.depth_pos i).le).trans (room g i))
  have k := ((h.focal hd acc ok i).weaken mono).project u
  rw [map_sub,M.act.inter F u (halo_cell _ hd)] at k
  exact k.redo ((acc.cut (w := .leaf (P.pin i)) (h.pin i)
    (u.inter (halo_cell _ hd))).mp (R.test ok mem _ (fun _ h => ⟨sub h.1,h.2⟩)
    _ b (fun t ht => (low t ht.1).trans (le_of_eq (zero_add _).symm))))

def bool (z : ZMod 2) := decide (z.val = 1)
lemma bool_inj : Function.Injective bool := by
  intro x y; fin_cases x <;> fin_cases y <;> first | intro; rfl | decide
lemma val_bool (z : ZMod 2) : (if bool z then (1:Cp two) else 0) = val z := by
  rcases show z.val = 0 ∨ z.val = 1 by fin_cases z <;> decide with a|a <;> simp [bool,val,a]

variable {ε : ℝ}

def bill (P : Cabin C α) : Config S K α :=
  Config.record (S.core (B.depth i)) (P.wire i)

/-- Buy input tap by paying upgrade fee plus error, via Hoist. -/
lemma pays [WAPI] (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ {α : Type} [Finite α] [Nonempty α] {P : Cabin C α}
      {c : Config S K α} {ts}, Valid c ts → P.Shield d c →
      c.Holds (S.core (-t)) (P.wire i) →
      full (g.desk hd) P.pin i ∈ ts → Valid (c + P.bill i) ts →
      R.cost (c + P.bill i) ts ≤ R.cost c ts + (fee g d i + ε) := by
  obtain ⟨t,ht,copy⟩ := Hoist.copy F (g.band i) (by norm_num [two,Good.band])
    (g.depth_pos i) (by simpa [two] using room g i) R he
  refine ⟨t,ht,?_⟩
  intro α _ _ P c ts ok h wall mem ok'
  let z := P.tilt g hd i
  refine (drop_tests R ok' (valid_add (z := z) ok' (h.pin i).add)).trans ?_
  rw [← add_assoc]
  refine le_trans ?_ (add_le_add_left (cost_tilt g R hd i ok h mem) ε)
  have ok2 := valid_add (z := z) ok (h.pin i)
  rw [bill,Config.record_congr (bool ∘ P.wire i) (fun _ _ => bool_inj.eq_iff.symm)]
  apply copy ok2 ((h.held (.inl i)).comp bool) (wall.comp bool)
  convert invoiced g R hd i ok2 h
    (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self z))) using 2
  exact funext fun _ => val_bool _

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
