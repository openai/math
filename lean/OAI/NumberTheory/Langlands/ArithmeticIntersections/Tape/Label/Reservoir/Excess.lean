module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir.Stable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalDebt

/-!
# Computing the excess

Cut a priced window into two priced windows. To compute the sum of
specialized kernels on suffix, project the sum W of actual kernels
from the long window. What is W pulled back to prefix? In fact the
actual kernel at min (up to eval-gap-zero).

Reason: split profiles along f ≥ g. By modular law twice, W is the
intersection of the actual kernel at min with V, the sum obtained
from the disjoint pieces of max. But V has constant codimension
and projects into its suffix counterpart; so pulled to prefix it's full.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable {cap f g : Profile G} {w D a b c : ℝ}

private lemma modular_pair {α : Type*} [Lattice α] [IsModularLattice α]
    {X X' Y Y' : α} (x : X ≤ X') (y : Y ≤ Y') :
    X ⊓ Y' ⊔ X' ⊓ Y = (X' ⊓ Y') ⊓ (X ⊔ Y) := by
  rw [inf_comm X Y',inf_sup_assoc_of_le _ (inf_le_right.trans y),
    inf_comm X' Y, ← sup_inf_assoc_of_le _ x]
  ac_rfl

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group G] in
private lemma half_pair {α : Type*} [Lattice α] [IsModularLattice α]
    (f g : Profile G) (K : Profile G → α) (anti : Antitone K)
    (join : ∀ f g, K (f ⊔ g) = K f ⊓ K g) :
    ∃ i j, (i ⊔ j ≤ f ⊔ g) ∧ (i ⊓ j = 0) ∧
      K f ⊔ K g = K (f ⊓ g) ⊓ (K i ⊔ K j) := by
  let s := {z | g z ≤ f z}
  have m : MeasurableSet s := measurableSet_le g.measurable f.measurable
  have halves (h : Profile G) : h.restrict m ⊔ h.restrict m.compl = h := by
    ext z
    by_cases hz : z ∈ s <;> simp [hz]
  have x : g.restrict m ≤ f.restrict m := by
    intro z
    by_cases hz : z ∈ s
    · simp [hz]; exact hz
    · simp [hz]
  have y : f.restrict m.compl ≤ g.restrict m.compl := by
    intro z
    by_cases hz : z ∈ s
    · simp [hz]
    · simpa [hz] using le_of_not_ge hz
  refine ⟨_, _, sup_le_sup
    (le_sup_left.trans_eq (halves f)) (le_sup_right.trans_eq (halves g)), ?_, ?_⟩
  · ext z
    by_cases hz : z ∈ s <;> simp [hz]
  · have meet : f ⊓ g = g.restrict m ⊔ f.restrict m.compl := by
      ext z
      by_cases hz : z ∈ s
      · simp [hz]; exact hz
      · simp [hz]; exact le_of_not_ge hz
    rw [meet,join,show K f = _ from (congrArg K (halves f).symm).trans (join ..),
      show K g = _ from (congrArg K (halves g).symm).trans (join ..)]
    exact modular_pair (anti x) (anti y)

section
variable {v : Place R} (e : v.Eval) {X : R.C} {S T A B : Sb X}

private lemma col_sup (hx : v.IsLocal X) (A B : Sb X) :
    e.gap ⊤ (A ⊔ B) = e.gap ⊤ A + e.gap ⊤ B - e.gap ⊤ (A ⊓ B) := by
  have h := e.gap_eq hx A B
  unfold Place.Eval.gap at h
  simp only [e.gap_eq hx, top_sup_eq]
  linarith

private lemma equal_join (hx : v.IsLocal X) (a : S ≤ A) (b : T ≤ B)
    (ha : e.gap ⊤ A = e.gap ⊤ S) (hb : e.gap ⊤ B = e.gap ⊤ T) :
    e.gap ⊤ (A ⊔ B) = e.gap ⊤ (S ⊔ T) := by
  apply (col_anti e hx (sup_le_sup a b)).antisymm
  rw [col_sup e hx, col_sup e hx,ha,hb]
  exact sub_le_sub_left (col_anti e hx (inf_le_inf a b)) _

private lemma meet_full (hx : v.IsLocal X) (zero : e.gap ⊤ B = 0) (A : Sb X) :
    e.gap ⊤ (A ⊓ B) = e.gap ⊤ A := by
  have h := col_sup e hx A B
  have eq : e.gap ⊤ (A ⊔ B) = 0 :=
    ((col_anti e hx le_sup_right).trans_eq zero).antisymm (e.gap_nonneg hx ..)
  linarith

end

variable [LengthComplete R.G] (res : Reservoir l h e cap w D)
include res
local notation "A" => l.actual p w
local notation "S" => l.spKernel p w
local notation "π" => fun a c b => Place.slide (P.place p) a b c b (Bundle.obj (t.T w))

local notation "B" => contact p (h e)

lemma cost_sum (ab : a ≤ b) (le : f ⊔ g ≤ cap) (pay : Mature p (h e) D (b-a) (f ⊔ g)) :
    e.gap ⊤ (A a b f ⊔ A a b g) =
      t.mult * ((b-a) * (f ⊓ g).mass + B (f ⊔ g) - B f - B g) := by
  rw [col_sup e (Place.isLocal_reduce ..),← (res.v.actual_laws res.hw a b).sup,
    res.price ab le pay,res.price ab (le_sup_left.trans le) (pay.down le_sup_left),
    res.price ab (le_sup_right.trans le) (pay.down le_sup_right),
    show (f ⊓ g).mass = f.mass + g.mass - (f ⊔ g).mass by
      linarith [mass_sup_add_mass_inf f g]]
  ring

lemma pull_disjoint (ac : a ≤ c) (cb : c ≤ b) (le : f ⊔ g ≤ cap)
    (pay : Mature p (h e) D (b-c) (f ⊔ g)) (dis : f ⊓ g = 0) :
    e.gap ⊤ (((P.place p).slide a c a b (t.T w).obj).pull (A a b f ⊔ A a b g)) = 0 := by
  have s := split_col e ac cb _ (A a b f ⊔ A a b g)
  have hi : (π a c b).push (A a b f ⊔ A a b g) ≤ A c b f ⊔ A c b g := by
    rw [Mor.push_sup]
    exact sup_le_sup (res.v.push_actual_suffix_le res.hw ac cb f)
      (res.v.push_actual_suffix_le res.hw ac cb g)
  have lo := col_anti e (Place.isLocal_reduce ..) hi
  rw [res.cost_sum cb le pay,dis,mass_zero] at lo
  rw [res.cost_sum (ac.trans cb) le (pay.later (by linarith)),dis,mass_zero] at s
  refine le_antisymm ?_ (e.gap_nonneg (Place.isLocal_reduce ..) ..)
  linarith

lemma split_sum (ac : a ≤ c) (cb : c ≤ b) (le : f ⊔ g ≤ cap)
    (pay : Mature p (h e) D (b-c) (f ⊔ g)) (long : D ≤ c-a) :
    e.gap ⊤ (A a b f ⊔ A a b g) =
      e.gap ⊤ (A a c (f ⊓ g)) + e.gap ⊤ (S c b f ⊔ S c b g) := by
  rw [split_col e ac cb _ (A a b f ⊔ A a b g)]
  congr 1
  · have k := res.v.actual_laws res.hw a b
    obtain ⟨i,j,ij,dis,eq⟩ := half_pair f g _ k.anti k.sup
    rw [eq,Mor.pull_inf,res.v.pull_actual_prefix res.hw ac cb]
    exact meet_full e (Place.isLocal_reduce ..)
      (res.pull_disjoint ac cb (ij.trans le) (pay.down ij) dis) _
  · rw [Mor.push_sup]
    exact equal_join e (Place.isLocal_reduce ..)
      (res.contains ac cb f) (res.contains ac cb g)
      (res.suffix_eq ac cb (le_sup_left.trans le) long)
      (res.suffix_eq ac cb (le_sup_right.trans le) long)

lemma contact_result (cb : c ≤ b) (le : f ⊔ g ≤ cap)
    (pay : Mature p (h e) D (b-c) (f ⊔ g)) :
    l.HasContact p e (h e) w c b f g := by
  refine ⟨res.price cb le pay,res.sp cb le,?_⟩
  let a := c-D
  have ac : a ≤ c := sub_le_self _ res.pos.le
  have long : D ≤ c-a := (sub_sub_cancel c D).ge
  have s := res.split_sum ac cb le pay long
  have meet := (inf_le_left (b := g)).trans (le_sup_left.trans le)
  rw [res.cost_sum (ac.trans cb) le (pay.later (by linarith)),
    res.price ac meet (.inl long)] at s
  have t' := res.sp cb meet
  have anti : Antitone (S c b) := fun _ _ h =>
    res.v.tape.places.sp_mono res.v.mem c b _
      ((res.v.label.kernel_laws res.v.tape res.hw).anti h)
  have hi : S c b f ⊔ S c b g ≤ S c b (f ⊓ g) :=
    sup_le (anti inf_le_left) (anti inf_le_right)
  rw [Place.Eval.gap,top_inf_eq] at s t'
  rw [Place.Eval.gap,inf_eq_right.mpr hi]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Reservoir
