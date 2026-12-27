module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Transfer.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Reduction

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

set_option maxHeartbeats 50000
namespace Transfer
attribute [-simp] End.one_def End.mul_def

open SimpleScore
open scoped RHom

variable {X M : A.C} {m : Mask V N α b}

variable {d : Grain} {O : Type} {p : Packet d b O} {r : Probe b M}

/-!
# Transferring a tuple of options

We compose the termwise static transfers, using an arbitrary fixed order
of the fine terms. When the options walk, the intertwining paths compose
too; to add up discrepancy bounds one only needs cross commutation
between paths and static transfers.
-/

structure Fleet (plan : Plan b α) (r : Probe b M) where
  fine : plan.J → Line α plan.fine r
  coarse : Line α plan.coarse r
  beta j : (fine j).coef = plan.β j
  gamma : coarse.coef = plan.γ
  cross : Pairwise (fun i j => (fine i).rig.Across (fine j).rig)
  extra j : coarse.rig.Across (fine j).rig

variable {plan : Plan b α}

namespace Fleet
variable (f : Fleet plan r) (h : Hull m X)

def run (x : plan.Tuple) : List plan.J → Motion X M
  | [] => f.coarse.move h x.1
  | j :: l => (f.fine j).move h (x.2 j) * run x l

variable (x : plan.Tuple) (l : List plan.J)

lemma send : (h.chart.right M).conjIso (f.run h x l) = f.run (plain m) x l := by
  induction l with
  | nil => simpa only [run] using f.coarse.send h x.1
  | cons j l ih => rw [run, run, map_mul, Line.send, ih]

lemma safe {D : A.C} (c : Cut (D ⊗ X))
    (stable : ∀ F, (RHom.left D (RHom.map (h.gate F).hom)).push c = c) :
    Safe c (f.run h x l) := by
  induction l with
  | nil => rw [run]; exact f.coarse.safe h c stable _
  | cons j l ih => rw [run]; exact ((f.fine j).safe h c stable _).mul ih

lemma fixed : Fixed r (f.run h x l) := by
  induction l with
  | nil => rw [run]; exact f.coarse.fixed ..
  | cons j l ih => rw [run]; exact ((f.fine j).fixed ..).mul ih

private lemma commute {T} {j} (ht : (f.fine j).Used h T) (hj : j ∉ l) :
    Commute T (f.run h x l) := by
  induction l with
  | nil =>
    rw [run]
    exact (f.fine j).commute_used h f.coarse (f.extra _) ht _
  | cons i l ih =>
    rw [run]
    obtain ⟨hne,hj⟩ : j ≠ i ∧ j ∉ l := by simpa using hj
    exact ((f.fine j).commute_used h (f.fine i) (f.cross hne.symm) ht _).mul_right (ih hj)

variable [Bundle X] [Bundle M]

lemma valid (v) (hv : v ∈ b.test) :
    (f.run h x l).Valid (A.shiftAt K (.finite v)).zone := by
  induction l with
  | nil => rw [run]; exact f.coarse.valid h _ _ hv
  | cons j l ih => rw [run]; exact ((f.fine j).valid h _ _ hv).mul ih

lemma pole (hx : mass X = 1) :
    (f.run h x l).hom.pole ⊤ ≤
      l.length * (2 * Grain.fine.fee s) + 2 * Grain.coarse.fee s := by
  induction l with
  | nil => simpa [run] using f.coarse.pole h x.1 hx
  | cons j l ih =>
    rw [run, RIso.mul_hom]
    exact (RHom.pole_mul_le ..).trans ((add_le_add ((f.fine j).pole h _ hx) ih).trans_eq (by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring))

lemma skip (hx : mass X = 1) {v y} (hv : v ∈ b.test)
    (hs : plan.coarse.Skips v x.1 y) {t} (pos : 0 < t) (le : t ≤ s.P) :
    let D := A.shiftAt K (.finite v) t
    sep D (h.rational_beat M) (f.run h x l) (f.run h (y, x.2) l) ≤
      D.cost * (2 * (3 * s.L) * (4 * s.P ^ (-100 * Grain.coarse.x k))) := by
  intro D
  induction l with
  | nil => rw [run, run]; exact f.coarse.skip h hx hv hs pos le
  | cons j l ih =>
    rw [run, run, sep_mul]
    · exact ih
    · exact ((f.fine j).valid h _ _ hv).zone t

variable [Bundle (V ⊗ N)] [TensorSlope A]

lemma walk (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    (nd : l.Nodup) (y : plan.Tuple) (co : x.1 = y.1)
    (q : Request b) (hw : ∀ j, plan.fine.Walk q (x.2 j) (y.2 j)) :
    ∃ P P', Sail h r q (f.run h x l) (f.run h y l) P P'
      (l.length * (s.P ^ (-2 * Grain.fine.x k))) := by
  induction l with
  | nil =>
    rw [run, run, co, List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨_, _, Sail.steady (f.coarse.fixed ..) (f.coarse.valid h _ _ q.test)⟩
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨_, _, tail⟩ := ih nd
    obtain ⟨_, _, u, u', head⟩ := (f.fine j).walk h hx hm (hw j)
    rw [run, run, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ), add_mul, one_mul]
    exact ⟨_, _, head.mul tail
      (f.commute h x l ((f.fine j).used ..) hj)
      (f.commute h x l u hj)
      (f.commute h y l ((f.fine j).used ..) hj)
      (f.commute h y l u' hj)⟩

omit [Bundle X] in
private lemma endpt_aux (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    (e : plan.J → Y) (ee : Y)
    (hc : plan.coarse.Endpt x.1 ee) (he : ∀ j, plan.fine.Endpt (x.2 j) (e j)) :
    (f.run h x l ▶ᵣ h.beat M).d₁
      (h.radio M (-((l.map (fun j => (f.fine j).label (e j))).sum +
        f.coarse.label ee)) ▶ᵣ h.beat M)
      ≤ l.length * (s.P ^ (-2 * Grain.fine.x k)) + s.P ^ (-2 * Grain.coarse.x k) := by
  induction l with
  | nil => simpa [run] using f.coarse.endpt h hx hm hc
  | cons j l ih =>
    rw [run, List.map_cons, List.sum_cons, add_assoc, neg_add, Hull.radio_add]
    refine (gap_mul_gate _ _ _ _ _ ((f.fine j).commute_radio ..) ?_).trans
      ((add_le_add ((f.fine j).endpt h hx hm (he j)) ih).trans_eq ?_)
    · rw [Commute, SemiconjBy, ← h.radio_add, ← h.radio_add, add_comm]
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one]; ring


omit [Bundle X] in
lemma endpt (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    (e : plan.J → Y) (ee : Y)
    (hc : plan.coarse.Endpt x.1 ee) (he : ∀ j, plan.fine.Endpt (x.2 j) (e j))
    (F : α → Y)
    (hf : ∀ a, F a = - ((plan.γ a).val • ee + ∑ j, (plan.β j a).val • (e j))) :
    (f.run h x Finset.univ.toList ▶ᵣ h.beat M).d₁
      (h.radio M F ▶ᵣ h.beat M)
      ≤ Fintype.card plan.J * (s.P ^ (-2 * Grain.fine.x k)) + s.P ^ (-2 * Grain.coarse.x k) := by
  have aux := f.endpt_aux h x Finset.univ.toList hx hm e ee hc he
  rw [Finset.sum_map_toList, Finset.length_toList, Finset.card_univ] at aux
  have eq : F = -((∑ j, (f.fine j).label (e j)) + f.coarse.label ee) := by
    funext a
    simp only [hf, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Line.label, f.beta, f.gamma]
    rw [add_comm]
  rw [eq]
  exact aux


end Fleet

/-- Numerical conditions for assembly. -/
structure Budget (s : Stage k) : Prop where
  pole : (s.P ^ (k.u : ℝ)) * (2 * Grain.fine.fee s) + 2 * Grain.coarse.fee s ≤
    s.P ^ (0.6 - 10 * k.a)
  sway : (s.P ^ (k.u : ℝ)) * s.P ^ (-2 * Grain.fine.x k) ≤ s.arcErr
  loss :
    (20 * s.arcErr + s.arcRate)
      + (2 * (3*s.L) * (4 * s.P ^ (-100 * Grain.coarse.x k)) +
         (s.arcErr + s.P ^ (-2 * Grain.coarse.x k)))
      ≤ s.L ^ (-30:ℝ)

/-- Arc criterion used here, proved in the final file via the RAM
arc theorem. -/
def Criterion (h : Hull m X) (r : Probe b M) [Bundle X] [Bundle M] : Prop :=
  ∀ {q} {T T' P P' : Motion X M} {δ : ℝ}, mass X = 1 → mass M = 1 →
    Fixed r T → Fixed r T' →
    T.Valid (q.shift A).zone → T'.Valid (q.shift A).zone →
    Sail h r q T T' P P' δ → δ ≤ s.arcErr →
      Arc s (q.shift A) q.κ (T ▶ᵣ h.beat M) (T' ▶ᵣ h.beat M)

namespace Fleet
variable (f : Fleet plan r) (h : Hull m X)

/-- Full transfer for the tuple. -/
def travel (x : plan.Tuple) := f.run h x Finset.univ.toList

variable [Bundle X] [Bundle M] [Bundle (V ⊗ N)] [TensorSlope A]

variable (hx : mass (V ⊗ N) = 1) (hm : mass M = 1)
    (budget : Budget s) (criterion : Criterion h r)
include hx hm budget criterion

private lemma arc {v κ} {x y : plan.Tuple} (hw : plan.Walk v κ x y) :
    Arc s (A.shiftAt K (.finite v)) κ (f.travel h x ▶ᵣ h.beat M)
      (f.travel h y ▶ᵣ h.beat M) := by
  obtain ⟨c, q, rfl, rfl, w⟩ := hw
  obtain ⟨_, _, sail⟩ := f.walk h x Finset.univ.toList hx hm (Finset.nodup_toList _) y c q w
  exact criterion (h.mass_eq hx) hm (f.fixed ..) (f.fixed ..)
    (f.valid h _ _ _ q.test) (f.valid h _ _ _ q.test) sail (by
      rw [Finset.length_toList, Finset.card_univ]
      exact (mul_le_mul_of_nonneg_right plan.count (by positivity)).trans budget.sway)


theorem travel_trip : Trip h plan (f.travel h) where
  safe x _ c stable := f.safe h x _ c stable
  valid x v hv := f.valid h x _ v hv
  pole x := by
    refine (f.pole h x _ (h.mass_eq hx)).trans (le_trans ?_ budget.pole)
    have fee : 0 ≤ 2 * Grain.fine.fee s := by unfold Grain.fee; positivity
    rw [Finset.length_toList, Finset.card_univ]
    exact add_le_add (mul_le_mul_of_nonneg_right plan.count fee) le_rfl
  arc := f.arc h hx hm budget criterion
  arrive {v x F} match_v t pos le := by
    intro D
    obtain ⟨c, o, ee, e, skips, hw, hc, he, hf⟩ := match_v
    let x' : plan.Tuple := (x.1, o)
    let y : plan.Tuple := (c, o)
    let rat := h.rational_beat M
    -- walks to x'
    have w := f.arc h hx hm budget criterion hw
    have walk : sep D rat (f.travel h x) (f.travel h x') ≤
        D.cost * (20 * s.arcErr + s.arcRate) := by
      refine (w.spec (rat.act _) (rat.act _) pos (by linarith)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) D.cost_nonneg)
      exact (div_le_iff₀ s.P_pos).mpr (mul_le_mul_of_nonneg_left le s.arcRate_pos.le)
    -- skips from x' to y
    have hv : v ∈ b.test := by
      obtain ⟨_, q, rfl, _⟩ := hw
      exact q.test
    have skip := f.skip h x' Finset.univ.toList (h.mass_eq hx) hv skips pos le
    -- y a genuine global endpoint
    have finish : sep D rat (f.travel h y) (h.radio M F) ≤
        D.cost * (s.arcErr + s.P ^ (-2 * Grain.coarse.x k)) := by
      refine (sep_le ..).trans (mul_le_mul_of_nonneg_left
        ((f.endpt h y hx hm e ee hc he F hf).trans (add_le_add ?_ le_rfl)) D.cost_nonneg)
      exact (mul_le_mul_of_nonneg_right plan.count (by positivity)).trans budget.sway
    -- total
    refine le_trans ?_ (mul_le_mul_of_nonneg_left budget.loss D.cost_nonneg)
    rw [mul_add, mul_add D.cost (2 * (3 * s.L) * _)]
    exact (sep_triangle ..).trans (add_le_add walk
      ((sep_triangle ..).trans (add_le_add skip finish)))

end Fleet

namespace Build

variable (plan : Plan b α)

def grain : Option plan.J → Grain
  | some _ => .fine
  | none => .coarse

def menus : Option plan.J → Type
  | some _ => plan.O
  | none => plan.C

def packets : (j : Option plan.J) → Packet (grain plan j) b (menus plan j)
  | some _ => plan.fine
  | none => plan.coarse

end Build

universe u

/-- Stagewise assembly of the ferry. -/
theorem assemble {A : Arith.{u}} [Shifts A] [TensorSlope A]
    (w : BSD.H.Mat.World A) (lifting : Lifting.{u} s)
    {V N : A.C} [Bundle V] [Bundle N]
    (m : Mask V N α b) (plan : Plan b α)
    (hv : mass V = 1) (hn : mass N = 1)
    (budget : Budget s)
    (criterion : ∀ {X M : A.C} [Bundle X] [Bundle M] (h : Hull m X) (r : Probe b M),
      Criterion h r) :
    Nonempty (Ferry plan m) := by
  obtain ⟨M,r,a,_,hm,lift,pw⟩ := lifting A w (Build.packets plan)
  let f : Fleet plan r := {
    fine j := ⟨a (some j), lift (some j), plan.β j⟩
    coarse := ⟨a none, lift none, plan.γ⟩
    beta _ := rfl
    gamma := rfl
    cross := fun {_ _} h => pw (Option.some_injective _ |>.ne h)
    extra j := pw (show none ≠ some j by simp)
  }
  have hx : mass (V ⊗ N) = 1 := by rw [mass_tensor, hv, hn, one_mul]
  exact ferry hm f.travel (fun h x => f.send h x _) (fun h =>
    f.travel_trip h hx hm budget (criterion h r))

end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
