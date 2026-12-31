module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.DAG

/-!
Oscillator DAG with external gate and capped endpoints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

/-- Ideal signed depth (row-facing minus). -/
def rate (e : P.E) (o : Var) (b : Bool) :=
  if P.row o = b then -P.depth e o else P.depth e o

abbrev bundle (panel : Panel s p L) (b : Bool) := cond b panel.src panel.dst

abbrev rack (R : Rack s p L) (b : Bool) :=
  Bundle.pi fun j => bundle (R.cell j) b

abbrev slab (e : P.E) (b : Bool) := rack (R.fiber P.assign e) b

include P in
lemma clock (b j) : (bundle (R.cell j) b).At (R.cell j).time := by
  cases b
  · exact (P.legal j).dst
  · exact (P.legal j).src

variable {P}

/-- Internal edges in an oscillator DAG, all with cap `n`. -/
abbrev edgeBundle (P : Plan f M d l R) (n : ℕ) (b : Bool) : Bundle s :=
  .split (fun _ : P.Edge ↦ f.space n)
    (fun g ↦ P.time (g.event b))
    (fun g ↦ f.linear n (P.rate (g.event b) g.var b))

structure Venue (P : Plan f M d l R) where
  c : Caps
  G : Gate s p L
  legal : G.Legal M
  time : P.time P.gate = G.time

namespace Venue
variable (v : Venue P) (n : ℕ)

abbrev gate (b : Bool) := cond b v.G.src v.G.dst

abbrev caps (b : Bool) := cond b v.c.1 v.c.2

abbrev extScore (_ : Venue P) (b : Bool) (o : Var) :=
  cond b ((M.port o).inScore (d o)) ((M.port o).outScore (d o))

lemma cont_ext (b o) : Continuous (v.extScore b o) := by
  cases b
  · exact (M.port o).outScore_continuous _
  · exact (M.port o).inScore_continuous _

abbrev bound (b : Bool) : Bundle s :=
  .split (fun o : M.dom ↦ f.space (v.caps b o))
    (fun o ↦ cond b (M.port o).lo (M.port o).hi)
    (fun o ↦ f.scores _ _ (v.cont_ext b o))

/-- The external bundle of inputs (`b=true`) or outputs (`b=false`). -/
abbrev side (b : Bool) := (v.bound b ⊗ᵦ rack R b) ⊗ᵦ v.gate b

def when (b) : (v.side b).Slot → P.E :=
  Sum.elim (Sum.elim (fun o ↦ P.endpoint b o) (fun j => P.assign j.1)) (fun _ ↦ P.gate)

/-- Local bundle at an event. -/
abbrev site (e : P.E) (b : Bool) :=
  (v.side b).sub (fun j ↦ v.when b j = e) ⊗ᵦ
  (P.edgeBundle n b).sub (fun g ↦ g.event b = e)

/-- Oscillator DAG. Its nodes use the bundles `site`. -/
abbrev dag : DAG (v.side true) (v.side false) P.E P.Edge where
  consume := v.when true
  produce := v.when false
  src g := g.event false
  dst g := g.event true
  wire _ := f.space n
  outTime g := P.time (g.event false)
  inTime g := P.time (g.event true)
  outScores g := f.linear n (P.rate (g.event false) g.var false)
  inScores g := f.linear n (P.rate (g.event true) g.var true)

lemma forward : (v.dag n).Forward where
  edge g := g.cover.lt
  time g := P.mono g.cover.lt.le

lemma grade : (v.side true).grade = (v.side false).grade := by
  simp only [side, Bundle.grade_pair]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl P.legal.grade) v.legal.grade

variable (e : P.E) (b : Bool)

lemma at_gate : (v.gate b).At (P.time P.gate) := by
  rw [v.time]
  cases b
  · exact v.legal.dst
  · exact v.legal.src

lemma time_when (j) : P.time (v.when b j) = (v.side b).time j := by
  rcases j with (o|j)|k
  · cases b
    · exact P.time_hi _ o.property
    · exact P.time_lo _ o.property
  · exact (P.time_assign j.1).trans (P.clock b j.1 j.2).symm
  · exact (v.at_gate b k).symm

lemma at_site : (v.site n e b).At (P.time e) := by
  rintro (⟨j,rfl⟩ | ⟨g,rfl⟩)
  · exact (v.time_when b j).symm
  · rfl

def pulseSlot : P.Fiber b e → (v.site n e b).Slot
  | ⟨.inl o,h⟩ => .inl ⟨.inl (.inl o),h⟩
  | ⟨.inr g,h⟩ => .inr ⟨g,h⟩

abbrev gateSlot (he : e = P.gate) (j : (v.gate b).Slot) : (v.site n e b).Slot :=
  .inl ⟨.inr j,he.symm⟩

abbrev slabSlot (j : (P.slab e b).Slot) : (v.site n e b).Slot :=
  .inl ⟨.inl (.inr ⟨j.1.1,j.2⟩),j.1.2⟩

private def splitSlot :
    P.Fiber b e ⊕ (P.slab e b).Slot ⊕ { _j : (v.gate b).Slot // e = P.gate } ≃
      (v.site n e b).Slot where
  toFun := Sum.elim (v.pulseSlot n e b)
    (Sum.elim (v.slabSlot n e b) (fun j ↦ v.gateSlot n e b j.property j))
  invFun
    | .inl ⟨.inl (.inl o),h⟩ => .inl ⟨.inl o,h⟩
    | .inl ⟨.inl (.inr j),h⟩ => .inr (.inl ⟨⟨j.1,h⟩,j.2⟩)
    | .inl ⟨.inr k,h⟩ => .inr (.inr ⟨k,h.symm⟩)
    | .inr ⟨g,h⟩ => .inl ⟨.inr g,h⟩
  left_inv := by rintro (⟨_|_,_⟩ | _ | _) <;> rfl
  right_inv := by rintro (⟨(_|_)|_,_⟩ | _) <;> rfl

def oscSlot (u : P.Pr e) := v.pulseSlot n e b ((P.participants b e).symm u)

/-- Slots for participants, panel slots and (at gate event) gate slots. -/
lemma finsum_slots {R : Type} [AddCommMonoid R] (F : (v.site n e b).Slot → R) :
    ∑ᶠ j, F j =
      (∑ u, F (v.oscSlot n e b u)) +
        ((∑ᶠ j, F (v.slabSlot n e b j)) +
        if he : e = P.gate then ∑ᶠ k, F (v.gateSlot n e b he k) else 0) := by
  rw [← finsum_comp_equiv (v.splitSlot n e b),Literal.finsum_sum_type,
    Literal.finsum_sum_type]
  congr 1
  · rw [← finsum_comp_equiv (P.participants b e).symm, finsum_eq_sum_of_fintype]
    rfl
  refine congrArg₂ (· + ·) rfl ?_
  split
  next he =>
    exact finsum_comp_equiv (f := fun k ↦ F (v.gateSlot n e b he k))
      (Equiv.subtypeUnivEquiv (p := fun _ ↦ e = P.gate) (fun _ ↦ he))
  next he =>
    have : IsEmpty { _j : (v.gate b).Slot // e = P.gate } := ⟨fun k ↦ he k.2⟩
    exact finsum_of_isEmpty _

lemma osc_grade (u) : ((v.site n e b).wire (v.oscSlot n e b u)).grade = 1 := by
  unfold oscSlot
  rcases (P.participants b e).symm u with ⟨_|_,_⟩ <;> rfl

lemma grade_eq : (v.site n e b).grade =
    (∑ _u : P.Pr e, 1) +
      ((P.slab e b).grade + if e = P.gate then (v.gate b).grade else 0) := by
  rw [Bundle.grade,finsum_slots]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun u _ ↦ v.osc_grade n e b u)) ?_
  refine congrArg₂ (· + ·) rfl ?_
  split <;> rfl

lemma site_grade : (v.site n e true).grade = (v.site n e false).grade := by
  have h : (v.gate true).grade = (v.gate false).grade := v.legal.grade
  have k : (P.slab e true).grade = (P.slab e false).grade := (P.legal_panel e).grade
  rw [grade_eq,grade_eq,h,k]

variable (i : s.ι)

/-- Restrict global external and internal indices to an event. -/
def restrict (a : (v.side b).Row i) (z : P.Edge → Fin (n * f.k i + 1)) :
    (v.site n e b).Row i :=
  (fun j ↦ (v.side b).tuple i a j, fun g ↦ z g)

def gateRow (a : (v.site n e b).Row i) (he : e = P.gate) : (v.gate b).Row i :=
  ((v.gate b).tuple i).symm fun j ↦ a.1 ⟨.inr j,he.symm⟩

lemma restrict_gate (a z) (he : e = P.gate) :
    v.gateRow n e b i (v.restrict n e b i a z) he = a.2 :=
  ((v.gate b).tuple i).symm_apply_apply a.2

def slabRow (a : (v.site n e b).Row i) : (P.slab e b).Row i :=
  ((P.slab e b).tuple i).symm fun j =>
    (v.site n e b).tuple i a (v.slabSlot n e b j)

lemma restrict_slab (a z) :
    v.slabRow n e b i (v.restrict n e b i a z) = (fun j => a.1.2 j.1 : (P.slab e b).Row i) :=
  ((P.slab e b).tuple i).symm_apply_apply (fun j => a.1.2 j.1)

def pulseVal (a : (v.site n e b).Row i) : P.Fiber b e → ℕ
  | ⟨.inl o,h⟩ => (a.1 ⟨.inl (.inl o),h⟩).val
  | ⟨.inr g,h⟩ => (a.2 ⟨g,h⟩).val

def val (a : (v.site n e b).Row i) (u : P.Pr e) : ℕ :=
  v.pulseVal n e b i a ((P.participants b e).symm u)

lemma val_at (a) (t : P.Fiber b e) :
    v.val n e b i a (P.participants b e t) = v.pulseVal n e b i a t := by
  rw [val,Equiv.symm_apply_apply]

lemma restrict_outer (a z) (o : M.dom) (h : P.endpoint b o = e) :
    v.val n e b i (v.restrict n e b i a z)
      ⟨o,P.part_of_event (x := .inl o) (b := b) h⟩ = (a.1.1 o).val :=
  v.val_at n e b i _ ⟨.inl o,h⟩

lemma restrict_inner (a z) (g : P.Edge) (h : g.event b = e) :
    v.val n e b i (v.restrict n e b i a z)
      ⟨g.var,P.part_of_event (x := .inr g) (b := b) h⟩ = (z g).val :=
  v.val_at n e b i _ ⟨.inr g,h⟩

def span (o : Var) := max (v.c.1 o) (v.c.2 o)

lemma caps_le (o) : v.caps b o ≤ v.span o := by
  cases b
  · exact le_max_right ..
  · exact le_max_left ..

lemma val_le (a) (u : P.Pr e) :
    v.val n e b i a u ≤ max (v.span u) n * s.K i := by
  obtain ⟨⟨t,h⟩,rfl⟩ := (P.participants b e).surjective u
  rw [val_at]
  cases t with
  | inl o =>
    exact (Nat.le_of_lt_succ (a.1 ⟨.inl (.inl o),h⟩).isLt).trans
      (Nat.mul_le_mul ((v.caps_le b o).trans (le_max_left _ _)) (f.k_le i))
  | inr g =>
    exact (Nat.le_of_lt_succ (a.2 ⟨g,h⟩).isLt).trans
      (Nat.mul_le_mul (le_max_right _ _) (f.k_le i))

/-- Contribution to site score. -/
def points (a : (v.site n e b).Row i) (j : (v.site n e b).Slot) :=
  ((v.site n e b).scores j).val i ((v.site n e b).tuple i a j)

/-- Gate contribution, if present. -/
def gateScore (a : (v.site n e b).Row i) :=
  if he : e = P.gate then (v.gate b).score i (v.gateRow n e b i a he) else 0

def slabScore (a : (v.site n e b).Row i) :=
  (P.slab e b).score i (v.slabRow n e b i a)

def bonus (a : (v.site n e b).Row i) :=
  v.slabScore n e b i a + v.gateScore n e b i a

lemma score_eq (a) :
    (v.site n e b).score i a =
      (∑ u, v.points n e b i a (v.oscSlot n e b u)) + v.bonus n e b i a := by
  rw [Bundle.score,finsum_slots,bonus,gateScore]
  refine congrArg₂ (· + ·) rfl ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · erw [slabScore,Bundle.score,slabRow,Equiv.apply_symm_apply]
  split
  · erw [Bundle.score,gateRow,Equiv.apply_symm_apply]
    rfl
  · rfl

end Venue

variable (P)

/-- Error in comparing damped endpoint scores to ideal scores. -/
def error (_ : Plan f M d l R) (o : Var) : ℝ :=
  ((M.port o).bPower - M.base o) * (d o).getD 0

include P in
lemma margin {o : Var} (ho : o ∈ M.dom) :
    0 ≤ (M.port o).bPower - M.base o :=
  sub_nonneg.mpr ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
    (P.valid.good _ ho).power)

lemma error_nonneg {o : Var} (ho : o ∈ M.dom) :
    0 ≤ P.error o :=
  mul_nonneg (P.margin ho) (Nat.cast_nonneg _)

variable {P}

namespace Venue
variable (v : Venue P) (n : ℕ) (e : P.E) (b : Bool) (i : s.ι)
variable (hd : ∀ o ∈ M.dom, (d o).isSome)

include hd

lemma ext_le {o : Var} (ho : o ∈ M.dom) {x : ℝ} (hx : 0 ≤ x) :
    v.extScore b o x ≤ P.rate e o b * x + P.error o := by
  have eq : v.extScore b o = if P.row o = b then (M.port o).rowScore
      else (M.port o).powerScore (d o) := by
    cases b <;> cases hr : (M.port o).rowFirst <;>
      simp [extScore,Port.inScore,Port.outScore,row,hr]
  rw [eq, rate]
  split
  · have he : P.depth e o ≤ (M.port o).bRow :=
      (P.depth_le e o).trans ((add_le_add le_rfl (by norm_num : (1:ℝ) ≤ 2)).trans
        (P.valid.good _ ho).row)
    exact (mul_le_mul_of_nonneg_right (neg_le_neg he) hx).trans
      (le_add_of_nonneg_right (P.error_nonneg ho))
  · obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (hd _ ho)
    rw [error,hk]
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_right (P.base_le e o) hx)
      (mul_le_mul_of_nonneg_left (min_le_right x k) (P.margin ho)))
    rw [Port.powerScore, Osc.base]
    ring

lemma points_le (a) (u : P.Pr e) :
    v.points n e b i a (v.oscSlot n e b u) ≤
      P.rate e u b * f.pos i (v.val n e b i a u) + P.error u := by
  obtain ⟨⟨t,h⟩,rfl⟩ := (P.participants b e).surjective u
  rw [val_at,oscSlot,Equiv.symm_apply_apply]
  cases t with
  | inl o =>
    exact v.ext_le e b hd o.property (f.pos_mem _ _ (a.1 ⟨.inl (.inl o),h⟩)).1
  | inr g =>
    subst e
    exact le_add_of_nonneg_right (P.error_nonneg g.dom)

end Venue

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
