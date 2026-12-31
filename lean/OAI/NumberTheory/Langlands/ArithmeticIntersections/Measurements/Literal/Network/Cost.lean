module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Flight

/-!
# Running and costing all subnetworks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {s : Scale} {A B : Bundle s} {E I : Type}
variable {F : Type} [CommRing F] {p : Budget s F}

/-- Induction on finite subsets by partition, optionally controlled cuts. -/
lemma cut_induction [Finite E] (P : Set E → Prop) (Good : Set E → Set E → Prop)
    (empty : P ∅) (single : ∀ e, P {e})
    (cut : ∀ U, U.Nonempty → ∃ e ∈ U, Good {e} (U \ {e}))
    (step : ∀ U L R, Part U L R → Good L R → P L → P R → P U) (U) : P U := by
  induction U using WellFoundedLT.induction with
  | ind U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hne
    · exact empty
    obtain ⟨e,he,hg⟩ := cut U hne
    refine step U {e} (U \ {e}) ⟨?_,fun _ hi h => h.2 hi⟩ hg (single e)
      (ih _ ⟨Set.sdiff_subset, fun h => (h he).2 rfl⟩)
    ext x
    by_cases h : x = e <;> simp [h,he]


variable [Finite I] (d : DAG A B E I)
variable {N : Type} (M : Meter s F N)

def leaf (C : Bundle s) (i : C.Slot) := Bundle.leaf (C.wire i) (C.time i) (C.scores i)

def singleLeaf (C : Bundle s) (i : C.Slot) : Iso (sub C {i}) (leaf C i) :=
  Iso.localMatch ⟨fun _ => ⟨i,rfl⟩,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim ..⟩
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => .refl _) fun _ _ _ => rfl

def Wired (p : Budget s F) (b : I → ℝ) : Prop :=
  ∀ i, Hop p M (leaf d.outs i).opp (leaf d.ins i).opp
    (fun _ y x => if x = y then 1 else 0) (b i)

variable {d : DAG A B E I} {M : Meter s F N}

lemma wire {b} (hw : Wired d M p b) (S : Set I) :
    Hop p M (sub d.outs S).opp (sub d.ins S).opp
      (fun _ y x => if x = y then 1 else 0) (∑ᶠ i : S, b i) := by
  revert S
  refine cut_induction _ (fun _ _ => True) ?_ ?_
    (fun _ h => h.imp fun _ h => ⟨h,trivial⟩) ?_
  · rw [finsum_eq_zero_of_forall_eq_zero (fun i => i.2.elim)]
    refine (Free.delta (.one (s := s))).hop.rewire
      (emptyIso _ (fun _ => id)).opp (.empty (sub d.ins ∅).opp) ?_
    intro _ k b a
    rw [ite_eq_left (by exact funext fun i => i.2.elim), ite_eq_left (by rfl)]
  · intro i
    rw [finsum_unique]
    refine (hw i).rewire (singleLeaf d.outs i).opp (singleLeaf d.ins i).opp ?_
    intro _ k b a
    by_cases h : a = b
    · erw [ite_eq_left h, ite_eq_left (congrArg ((singleLeaf d.outs i).row k) h)]
    · erw [ite_eq_right h, ite_eq_right (((singleLeaf d.outs i).row k).injective.ne h)]
  · intro U L R g _ hl hr
    rw [g.sum]
    refine (hl.tensor hr).left.rewire (g.iso.opp.trans (.oppPair ..))
      (g.iso.opp.trans (.oppPair ..)) ?_
    intro _ k y x
    let e := g.tuple (fun i => (d.wire i).basis k)
    change _ = (if (e x).1 = (e y).1 then (1 : F) else 0) *
      (if (e x).2 = (e y).2 then (1 : F) else 0)
    rw [← e.injective.eq_iff, Prod.ext_iff, ite_mul, one_mul, zero_mul]
    split <;> simp_all

variable [Finite E]
variable (d : DAG A B E I)

def cost (c : E → ℝ) (b : I → ℝ) (U : Set E) :=
  (∑ᶠ e : U, c e) + ∑ᶠ i : link d U U, b i

variable {d : DAG A B E I}

lemma Cut.cost {U L R} (g : Cut d U L R) (c b) : cost d c b U =
    (cost d c b L + ∑ᶠ i : link d L R, b i) + cost d c b R := by
  unfold Network.cost
  rw [g.toPart.sum, g.links₁.sum, g.links₂.sum]
  abel

def Covered (p : Budget s F) (M : Meter s F N)
    (d : DAG A B E I) (c : E → ℝ) (b : I → ℝ) (z : E → Prop)
    (T : Tag N) (f : T.Val → d.Nodes F) (U : Set E) : Prop :=
  Fly p M (In d U) (Out d U) T (∃ e ∈ U, z e) (fun t => seg d U (f t)) (cost d c b U)

variable {c : E → ℝ} {b : I → ℝ} {z : E → Prop} {T : Tag N} {f : T.Val → d.Nodes F}

omit [Finite E] in
/-- Costed lower half with cross-link wire already included. -/
lemma Cut.lower_fly {U L R} (g : Cut d U L R) (hw : Wired d M p b)
    (hl : Covered p M d c b z T f L) :
    Fly p M (In d L) (G d U L ⊗ᵦ (sub d.ins (link d L R)).opp) T
      (∃ e ∈ L, z e) (fun t => g.bottomSeg (f t))
      (Network.cost d c b L + ∑ᶠ i : link d L R, b i) := by
  unfold Covered at hl
  exact (hl.pull (.refl _) g.lower.symm).redirect (Y := (sub d.ins (link d L R)).opp)
    (fun _ x => x) (wire hw _)

omit [Finite E] in
lemma Cut.upper_fly {U L R} (g : Cut d U L R)
    (hr : Covered p M d c b z T f R) :
    Fly p M (H d U R ⊗ᵦ sub d.ins (link d L R)) (Out d R) T
      (∃ e ∈ R, z e) (fun t => g.topSeg (f t)) (Network.cost d c b R) := by
  unfold Covered at hr
  exact hr.pull g.upper.symm (.refl _)

lemma Cut.join {U L R} (g : Cut d U L R) (hw : Wired d M p b)
    (hz : ∀ i j, z i → z j → i = j)
    (hl : Covered p M d c b z T f L) (hr : Covered p M d c b z T f R) :
    Covered p M d c b z T f U := by
  have dj : (∃ e ∈ L, z e) → ¬ (∃ e ∈ R, z e) := by
    rintro ⟨e,h,ze⟩ ⟨e',h',ze'⟩
    obtain rfl := hz _ _ ze ze'
    exact g.disj _ h h'
  refine (((g.lower_fly hw hl).connect (g.upper_fly hr) dj).pull g.splitIn g.splitOut).cong
    ?_ (g.cost ..).symm fun _ _ _ _ => (g.split ..).symm
  rw [g.union]
  simp [or_and_right,exists_or]

lemma cover [LinearOrder E] (hf : d.Forward) (hw : Wired d M p b)
    (hz : ∀ i j, z i → z j → i = j)
    (hen : ∀ e, Fly p M (d.inputs e) (d.outputs e) T (z e) (fun t => f t e) (c e)) :
    ∀ U, Covered p M d c b z T f U := by
  refine cut_induction _ (fun L R => ∀ i, d.src i ∈ R → d.dst i ∈ L → False) ?_ ?_ ?_ ?_
  · have h : Free p .one (.one (s := s)) (fun _ _ _ => 1) :=
      Free.instant (t := 0) (fun i => Empty.elim i) (fun i => Empty.elim i) (.one rfl)
        (fun ε he => .of_forall fun k _ _ => p.le_mono (p.le_one k) (by simpa using he.le))
    refine ((Fly.free h).pull (emptyIn d) (emptyOut d)).cong (by simp) ?_
      fun _ _ _ _ => (seg_empty ..).symm
    have h₁ : (∑ᶠ i : link d ∅ ∅, b i) = 0 :=
      finsum_eq_zero_of_forall_eq_zero (fun i => i.2.1.elim)
    rw [cost,h₁,add_zero,finsum_eq_zero_of_forall_eq_zero (fun i => i.2.elim)]
  · intro e
    refine ((hen e).pull (singleIn hf e) (singleOut hf e)).cong (by simp) ?_
      fun _ _ _ _ => (seg_single ..).symm
    rw [cost,finsum_unique,finsum_eq_zero_of_forall_eq_zero,add_zero]
    · rfl
    intro i
    exact (no_loop hf e i i.2.1 i.2.2).elim
  · intro U hu
    obtain ⟨e,he,hmin⟩ := U.toFinite.exists_minimalFor id U hu
    refine ⟨e,he,fun i hi hi' => ?_⟩
    obtain rfl := Set.mem_singleton_iff.mp hi'
    exact (hf.edge i).not_ge (hmin hi.1 (hf.edge i).le)
  · exact fun U L R g no => Cut.join ⟨g,no⟩ hw hz

omit [Finite E] in
lemma total (h : Covered p M d c b z T f Set.univ) :
    Fly p M A B T (∃ e, z e) (fun t => d.contract (f t)) ((∑ᶠ e, c e) + ∑ᶠ i, b i) := by
  unfold Covered at h
  refine (h.pull (allIn d) (allOut d)).cong (by simp) ?_ fun _ _ _ _ => seg_all ..
  let el : link d Set.univ Set.univ ≃ I :=
    ⟨Subtype.val, fun i => ⟨i,trivial,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  exact congrArg₂ (· + ·) (finsum_comp_equiv (Equiv.Set.univ E)) (finsum_comp_equiv el)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
