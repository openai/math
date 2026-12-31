module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Spool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget

/-!
Local oscillator nodes and admissibility, and the target composite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

section Family

def Mild (s : Scale) {X : s.ι → Type} (g : ∀ i, X i → Poly p Var) : Prop :=
  Tame s (fun i ↦ Set.range (g i))

variable {X : s.ι → Type} {g h : ∀ i, X i → Poly p Var}

lemma mild_sub {S : s.ι → Set (Poly p Var)} (hs : Tame s S)
    (hg : ∀ i x, g i x ∈ S i) : Mild s g :=
  hs.subset fun i ↦ Set.range_subset_iff.mpr (hg i)

lemma Mild.mul (hg : Mild s g) (hh : Mild s h) :
    Mild s (fun i x ↦ g i x * h i x) :=
  mild_sub (Tame.mul hg hh) fun _ x ↦ ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

lemma mild_prod {A : Type} [Fintype A] {g : A → ∀ i, X i → Poly p Var}
    (hg : ∀ a, Mild s (g a)) :
    Mild s (fun i x ↦ ∏ a, g a i x) := by
  classical
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact mild_sub (tame_const 1) fun _ _ ↦ rfl
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a).mul ih

lemma mild_pow (Q : Poly p Var) {n : ∀ i, X i → ℕ} {m : ℕ}
    (hn : ∀ i x, n i x ≤ m * s.K i) :
    Mild s (fun i x ↦ Q ^ n i x) :=
  mild_sub (tame_powers Q m) fun _ _ ↦ ⟨_,hn _ _,rfl⟩

lemma Mild.chart (hg : Mild s g) (e) :
    Mild s (fun i x ↦ P.chart e (g i x)) :=
  mild_sub (P.tame_chart e hg) fun _ x ↦ ⟨_,⟨x,rfl⟩,rfl⟩

lemma Mild.rename (hg : Mild s g) (r : Var → Var) :
    Mild s (fun i x ↦ MvPolynomial.rename r (g i x)) :=
  mild_sub (Tame.rename hg r) fun _ x ↦ ⟨_,⟨x,rfl⟩,rfl⟩

lemma Mild.coeff (hg : Mild s g) :
    LocalAdm s (fun i ↦ {c | ∃ x j, (g i x).coeff j = c}) where
  fixed := by
    filter_upwards [Tame.defined hg] with E he
    filter_upwards [he] with i hi
    rintro c ⟨x,j,rfl⟩
    exact hi _ ⟨x,rfl⟩ j
  bound := by
    obtain ⟨d,hd⟩ := Tame.grade hg
    refine ⟨-d,?_⟩
    filter_upwards [hd] with i hi
    rintro c ⟨x,j,rfl⟩
    simpa using hi _ ⟨x,rfl⟩ j

end Family

/-- Stamp and panel contribution at an event. -/
def stock (e : P.E) (i : s.ι)
    (y : (P.slab e false).Row i) (x : (P.slab e true).Row i) :=
  P.stamp e i * (P.panel e).val l i y x

lemma here_stock (e i y x) :
    M.Here (P.time e) l (P.stock e i y x) :=
  (P.here e i).mul ((P.legal_panel e).here l i y x)

lemma tame_stock (e) :
    Tame s (fun i => {m | ∃ y x, m = P.stock e i y x}) :=
  ((P.tame e).mul (P.legal_panel e).tame).subset (by
    rintro _ _ ⟨_,_,rfl⟩
    exact ⟨_,rfl,_,⟨_,_,_,rfl⟩,rfl⟩)

namespace Venue

variable {P}
variable (v : Venue P) (n : ℕ)

/-- Indices selected on a given side. -/
def pick (sides : Var → Bool) (e : P.E) (i : s.ι)
    (y : (v.site n e false).Row i) (x : (v.site n e true).Row i) (u : P.Pr e) :=
  if sides u then v.val n e true i x u else v.val n e false i y u

lemma pick_le (side e i y x u) :
    v.pick n side e i y x u ≤ max (v.span u) n * s.K i := by
  rw [pick]
  split <;> exact val_le ..

def factor (t : v.G.I) (e : P.E) (i : s.ι)
    (y : (v.site n e false).Row i) (x : (v.site n e true).Row i) : Poly p Var :=
  P.stock e i (v.slabRow n e false i y) (v.slabRow n e true i x) *
    if he : e = P.gate then
      v.G.val l t i (v.gateRow n e false i y he) (v.gateRow n e true i x he)
    else 1

def node (t : v.G.I) (e : P.E) :
    Block (QpBar p) (v.site n e true) (v.site n e false) :=
  fun i y x ↦ P.localCoeff e (v.factor n t e i y x)
    (v.pick n P.row e i y x) (v.pick n P.power e i y x)

lemma node_indep {e : P.E} (hne : e ≠ P.gate) (t u : v.G.I) :
    v.node n t e = v.node n u e := by
  funext i y x
  simp only [node,factor,dite_eq_right hne]

lemma allowed (t : v.G.I) (e : P.E) :
    Allowed (localBudget f p) (v.site n e true) (v.site n e false) (v.node n t e) := by
  let X (i) := (v.site n e false).Row i × (v.site n e true).Row i
  have hm : Mild s (fun i (j : X i) ↦ v.factor n t e i j.1 j.2) := by
    unfold factor
    refine Mild.mul (mild_sub (P.tame_stock e) (fun _ _ ↦ ⟨_,_,rfl⟩)) ?_
    split
    · exact mild_sub v.legal.tame (fun _ _ ↦ ⟨_,_,_,_,rfl⟩)
    · exact mild_sub (tame_const 1) (fun _ _ ↦ rfl)
  have hc : Mild s (fun i (j : X i) ↦ P.cell e (v.factor n t e i j.1 j.2)
      (v.pick n P.power e i j.1 j.2)) := by
    unfold cell
    refine (hm.chart P e).mul (mild_prod (fun u ↦ mild_pow (m := max (v.span u) n) _ ?_))
    exact fun i j ↦ v.pick_le n P.power e i j.1 j.2 u
  refine ⟨v.site_grade n e, hc.coeff.mono (.of_forall ?_)⟩
  rintro i c ⟨y,x,rfl⟩
  exact ⟨(y,x),_,rfl⟩

lemma valid (t : v.G.I) :
    (v.dag n).Valid (localBudget f p) (v.node n t) :=
  fun e ↦ Runs.forward (v.allowed n t e)
    (fun i j ↦ ((v.at_site n e true i).trans (v.at_site n e false j).symm).le)

/-- Target of the contraction: combined stamp entry extracted with gate. -/
def target (t : v.G.I) : Block (QpBar p) (v.side true) (v.side false) :=
  fun i y x ↦ f.kernel M v.c l i y.1.1 x.1.1
    (P.raw i * R.val l i y.1.2 x.1.2 * v.G.val l t i y.2 x.2)

/-- One external target coefficient to evaluate. -/
structure Case (i : s.ι) where
  t : v.G.I
  y : (v.side false).Row i
  x : (v.side true).Row i

namespace Case

variable {v} {i : s.ι} (c : v.Case i)

def factors (e : P.E) : Poly p Var :=
  P.stock e i (fun j => c.y.1.2 j.1) (fun j => c.x.1.2 j.1) *
    if e = P.gate then v.G.val l c.t i c.y.2 c.x.2 else 1

def outIx := f.foot M.dom v.c.2 i c.y.1.1
def inIx := f.foot M.dom v.c.1 i c.x.1.1

def row := M.rowIx c.outIx c.inIx
def power := M.powerIx c.outIx c.inIx

lemma row_on : On c.row M.dom :=
  M.rowIx_on (Frame.foot_on ..) (Frame.foot_on ..)

lemma power_on : On c.power M.dom :=
  M.powerIx_on (Frame.foot_on ..) (Frame.foot_on ..)

def slot (sides : Var → Bool) (o : M.dom) : ℕ :=
  if sides o then (c.x.1.1 o).val else (c.y.1.1 o).val

lemma row_slot (o : M.dom) : c.row o = c.slot P.row o := by
  rw [row,Osc.rowIx_apply,outIx,inIx,Frame.foot_slot,Frame.foot_slot]
  rfl

lemma power_slot (o : M.dom) : c.power o = c.slot P.power o := by
  rw [power,Osc.powerIx_apply,outIx,inIx,Frame.foot_slot,Frame.foot_slot]
  cases h : (M.port o).rowFirst <;> simp [slot,Plan.power,Plan.row,h]

lemma power_le (o : M.dom) : c.power o ≤ v.span o * s.K i := by
  rw [power_slot,slot]
  split
  · exact (Nat.le_of_lt_succ (c.x.1.1 o).isLt).trans
      (Nat.mul_le_mul (v.caps_le true o) (f.k_le i))
  · exact (Nat.le_of_lt_succ (c.y.1.1 o).isLt).trans
      (Nat.mul_le_mul (v.caps_le false o) (f.k_le i))

lemma target_eq :
    v.target c.t i c.y c.x = M.ex l c.row c.power (∏ e, c.factors e) := by
  simp only [factors,stock,Finset.prod_mul_distrib,Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]
  rw [target,R.val_fiber P.assign,finprod_eq_prod_of_fintype]
  rfl

variable (z : P.Edge → Fin (n * f.k i + 1))

lemma factors_eq (e) :
    v.factor n c.t e i (v.restrict n e false i c.y z)
      (v.restrict n e true i c.x z) = c.factors e := by
  rw [factor,factors,restrict_slab,restrict_slab]
  split
  · rw [restrict_gate,restrict_gate]
  · rfl

lemma matches_idx (sides : Var → Bool) (x : Ix)
    (hx : ∀ o : M.dom, x o = c.slot sides o) :
    P.Match sides x (fun g ↦ (z g).val)
      (fun e ↦ v.pick n sides e i
        (v.restrict n e false i c.y z) (v.restrict n e true i c.x z)) where
  outer o := by
    rw [hx,slot,pick]
    change (if sides o then _ else _) = _
    cases hs : sides o
    · exact v.restrict_outer n _ false i c.y z o rfl
    · exact v.restrict_outer n _ true i c.x z o rfl
  inner g := by
    rw [pick]
    change (if sides g.var then _ else _) = _
    cases hs : sides g.var
    · exact v.restrict_inner n _ false i c.y z g rfl
    · exact v.restrict_inner n _ true i c.x z g rfl

lemma step (h : ∀ e, M.Here (P.time e) l (c.factors e))
    (hd : (P.spool c.factors c.power).totalDegree * P.boost ≤ n * f.k i) :
    (v.dag n).contract (v.node n c.t) i c.y c.x = v.target c.t i c.y c.x := by
  rw [target_eq]
  refine P.contract_ex h c.row_on c.power_on hd
    (fun z e ↦ v.node n c.t e i (v.restrict n e false i c.y z)
      (v.restrict n e true i c.x z)) (fun z ↦ ?_)
  refine ⟨_,_,c.matches_idx n z _ _ c.row_slot,
    c.matches_idx n z _ _ c.power_slot, fun e ↦ ?_⟩
  rw [node,c.factors_eq n z]

end Case

lemma spool_mild :
    Mild s (fun i (c : v.Case i) ↦ P.spool c.factors c.power) := by
  have fac (e) : Mild s (fun i (c : v.Case i) ↦ c.factors e) := by
    unfold Case.factors
    refine Mild.mul (mild_sub (P.tame_stock e) (fun _ _ ↦ ⟨_,_,rfl⟩)) ?_
    split
    · exact mild_sub v.legal.tame (fun _ _ ↦ ⟨_,_,_,_,rfl⟩)
    · exact mild_sub (tame_const 1) (fun _ _ ↦ rfl)
  exact (mild_prod (fun e ↦ ((fac e).chart P e).rename (P.code e))).mul
    (mild_prod (fun o ↦ mild_pow _ (fun i (c : v.Case i) ↦ c.power_le o)))

def Matches : Prop :=
  ∀ t, ∀ᶠ i in s.U, ∀ y x, (v.dag n).contract (v.node n t) i y x = v.target t i y x

lemma exists_matches : ∃ n, v.Matches n := by
  obtain ⟨d,hd⟩ := Tame.degree v.spool_mild
  refine ⟨P.boost * d * f.m, fun t ↦ ?_⟩
  filter_upwards [hd,v.legal.here,f.mul_k] with i hi hh hk y x
  let c : v.Case i := ⟨t,y,x⟩
  refine c.step _ (fun e ↦ ?_) ?_
  · unfold Case.factors
    apply (P.here_stock e i _ _).mul
    split
    · subst e
      rw [v.time]; exact hh _ _ _ _
    · exact Osc.here_one
  · rw [mul_assoc _ f.m,hk,mul_assoc,mul_comm]
    exact Nat.mul_le_mul_left _ (hi _ ⟨c,rfl⟩)

end Venue

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
