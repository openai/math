module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Mesa
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Sides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Spark

/-!
# Settling a Film build

Paid in energy; pads are themselves paid from spark. Quiet repair is at the pivot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk
open Real (log)

def Desk.choir {X Y : Type} {n : ℕ} (f : X → Y) (x : Fin n → X) (i : Fin n) : Y := f (x i)

namespace Film.Params
variable {O : Type} [CommRing O] (m : Params O)

abbrev Base (X : Type) := Plan.Base m X

/-- Data plus the pads used. -/
abbrev Label (L : Type) (r : Finset Plan.Key) :=
  L × ((k : r) → Plan.Pad m k)

variable {X L : Type}

def read (r) (x : L → X) (l : m.Label L r) : m.Base X :=
  (x l.1,fun k => if h : k ∈ r then l.2 ⟨k,h⟩ else Classical.arbitrary _)


abbrev Bank (r : Finset Plan.Key) := (k : r) → Plan.Pad m k

lemma credit (r : Finset Plan.Key) :
    log (Nat.card (m.Bank r)) = Plan.credit m r := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_pi,Nat.cast_prod,Real.log_prod]
  · rw [Plan.credit, ← Finset.sum_attach r]
    refine Finset.sum_congr ?_ (fun i _ => Plan.log_tile m.box i.val.1)
    ext; simp
  · intro i _
    exact_mod_cast Fintype.card_ne_zero

lemma read_pad (r) (x : L → X) (k : ↥(r : Finset Plan.Key)) (l : m.Label L r) :
    Plan.pad (P := m) k.val (m.read r x l) =
      (l.2 k).val - m.box.repeatDigit k.val.1 := by
  simp [read, Plan.pad, k.property]

lemma code_bank (r) (x : L → X) :
    info (@Prod.snd L (m.Bank r)) ≤ ⨆ k : r, info (Plan.pad (P := m) k.val ∘ m.read r x) := by
  apply (info_le_iSup ..).mpr
  intro i j h
  funext k
  have e : Plan.pad (P := m) k.val (m.read r x i) =
      Plan.pad k.val (m.read r x j) := h k
  rw [m.read_pad,m.read_pad] at e
  exact Subtype.ext (sub_left_inj.mp e)

lemma code_read (r) (x : L → X) :
    info (m.read r x) = expanded (info x) (m.Bank r) := by
  apply le_antisymm
  · apply (info_le_sup ..).mpr
    intro i j h k
    change x i.1 = x j.1 at h
    change i.2 = j.2 at k
    simp [read,h,k]
  · exact sup_le (info_map_le _ Prod.fst)
      ((m.code_bank r x).trans (iSup_le fun _ => info_map_le ..))

section
variable {n : ℕ} (r : Finset Plan.Key) (x : L → Fin n → X)

def bundle (l : L × (Fin n → m.Bank r)) (i) :=
  m.read r (col x i) (l.1,l.2 i)

lemma code_cell (i) :
    info (col (m.bundle r x) i) = info (col (x ∘ Prod.fst) i) ⊔ info (col Prod.snd i) := by
  change (info (m.read r (col x i))).pull (fun l : L × (Fin n → m.Bank r) => (l.1,l.2 i)) = _
  rw [m.code_read,expanded, Code.pull_sup]
  rfl

lemma cell_pads (i) :
    info (col Prod.snd i) ≤ ⨆ k : r, info (Plan.pad k.val ∘ col (m.bundle r x) i) := by
  have h := Code.pull_mono (m.code_bank r (col x i))
    (fun l : L × (Fin n → m.Bank r) => (l.1,l.2 i))
  rw [Code.pull_iSup] at h
  exact h

lemma code_bundle :
    info (m.bundle r x) = expanded (info x) (Fin n → m.Bank r) := by
  rw [info_col (m.bundle r x)]
  simp only [code_cell,iSup_sup_eq,← info_col]
  rfl

end

private lemma maps {I X Y : Type} [Fintype I] (f : X → Y) (l : I → Multiset X) :
    (∑ i, l i).map f = ∑ i, (l i).map f :=
  map_sum ({ toFun := Multiset.map f, map_zero' := rfl, map_add' := by simp } : _ →+ _) _ _

variable [VerticalSystem] {V : Venue}

def order (M : ℝ) (aisle : Chart → Apt V.N) (z : L → m.Base X) (s : Plan.Side m X) : Desk.Side V L where
  a := aisle s.cut.chart
  edge := s.cut.edge M
  y := info (s.x ∘ z)
  cost := s.fee M
  bound := by
    let f : L → m.box.Letter (2*s.radius+1) := fun l =>
      ⟨s.x (z l) + m.box.repeatDigit s.radius, (Frame.small_translate _).mp
        (by rw [add_sub_cancel_right]; exact s.bound _)⟩
    refine ⟨_,inferInstance,inferInstance,f,Setoid.ext (fun i j => ?_),?_⟩
    · change s.x (z i) = s.x (z j) ↔ f i = f j
      rw [Subtype.ext_iff]
      simp [f]
    · rw [Nat.card_eq_fintype_card,Plan.log_tile]
      exact le_rfl

end Film.Params

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

namespace Mesa
variable (m : Mesa)

abbrev Base (X : Type) := Plan.Base m.params X

variable {X L : Type} [VerticalSystem] {V : Venue}
variable [Finite L] [Nonempty L] [SaveAPI]

/-- The postcondition at every later state. -/
def Effect (post : Test m.params (m.Base X) → Prop → Prop)
    (s : Raster V L) (z : L → m.Base X) : Prop :=
  ∀ u ≥ s, ∀ w, ∃ t Q, m.Shows w u z t ∧ post t Q ∧
    (w.p = m.q → Q → w.Quiet u m.o (info (Prod.fst ∘ z)) → w.Quiet u m.o (info z))

lemma run {Y : Type} {cost c : ℝ} {ok : Y → Prop}
    {post : Y → Test m.params (m.Base X) → Prop → Prop}
    (h : Build (Plan.machine m.params X m.hm) cost ok post) (look : m.Look V)
    {T : Teller V} {A : Stack V L} {d} {n : ℕ} {x : L → Fin n → X}
    (p : Till T A ⟨d,m.o⟩ (info x) c) :
    ∃ y, ok y ∧ ∃ (N : Type) (_ : Finite N) (_ : Nonempty N)
      (B : Stack V N) (g : Clock) (j : N → L) (z : N → Fin n → m.Base X),
      choir Prod.fst ∘ z = x ∘ j ∧ Till T B ⟨g,m.o⟩ (info z) c ∧
      Keeps (focus A d) (focus B g) j (info x) ∧
      energy A ⟨d,m.o⟩ (info x) ≤ energy B ⟨g,m.o⟩ (info z) + n * cost * m.C.arch ∧
      (∀ v ≤ info x, energy B ⟨g,m.o⟩ (v.pull j) ≤ energy A ⟨d,m.o⟩ v) ∧
      ∀ i, m.Effect (post y) (focus B g) (col z i) := by
  obtain ⟨y,hy,r,l,fee,f⟩ := Plan.build h
  obtain ⟨R,v,k,e,a⟩ := p.expand (Fin n → m.params.Bank r)
  rw [← m.params.code_bundle] at v e
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,m.params.credit] at e
  let z := m.params.bundle r x
  obtain ⟨B,g,t,w,b,sides⟩ := Side.batch (∑ i, l.map (m.params.order m.M V.aisle (col z i))) (by
    intro i hi
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hi
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hi
    exact (info_map_le ..).trans (col_le _ i)) v
  have le : (info x).pull Prod.fst ≤ info z := info_map_le z (choir Prod.fst)
  refine ⟨y,hy,_,inferInstance,inferInstance,B,g,Prod.fst,z,rfl,t,
    (Keeps.along (k.2 d)).comp (w.keeps.mono le),?_,?_,?_⟩
  · rw [e,Params.maps, Multiset.sum_sum] at b
    simp only [Multiset.map_map] at b
    change _ - energy B ⟨g,m.o⟩ (info z) ≤ ∑ _ : Fin n, (l.map (Plan.Side.fee m.M)).sum at b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at b
    unfold C
    linarith [mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α := ℝ) n)]
  · intro _ h
    exact (w.down ((Code.pull_mono h Prod.fst).trans le)).trans_eq (a _)
  intro lane u hu i
  have back : i.Face u V.ap (-m.o.axis) (info z) := by
    rw [← Pole.rev_axis]
    exact (t.back i).more (i.free hu)
  obtain ⟨e,showing⟩ := look (back.mono (col_le _ lane))
  obtain ⟨Q,h,q⟩ := f e fun s hs => (showing.facet ..).mpr
    ((sides _ (Multiset.mem_sum.mpr ⟨lane,Finset.mem_univ _, Multiset.mem_map.mpr ⟨s,hs,rfl⟩⟩) i).more (i.free hu))

  refine ⟨e,Q,showing,h,fun hp hq hx => ?_⟩
  unfold z
  rw [m.params.code_cell]
  refine hx.sup (View.Quiet.mono (View.Quiet.iSup ?_) (m.params.cell_pads r x lane))
  intro k
  exact (showing.quiet _).mp (q hq _ k.property) hp

end Mesa

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
