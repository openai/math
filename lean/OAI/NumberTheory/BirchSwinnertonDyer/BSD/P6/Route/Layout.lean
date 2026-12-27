module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Zones
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Design

/-!
# Layout of themes for a detector
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
open BSD.P4.Snake


/-- Axes of labels in link layout. -/
def axesOf (X : Finset ℝ) (T : Tri → Theme) : Block → Finset ℝ
  | .pos .x => X
  | .pos (.made (.b i)) => (T i).B
  | .pos (.made (.c i)) => (T i).L
  | .neg i => (T i).A

structure Layout where
  X : Finset ℝ
  T : Tri → Theme
  sep : Pairwise (Function.onFun Disjoint (axesOf X T))

namespace Layout

variable (p : Layout)

abbrev axes := axesOf p.X p.T

/-- Tier in the snake order. -/
def tier : Block → ℕ
  | .pos (.made (.b _)) => 2
  | .neg _ => 1
  | _ => 0

def tierAxes (n : ℕ) (q : Block) : WithBot (Finset ℝ) :=
  if tier q = n then ↑(p.axes q) else ⊥

def zone' (s : Scope) : WithBot (Finset ℝ) :=
  s.sup (p.tierAxes 0) ⊔ s.sup (p.tierAxes 1) ⊔ s.sup (p.tierAxes 2)

/-- Axes of a scope. Defined to give the vocab of Snake links
without needing casts. -/
def zone (s : Scope) : Finset ℝ :=
  (p.zone' s).unbotD ∅

lemma zone_VX : p.zone VX = p.X := rfl

variable (i : Tri)
lemma zone_VB : p.zone (VB i) = (p.T i).B := rfl
lemma zone_VC : p.zone (VC i) = (p.T i).L := rfl
lemma zone_VL : p.zone (VL i) = (p.T i).A := rfl
lemma zone_VBL : p.zone (VBL i) = (p.T i).BA := rfl
lemma zone_VLC : p.zone (VLC i) = (p.T i).AL := rfl
lemma zone_triple : p.zone (triple i) = (p.T i).all := rfl

lemma zone_empty : p.zone ∅ = ∅ := rfl

lemma zone_one (b) : p.zone {b} = p.axes b := by
  rcases b with (_|(_|_))|_ <;> rfl

lemma zone_union (s t) : p.zone (s ∪ t) = p.zone s ∪ p.zone t := by
  have h : p.zone' (s ∪ t) = p.zone' s ⊔ p.zone' t := by
    simp only [zone', Finset.sup_union]
    ac_rfl
  unfold zone
  rw [h]
  cases p.zone' s <;> cases p.zone' t
  · rfl
  · exact (Finset.empty_union _).symm
  · exact (Finset.union_empty _).symm
  · rfl

lemma mem_zone {x s} : x ∈ p.zone s ↔ ∃ b ∈ s, x ∈ p.axes b := by
  induction s using Finset.induction_on with
  | empty => rw [zone_empty]; simp
  | @insert b s _ ih =>
    rw [Finset.insert_eq, zone_union, zone_one, Finset.mem_union, ih, Finset.singleton_union]
    simp


lemma separate {s t : Scope} (h : Disjoint s t) :
    Disjoint (p.zone s) (p.zone t) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,hx⟩ := p.mem_zone.mp hx
  obtain ⟨b,hb,hy⟩ := p.mem_zone.mp hy
  exact Finset.disjoint_left.mp (p.sep (ne_of_mem_of_not_mem ha
    (fun h' => Finset.disjoint_left.mp h h' hb))) hx hy

lemma split {a b c : Scope} (h : Split a b c) :
    SplitZone (p.zone a) (p.zone b) (p.zone c) :=
  ⟨p.separate h.disjoint, by rw [← zone_union,h.union]⟩

lemma mono : Monotone p.zone := fun _ _ h => (p.split (.of_subset h)).sub_left

lemma minus {a c : Scope} (h : a ⊆ c) :
    p.zone (c \ a) = p.zone c \ p.zone a :=
  (p.split (.of_subset h)).sdiff_left.symm

end Layout


namespace Layout

variable {X : Finset ℝ} {T : Tri → Theme}

lemma block_cases (a : Block) : a = .pos .x ∨ ∃ i, a ∈ triple i := by
  rcases a with (_ | (i | i)) | i
  · exact .inl rfl
  all_goals exact .inr ⟨i, by simp [triple,PosLabel.b,PosLabel.c]⟩

lemma axes_subset {i a} (h : a ∈ triple i) :
    axesOf X T a ⊆ (T i).all := by
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact (T i).B_all
  · exact (T i).L_all
  · exact (T i).A_all

lemma within {i a b} (ha : a ∈ triple i) (hb : b ∈ triple i) (h : a ≠ b) :
    Disjoint (axesOf X T a) (axesOf X T b) := by
  simp only [triple, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have t := (T i).trio
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · contradiction
  · exact t.lb.disjoint.symm
  · exact t.ab.disjoint.symm
  · exact t.lb.disjoint
  · contradiction
  · exact t.la.disjoint
  · exact t.ab.disjoint
  · exact t.la.disjoint.symm
  · contradiction


lemma separated
    (dx : ∀ i, Disjoint X (T i).all)
    (dt : Pairwise (fun i j => Disjoint (T i).all (T j).all)) :
    Pairwise (Function.onFun Disjoint (axesOf X T)) := by
  intro a b h
  rcases block_cases a with rfl | ⟨i,ha⟩
  · rcases block_cases b with rfl | ⟨j,hb⟩
    · contradiction
    · exact (dx j).mono_right (axes_subset hb)
  rcases block_cases b with rfl | ⟨j,hb⟩
  · exact (dx i).symm.mono_left (axes_subset ha)
  rcases eq_or_ne i j with rfl|ne
  · exact within ha hb h
  · exact (dt ne).mono (axes_subset ha) (axes_subset hb)

variable (p : Layout)

lemma mem_aux {x} : x ∈ p.zone aux ↔ ∃ i, x ∈ (p.T i).all := by
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := p.mem_zone.mp hx
    rcases block_cases a with rfl | ⟨i,hi⟩
    · simp [aux] at ha
    · exact ⟨i,axes_subset hi hx⟩
  · rintro ⟨i,hx⟩
    exact p.mono (aux_triple i) hx


lemma tri_disjoint {i j : Tri} (ne : i ≠ j) : Disjoint (p.T i).all (p.T j).all := by
  rw [← zone_triple, ← zone_triple]
  apply p.separate
  simp [triple,PosLabel.b,PosLabel.c,ne.symm]

lemma target_disjoint : Disjoint p.X (p.zone aux) :=
  p.separate split_aux.disjoint

lemma either {s : Scope} (h : s ⊆ aux) :
    Disjoint p.X (p.zone s) :=
  p.target_disjoint.mono_right (p.mono h)

lemma patch {α : Type*} (x : ℝ → α) (y : Tri → ℝ → α) :
    ∃ g, Set.EqOn g x p.X ∧ ∀ i, Set.EqOn g (y i) (p.T i).all := by
  classical
  refine ⟨fun t => if h : ∃ i, t ∈ (p.T i).all then y h.choose t else x t,?_,?_⟩
  · intro t ht
    exact _root_.dite_eq_right fun h => Finset.disjoint_left.mp p.target_disjoint ht (p.mem_aux.mpr h)
  · intro i t ht
    have h : ∃ i, t ∈ (p.T i).all := ⟨i,ht⟩
    have e : h.choose = i := by
      by_contra ne
      exact Finset.disjoint_left.mp (p.tri_disjoint ne) h.choose_spec ht
    beta_reduce
    rw [_root_.dite_eq_left h,e]

end Layout


/-- Positive windows designed for transfer. -/
structure Matched (t : Tempo) (K : Finset ℝ) (ℓ bw : ℝ) (k : ℤ) : Prop where
  short : t.τ ≤ ℓ
  firm : t.Firm K bw
  size : k + 2 ≤ K.card

structure Ready (t : Theme) (b ℓ bw : ℝ) (k : ℤ) : Prop where
  width : t.b = b
  joint : Matched t.toTempo t.posLists ℓ bw k
  size : k + 2 ≤ t.B.card

variable {b ℓ bw : ℝ} {k : ℤ} {t : Theme}

lemma Ready.matchedB (h : Ready t b ℓ bw k) : Matched t.toTempo t.B ℓ bw k :=
  ⟨h.joint.short, h.joint.firm.sub t.B_pos, h.size⟩

lemma Ready.matchedC (h : Ready t b ℓ bw k) : Matched t.toTempo t.L ℓ bw k :=
  ⟨h.joint.short, h.joint.firm.sub t.L_pos,
    h.size.trans (by exact_mod_cast t.trio.cardBA.trans t.trio.cardAL)⟩

open Set


private lemma room (f : ℕ → ℝ) (h : StrictMono f) (a n : ℕ) :
    ∃ s : Finset ℝ, s.card = n ∧ ↑s ⊆ Ico (f a) (f (a+n)) ∩ range f := by
  refine ⟨(Finset.Ico a (a+n)).map ⟨f,h.injective⟩, by simp,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact ⟨⟨h.monotone (Finset.mem_Ico.mp hi).1,h (Finset.mem_Ico.mp hi).2⟩,i,rfl⟩

private lemma ready_in (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) (k : ℤ)
    (f : ℕ → ℝ) (h : StrictMono f) (a : ℕ) :
    ∃ t : Theme, Ready t b ℓ bw k ∧
      ↑t.all ⊆ Ico (f a) (f (a+25*(k.toNat+2))) ∩ range f := by
  let n := k.toNat + 2
  obtain ⟨L,cL,uL⟩ := room f h a (3 * (6 * n))
  obtain ⟨A,cA,uA⟩ := room f h (a+3*(6*n)) (6 * n)
  obtain ⟨B,cB,uB⟩ := room f h (a+3*(6*n)+6*n) n
  have q : Trio L A B := {
    la := fun _ _ x y => (uL x).1.2.trans_le (uA y).1.1
    ab := fun _ _ x y => (uA x).1.2.trans_le (uB y).1.1
    longL := by omega
    longA := by omega
    evenA := ⟨3*n,by omega⟩
    neB := Finset.card_pos.mp (by omega) }
  obtain ⟨T,st,f,g⟩ := q.design hb hl bw
  have size : k + 2 ≤ B.card := by omega
  have large := Finset.card_le_card g.theme.B_pos
  refine ⟨g.theme,⟨rfl,⟨st,f,size.trans (by exact_mod_cast large)⟩,size⟩,?_⟩
  rw [Theme.all,Finset.coe_union,Finset.coe_union]
  refine union_subset (union_subset (uL.trans ?_) (uA.trans ?_)) (uB.trans ?_)
  all_goals exact inter_subset_inter (Ico_subset_Ico (h.monotone (by omega)) (h.monotone (by omega))) Subset.rfl


theorem matched_target (X : Finset ℝ) (hl : 0 < ℓ) (bw : ℝ)
    (size : k+2 ≤ X.card) : ∃ T, Matched T X ℓ bw k := by
  obtain ⟨T,s,f,_⟩ := exists_design (n:=0) (fun _ => X) (fun _ => ∅)
    (fun i => i.elim0) (b:=1) (by norm_num) hl bw
  refine ⟨T,s,f.sub ?_,size⟩
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,hx⟩


theorem layout_away (X : Finset ℝ) (hb : 0 < b) (hl : 0 < ℓ)
    (bw : ℝ) (k : ℤ) (f : ℕ → ℝ) (h : StrictMono f)
    (d : Disjoint ↑X (range f)) :
    ∃ p : Layout, p.X = X ∧ (∀ i, Ready (p.T i) b ℓ bw k) ∧
      ↑(p.zone aux) ⊆ range f := by
  choose T hT sub using fun i : Tri =>
    ready_in hb hl bw k f h (i.val * (25*(k.toNat+2)))
  have dx (i) : Disjoint X (T i).all :=
    Finset.disjoint_left.mpr fun _ hx hy => disjoint_left.mp d hx (sub i hy).2
  have ahead {i j : Tri} (hij : i < j) : Ahead (T i).all (T j).all := by
    intro x y hx hy
    refine (sub i hx).1.2.trans_le ((h.monotone ?_).trans (sub j hy).1.1)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hij
  have dt : Pairwise (fun i j => Disjoint (T i).all (T j).all) := by
    intro i j ne
    rcases ne.lt_or_gt with h|h
    · exact (ahead h).disjoint
    · exact (ahead h).disjoint.symm
  let p : Layout := ⟨X,T,Layout.separated dx dt⟩
  refine ⟨p,rfl,hT,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := p.mem_aux.mp hx
  exact (sub i hi).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
