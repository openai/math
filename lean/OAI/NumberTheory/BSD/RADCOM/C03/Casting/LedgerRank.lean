module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
public import OAI.NumberTheory.ShaFiniteness.Flags.Product

/-!
# Ledger topology

The rank lattice is metrically complete and reference degrees are full
and densely defined. Transfer from the finite weighted product of
indicator objects on live grades.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ledger
open OAI.NumberTheory.ShaFiniteness Filter Topology

def weight (X : Shape c) (a : X.live) : {r : ℝ // 0 < r} :=
  have : Nonempty (X.Slot a) := X.live_slot a
  ⟨c.g.weight a * Fintype.card (X.Slot a), mul_pos (c.g.weight_pos _) (Nat.cast_pos.mpr Fintype.card_pos)⟩

def register (X : Shape c) (a : X.live) : c.S.F :=
  c.S.F.copy (tray _ (X.live_slot a)) ▣ c.g.R a

def row (x : Ledger X) (a : X.live) : c.S.X (register X a) :=
  (x a).tile.row (X.live_slot a)

lemma row_order {x y : Ledger X} :
    x ≤ y ↔ ∀ a, row x a ≤ row y a :=
  ⟨fun h a => h a _, fun h a i => h ⟨a,(X.mem_live a).mpr i⟩⟩

variable [RecognitionAPI.{1}]

abbrev L (X : Shape c) (a : X.live) := Obj (c.S.X (register X a))

abbrev Model (X : Shape c) := WProd (L X) (weight X)

def repr (x : Ledger X) : Model X :=
  WProd.mk fun a => cut (row x a) 1

variable [CutAPI.{1}]

lemma ind_repr (x : Ledger X) (a) :
    ind (repr x a) = row x a :=
  ind_cut_one ((x a).ind _)

lemma repr_order {x y : Ledger X} :
    repr x ≤ repr y ↔ x ≤ y := by
  rw [WProd.le_iff,row_order]
  exact forall_congr' fun _ => by rw [← ind_le_ind_iff,ind_repr,ind_repr]

lemma repr_surjective : Function.Surjective (repr (X := X)) := by
  classical
  intro u
  let f (a : X.live) : Chip c.S (c.g.R a) (X.Slot a) :=
    Chip.ofRow (X.live_slot a) (ind (u a)) (isInd_ind _)
  let x : Ledger X := mk fun a =>
    if h : a ∈ X.live then f ⟨a,h⟩ else ⊥
  refine ⟨x,WProd.ext fun a => ?_⟩
  have e : row x a = ind (u a) := by
    dsimp only [row,x,mk]
    rw [dite_eq_left a.2]
    rfl
  change cut (row x a) 1 = _
  rw [e,cut_ind_of_mem _ zero_lt_one le_rfl]

def iso (X : Shape c) : Ledger X ≃o Model X where
  toEquiv := Equiv.ofBijective repr ⟨fun _ _ e =>
    le_antisymm (repr_order.mp e.le) (repr_order.mp e.ge),repr_surjective⟩
  map_rel_iff' := repr_order

lemma iso_len (x : Ledger X) : len (iso X x) = len x := by
  rw [WProd.len_eq,(tally_len x).live X (fun _ _ => Chip.mass_empty _)]
  apply Finset.sum_congr rfl
  intro i _
  change (c.g.weight i * _) * len (repr x i) = _
  rw [mul_assoc,← len_ind,ind_repr,Chip.mass_eq _ (X.live_slot i)]
  rfl

section
local instance strictLedger : Strict (Ledger X) where
  strictMono_len x y h := by
    rw [← iso_len,← iso_len]
    exact strictMono_len ((iso X).lt_iff_lt.mpr h)

local instance metric : MetricSpace (Ledger X) := rankMetric _

lemma isometry : Isometry (iso X) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist _ _ = d1 x y
  rw [dist_eq_d1,d1_eq_sub,d1_eq_sub,← (iso X).map_sup,← (iso X).map_inf,iso_len,iso_len]

local instance : CompleteSpace (Ledger X) :=
  (completeSpace_congr (e := (iso X).toEquiv) isometry.isUniformEmbedding).mpr inferInstance

instance : RankLat (Ledger X) :=
  RankLat.of _ len_bot fun _ _ => rfl
end

def eval (i : X.live) (x : Ledger X) : L X i := iso X x i

def refs (p : Palette X) (i : X.live) : c.S.Ref (register X i) :=
  (p i).ref (X.live_slot i)

def subdegree (p : Palette X) (i : X.live) : Deg (Ledger X) ℝ :=
  (weight X i).val • (c.S.D (refs p i)).comap (eval i)

lemma subdegree_good (p : Palette X) (i : X.live) :
    (subdegree p i).Good := by
  have v : c.S.Valid (refs p i) := (p i).valid _
  unfold subdegree
  apply Deg.Good.smul _ (weight X i).property
  apply (c.S.full_D v).toGood.comap
  · rw [eval,(iso X).map_bot,WProd.bot_apply]
  · intro x y
    unfold eval
    rw [(iso X).map_sup,WProd.sup_apply]
  · intro x y
    unfold eval
    rw [(iso X).map_inf,WProd.inf_apply]
  · exact (WProd.uniformContinuous_apply i).continuous.comp isometry.continuous

lemma reg_repr (p : Palette X) (x : Ledger X) :
    x.Reg ↔ ∀ i : X.live, (c.S.D (refs p i)).Reg (repr x i) := by
  simp only [c.S.D_reg,ind_repr]
  exact ⟨fun h i => h i _,fun h a k => h ⟨a,(X.mem_live a).mpr k⟩⟩

lemma D_eq (p : Palette X) : D p = ∑ i, subdegree p i := by
  ext x
  · simp only [Deg.reg_sum,Finset.mem_univ,true_implies]
    exact reg_repr p x
  · rw [Deg.deg_sum]
    change deg p x = _
    rw [(tally_deg p x).live X (fun _ _ => Chip.deg_empty ..)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Chip.deg_eq _ _ (X.live_slot i),← mul_assoc]
    change _ = _ * (c.S.D (refs p i)).deg (repr x i)
    rw [c.S.D_deg,ind_repr]
    rfl

lemma full (p : Palette X) : (D p).Full := by
  apply Deg.Good.full _ reg_top
  rw [D_eq]
  exact Deg.Good.sum fun i _ => subdegree_good p i

lemma dense : Dense {x : Ledger X | x.Reg} := by
  intro x
  choose u hu tu using fun i : X.live => mem_closure_iff_seq_limit.mp
    (c.S.dense_D c.trimmed (refs 0 i) (iso X x i))
  choose y e using fun n => (iso X).surjective (WProd.mk fun i => u i n)
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨y,fun n => (reg_repr 0 _).mpr (fun i => ?_),?_⟩
  · change (c.S.D (refs 0 i)).Reg (iso X (y n) i)
    rw [e]
    exact hu i n
  apply isometry.tendsto_nhds_iff.mpr
  rw [WProd.tendsto_iff]
  simp only [Function.comp_apply,e,WProd.mk_apply]
  exact tu

end Ledger
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
