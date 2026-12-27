module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam

/-!
# Inserting a fresh leaf

Geometry of a direct supercritical insertion (a "burst").
Scaling to physical stars, behavior of mass and gap.
Family budgets for the ensuing removal map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open P3.Stars P4 SharedCat BSD.Bound

namespace Docking

variable (k : Docking) {A B : Aster ℝ Unit} {x : ℝ}

lemma spoke_congr (hr : A.root = B.root) (hw : A.wind x = B.wind x) :
    k.spoke A x = k.spoke B x := by
  ext; rw [spoke_apply,spoke_apply,hr,hw]

lemma mass (A : Aster ℝ Unit) (x) :
    (k.spoke A x).mass = k.scale x * (A.wind x ()).mass := by
  rw [show k.spoke A x = (fun _ => (k.physical A).wind x ()) from rfl,Spoke.mass_const]
  simp only [physical_wind,MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add_right_eq_self,scale_eq]; rfl

/-- Direct branch for removal, using the open place 3. -/
abbrev branch (B : Aster ℝ Unit) (x : ℝ) : Branch :=
  ⟨x,B.root,k.spoke B x,.three⟩

lemma branch_congr (hr : A.root = B.root) (hw : A.wind x = B.wind x) :
    k.branch A x = k.branch B x := by
  unfold branch
  rw [hr,k.spoke_congr hr hw]

end Docking

namespace Epoch

variable {I : Type} {s : Finset ℝ} {A B : Aster ℝ Unit} {x : ℝ}
variable (e : Epoch)

def gap (e : Epoch) (B : Aster ℝ Unit) (x : ℝ) : ℝ :=
  (B.wind x ()).mass - e.R.b

/-- Branch cost, in nominal units. -/
def key (k : Docking) (B : Aster ℝ Unit) (x : ℝ) : ℝ :=
  (k.spoke B x).lock (k.scale x * e.gap B x) .three (k.scale x * e.R.b) / k.scale B.root

lemma key_nonneg (k : Docking) (B x) : 0 ≤ e.key k B x :=
  div_nonneg (Spoke.lock_nonneg _ _ _ (mul_nonneg (k.scale_pos _).le e.R.b_pos.le)) (k.scale_pos _).le

lemma key_none (B x) :
    e.key none B x = (Docking.spoke none B x).lock (e.gap B x) .three e.R.b := by
  simp [key]

lemma key_plate (p : Motion.Place) (B x) :
    e.key (Docking.plate p) B x = e.key none B x := by
  rw [key_none,key]
  simp only [Docking.scale_plate]
  rw [(Docking.zoom_plate p B x).lock,mul_div_cancel_left₀ _ p.len_pos.ne']

structure Burst (e : Epoch) (A B : Aster ℝ Unit) (x : ℝ) : Prop where
  root : A.root = B.root
  fresh : x ∉ A.face
  face : B.face = insert x A.face
  wind (i : ℝ) : A.Leaf i → B.wind i = A.wind i
  pos : 0 < e.gap B x

lemma branch_gap (k : Docking) (q : ℝ) (B : Aster ℝ Unit) (hx : x ∈ s) :
    (k.branch B x).gap (e.ribbon s k q B) = k.scale x * e.gap B x := by
  change (k.spoke B x).mass - (e.ribbon s k q B).width x = _
  rw [k.mass,width_ribbon _ _ _ _ _ hx,gap,mul_sub]

namespace Burst
variable {e}

lemma leaf (h : e.Burst A B x) : B.Leaf x := by
  refine ⟨by simp [h.face],?_⟩
  rw [← h.root]
  exact fun a => h.fresh (a.symm ▸ A.root_mem)

lemma le (h : e.Burst A B x) : A ≤ B :=
  Aster.le_root (by rw [h.face]; exact Finset.subset_insert ..) h.root
    (fun i hi => (h.wind i hi).le)

lemma applies {B : Short s} (h : e.Burst A B x) (k : Docking) (q : ℝ) :
    (k.branch B x).Applies (e.ribbon s k q B) (e.ribbon s k q A) where
  fresh := h.fresh
  face := h.face
  root := h.root.symm
  spoke i hi := k.spoke_congr h.root.symm (h.wind i hi)
  hook_mem := show B.val.root ∈ A.face from h.root ▸ A.root_mem
  atCenter _ := le_rfl
  atLeaf ne := (ne h.root.symm).elim
  valid := k.spoke_valid ..
  width := by
    apply sub_pos.mp
    change 0 < (k.branch B x).gap (e.ribbon s k q B)
    exact (e.branch_gap k q B (B.face_subset h.leaf.1)).symm ▸
      mul_pos (k.scale_pos _) h.pos
  coeff := by simp [h.root]
  base := rfl

lemma cost {B : Short s} (h : e.Burst A B x) (k : Docking) (q : ℝ) :
    (k.branch B x).cost (e.ribbon s k q B) (e.ribbon s k q A) =
      e.key k B x * k.scale B.val.root := by
  have hx := B.face_subset h.leaf.1
  rw [key,div_mul_cancel₀ _ (k.scale_pos _).ne',Branch.cost,ite_eq_left
    (show (k.branch B x).hook = (e.ribbon s k q A).star.root from h.root.symm),
    Branch.lock, e.branch_gap k q B hx, Branch.pin, abs_of_pos (e.width_ribbon_pos ..)]
  exact congrArg _ (e.width_ribbon s k q A hx)

end Burst

/-- Family budget for a direct removal. -/
structure Full (e : Epoch) (b : Bgt I) (k : I → Docking)
    {s : Finset ℝ} (A B : I → Short s) (x : I → ℝ) : Prop where
  burst (i : I) : e.Burst (A i) (B i) (x i)
  inv : ExpLin b.u (fun i => (e.gap (B i) (x i))⁻¹)
  cost : ∃ c, 0 < c ∧ ∀ i, e.key (k i) (B i) (x i) ≤ c * b.rate i

variable {e} {b : Bgt I} {k : I → Docking}

namespace Full
variable {A B : I → Short s} {x : I → ℝ}

lemma le (h : e.Full b k A B x) : A ≤ B := fun i => (h.burst i).le

lemma root (h : e.Full b k A B x) (i : I) : (A i).val.root = (B i).val.root :=
  (h.burst i).root

lemma reindex (h : e.Full b k A B x) {J : Type} {c : Bgt J} {p : J → I}
    (hp : b.Change c p) :
    e.Full c (fun j => k (p j)) (fun j => A (p j)) (fun j => B (p j)) (fun j => x (p j)) where
  burst j := h.burst _
  inv := (h.inv.comp p).mono hp.param
  cost := by
    obtain ⟨C,hC,u⟩ := h.cost
    obtain ⟨K,hK,v⟩ := hp.rate
    refine ⟨_,mul_pos hC hK,fun j => (u _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (v j) hC.le

lemma ctrl (h : e.Full b k A B x) {q} (hB : e.Good b k q B) :
    Branch.Ctrl b.u (fun i => (k i).branch (B i) (x i))
      (fun i => e.ribbon s (k i) (q i) (B i)) where
  edge := hB.geo.spoke (fun i => (Ribbon.mem_leaves _).mpr (h.burst i).leaf)
  place := .const b.u (Place.three.size)
  inverse := by
    have hx (i) : x i ∈ s := (B i).face_subset (h.burst i).leaf.1
    refine ((hB.layout.inv_scale hx).mul h.inv).congr fun i => ?_
    rw [e.branch_gap _ _ _ (hx i),mul_inv]

end Full

lemma Burst.full {A B : Short s} (h : e.Burst A B x) (hk : b.Orb k) :
    e.Full b k (fun _ => A) (fun _ => B) (fun _ => x) where
  burst _ := h
  inv := .const ..
  cost := by
    obtain ⟨C,f⟩ : ∃ C, ∀ i, e.key (k i) B x = C := by
      rcases hk with (⟨_,rfl⟩|⟨_,_,rfl⟩)
      · exact ⟨_,fun _ => rfl⟩
      · exact ⟨_,fun _ => e.key_plate ..⟩
    have hc := zero_lt_one.trans_le (le_max_left 1 C)
    exact ⟨_,hc,fun i => (f i).le.trans ((le_max_right ..).trans
      (le_mul_of_one_le_right hc.le (b.one_le_rate i)))⟩

variable {J : Finset ℝ}

/-- Star of a corner of the insertion diagram. -/
abbrev bud (E : Insertion (short s) J) (t : Subsets J) : Short s :=
  E.stars.obj t

section
variable (E : Insertion (short s) J) {r t : Subsets J}

lemma bud_mono (le : r ≤ t) : bud E r ≤ bud E t :=
  E.base.put_mono E.w _ le (E.disjoint.mono_right t.property)

lemma bud_face (t : Subsets J) : (bud E t).val.face = E.base.face ∪ t.val :=
  E.base.put_face _ _

lemma bud_wind (m : x ∈ t.val) : (bud E t).val.wind x = E.w x :=
  (E.base.put_wind ..).trans (ite_eq_left m)

lemma bud_gap (e : Epoch) (m : x ∈ t.val) :
    e.gap (bud E t) x = (E.w x ()).mass - e.R.b := by rw [gap,bud_wind E m]

lemma bud_burst (d : AddsFr x r t) (hp : e.R.b < (E.w x ()).mass) :
    e.Burst (bud E r) (bud E t) x := by
  have hx : x ∉ (bud E r).val.face := by
    rw [bud_face,Finset.mem_union]
    exact not_or.mpr ⟨Finset.disjoint_right.mp E.disjoint d.mem_base,d.notMem⟩
  refine ⟨rfl,hx,?_,fun i hi => ?_,?_⟩
  · rw [bud_face,bud_face,← d.insert_eq]
    ext; simp only [Finset.mem_union,Finset.mem_insert]; tauto
  · have n : i ≠ x := fun p => hx (p ▸ hi.1)
    exact (E.base.put_wind ..).trans ((if_congr
      (d.mem_iff.trans (or_iff_right n)) rfl rfl).trans (E.base.put_wind ..).symm)
  · rw [bud_gap _ _ d.mem]
    exact sub_pos.mpr hp

end

/-- Good family of insertions, with removal costs. -/
structure Ripe (e : Epoch) (b : Bgt I) (k : I → Docking) (q : I → ℝ)
    {s J : Finset ℝ} (E : I → Insertion (short s) J) : Prop where
  good (t : Subsets J) : e.Good b k q (fun i => bud (E i) t)
  full {x : ℝ} {r t : Subsets J} (d : AddsFr x r t) :
    e.Full b k (fun i => bud (E i) r) (fun i => bud (E i) t) (fun _ => x)

lemma Ripe.reindex {q} {E : I → Insertion (short s) J} (h : e.Ripe b k q E)
    {K : Type} {c : Bgt K} {p : K → I} (hp : b.Change c p) :
    e.Ripe c (fun j => k (p j)) (fun j => q (p j)) (fun j => E (p j)) where
  good _ := (h.good _).reindex hp
  full d := (h.full d).reindex hp

/-- Strict mass condition (no quantitative control). -/
def Sweet (e : Epoch) (E : Insertion (short s) J) : Prop :=
  ∀ x ∈ J, e.R.b < (E.w x ()).mass

lemma sweet_of_large {E : Insertion (short s) J} {ℓ}
    (h : E.Large ℓ (fun _ => e.R.b)) : e.Sweet E := by
  intro x m
  obtain ⟨⟨-,r,⟨-,hr⟩,k⟩,-⟩ := h x m
  exact hr.trans_le ((E.w x ()).area_le_mass r.lt.le (k ()))

lemma Sweet.ripe {E : Insertion (short s) J} (h : e.Sweet E) (hk : b.Orb k) (q : ℝ) :
    e.Ripe b k (fun _ => q) (fun _ => E) where
  good _ := hk.good ..
  full d := (bud_burst E d (h _ d.mem_base)).full hk

end Epoch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
