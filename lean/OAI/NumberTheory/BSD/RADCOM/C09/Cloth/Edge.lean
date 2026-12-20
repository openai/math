module

public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Fabric
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Ready
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}


namespace Cloth
variable (c : L.Cloth ι)

@[simp] theorem slot_width (i) : (c.slot i).width = max (c.width i) 0 := rfl
@[simp] theorem slot_ρ (i) : (c.slot i).ρ = 1 := rfl

section
variable [L.Ready]

theorem basic (i) : (c.slot i).Basic := Ready.basic ..

theorem algebra (i j) : (c.slot i).DiagAlgebra (c.slot j) := Ready.algebra ..

theorem diag_le (i j P) :
    (c.slot i).diag (c.slot j) P ≤ (c.fiber i * c.fiber j).full := by
  simpa only [W.η.ob_mulT] using (c.algebra i j).diag_le P

theorem diag_swap {i j} (h : i ≠ j) (P) :
    (c.slot i).diag (c.slot j) P = (c.slot j).diag (c.slot i) P.rev := by
  rw [← (c.algebra i j).swap, (c.aparte h).swap, Ob.map_id]
  exact (inf_eq_left.mpr (c.diag_le i j P)).symm

variable [Finite ι]

theorem edge_le {i j} (h : i ≠ j) (P) : c.edge i j P ≤ c.full := by
  rw [edge, c.full_peel_pair h]
  exact mul_le_mul' (by simpa only [full_mul] using c.diag_le i j P) le_rfl

theorem edge_zero {i j} (h : i ≠ j) : c.edge i j 0 = c.full := by
  rw [edge, (c.algebra i j).diag_zero, c.full_peel_pair h, W.η.ob_mulT, full_mul]

theorem edge_swap {i j} (h : i ≠ j) (P) : c.edge i j P = c.edge j i P.rev := by
  rw [edge, c.diag_swap h, edge, full, c.obj_two_symm]; rfl

theorem edge_flip (E : Edges ι (Profile G)) {i j} (h : i ≠ j) :
    c.edge i j (E i j) = c.edge j i (E j i) := by
  rw [c.edge_swap h, ← E.flip i j]; rfl

end

variable [Finite ι] [Finite J] [Finite K]

theorem edge_split (d : Divides f g) (i j P) :
    c.edge (f i) (f j) P = (c.pull f).edge i j P * (c.pull g).full := by
  rw [edge, full, c.obj_two_split d, W.η.ob_mulT, full_mul, ← mul_assoc]; rfl

theorem edge_peel {i} (d : Removes i f) (j P) :
    c.edge i (f j) P =
      (c.slot i).diag ((c.pull f).slot j) P * ((c.pull f).erase j).full := by
  rw [edge, c.full_two_rest d, slot_pull]

variable [W.Metric] {X : W.G.Cut}

theorem edge_antitone (i j) : Antitone (c.edge i j) :=
  fun _ _ h => mul_le_mul' ((c.slot i).diag_antitone (c.slot j) h) le_rfl

theorem le_sec {E} : X ≤ c.sec E ↔ X ≤ c.full ∧
    ∀ i j, i ≠ j → X ≤ c.edge i j (E i j) := by
  rw [sec, le_meets_iff]
  exact and_congr_right fun _ => ⟨fun h i j e => h ⟨⟨i,j⟩,e⟩, fun h ij => h _ _ ij.2⟩

theorem sec_le (E) : c.sec E ≤ c.full :=
  (c.le_sec.mp le_rfl).1

theorem sec_le_edge (E) {i j} (h : i ≠ j) : c.sec E ≤ c.edge i j (E i j) :=
  (c.le_sec.mp le_rfl).2 i j h

theorem sec_anti {E F : Edges ι (Profile G)} (h : ∀ i j, E i j ≤ F i j) :
    c.sec F ≤ c.sec E :=
  c.le_sec.mpr ⟨c.sec_le _,fun i j ij => (c.sec_le_edge _ ij).trans
    (c.edge_antitone i j (h _ _))⟩

theorem sec_single [Subsingleton ι] (E) : c.sec E = c.full :=
  le_antisymm (c.sec_le _) <| c.le_sec.mpr
    ⟨le_rfl,fun i j ij => (ij (Subsingleton.elim i j)).elim⟩

variable [L.Ready]

@[simp] theorem sec_zero : c.sec 0 = c.full :=
  le_antisymm (c.sec_le _) <| c.le_sec.mpr ⟨le_rfl,fun _ _ ij => (c.edge_zero ij).ge⟩

/-- Internal edges in a subblock cut out that block's section as cylinder. -/
theorem le_sec_block (d : Divides f g) (E : Edges ι (Profile G)) :
    X ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).full ↔ X ≤ c.full ∧
    ∀ i j, i ≠ j → X ≤ c.edge (f i) (f j) (E (f i) (f j)) := by
  rw [sec, meets_mul_cut (X := (c.pull f).baseOb) (Y := (c.pull g).baseOb)
      (by exact le_rfl) (fun ij => (c.pull f).edge_le ij.2 _) (by exact le_rfl),
    ← c.full_split d, le_meets_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i j ij
    rw [c.edge_split d]
    exact h ⟨⟨i,j⟩,ij⟩
  · rintro h ⟨⟨i,j⟩,ij⟩
    specialize h i j ij
    rw [c.edge_split d] at h
    exact h

theorem sec_le_block (d : Divides f g) (E) :
    c.sec E ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).full :=
  (c.le_sec_block d E).mpr ⟨c.sec_le _, fun _ _ h => c.sec_le_edge E (f.injective.ne h)⟩

theorem sec_le_split (d : Divides f g) (E) :
    c.sec E ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g) := by
  rw [← exchange ((c.pull f).sec_le _) ((c.pull g).sec_le _)]
  refine le_inf (c.sec_le_block d E) ?_
  have comm := (c.aparte_pull d.disj).commute_cut le_rfl ((c.pull g).sec_le (E.submatrix g))
  rw [comm.eq]
  exact c.sec_le_block d.symm E

/-- Split estimate plus the remaining incidence constraints. -/
theorem le_sec_split (d : Divides f g) (E) : X ≤ c.sec E ↔
    X ≤ (c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g) ∧
    ∀ i j, X ≤ c.edge (f i) (g j) (E (f i) (g j)) := by
  refine ⟨fun h => ⟨h.trans (c.sec_le_split d E), fun i j =>
    h.trans (c.sec_le_edge _ (d.disj i j))⟩,?_⟩
  rintro ⟨hm,h⟩
  have hf := (c.le_sec_block d E).mp (hm.trans (mul_le_mul' le_rfl ((c.pull g).sec_le _)))
  rw [((c.aparte_pull d.disj).commute_cut ((c.pull f).sec_le _) ((c.pull g).sec_le _)).eq] at hm
  have hg := (c.le_sec_block d.symm E).mp (hm.trans (mul_le_mul' le_rfl ((c.pull f).sec_le _)))
  refine c.le_sec.mpr ⟨hf.1, fun i j ij => ?_⟩
  rcases d.cover i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases d.cover j with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact hf.2 i j (ne_of_apply_ne _ ij)
  · exact h i j
  · rw [c.edge_flip E ij]; exact h j i
  · exact hg.2 i j (ne_of_apply_ne _ ij)

theorem sec_split (d : Divides f g) {E : Edges ι (Profile G)}
    (h : ∀ i j, E (f i) (g j) = 0) :
    c.sec E = (c.pull f).sec (E.submatrix f) * (c.pull g).sec (E.submatrix g) := by
  refine le_antisymm (c.sec_le_split d E) <| (c.le_sec_split d E).mpr ⟨le_rfl,fun i j => ?_⟩
  rw [h, c.edge_zero (d.disj i j), c.full_split d]
  exact mul_le_mul' ((c.pull f).sec_le _) ((c.pull g).sec_le _)

theorem sec_reindex (h : Function.Surjective f) (E) :
    c.sec E = (c.pull f).sec (E.submatrix f) := by
  have : IsEmpty {i // i ∉ Set.range f} := ⟨fun i => i.2 (h i)⟩
  rw [c.sec_split (dividesCompl f) (fun _ i => isEmptyElim i), sec_single (c := c.pull (.subtype _)),
    full_empty, mul_one]

theorem le_sec_peel {i} (d : Removes i f) (E) : X ≤ c.sec E ↔
    X ≤ (c.fiber i).full * (c.pull f).sec (E.submatrix f) ∧
    ∀ j, X ≤ c.edge i (f j) (E i (f j)) := by
  rw [c.le_sec_split d.divides.symm, (c.pull (spot i)).sec_single, (c.pull (spot i)).full_single ()]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem sec_le_peel {i} (d : Removes i f) (E) :
    c.sec E ≤ (c.fiber i).full * (c.pull f).sec (E.submatrix f) :=
  ((c.le_sec_peel d E).mp le_rfl).1

theorem tendsto_sec {E : ℕ → Edges ι (Profile G)} {F : Edges ι (Profile G)}
    (h : ∀ n i j, (E n i j).Lsc) (hm : ∀ i j, Monotone (fun n => E n i j))
    (hl : ∀ i j z, Tendsto (fun n => E n i j z) atTop (𝓝 (F i j z))) :
    Tendsto (fun n => c.sec (E n)) atTop (𝓝 (c.sec F)) := by
  refine tendsto_const_nhds.meets ?_
  rintro ⟨⟨i,j⟩,_⟩
  exact ((c.algebra i j).tendsto (fun n => h n _ _) (hm i j) (hl i j)).mul tendsto_const_nhds

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
