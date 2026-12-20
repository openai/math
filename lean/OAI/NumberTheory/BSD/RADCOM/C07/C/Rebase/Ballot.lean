module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Ops
public import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Knit
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic

/-!
# Voting to rebase one axis of a vertical pen

Input: vertical marker, masks, and a recipe with integral masks ("buckets").
Restricting to unary slices gives voters.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}

/-- Input to the single-axis rebase. -/
structure Drill (T : Tower) (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P] (G : QGroup) where
  y : Finset ℕ
  K : ℝ
  v : PhaseV T W P G
  valid : v.toVMark.Valid y 1 K
  masks : v.Masks y
  r : Recipe
  hx : r.x ∈ y
  bucket (j : ℕ) : Z G → Fin (r.size j)
  measurable (j) : Measurable (bucket j)
  lifts {A : HMat ℕ} : A.DP y → ∀ j m, ∃ f, (v.phase A).fam.IsHom (v.phase A).fam f ∧
    ∀ B w, W.η.arr (f (.slot B w)) = v.proj A B w (bucket j ⁻¹' m)

section Geometry

open HMat
variable {y : Finset ℕ} {x : ℕ} {A d b : HMat ℕ}

lemma axes_union (h : x ∈ y) : {x} ∪ y.erase x = y := by simp [Finset.insert_erase h]

lemma axes_disjoint : Disjoint ({x} : Finset ℕ) (y.erase x) := by simp

lemma dp_add (h : x ∈ y) (hd : d.DP {x}) (hb : b.DP (y.erase x)) :
    (d+b).DP y :=
  axes_union h ▸ hd.add_union hb

lemma unary (x) : dpDom {x} = widths x := by
  ext A
  rw [mem_dpDom]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h.rat x
    have hp : 0 < q := Rat.cast_pos (K := ℝ) |>.mp (hq.symm ▸ h.pos (by simp))
    refine ⟨q,hp,h.ext ((DP.diagId _).rat_smul hp) ?_⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    rw [← Rat.cast_smul_eq_qsmul (R := ℝ), diagonal_smul, diagonal_diagId, hq]
    simp
  · rintro ⟨q,hq,rfl⟩
    exact (DP.diagId _).rat_smul hq

lemma dp_split (h : x ∈ y) (ha : A.DP y) :
    ∃ d b, d.DP {x} ∧ b.DP (y.erase x) ∧ A = d + b :=
  DP.split (by rwa [axes_union h]) axes_disjoint

lemma unary_domain (x) : Domain {x} (dpDom {x}) := by
  suffices dpDom {x} = pdDom {x} by rw [this]; exact pd_domain _
  refine Set.Subset.antisymm dpDom_subset_pdDom ?_
  intro A (h : A.PD {x})
  refine ⟨h, ?_⟩
  intro i j hij
  by_contra hh
  exact hij ((Finset.mem_singleton.mp (h.on.1 hh)).trans
    (Finset.mem_singleton.mp (h.on.2 hh)).symm)

variable {C : Sheet}

/-- Single-axis slice. -/
def solo (F : Pen T C) (x : ℕ) (b : HMat ℕ) : Pen T C :=
  (F.slice {x} b).over (dpDom {x})

lemma solo_fine [C.Linear KB] {F : Pen T C} (hf : F.PD y) (h : x ∈ y)
    (hb : b.DP (y.erase x)) : (solo F x b).Fine := by
  have sub : dpDom {x} ⊆ (F.slice {x} b).dom :=
    fun _ (hd : DP _ _) => ⟨hd.width,hf.mem (dp_add h hd hb).toPD⟩
  exact ⟨(hf.ex.slice (by simpa [hf.supp]) b).over sub (unary_domain _),
    (hf.linear.slice ..).over sub, dp_nonempty _⟩

end Geometry

lemma slot_ext {f g : (W.R P).Arr}
    (hf : f.Par g)
    (h : ∀ B w, (W.gv P (.slot B w)).arr f = (W.gv P (.slot B w)).arr g) :
    f = g := by
  let B : Box := ⟨⟨0,0.5,by norm_num,by norm_num⟩,1,by norm_num⟩
  have : (W.gv P (.slot B 0)).Reflects := W.reflects_gv P (by simp [Box.mass_pos, B])
  exact ((W.gv P (.slot B 0)).arr_injT hf).mp (h ..)

namespace Drill
variable (p : Drill T W P G)
variable {A A' d d' b b' : HMat ℕ}

abbrev x := p.r.x
abbrev passive := p.y.erase p.x

def part (A : HMat ℕ) (j : ℕ) (m : Set (Fin (p.r.size j))) : (p.v.V.obj A).End :=
  @Classical.epsilon _ ⟨0⟩ fun f => ∀ B w,
    (W.gv P (.slot B w)).arr f.arr = p.v.proj A B w (p.bucket j ⁻¹' m)

lemma part_slot (ha : A.DP p.y) (j m B w) :
    (W.gv P (.slot B w)).arr (p.part A j m).arr = p.v.proj A B w (p.bucket j ⁻¹' m) := by
  refine Classical.epsilon_spec (p := fun f : (p.v.V.obj A).End => ∀ B w,
    (W.gv P (.slot B w)).arr f.arr = p.v.proj A B w (p.bucket j ⁻¹' m))
    ?_ B w
  rw [p.valid.obj ha]
  obtain ⟨f,hf,h⟩ := p.lifts ha j m
  obtain ⟨g,hg,hgf⟩ := (W.rack P).full hf
  exact ⟨⟨g,hg⟩, fun B w => (congrArg W.η.arr (hgf _)).trans (h ..)⟩


lemma piece_meas (j m) : MeasurableSet (p.bucket j ⁻¹' m) :=
  p.measurable j (Set.toFinite m).measurableSet

open Map in
def partition (ha : A.DP p.y) (j) : Selector (p.v.V.obj A).End (Fin (p.r.size j)) where
  event := p.part A j
  event_univ := by
    refine Ob.Hom.ext (slot_ext (Ob.Hom.par ..) (fun B w => ?_))
    rw [p.part_slot ha, Set.preimage_univ, Ob.Hom.arr_one, arr_idT, p.valid.obj ha]
    exact (p.masks.phase ha).proj_univ ..
  event_compl m := by
    have := (p.part A j m).on
    refine Ob.Hom.ext (slot_ext (Ob.Hom.par ..) (fun B w => ?_))
    rwₒ [p.part_slot ha, Set.preimage_compl, Ob.Hom.arr_sub, Ob.Hom.arr_one,
      arr_subT, arr_idT, p.part_slot ha, p.valid.obj ha]
    exact (p.masks.phase ha).proj_compl _ _ (p.piece_meas ..)
  event_inter m n := by
    have := (p.part A j m).on
    have := (p.part A j n).on
    refine Ob.Hom.ext (slot_ext (Ob.Hom.par ..) (fun B w => ?_))
    rwₒ [p.part_slot ha, Set.preimage_inter, Ob.Hom.arr_mul, arr_compT,
      p.part_slot ha, p.part_slot ha]
    exact (p.masks.phase ha).proj_inter _ _ (p.piece_meas ..) (p.piece_meas ..)

lemma part_map (ha : A.DP p.y) (ha' : A'.DP p.y) {s} (hs : s ∈ T.H (A'-A)) (j m) :
    p.v.V.map A A' s ⊚ (p.part A j m).arr = (p.part A' j m).arr ⊚ p.v.V.map A A' s := by
  have := (p.part A j m).on
  have := (p.part A' j m).on
  apply slot_ext (by wt)
  intro B w
  rwₒ [Map.arr_compT, Map.arr_compT, p.part_slot ha, p.part_slot ha']
  exact (p.masks.proj_map ha ha' hs B w (p.piece_meas ..)).symm

def voter (b : HMat ℕ) : Voter T (W.R P) p.r where
  pen := solo p.v.V p.x b
  proj j i d := (p.part (d+b) j {i}).arr

lemma voter_valid (hb : b.DP p.passive) : (p.voter b).Valid where
  toFine := solo_fine p.valid.pd p.hx hb
  supp := rfl
  dom := unary _
  hom _ _ :=
    { on := fun _ => (p.part ..).on
      natural := fun hd hd' hs =>
        p.part_map (dp_add p.hx hd.1 hb) (dp_add p.hx hd'.1 hb) (left_mem _ hs) .. }
  part j _ hd := ⟨p.partition (dp_add p.hx hd hb) j, fun _ => rfl⟩

lemma voter_slot (hd : d.DP {p.x}) (hb : b.DP p.passive) (j i B w) :
    (W.gv P (.slot B w)).arr ((p.voter b).proj j i d) =
      p.v.proj (d+b) B w (p.bucket j ⁻¹' {i}) :=
  p.part_slot (dp_add p.hx hd hb) j {i} B w

lemma mask_hom (hb : b.DP p.passive) (B w) {m} (hm : MeasurableSet m) :
    (p.voter b).Hom (p.voter b) (W.gv P (.slot B w)) (fun d => p.v.proj (d+b) B w m) where
  hom :=
    { on := by
        intro d hd
        change _ :ₒ (W.gv P _).ob (p.v.V.obj _) ⟶ (W.gv P _).ob (p.v.V.obj _)
        rw [p.valid.obj (dp_add p.hx hd.1 hb)]
        exact p.v.proj_on ..
      natural := fun hd hd' hs =>
        (p.masks.proj_map (dp_add p.hx hd.1 hb) (dp_add p.hx hd'.1 hb) (left_mem _ hs) B w hm).symm }
  commute := by
    intro j i d hd
    rw [p.voter_slot hd hb]
    have h := p.masks.phase (dp_add p.hx hd hb)
    exact (h.proj_inter B w (p.piece_meas j {i}) hm).symm.trans (by
      rw [Set.inter_comm]; exact h.proj_inter _ _ hm (p.piece_meas ..))

lemma mem (hd : d.DP {p.x}) (hb : b.DP p.passive) : d+b ∈ p.v.V.dom :=
  p.valid.pd.mem (dp_add p.hx hd hb).toPD

lemma passive_hom (hb : b.DP p.passive) (hb' : b'.DP p.passive) {t} (ht : t ∈ T.H (b'-b)) (B w) :
    (p.voter b).Hom (p.voter b') (W.gv P (.slot B w))
      (fun d => (W.gv P (.slot B w)).arr (p.v.V.map (d+b) (d+b') t)) where
  hom :=
    { on := fun _ => (W.gv P (.slot B w)).arr_on (p.v.V.map_on ..)
      natural := by
        intro d d' s hd hd' hs
        change (W.gv P _).arr (p.v.V.map (d+b') (d'+b') s) ⊚ _ =
          _ ⊚ (W.gv P _).arr (p.v.V.map (d+b) (d'+b) s)
        rwₒ [← Map.arr_compT, ← Map.arr_compT, p.valid.pd.ex.map_square
          (p.mem hd.1 hb) (p.mem hd.1 hb') (p.mem hd'.1 hb) (p.mem hd'.1 hb')
          (right_mem _ ht) (left_mem _ hs) (by abel)] }
  commute := by
    intro j i d hd
    rw [p.voter_slot hd hb', p.voter_slot hd hb]
    exact p.masks.proj_map (dp_add p.hx hd hb) (dp_add p.hx hd hb') (right_mem _ ht)
      B w (p.piece_meas ..)

end Drill
end OAI.NumberTheory.BSD.RADCOM.Rot
