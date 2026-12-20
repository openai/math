module
public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Clear
public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Recolor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Tag

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

structure Portion where
  l : ℝ
  r : ℝ

def Portion.seg (P : Portion) := Set.Ico P.l P.r
def Portion.size (P : Portion) := max (P.r - P.l) 0

def initial (r : ℝ) : Portion := ⟨0, r⟩

lemma Portion.nonneg (P : Portion) : 0 ≤ P.size := le_max_right ..
lemma size_initial {r : ℝ} (h : 0 ≤ r) : (initial r).size = r := by
  simp [Portion.size, initial, h]

variable {W : Coh} [W.Core] {G : QGroup}
variable (L : Weaver W G) [L.Ready] (c d e w : ℝ) (P Q : Portion)

/-- Pre-exit object. -/
def port : W.N.Ob := (L.tape c w).obj.narrow (L.basic c w).neutral

lemma rk_port : (L.port c w).rk = max w 0 := by
  rw [← W.r_widen]
  exact (L.basic c w).rank.trans (one_mul _)

lemma port_colors : (L.port c w).Colors {c} := by
  have h : W.Neutral (L.spool w) :=
    (L.basic c w).neutral.of_iso (by constructor <;> simp [tape, Kernel.tag, base]) ((L.spool w).iso_enter c).inv
  exact .tag ((L.spool w).narrow h) (Set.mem_singleton c)

def tint : W.N.Arr :=
  (L.retag c d w).narrow
    ((L.retag_on c d w).src.symm ▸ (L.basic c w).neutral)
    ((L.retag_on c d w).tgt.symm ▸ (L.basic d w).neutral)

lemma tint_on : L.tint c d w :ₒ L.port c w ⟶ L.port d w :=
  ⟨Ob.widen_inj.mp (L.retag_on c d w).src, Ob.widen_inj.mp (L.retag_on c d w).tgt⟩

lemma tint_self : L.tint c c w = (L.port c w).id :=
  Arr.widen_inj.mp (L.retag_self c w)

lemma tint_comp : L.tint d e w ⊚ L.tint c d w = L.tint c e w :=
  Arr.widen_inj.mp (L.retag_comp c d e w)

def shoot : W.N.Arr :=
  if w ≤ P.size then (L.port c w).id else
    let f := (L.port c w).proj (W.nCut (L.tape c w).obj (L.mask c w P.l P.r))
    f.tgt.enter c ⊚ f

def pane := (L.shoot c w P).tgt

lemma shoot_on : L.shoot c w P :ₒ L.port c w ⟶ L.pane c w P := by
  refine ⟨?_, rfl⟩
  unfold shoot
  split <;> simp

lemma shoot_epi : (L.shoot c w P).Epi := by
  unfold shoot
  split
  · exact Ob.epi_id _
  · exact (Ob.iso_enter ..).epi.comp (Ob.epi_proj ..) (by simp)

lemma pane_full (h : w ≤ P.size) : L.pane c w P = L.port c w := by
  simp [pane, shoot, h]

lemma shoot_full (h : w ≤ P.size) : L.shoot c w P = (L.port c w).id :=
  ite_eq_left h

lemma pane_colors : (L.pane c w P).Colors {c} := by
  unfold pane shoot
  split <;> simp
  exact L.port_colors ..

def move : W.N.Arr :=
  (L.shoot d w Q ⊚ L.tint c d w).outOf (L.shoot c w P)

lemma move_on : L.move c d w P Q :ₒ L.pane c w P ⟶ L.pane d w Q := by
  constructor <;> simp [move, pane]

variable [L.Masked]

lemma shoot_ker : W.νη.cut (L.shoot c w P).ker = L.mask c w P.l P.r := by
  unfold shoot
  split
  · rename_i h
    rw [Ob.ker_id, W.νη.cut_bot]
    symm
    apply Cut.len_eq_zero.mp
    rw [L.len_mask]
    exact max_eq_right (sub_nonpos.mpr h)
  · dsimp only
    rw [(Ob.iso_enter ..).mono.ker_comp (by simp),
      port, Ob.ker_proj (L.clear_mask c w P.l P.r).nCut_le, (L.clear_mask ..).νη_nCut]

variable {P Q}

lemma move_shoot (h : Q.seg ⊆ P.seg) :
    L.move c d w P Q ⊚ L.shoot c w P = L.shoot d w Q ⊚ L.tint c d w := by
  have t := L.tint_on c d w
  refine Arr.outOf_comp (L.shoot_epi ..) (by rw [Arr.src_comp, t.src, (L.shoot_on ..).src]) ?_
  have u : (L.shoot c w P).ker ≤ (L.tint c d w).src.full := by
    rw [t.src, ← (L.shoot_on c w P).src]
    exact Arr.ker_le_full _
  have m := t.tgt.trans (L.shoot_on d w Q).src.symm
  rw [Arr.ker_comp m, ← Arr.map_le_iff_le_comap u, ← W.νη.cut_le_cutT
     (by rw [←m]; exact Arr.map_le_full ..) (Arr.ker_le_full _),
    W.νη.cut_mapT u, L.shoot_ker, L.shoot_ker]
  change (L.retagG c d w).map _ ≤ _
  rw [L.retagG_mask]
  exact L.mask_anti _ _ h

lemma move_shoot_same (h : Q.seg ⊆ P.seg) :
    L.move c c w P Q ⊚ L.shoot c w P = L.shoot c w Q := by
  rw [L.move_shoot _ _ _ h, L.tint_self, Arr.comp_id (L.shoot_on ..).src]

lemma move_epi (h : Q.seg ⊆ P.seg) : (L.move c d w P Q).Epi := by
  apply Arr.Epi.of_comp (f := L.shoot c w P)
  rw [L.move_shoot _ _ _ h]
  refine (L.shoot_epi ..).comp ?_ ((L.tint_on ..).tgt.trans (L.shoot_on ..).src.symm)
  apply Arr.Epi.of_comp (f := L.tint d c w)
  rw [L.tint_comp, L.tint_self]
  exact Ob.epi_id _

lemma move_self (P) : L.move c c w P P = (L.pane c w P).id := by
  refine (L.shoot_epi c w P).cancel (L.move_on ..).src.symm (Ob.src_id _).symm ?_
  rw [L.move_shoot_same _ _ le_rfl, Arr.id_comp (L.shoot_on ..).tgt]

lemma move_comp {R : Portion} (h : Q.seg ⊆ P.seg) (h' : R.seg ⊆ Q.seg) :
    L.move d e w Q R ⊚ L.move c d w P Q = L.move c e w P R := by
  refine (L.shoot_epi c w P).cancel ?_ (L.move_on ..).src.symm ?_
  · rw [Arr.src_comp]; exact (L.move_on ..).src.symm
  rw [Arr.comp_assoc, L.move_shoot _ _ _ h, ← Arr.comp_assoc, L.move_shoot _ _ _ h',
    Arr.comp_assoc, L.tint_comp, L.move_shoot _ _ _ (h'.trans h)]

variable (P)

lemma pane_rank : (L.pane c w P).rk = min P.size (max w 0) := by
  have r := eq_sub_of_add_eq (L.shoot c w P).len_add_ker
  rw [(L.shoot_epi ..).len_eq, (L.shoot_on ..).src, L.rk_port,
    ← W.νη.len_cut (W.νη.dom_all _) (Arr.ker_le_full _), L.shoot_ker, L.len_mask] at r
  apply r.trans
  change max w 0 - max (w - P.size) 0 = _
  have := P.nonneg
  grind

lemma pane_rank_le : (L.pane c w P).rk ≤ P.size := by
  rw [L.pane_rank]
  exact min_le_left ..

lemma pane_rank_eq (h : P.size ≤ w) : (L.pane c w P).rk = P.size := by
  rw [L.pane_rank]
  exact min_eq_left (le_max_of_le_left h)

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
