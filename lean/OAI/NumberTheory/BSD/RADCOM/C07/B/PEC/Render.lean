module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Ground
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Horizontal
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Rendering generic and local plots

Packet carry by acting on the appropriate factor. Detection on that factor
persists after tensoring, also for reductions (reduce just the active factor;
spectator remains flat).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint
open Sheet Pen HMat Cones

-- Throughout a fixed setup.
set_option linter.unusedSectionVars false

section
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Reg]
  {T : Tower} {A B : HMat ℕ} {a b : T.A}
  {H : Pen T C} {X : HMat ℕ → C.Cut} {Y : C.Ob}

private theorem tensor_left (h : H.Detect X A B a b) (y : Y.Flat)
    (le : X B ≤ (H.obj B).full) :
    (H.map A B a * Y.id).comap (X B * Y.full) ⊓
      (H.map A B b * Y.id).comap (X B * Y.full) ≤ X A * Y.full := by
  rwₒ [y.comap_mul_id, y.comap_mul_id, ← y.inf_mul_full (X := H.obj A)]
  exact mul_le_mul' h le_rfl

private theorem tensor_right (h : H.Detect X A B a b) (y : Y.Flat)
    (le : X B ≤ (H.obj B).full) :
    (Y.id * H.map A B a).comap (Y.full * X B) ⊓
      (Y.id * H.map A B b).comap (Y.full * X B) ≤ Y.full * X A := by
  rwₒ [y.comap_id_mul, y.comap_id_mul, ← y.full_mul_inf (Y := H.obj A)]
  exact mul_le_mul' le_rfl h

end

namespace Setup

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
  {h : Color} {v : VMark T h W P} {y z : Finset ℕ} {c K : ℝ}
variable {m : Pairing (h.curve T.E).dyadic} {p : Nat.Primes} {d w : ℝ}
  {B U J : Box} {A A' C C' D : HMat ℕ}
variable {i : ℕ} {a t : T.A} {q : ℚ}
variable [JointTheory] [Coh.MarkerAPI] [LoomTheory]
  [Coh.HJetAPI] [Coh.HWallsAPI] [Tower.BaseMultAPI] [LitMult.Arithmetic]
variable (h₀ : Setup v y z c K m)
include h₀

local notation "V" => v.vertical B w
local notation "Z" => W.marker T z

private theorem vertical_obj (ha : A.DP y) : (V).obj A = (v.q.rf A).S B w :=
  congrArg (W.vertex P (.slot B w)).ob (h₀.valid.obj ha)

private theorem vertical_bun : W.Bundle ((V).obj A) :=
  W.bundle_vertex (.slot B w) _

private theorem horizontal_bun (hc : C.DP z) : W.Bundle ((Z).obj C) :=
  (W.neutral_horiz T.E hc.toPD).bundle

private theorem obj_mul (ha : A.DP y) (hc : C.DP z) :
    (v.slot z B w).obj (A+C) = (V).obj A * (Z).obj C :=
  (h₀.joint.slot_product B w).obj (h₀.mem_left ha ..) (h₀.mem_right hc)

private theorem grid_left (ha : A.DP y) (hc : C.DP z) (i g b) :
    (grid v y z w B (A+C)).packet (.inl i) g b =
      v.yKer B w i g b A * (W.η.ob ((Z).obj C)).full := by
  rw [h₀.grid_add ha hc]
  rfl

private theorem grid_right (ha : A.DP y) (hc : C.DP z) (i g b) :
    (grid v y z w B (A+C)).packet (.inr i) g b =
      (W.η.ob ((V).obj A)).full * W.hdy T.E h C i g b := by
  rw [h₀.grid_add ha hc, h₀.vertical_obj ha]
  rfl

private theorem left_le (ha : A.DP y) (hi : i ∈ y) (g b) :
    v.yKer B w i g b A ≤ (W.η.ob ((V).obj A)).full := by
  rw [h₀.vertical_obj ha]
  exact h₀.valid.full.le ha.wallPD.valid (.axis hi) ..

private theorem right_le (hc : C.DP z) (hi : i ∈ z) (g b) :
    W.hdy T.E h C i g b ≤ (W.η.ob ((Z).obj C)).full :=
  W.hjet_le T.E hc hi (h₀.room.color hi) _ b

private theorem left_dom (ha : A.DP y) (hi : i ∈ y) (g b) :
    (W.place p).Dom ((V).obj A) (v.yKer B w i g b A) :=
  (W.extended p).dom ⟨h₀.vertical_bun, h₀.left_le ha hi g b⟩

private theorem right_dom (hc : C.DP z) (hi : i ∈ z) (g b) :
    (W.place p).Dom ((Z).obj C) (W.hdy T.E h C i g b) :=
  (W.extended p).dom ⟨h₀.horizontal_bun hc, h₀.right_le hc hi g b⟩

private theorem area_left (hd : 0 ≤ d) (ha : A.DP y) (hc : C.DP z) (hi : i ∈ y) (g b) :
    (area v y z p d w B (A+C)).packet (.inl i) g b =
      (V).spec (W.place p) d (v.yKer B w i g b) A * ((Z).obj C).full := by
  rw [← h₀.spec_packet (ha.add_union hc), h₀.obj_mul ha hc, h₀.grid_left ha hc]
  exact (h₀.left_dom ha hi g b).spec_mul_full hd (h₀.horizontal_bun hc)

private theorem area_right (hd : 0 ≤ d) (ha : A.DP y) (hc : C.DP z) (hi : i ∈ z) (g b) :
    (area v y z p d w B (A+C)).packet (.inr i) g b =
      ((V).obj A).full * W.hdyAt T.E h p d C i g b := by
  rw [← h₀.spec_packet (ha.add_union hc), h₀.obj_mul ha hc, h₀.grid_right ha hc]
  exact (h₀.right_dom hc hi g b).spec_full_mul hd h₀.vertical_bun

private theorem map_left (ha : A.DP y) (ha' : A'.DP y) (hc : C.DP z) (hs : a ∈ T.H (A'-A)) :
    (v.slot z B w).map (A+C) (A'+C) a = (V).map A A' a * ((Z).obj C).id :=
  (h₀.joint.slot_product B w).map_left (W.marker_pd T z).act
    (h₀.mem_left ha ..) (h₀.mem_left ha' ..) (h₀.mem_right hc) hs

private theorem map_right (ha : A.DP y) (hc : C.DP z) (hc' : C'.DP z) (hs : a ∈ T.H (C'-C)) :
    (v.slot z B w).map (A+C) (A+C') a = ((V).obj A).id * (Z).map C C' a :=
  (h₀.joint.slot_product B w).map_right (h₀.valid.pd.act.pushT _)
    (h₀.mem_left ha ..) (h₀.mem_right hc) (h₀.mem_right hc') hs

private theorem carry_left (ha : A.DP y) (ha' : A'.DP y) (hc : C.DP z)
    {f g b} (on : f :ₒ (V).obj A ⟶ (v.vertical U w).obj A')
    (map : ∀ i ∈ y,
      (W.η.arr f).map (v.yKer B w i g b A) ≤ v.yKer U w i g b A')
    {j} (hj : j ∈ y.disjSum z) :
    (W.η.arr (f * ((Z).obj C).id)).map ((grid v y z w B (A+C)).packet j g b) ≤
      (grid v y z w U (A'+C)).packet j g b := by
  rw [W.η.arr_mulT, W.η.arr_idT]
  cases j <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hj
  · rw [h₀.grid_left ha hc, h₀.grid_left ha' hc, Arr.map_mul_id _ le_rfl]
    · exact mul_le_mul' (map _ hj) le_rfl
    rw [show (W.η.arr f).src = W.η.ob ((V).obj A) by wt]
    exact h₀.left_le ha hj ..
  · rwₒ [h₀.grid_right ha hc, h₀.grid_right ha' hc, Arr.map_mul_id _ (h₀.right_le hc hj g b)]
    exact mul_le_mul' (by wt) le_rfl

private theorem grid_res (hD : D.DP (y ∪ z)) {j} (hj : j ∈ y.disjSum z) (g b) :
    (γ v z w B U D).map ((grid v y z w B D).packet j g b) ≤
      (grid v y z w U D).packet j g b := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [γ, gres, h₀.res_add ha hc]
  refine h₀.carry_left ha ha hc ?_ ?_ hj
  · rw [h₀.vertical_obj ha, h₀.vertical_obj ha]
    exact (W.isRF _).valid.res ..
  · intro i hi
    exact (h₀.valid.full.packet ha.wallPD.valid ha.pd (.axis hi)).map_res B U w g b

private theorem carry_right (ha : A.DP y) (hc : C.DP z) (hc' : C'.DP z)
    (hs : a ∈ T.H (C'-C)) {j} (hj : j ∈ y.disjSum z) (g b) :
    ((F v z w B).map (A+C) (A+C') a).map ((grid v y z w B (A+C)).packet j g b) ≤
      (grid v y z w B (A+C')).packet j g b := by
  rw [F, gen_map, h₀.map_right ha hc hc' hs, W.η.arr_mulT, W.η.arr_idT]
  cases j <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hj
  · rwₒ [h₀.grid_left ha hc, h₀.grid_left ha hc', Arr.map_id_mul (h₀.left_le ha hj g b)]
    exact mul_le_mul' le_rfl (by wt)
  · rw [h₀.grid_right ha hc, h₀.grid_right ha hc', Arr.map_id_mul le_rfl]
    · exact mul_le_mul' le_rfl (W.mark_hjet T hc hc' hj (h₀.room.color hj) hs
        ((h.curve T.E).dyadic_le_tors g.property) b)
    · rw [show (W.η.arr ((Z).map C C' a)).src = W.η.ob ((Z).obj C) by wt]
      exact h₀.right_le hc hj ..

private theorem grid_axis {k j} (hD : D.DP (y ∪ z)) (hi : k ∈ y.disjSum z)
    (hq : 0 < q) (hs : a ∈ T.H (q • inc k)) (hj : j ∈ y.disjSum z) (B g b) :
    ((F v z w B).map D (D + q • inc k) a).map ((grid v y z w B D).packet j g b) ≤
      (grid v y z w B (D + q • inc k)).packet j g b := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  cases k with
  | inl i =>
    simp at hi
    dsimp only [inc, sumAxis, id_eq, Sum.elim_inl, Sum.elim_inr] at hs ⊢
    have ha' := ha.step hi hq.le
    have hs' : a ∈ T.H (A + q • diagId {i} - A) := by simpa using hs
    rw [add_right_comm, F, gen_map, h₀.map_left ha ha' hc hs']
    exact h₀.carry_left ha ha' hc ((v.vertical B w).map_on ..)
      (fun _ h => h₀.valid.map_packet ha ha' hs' h ..) hj
  | inr i =>
    simp at hi
    dsimp only [inc, sumAxis, id_eq, Sum.elim_inl, Sum.elim_inr] at hs ⊢
    rw [add_assoc]
    exact h₀.carry_right ha hc (hc.step hi hq.le) (by simpa using hs) hj g b

private theorem detection {k} (hD : D.DP (y ∪ z)) (hi : k ∈ y.disjSum z)
    (hp : T.Pencil (inc k) a t) (hq : 0 < q) (lt : q < D.diagonal (sumAxis k)) (g) :
    (F v z w B).Detect (fun E => (grid v y z w B E).packet k g q) D (D + inc k) a t ∧
    ∀ ⦃p d⦄, p ∈ P → 0 ≤ d → v.Spec y →
      (G v z p d w B).Detect (fun E => (area v y z p d w B E).packet k g q)
        D (D + inc k) a t := by
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  cases k with
  | inl i =>
    simp at hi
    dsimp only [inc, sumAxis, id_eq, Sum.elim_inl] at hp lt ⊢
    rw [h₀.diagonal_left hc hi] at lt
    rw [add_right_comm]
    have ha' : (A + diagId {i}).DP y := by simpa using ha.step hi zero_le_one
    have ma := h₀.map_left (B := B) (w := w) ha ha' hc (a := a) (by simpa using hp.left)
    have mt := h₀.map_left (B := B) (w := w) ha ha' hc (a := t) (by simpa using hp.right)
    have hp' : T.Pencil ((1 : ℚ) • diagId {i}) a t := by simpa
    constructor
    · have detect := h₀.valid.detect_packet ha hi zero_lt_one hp' lt B w g
      rw [one_smul] at detect
      simp only [Detect, F, gen_map, ma, mt, W.η.arr_mulT, W.η.arr_idT,
        h₀.grid_left ha hc, h₀.grid_left ha' hc]
      have tns := tensor_left detect
        (W.η.ob ((Z).obj C)).flat (h₀.left_le ha' hi g q)
      exact tns
    · intro p d hP hd hs
      have detect := hs.detect_spec_packet hP hd ha hi zero_lt_one hp' lt B w g
      rw [one_smul] at detect
      simp only [Detect, G, red_map, ma, mt, (W.place p).redArr_mul,
        h₀.area_left hd ha hc hi, h₀.area_left hd ha' hc hi]
      have tns := tensor_left detect
        (h₀.horizontal_bun hc).flat ((h₀.left_dom ha' hi g q).spec_le hd)
      exact tns
  | inr i =>
    simp at hi
    dsimp only [inc, sumAxis, id_eq, Sum.elim_inr] at hp lt ⊢
    rw [h₀.diagonal_right ha hi] at lt
    rw [add_assoc]
    have hc' : (C + diagId {i}).DP z := by simpa using hc.step hi zero_le_one
    have ma := h₀.map_right (B := B) (w := w) ha hc hc' (a := a) (by simpa using hp.left)
    have mt := h₀.map_right (B := B) (w := w) ha hc hc' (a := t) (by simpa using hp.right)
    constructor
    · have detect := horizontal_detect W hc hi (h₀.room.color hi) hp hq.le lt g
      simp only [Detect, F, gen_map, ma, mt, W.η.arr_mulT, W.η.arr_idT,
        h₀.grid_right ha hc, h₀.grid_right ha hc']
      have tns := tensor_right detect
        (W.η.ob ((V).obj A)).flat (h₀.right_le hc' hi g q)
      exact tns
    · intro p d hP hd _
      have detect := horizontal_detect_red W hc hi (h₀.room.color hi) hp hq.le lt g
        (h₀.good p hP) hd
      simp only [Detect, G, red_map, ma, mt, (W.place p).mul_redArr,
        h₀.area_right hd ha hc hi, h₀.area_right hd ha hc' hi]
      have tns := tensor_right detect
        (h₀.vertical_bun (B := B) (w := w) (A := A)).flat
        ((h₀.right_dom hc' hi g q).spec_le hd)
      exact tns

public theorem plot (w) :
    Plot y z (Length.loc W.G) c m (F v z w) (γ v z w) (grid v y z w) where
  disj := h₀.dis
  pairs := h₀.pairs
  pd B := gen_pd (h₀.pd B w)
  loc _ := fun _ _ => trivial
  hom _ := h₀.γ_hom ..
  epi := h₀.γ_epi
  comp := h₀.γ_comp
  law := h₀.grid_law
  lo _ _ := rfl
  hi := h₀.grid_hi
  box hD _ := h₀.grid_box hD
  res hD _ := h₀.grid_res hD
  axis := h₀.grid_axis
  detect hD hi hp hq lt _ g := (h₀.detection hD hi hp hq lt g).1

public theorem loc_plot (hs : v.Spec y) (hp : p ∈ P) (hd : 0 ≤ d) (w) :
    Plot y z W.charge.loc (d*c) m (G v z p d w) (ρ v z p d w) (area v y z p d w) where
  disj := h₀.dis
  pairs := h₀.pairs
  pd B := red_pd (h₀.pd B w) (v.slot_bun z B w) ..
  loc _ := red_isLocal _ _ hd
  hom _ := h₀.ρ_hom ..
  epi := h₀.ρ_epi
  comp := h₀.ρ_comp
  law := h₀.area_law hp hd
  lo _ _ := rfl
  hi := h₀.area_hi
  box := h₀.area_box hd
  res hD _ hj g b := h₀.spec_carry hd hD hD (h₀.res_on ..) hj (h₀.grid_res hD hj g b)
  axis hD hi hq ha hj B g b :=
    h₀.spec_carry hd hD (hD.step (axis_mem hi) hq.le) ((v.slot z B w).map_on ..) hj
      (h₀.grid_axis hD hi hq ha hj B g b)
  detect hD hi ha hq lt _ g := (h₀.detection hD hi ha hq lt g).2 hp hd hs

end Setup
end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
