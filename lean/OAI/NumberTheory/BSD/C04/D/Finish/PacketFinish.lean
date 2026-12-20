module

public import OAI.NumberTheory.BSD.C04.Diagonal.Criteria
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.D.Finish.PacketGap
import OAI.NumberTheory.BSD.C04.D.Finish.Crossing
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.BSD.C04.B.Complete.Grid

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Function
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C04.Finish

namespace Leaf
variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

private lemma u_min (B : Box) (w s : ℝ) : L.u B w (min B.h s) = L.u B w s := by
  rcases le_total B.h s with h | h
  · rw [min_eq_left h, (L.readEmpty B w).age_full h, (L.readEmpty B w).age_full le_rfl]
  rw [min_eq_right h]

private lemma ageCut_eq (B : Box) (w : ℝ) : ageCut B (L.X.slotCut B w) = L.u B w := by
  funext s
  unfold ageCut
  split
  · next hs =>
    let C : Box := ⟨B.band, min B.h s, lt_min B.pos hs⟩
    have h : C ≤ B := ⟨le_rfl, min_le_left ..⟩
    rw [← L.u_min]
    change L.X.slotCut B w C = L.u B w C.h
    rw [L.u_short h rfl, BDiag.slotCut, dite_eq_left h]
    rfl
  next hs => exact ((L.readEmpty B w).age_empty (not_lt.mp hs)).symm

section Diagonal

open Diagonal

variable [SlotAPI] {v : Col ι} (hv : v.Allowed)

private def wide (hv : v.Allowed) (B : Box) (w : ℝ) :
    Panel (L.X.slot B w).DCut (ShaFiniteness.Algebraic E) where
  width := L.span v
  pos := L.span_pos v
  pkt P := L.packet B w v P
  mono P := L.pkt_mono hv P.2 B w
  law s d := L.pkt_finset hv _ Subtype.property Subtype.val_injective B w s d

private lemma wide_stable (B : Box) (w u : ℝ) :
    (L.wide hv B w).Stable (L.u B w u) := by
  intro s d h
  change (s.sup fun P => L.u B w u ⊓ L.packet B w v P (d P)) = _
  rcases le_or_gt u 0 with hu | hu
  · rw [(L.readEmpty B w).age_empty hu]
    simp
  let C : Box := ⟨B.band, min B.h u, lt_min B.pos hu⟩
  have hc : C ≤ B := ⟨le_rfl, min_le_left ..⟩
  rw [← L.u_min]
  have e (P : ShaFiniteness.Algebraic E) :=
    (L.pkt_short hv P.2 hc rfl w (d P)).symm
  change (s.sup fun P => L.u B w C.h ⊓ L.packet B w v P (d P)) = L.u B w C.h
  simp_rw [e]
  have hh : (s.sup fun P => L.packet C w v P (d P)) = ⊤ :=
    (L.wide hv C w).span h.ge
  rw [← Hom.dmap_finset_sup, hh, Hom.dmap_top, L.u_short hc rfl]

include hv

private lemma pkt_parts (B : Box) (w : ℝ) {s : Finset Band}
    (hs : Band.Parts s B.band.lo B.band.hi)
    (P : ShaFiniteness.Algebraic E) (d : ℝ) :
    L.packet B w v P d = ⨆ i : s, (L.X.res (hs.onBand_le i.2) w).fiber.dmap
      (L.packet (B.onBand i) w v P d) := by
  let x := ⨆ i : s, (L.X.res (hs.onBand_le i.2) w).fiber.dmap
      (L.packet (B.onBand i) w v P d)
  have sum : ∑ i : s, (B.onBand i).m = B.m := by
    rw [← hs.sum_onBand_m]
    exact Finset.sum_attach s (fun i => (B.onBand i).m)
  change _ = x
  refine congrArg toDual (eq_of_len (x := ofDual (L.packet B w v P d))
    (y := ofDual x) (show x ≤ _ from iSup_le fun i => L.pkt_res hv P.2 _ w d) ?_)
  refine le_trans (L.pre.len_le_sum (fun i : s => hs.onBand_le i.2)
    (fun i j h => hs.apart i.2 j.2 (Subtype.coe_injective.ne h)) sum (ofDual x)) ?_
  calc
    _ ≤ ∑ i : s, len (ofDual (L.packet (B.onBand i) w v P d)) :=
      Finset.sum_le_sum fun i _ => len_mono ((map_ofDual_iff ..).mpr (le_iSup_of_le i le_rfl))
    _ = _ := by
      have e (C : Box) := sub_eq_iff_eq_add.mp
        (len_slot L.pre C w (L.packet C w v P d)).symm
      simp_rw [fun C => eq_sub_of_add_eq' (e C).symm,
        L.len_packet hv P.2, L.pre.slot_rank]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum]

variable [SharpAPI]

private lemma pkt_fee (B : Box) (w : ℝ) (F : ShaFiniteness.Amb) [NumberField F] [IsGalois ℚ F]
    {d} (hd : d ∈ Set.Ioo 0 (L.span v)) :
    ∃ K, ∀ (P : ShaFiniteness.Algebraic E), (P : Pt) ∈ Defined E F →
      (L.X.slot B w).fee (L.packet B w v P d) ≤
        B.band.upper * L.span v * height E P * len (L.packet B w v P d) + K := by
  let r := (L.X.slot B w).rank * min 1 (max d 0 / L.span v)
  let charges := L.C * (B.h * (Real.log (2 / B.band.ell) + rdLog F) +
    d * Real.log (Real.exp 1 * L.span v / d))
  refine ⟨r * (B.band.avg * (w + charges)), fun P hP => ?_⟩
  have h := (AC.Bundle.cost_le_coe.mp (L.cost_rect (.single hv) F
    (P := fun _ : Unit => P) (fun _ => hP) (fun _ => d) (fun _ => hd.1)
    (fun _ => hd.2.le) B w)).2
  simp [ageBound] at h
  refine le_trans h ?_
  rw [show r = len (L.packet B w v P d) from (L.len_packet hv P.2 B w d).symm]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right B.band.avg_le_upper (L.span_pos v).le)
      (height_nonneg P.2)) (len_nonneg (L.packet B w v P d))
  unfold charges
  linear_combination h

private def palette (B : Box) (w : ℝ) :
    Palette S E (L.span v) B.band.lower B.band.upper B.h where
  b_pos := B.band.lower_pos
  b_le_c := B.band.lower_lt_upper.le
  h_pos := B.pos
  bundle := L.X.slot B w
  panel := L.wide hv B w
  width := rfl
  age := L.u B w
  tri P := L.prof B w v P 1
  good_age := L.dgood_u B w
  good_pkt P := L.dgood_packet hv P.2 B w
  good_tri P := L.dgood_prof hv P.2 one_pos B w
  mono_age := (L.readEmpty B w).age_mono
  age_zero := (L.readEmpty B w).age_empty le_rfl
  age_h := (L.readEmpty B w).age_full le_rfl
  stable := L.wide_stable hv B w
  mono_tri P := (L.single hv P.2 B w).prof_mono () one_pos
  le_tri P _ _ _ := (L.single hv P.2 B w).inf_le_prof () one_pos (by linarith)
  tri_le P _ _ _ := (L.single hv P.2 B w).prof_le_sup () one_pos (by linarith)
  locals F _ _ := by
    filter_upwards [goodPrimes_cofinite E, cofinite_unram F] with p hp hun
    intro q
    let s : Sector := ⟨F,p,q⟩
    constructor
    · intro P hP d u t
      exact (reduce_inf_iff ((S.sector s).dspec_mono t _)
        ((S.sector s).len_dspec t _) ..).mp
        (L.spec_age_pkt hv s hp ⟨F, inferInstance, inferInstance, hun, hP⟩ B w t u d)
    · intro P Q hP hQ hc d d' hd hd'
      exact L.contact_prof hv s hp hun hP hQ hc hd hd' B w
  fee F _ _ := L.pkt_fee hv B w F

private def vertical (w : ℝ) : Vertical S E (L.span v) where
  box B := L.palette hv B w
  rho := L.X.rho
  rank B := L.pre.slot_rank B w
  len_age B {u} hu := by
    have e := (L.readEmpty B w).len_age u
    rw [L.total_slot, ← L.pre.slot_rank B w, min_eq_left hu.2, max_eq_left hu.1] at e
    exact e
  shorter B _ hu := by
    intro C
    have hc : C ≤ B := ⟨le_rfl, hu.2⟩
    exact ⟨L.X.res hc w, fun P => L.pkt_short hv P.2 hc rfl w⟩
  parts B _ hs := ⟨fun i => L.X.res (hs.onBand_le i.2) w, L.pkt_parts hv B w hs⟩

lemma diagonal [Criterion] (B : Box) (w : ℝ) (C : ℚ) (hC : 0 < C) :
    Bound B (L.span v) C (ageCut B (L.X.slotCut B w))
      (fun g : Dyad => L.packet B w v g) (fun g => Horiz.pkt S.coord E C g) := by
  rw [L.ageCut_eq]
  exact (Criterion.bound (L.vertical hv w) hC B).comp (fun g : Dyad => ⟨g, dyad_alg E g⟩)

end Diagonal

/-- Slot degree bound: apply the packet cost estimate even to an empty
frame and the trivial label field. -/
lemma degree [SlotAPI] [SharpAPI] : L.X.DegreeBound L.C := by
  intro B w
  let F : ShaFiniteness.Amb := ⊥
  let e : F ≃ₐ[ℚ] ℚ := IntermediateField.botEquiv ..
  have hrd : rdLog F = 0 := by
    simp [rdLog, NumberField.discr_eq_discr_of_algEquiv F e]
  have : IsGalois ℚ F := IsGalois.of_algEquiv e.symm
  have h := (AC.Bundle.cost_le_coe.mp (L.cost_rect
    (v := Empty.elim) (.of_subsingleton (fun i => i.elim)) F
    (P := Empty.elim) (fun i => i.elim) Empty.elim (fun i => i.elim) (fun i => i.elim) B w)).2
  have hl : len (⊤ : (L.X.slot B w).DCut) = L.X.rho * B.m :=
    DCut.len_top.trans (L.pre.slot_rank B w)
  rw [iInf_of_empty, AC.Bundle.fee_top, hl] at h
  simp [ageBound, hrd] at h
  refine h.trans_eq ?_
  rw [Box.budget, ← B.m_mul_avg]
  ring

end Leaf

/-- Uniform grid constant. -/
structure GridOK (E : Geo) (C K : ℝ) : Prop where
  pos : 0 < K
  ge : C ≤ K
  valid {S : ArithSys} {ι : Type} [Finite ι] (L : Leaf S E ι) (hc : L.C = C)
    {α : Type} [Fintype α] {v : α → Col ι} (hv : ValidFrame L.A v) (B : Box) :
    PacketGrid K B (L.X.slot B B.m) (fun i => L.span (v i))
      (fun i g => L.packet B B.m (v i) g)

private lemma two_sq (n : ℕ) : ((2^n : ℕ) : ℝ)^2 = 4^n := by
  push_cast
  rw [pow_right_comm]
  norm_num

private lemma gridBudget_ge (B : Box) {K : ℝ} (hk : 0 ≤ K) {α : Type} [Fintype α]
    (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    B.gridBound K (2^n) a ≤ B.gridBudget K a n := by
  unfold Box.gridBound Box.gridBudget
  simp only [two_sq]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg
    (div_nonneg B.pos.le B.band.ell_pos.le)
    (Finset.sum_nonneg fun i _ => div_nonneg (ha i) (by positivity)))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk B.band.lower_pos.le)
  push_cast
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma exists_gridOK [SlotAPI] [SharpAPI] (E : Geo) {C : ℝ} (hc : 0 ≤ C) :
    ∃ K, GridOK E C K := by
  obtain ⟨K,hK,hK',h⟩ := ageBound_grid_le E C hc
  refine ⟨K,hK,hK',?_⟩
  intro S ι _ L e α _ v hv B n hn g hg
  let p : α → Pt := fun i => g i
  have hp (i) : p i ∈ grid (2^n) := by
    rw [mem_grid]
    exact congrArg Subtype.val (hg i)
  let a : α → ℝ := fun i => L.span (v i)
  have ha (i) : 0 < a i := L.span_pos _
  have hb := (AC.Bundle.cost_le_coe.mp (L.cost_rect hv (gridField E (2^n))
    (P := p) (fun i => grid_defined _ _ (hp i)) (fun i => a i / 4^n)
    (fun i => div_pos (ha i) (by positivity))
    (fun i => div_le_self (ha i).le (one_le_pow₀ (by norm_num))) B B.m)).2
  rw [e] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (len_nonneg _))
  have h1 := h B (2^n) (le_self_pow₀ (by norm_num) hn.ne') a ha p hp
  simp only [two_sq] at h1
  exact h1.trans (gridBudget_ge B hK.le a (fun i => (ha i).le) n)

end OAI.NumberTheory.BSD.C04.Finish

namespace OAI.NumberTheory.BSD.C04

open Finish

variable [RFClosed]

namespace Assembled

variable {S : ArithSys} {E : Geo} {C : ℝ} {T : AgeError.Output} {ι : Type} [Finite ι]
  (Z : Assembled S E C T ι)
  {A D : Herm ι ℚ} {v : Col ι}

lemma rho (A : Herm ι ℚ) : (Z.W.obj A).rf.rho = (A.delta : ℝ) := by
  simp [Obj.rf_rho, Z.W.vol]

def leaf (ha : A.PD) : Leaf S E ι where
  X := (Z.W.obj A).rf
  g := Z.gen A
  A := A
  C := C
  T := T
  pd := ha
  full := (Z.W.obj A).rfFull
  rho := Z.rho A
  eval hw := (Z.eval A _ _ hw).symm
  law := Z.laws A ha _
  cheap := Z.cheap A ha _
  good _ := Z.gen_good A _
  project p _ _ _ h z hz hv hv' :=
    (Leaf.map_ofDual_iff ..).mp (Z.project_rad p A _ _ h z hz hv hv')

open Classical in
def pktSys : PacketSys S E ι where
  W := Z.W.obj
  D := Z.W.D
  Y A B w v g d := if h : A.PD ∧ v.Allowed then (Z.leaf h.1).packet B w v g d else ⊥

lemma pkt_on (ha : A.PD) (hv : v.Allowed) (B : Box) (w : ℝ) :
    Z.pktSys.Y A B w v = fun g : Dyad => (Z.leaf ha).packet B w v g := by
  funext g d
  exact dite_eq_left ⟨ha,hv⟩

lemma pkt_off (h : ¬(A.PD ∧ v.Allowed)) (B w g d) :
    Z.pktSys.Y A B w v g d = ⊥ := dite_eq_right h

lemma slot_sub (ha : ¬ A.PD) (B : Box) (w : ℝ) :
    Subsingleton (Z.pktSys.slot A B w).DCut :=
  subsingleton_of_top_eq_bot <| (eq_of_len bot_le (by
    rw [DCut.len_top, len_bot]
    change ((Z.W.obj A).rf.slot B w).rank ≤ 0
    simp [(Z.W.obj A).rfPre.slot_rank, Z.rho, Herm.delta_of_not ha])).symm

lemma respects_single (a : Wall ι) (s : Thick ℚ) (A D) :
    Z.pktSys.Respects ((Z.pktSys.D.single a s).run A D) := by
  intro B w v g d
  rw [Leaf.map_ofDual_iff]
  by_cases hd : D.PD ∧ v.Allowed
  swap
  · rw [Z.pkt_off hd, Hom.dmap_bot]
    exact bot_le
  by_cases ha : A.PD
  swap
  · exact ((Z.slot_sub ha B w).elim ..).le
  rw [Z.pkt_on hd.1 hd.2, Z.pkt_on ha hd.2]
  exact (Z.leaf hd.1).pkt_hom hd.2 (Leaf.dyad_alg E g) (Z.leaf ha)
    ((Z.W.D.single a s).run A D).rf
    (fun {_} _ z hz hx hy => (Leaf.map_ofDual_iff ..).mp
      (Z.project_wall a s A D _ z hz hy hx)) B w d

lemma respects (p : WallPos ι ℚ) (A D) :
    Z.pktSys.Respects ((Z.pktSys.D p).run A D) := by
  intro B w v g d
  induction p using WallPos.induction generalizing A D with
  | zero =>
      rw [← map_zero (WallPos.single (R := ℚ) (v.wall 0))]
      exact Z.respects_single (v.wall 0) 0 A D B w v g d
  | single a s => exact Z.respects_single a s A D B w v g d
  | add p q ihp ihq =>
      rw [Z.pktSys.D.add, GOp.run_mul_right _ _ rfl, Hom.rf_comp,
        BDiag.Hom.slot, BDiag.Hom.comp_app, AC.Bundle.Hom.comp_fiber, Hom.comp_map]
      exact (Hom.map_mono _ (ihq A _)).trans (ihp _ D)

variable [SlotAPI]

lemma complement (ha : A.PD) (hv : v.Allowed) (B w) :
    Z.pktSys.Complement A B w v := by
  intro s hs j g D hD
  rw [Z.pkt_on ha hv]
  refine (Z.leaf ha).complement (Z.W.obj D).rfPre
    ((Z.W.D.single (v.wall j) s).run D A).rf hv g j s.val s.2
    (Rat.cast_le.mpr hs) ?_ ?_ B w
  · exact Eventually.of_forall fun w =>
      (Z.wall (v.wall j) s D A (by simpa using hD.symm) w).ge
  · change (Z.W.obj D).rf.rho ≤ (Z.W.obj A).rf.rho *
      (((A.span (v.vec ℚ) : ℝ) - s.val) / A.span (v.vec ℚ))
    rw [Z.rho, Z.rho, eq_sub_of_add_eq hD, Col.sq, ha.delta_sub_outer (v.vec_ne_zero ℚ),
      max_eq_left (sub_nonneg.mpr hs)]
    push_cast
    exact le_of_eq (by ring)

variable [SharpAPI]

lemma base : Z.pktSys.Base .full 1 where
  wall := .of_sys Z.W
  triangle _ := Z.triangle
  respects := Z.respects
  off hv _ := Z.pkt_off (fun h => hv h.2)
  neg A B w v g d := by
    by_cases h : A.PD ∧ v.Allowed
    · rw [Z.pkt_on h.1 h.2, Z.pkt_on h.1 h.2.neg]
      exact (Z.leaf h.1).pkt_neg h.2 (Leaf.dyad_alg E g) B w d
    rw [Z.pkt_off h, Z.pkt_off (by simpa using h)]
  packets hv := by
    simp_rw [fun i => Z.pkt_on hv.pd.pd (hv.valid.allowed i)]
    exact (Z.leaf hv.pd.pd).packetLaw hv.valid
  complement h _ hv := Z.complement h.pd hv
  mix _ {A} ha hd B w {i j} hij g g' {d d'} _ _ := by
    rw [Z.pkt_on ha i.allowed_col, Z.pkt_on ha j.allowed_col,
      Z.pkt_on ha (i.allowed_pair j)]
    let c (b : Bool) := if b then j else i
    have hc : Injective (fun b => (c b).idx) := by
      intro b b'
      cases b <;> cases b' <;> simp [c, hij, Ne.symm hij]
    exact (Z.leaf ha).pkt_add (i.allowed_pair j)
      (ValidFrame.signed hd c hc)
      (p := fun b => ((if b then g' else g : Dyad) : Pt))
      (fun _ => Leaf.dyad_alg E _) (SignedAxis.pair_apply hij) B w d d'

lemma degree (A : Herm ι ℚ) : (Z.W.obj A).rf.DegreeBound C := by
  by_cases ha : A.PD
  · exact (Z.leaf ha).degree
  intro B w
  let U := (Z.W.obj A).rf.slot B w
  have h : (⊤ : U.DCut) = ⊥ := (Z.slot_sub ha B w).elim ..
  rw [Z.rho, Herm.delta_of_not ha, Rat.cast_zero, zero_mul]
  change U.mass ≤ _
  rw [← U.fee_top, h, U.fee_bot]

lemma valid [Diagonal.Criterion] {K : ℝ} (h : GridOK E C K) :
    Z.pktSys.Valid .full 1 K where
  toBase := Z.base
  nonneg := h.pos.le
  degree A := (Z.degree A).mono h.ge
  grid hv B := by
    simp_rw [fun i => Z.pkt_on hv.pd.pd (hv.valid.allowed i)]
    exact h.valid (Z.leaf hv.pd.pd) rfl hv.valid B
  diagonal ha _ hv B w d hd := by
    rw [Z.pkt_on ha.pd hv]
    exact (Z.leaf ha.pd).diagonal hv B w d hd

end Assembled

public theorem packetFinish [SlotAPI] [SharpAPI] [Diagonal.Criterion] :
    PacketFinishGap where
  run S E C hc _ h := by
    obtain ⟨K,hK⟩ := exists_gridOK E hc
    refine ⟨K,hK.pos,fun n => ?_⟩
    obtain ⟨Z⟩ := h n
    exact ⟨Z.pktSys, Z.valid hK⟩

end OAI.NumberTheory.BSD.C04
