module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse.Spur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Pulse audit

The start and end values of a journey agree at audit height in slot
(seam, arch tooth), which has length only slightly less than
the slot (arch ruler, arch tooth) restricting onto it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 SharedCat QSlot _root_.CategoryTheory CategoryTheory Log Couple Filter
open scoped SharedCat.Cut ENNReal

variable {R : Realization} [R.World] {T : Primary}
  {ℓ : Nat.Primes}
local notation "ρ" => xyRay ℓ
variable (S : Sense R ℓ Bool)


section
variable {ps qs : List (Cut (STw ℓ Bool))}

def span (a : ℝ) (h : 0 ≤ a) : Cut Pole :=
  ⟨_,smul_nonneg h Pole.H_nonneg⟩

/-- Both axes are killed by arch pins at this slot. -/
def Shut (ps : List (Cut (STw ℓ Bool))) : Prop :=
  ∀ i, ∃ a, ∃ h : 0 ≤ a, S.Killed ps (STw.ordPin ℓ i (span a h))

variable {S} (sh : Shut S ps)
include sh

lemma Shut.res (r : S.Restr ps qs) : Shut S qs := by
  intro i
  obtain ⟨a,h,k⟩ := sh i
  exact ⟨a,h,k.res r⟩

variable {w : ℝ}

lemma Shut.ray (i) (hw : 0 ≤ w) {d e} (h : e - S.rays.ray i true w = d) (l : d ≤ e) :
    IsIso ((Γ (S.slot 1 ps)).map (homOfLE l)) := by
  obtain ⟨a,u,k⟩ := sh i
  subst d
  let b : Cut Pole := ⟨w • B,Scenic.Bn hw⟩
  have hi := iso_pin S 1 i (p := span a u) (q := b) (Scenic.apart_pins (by simp) _ _) k e
  change IsIso ((sections ..).map (inc (S.slot 1 ps) (STw.ordPin ℓ i b) e))
  infer_instance

def twos : Chart Bool := ⟨fun _ => ⟨{true},by simp⟩⟩

lemma Shut.bump (hw : 0 ≤ w) {d} (l : d ≤ d + S.rays.bump twos w) :
    IsIso ((Γ (S.slot 1 ps)).map (homOfLE l)) := by
  have e : S.rays.bump twos w = S.rays.ray false true w + S.rays.ray true true w := by
    simp [RayData.bump,twos, Patch.toFinset]
    rw [show Fintype.ofFinite Bool = (inferInstance : Fintype Bool) from Subsingleton.elim ..,
      Fintype.sum_bool,add_comm]
  let b := d + S.rays.ray false true w
  have h : d ≤ b := le_add_of_nonneg_right (map_nonneg _ hw)
  have k : b ≤ d + S.rays.bump twos w := by
    rw [e,← add_assoc]
    exact le_add_of_nonneg_right (map_nonneg _ hw)
  have i := sh.ray false hw (add_sub_cancel_right ..) h
  have j := sh.ray true hw (by rw [e,← add_assoc,add_sub_cancel_right]) k
  rw [show homOfLE l = homOfLE h ≫ homOfLE k from rfl,Functor.map_comp]
  exact IsIso.comp_isIso

lemma Shut.epi (r : S.Restr ps qs) (reg : Regular (S.X 1) qs) (d) :
    Epi ((Γmap (QSlot.res _ _ _ (r 1))).app d) := by
  let f := Γmap (QSlot.res _ _ _ (r 1))
  obtain ⟨z,hz,hi⟩ := ((eventually_ge_atTop 0).and (S.rays.eventually_high.mp
    (reg.epi_high (S.isPMat 1).conc_high) d twos)).exists
  let e := d + S.rays.bump twos z
  have ef : Epi (f.app e) := by
    have g := congrArg (fun a => (Γmap a).app e) (π_res _ _ _ (r 1))
    rw [Γmap_comp,NatTrans.comp_app] at g
    exact epi_of_epi_fac g
  have l : d ≤ e := le_add_of_nonneg_right (map_nonneg _ hz)
  have i := sh.bump hz l
  have j := (sh.res r).bump hz l
  have g := f.naturality (homOfLE l)
  rw [← IsIso.comp_inv_eq] at g
  change Epi (f.app d)
  rw [← g]
  infer_instance

end

lemma pruning_span {ps : List (Cut (STw ℓ Bool))} {s c i}
    (h : Sense.Pruning ps s c) (hi : i ∈ s)
    {a : ℝ} (ha : 0 ≤ a) :
    Sense.Pruning (STw.ordPin ℓ i (span a ha) :: ps) (s.erase i) (c * a) := by
  let p := (TMap.ofHom (ordinary (RefinedPole ℓ))).cut (span a ha)
  have e : mass p.val = a := by
    change mass (ordinary _ (a • Pole.H)) = _
    simp [Pole.H]
  rw [Sense.ordPin_base]
  have k := h.pin hi p
  rw [e] at k
  exact k

variable {q : Pulse}

namespace Proper
variable (h : Proper T q)
section
variable (ℓ)
abbrev ruler := STw.ordPin ℓ false (span q.L h.L_nn)
abbrev tooth := STw.ordPin ℓ true (span q.d h.d_pos.le)
abbrev hinge := h.spur_good.first.stampK ℓ
abbrev slot := [h.ruler ℓ,h.tooth ℓ]
abbrev notch := [h.hinge ℓ,h.tooth ℓ]
end

lemma tooth_stamp : h.spur_good.second.stampK ℓ = h.tooth ℓ :=
  h.spur_good.second.straightK rfl

lemma hinge_edge :
    h.hinge ℓ = LegTwist.edgeCut false true ⟨q.S,h.S_nn⟩ :=
  h.spur_good.first.switchK (by decide)

lemma slot_pruning : Sense.Pruning (h.slot ℓ) ∅ (q.d * q.L) := by
  have g : Sense.Pruning [h.tooth ℓ] {false} q.d := by
    rw [← one_mul q.d]
    exact pruning_span .nil (by decide) _
  exact pruning_span g (by decide) _

lemma notch_pruning : Sense.Pruning (h.notch ℓ) ∅ (q.d * q.S.mu) := by
  have g : Sense.Pruning [h.tooth ℓ] {false} q.d := by
    rw [← one_mul q.d]
    exact pruning_span .nil (by decide) _
  rw [notch,h.hinge_edge]
  exact g.seam (by decide) (by decide) _
    (.of_edge (h.bpay.compact h.S_nn))

lemma restrict : S.Restr (h.slot ℓ) (h.notch ℓ) := by
  intro x p hp
  simp only [slot,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · rw [notch,h.hinge_edge]
    exact (hinged_rev S x (by decide) h.prefix_guard).kill
  · exact killed _ (by simp [notch])

lemma onto (D) :
    Epi ((Γmap (res _ _ _ (h.restrict S 1))).app D) := by
  apply Shut.epi _ _ (h.notch_pruning.regular S 1)
  rintro (_|_)
  · exact ⟨q.L,_,fun _ => killed _ List.mem_cons_self⟩
  · exact ⟨q.d,_,fun _ => killed _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

lemma match_notch {C : Obj S.P}
    {x : C ⟶ Deck S q.spur.start.halt}
    {z : C ⟶ Deck S q.spur.finish.halt}
    (j : Journey S h.spur_good x z) :
    Hops (h.notch ℓ) (ρ q.audit) x z := by
  let s := q.spur.second
  let d := s.paddedDen q.spur.mid
  let c := s.paddedCharge q.spur.pen
  have g : Hops (h.notch ℓ) (ρ q.platform + ρ d) x z := by
    obtain ⟨y,v,f,t,e⟩ := j
    have e' : v = z := e.eq
    subst v
    rw [← map_add]
    apply Hops.trans
      (Hops.mono (Hops.smaller f (restrict_head _ _ _)) ((ρ).monotone' h.tally_le))
    unfold TripStep at t
    rw [h.tooth_stamp] at t
    exact Hops.mono (Hops.smaller t (restrict_tail _ _ _))
      ((ρ).monotone' (add_le_add h.arrival le_rfl))
  have D := h.spur_good.second.division_pad S h.spur_good.mid h.spur_good.pen 1
  rw [h.tooth_stamp] at D
  rw [show q.audit = q.platform + c from q.audit_eq,map_add]
  exact g.both.exchange (p := ⟨ρ d,D.nonneg⟩) ((ρ).monotone' h.entrance) ((ρ).monotone' h.arrival)
    (map_nonneg (ρ) (add_nonneg h.spur_good.second.charge h.spur_good.pen.extra))
    (D.slides.descend (restrict_tail _ _ _))

abbrev rate (R : Realization) (q : Pulse) :=
  ENNReal.ofReal ((q.L - q.S.mu) * q.d / R.b^2)

lemma cost (hn : S.n ≠ 0) (D) {C : Obj S.P}
    (e : C ⟶ (Γ (S.slot 1 (h.slot ℓ))).obj D)
    (he : e ≫ (Γmap (res _ _ _ (h.restrict S 1))).app D = 0) :
    S.len.rk e ≤ rate R q := by
  let x := S.len ((Γ (S.slot 1 (h.slot ℓ))).obj D)
  let y := S.len ((Γ (S.slot 1 (h.notch ℓ))).obj D)
  have i : S.len.rk e + y ≤ x := by
    have := h.onto S D
    have r := S.len.rk_add_rk_le_rk_comp_add_len e
      ((Γmap (res _ _ _ (h.restrict S 1))).app D)
    rwa [he,S.len.rk_zero,zero_add,S.len.rk_of_epi ((Γmap _).app D)] at r
  have fx : x ≠ ⊤ := S.len_slot_finite 1 (h.slot_pruning.regular S 1) D
  have fy : y ≠ ⊤ := S.len_slot_finite 1 (h.notch_pruning.regular S 1) D
  rw [rate,show (q.L - q.S.mu) * q.d / R.b^2 = x.toReal - y.toReal from ?_,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal fx,
    ENNReal.ofReal_toReal fy]
  · exact (ENNReal.add_le_add_iff_right fy).mp (i.trans le_tsub_add)
  · rw [show x.toReal = _ by exact S.len_slot_full 1 hn h.slot_pruning D,
        show y.toReal = _ by exact S.len_slot_full 1 hn h.notch_pruning D]
    have a : Fintype.card (1 : Wrd Bool).ι = 1 := Fintype.card_unit
    simp [a]; ring

def note (ps) {a b} (u : a ≤ b) : (Γ (S.X 1)).obj a ⟶ (Γ (S.slot 1 ps)).obj b :=
  (Γ _).map (homOfLE u) ≫ (Γmap (π _ _)).app _

abbrev record {i : Bool} (p : Port i) (u : p.halt.padded ≤ q.audit) :
    Deck S p.halt ⟶ (Γ (S.slot 1 (h.slot ℓ))).obj (ρ q.audit) :=
  note S _ ((ρ).monotone' u)

lemma discrepancy {ps qs} {a b j} {C : Obj S.P}
    {x : Sect C (S.X 1) a} {z : Sect C (S.X 1) b}
    (r : S.Restr ps qs) (v : Hops qs j x z) :
    (z ≫ note S ps v.both.right - x ≫ note S ps v.both.left) ≫
       (Γmap (res _ _ _ (r 1))).app _ = 0 := by
  unfold note
  rw [Preadditive.sub_comp,sub_eq_zero]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app, ← Γmap_comp,π_res, (Γmap (π _ qs)).naturality,
    (Γmap (π _ qs)).naturality,← Category.assoc,← Category.assoc x]
  exact v.both.climbs.symm

include h

lemma start : q.spur.start.halt.padded ≤ q.audit := h.entrance.trans h.toAudit

lemma finish : q.spur.finish.halt.padded ≤ q.audit := h.arrival.trans h.toAudit

lemma spread (hn : S.n ≠ 0) {C : Obj S.P}
    {x : C ⟶ Deck S q.spur.start.halt}
    {z : C ⟶ Deck S q.spur.finish.halt}
    (j : Journey S h.spur_good x z) :
    S.len.rk (z ≫ h.record S q.spur.finish h.finish - x ≫ h.record S q.spur.start h.start) ≤ rate R q := by
  exact h.cost S hn _ _ (discrepancy S (h.restrict S) (h.match_notch S j))

end Proper

/-! ## Audit readout -/

section
variable (R) (q : Pulse)

abbrev ticketType := q.spur.start.page R q.toCouple ⟶ q.spur.finish.page R q.toCouple

/-- Target of error -/
abbrev front := q.bands R (q.p-q.t) (q.p+q.t) 0 q.d

abbrev pane := q.bands R q.auditStart q.auditX.t 0 q.d

abbrev offset := q.bands R q.auditStart (q.p+q.t) 0 q.d

def shift : q.front R ⟶ q.offset R :=
  (q.K R).map (crop R q.x (q.p-q.t) (q.p+q.t) q.auditStart (q.p+q.t)) (𝟙 _)

def left : q.spur.start.page R q.toCouple ⟶ q.front R :=
  (q.K R).map (crop R q.x q.p (q.p+q.t) (q.p-q.t) (q.p+q.t)) (crop R q.y 0 q.u 0 q.d)

def right : q.spur.finish.page R q.toCouple ⟶ q.front R :=
  (q.K R).map (crop R q.x (q.p-q.t) q.z (q.p-q.t) (q.p+q.t)) (𝟙 _)

def thin : q.pane R ⟶ q.offset R :=
  (q.K R).map (crop R q.x q.auditStart q.auditX.t q.auditStart (q.p+q.t)) (𝟙 _)

def diff (g : q.ticketType R) := g ≫ q.right R - q.left R

lemma audit_shape : ρ q.audit = shape ℓ q.auditX.pole q.auditY.pole :=
  xy_boost ..

end

variable (t : q.Sight R ℓ)
namespace Proper
variable (h : Proper T q)

lemma desc : t.Desc [APcut ℓ q.auditStart q.auditX.t] [APcut ℓ 0 q.d] (h.slot ℓ) := by
  have x : Files ℓ (AP q.auditStart q.auditX.t) q.auditX.pole _ :=
    (q.auditX.b.loads _).files _
  have y : Files ℓ (AP 0 q.d) q.auditY.pole _ :=
    (q.auditY.b.loads _).files _
  have ex : step false (APcut ℓ q.auditStart q.auditX.t) = h.ruler ℓ := by
    apply Subtype.ext
    rw [Files.step_val x, ruler, pin_val, AP,Pane.band_depth]
    rw [show q.auditX.t - q.auditStart = q.L from add_sub_cancel_left ..,
      posPart_eq_self.mpr h.L_nn]
    rfl
  have ey : step true (APcut ℓ 0 q.d) = h.tooth ℓ := by
    apply Subtype.ext
    rw [Files.step_val y,tooth,pin_val, AP,Pane.band_depth,sub_zero,
      posPart_eq_self.mpr h.d_pos.le]
    rfl
  apply t.descBoth (h.slot_pruning.regular t.S 1)
  simp [ex,ey,slot]

abbrev display : t.δ.obj (q.pane R) ≅ (Γ (t.S.slot 1 (h.slot ℓ))).obj (ρ q.audit) :=
  t.openBoth q.audit_shape ((q.auditX.b.loads _).files _)
    ((q.auditY.b.loads _).files _) (h.desc t)

def output := (h.display t).inv ≫ t.δ.map (q.thin R)

variable {i : Bool}
variable (R q) in
def glanceBoth : q.web R q.auditX.pole q.auditY.pole ⟶ q.pane R :=
  (q.K R).map (glance R q.x _ _ _) (glance R q.y _ _ _)

variable (R q) in
def trim (p : Port i) : p.page R q.toCouple ⟶ q.offset R :=
  (q.K R).map (crop R q.x _ _ _ _) (crop R q.y _ _ _ _)

include h

lemma glass :
    t.δ.map (glanceBoth R q) ≫ (h.display t).hom =
    (t.tube q.audit_shape).hom ≫ (Γmap (π _ (h.slot ℓ))).app _ :=
  t.read_openBoth ..

lemma trim_code (p : Port i) (u : p.halt.padded ≤ q.audit)
    (x : q.auditStart ≤ p.s false) (x' : q.p+q.t ≤ p.t false)
    (y : 0 ≤ p.s true) (y' : q.d ≤ p.t true) :
    p.encode t ≫ t.δ.map (trim R q p) = h.record t.S p u ≫ h.output t := by
  have a : p.boosted false ≤ q.auditX.pole := by
    simpa [p.padded_eq,audit,Scenic.ux,Scenic.uy] using ((Twist.le_def ..).mp u).1 false
  have b : p.boosted true ≤ q.auditY.pole := by
    simpa [p.padded_eq,audit,Scenic.ux,Scenic.uy] using ((Twist.le_def ..).mp u).1 true
  let f := (q.K R).map ((q.wx R).go a) ((q.wy R).go b)
  have ex : glance R q.x q.auditX.pole q.auditStart q.auditX.t ≫
      crop R q.x q.auditStart q.auditX.t q.auditStart (q.p+q.t) =
      glance R q.x q.auditX.pole q.auditStart (q.p+q.t) :=
    Pane.read_crop _ (R.binary_sWire _) le_rfl h.audit_end ((q.auditX.b.loads _).below _)
  have m : p.printPage R q.toCouple ≫ trim R q p = f ≫ glanceBoth R q ≫ q.thin R := by
    rw [Port.printPage,trim,glanceBoth,thin,← Kronecker.map_comp,
      ← Kronecker.map_comp,Category.comp_id,ex]
    unfold f
    rw [← Kronecker.map_comp]
    exact congrArg₂ (q.K R).map
      (glance_crop _ (p.loads _) (q.auditX.b.loads _) a x x')
      (glance_crop _ (p.loads _) (q.auditY.b.loads _) b y y')
  rw [← cancel_epi (p.launch t).hom,Port.launch_encode_assoc, ← t.δ.map_comp,m,
    t.δ.map_comp,t.δ.map_comp,record,note,output]
  rw [Category.assoc ((Γ _).map _),← Category.assoc (p.launch t).hom, Port.launch]
  have n : t.δ.map f ≫ (t.tube q.audit_shape).hom =
      (t.tube p.entry).hom ≫ (Γ _).map (homOfLE ((ρ).monotone' u)) :=
    t.tube_go _ _ a b _
  rw [← n,Category.assoc (t.δ.map _)]
  rw [← Category.assoc (t.tube q.audit_shape).hom, ← h.glass t,Category.assoc,
    Iso.hom_inv_id_assoc]

lemma offset_le : q.auditStart ≤ q.p - q.t := by
  unfold auditStart; linarith [h.t_nn]

variable (R)

lemma left_trim :
    q.left R ≫ q.shift R = trim R q q.spur.start := by
  rw [left,shift,← Kronecker.map_comp,Category.comp_id]
  have e := Pane.crop_comp (.infinite ()) (R.binary_sWire (realAxis q.x))
    (show Set.Ico q.p (q.p+q.t) ∩ Set.Ico q.auditStart (q.p+q.t) ⊆ Set.Ico (q.p-q.t) (q.p+q.t)
      from Set.inter_subset_left.trans
        (Set.Ico_subset_Ico (sub_le_self _ h.t_nn) le_rfl))
  exact congrArg₂ (q.K R).map e rfl

omit h in
lemma right_trim :
    q.right R ≫ q.shift R = trim R q q.spur.finish := by
  rw [right,shift,← Kronecker.map_comp,Category.comp_id]
  have e := Pane.crop_comp (.infinite ()) (R.binary_sWire (realAxis q.x))
    (show Set.Ico (q.p-q.t) q.z ∩ Set.Ico q.auditStart (q.p+q.t) ⊆ Set.Ico (q.p-q.t) (q.p+q.t)
      from fun _ h => ⟨h.1.1,h.2.2⟩)
  exact congrArg₂ (q.K R).map e (Pane.crop_id _ (R.binary_sWire _) _ _).symm

lemma split_shift : IsSplitMono (q.shift R) := by
  refine ⟨⟨(q.K R).map
    (crop R q.x q.auditStart (q.p+q.t) (q.p-q.t) (q.p+q.t)) (𝟙 _), ?_⟩⟩
  rw [shift,← Kronecker.map_comp,Category.comp_id,
    crop,Pane.crop_comp _ (R.binary_sWire _)
      (Set.inter_subset_left.trans (Set.Ico_subset_Ico h.offset_le le_rfl)),
    Pane.crop_id _ (R.binary_sWire _),Kronecker.map_id]

variable {R}

lemma bound_delta {g : q.ticketType R} (hg : Ticket h.spur_good g) (hn : t.n ≠ 0) :
    t.S.len.rk (t.δ.map (q.diff R g)) ≤ rate R q := by
  obtain ⟨z,j⟩ := h.spur_good.journey t.S (𝟙 _)
  have G := hg ℓ t j
  have l := h.trim_code t q.spur.start h.start
    (h.offset_le.trans (sub_le_self _ h.t_nn)) le_rfl le_rfl h.read
  have r := h.trim_code t q.spur.finish h.finish h.offset_le h.z_ge le_rfl le_rfl
  have s := h.spread t.S hn j
  rw [Category.id_comp] at G s
  have := h.split_shift R
  have := h.spur_good.start.epi t
  have : t.test.Additive :=
    inferInstanceAs (((R.refine ℓ).point t.S.B t.n).Additive)
  have : t.δ.Additive := by unfold Sight.δ Obj.toReps; infer_instance
  rw [← t.S.len.rk_comp_mono _ (t.δ.map (q.shift R)),
    ← t.S.len.rk_epi_comp (q.spur.start.encode t),
    ← t.δ.map_comp, diff, Preadditive.sub_comp,Category.assoc,h.left_trim R,
    right_trim R,t.δ.map_sub,t.δ.map_comp,Preadditive.comp_sub,
    ← Category.assoc,G,Category.assoc,r,l,← Category.assoc,← Preadditive.sub_comp]
  exact (t.S.len.rk_comp_le_left ..).trans s

lemma bound_eye {g : q.ticketType R} (hg : Ticket h.spur_good g) :
    (R.eyeLen ℓ t.n).rk ((R.eye ℓ t.n).map (q.diff R g).raw) ≤ rate R q := by
  by_cases e : t.n = 0
  · rw [e,(R.eye_zero ℓ _).eq_of_src ((R.eye ℓ 0).map _) 0, Len.rk_zero]
    exact bot_le
  · rw [← Len.rk_comp_mono _ _ (t.glass (q.front R)).hom,t.glass_map,
      Len.rk_epi_comp, Len.rk_map_eq_precomp]
    exact h.bound_delta t hg e

end Proper
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse
