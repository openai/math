module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco.Tariff

/-!
# Contacts with spectators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} {p : Primes}
variable {C : Type*} [Category* C] [Abelian C]

open Limits

/-! ## Global regularity, concentration and RR pricing -/

section

variable [Fintype I] [LinearOrder I]
variable {X : Sh I (T I p) C} {c : ℝ} {P : Box I p} {D : T I p}
variable {x y : I} {E Q : Cut Seam} {F : Level}

/-- Just the spectator pins. -/
def sides (P : Box I p) (x y : I) : Box I p where
  active := ({x,y} : Set I)ᶜ
  d := P.d

/-- Regular with slot cohomology concentrated at zero. -/
structure Firm (X : Sh I (T I p) C) (ps : List (Job I p)) : Prop where
  regular : QSlot.Regular X ps
  concentrated (D : T I p) : Concentrated (QSlot X ps) D

omit [LinearOrder I] in
lemma sides_nodup (ne : x ≠ y) : (x :: y :: (sides P x y).members).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, Row.mem_members]
  refine ⟨by simp [sides, ne], by simp [sides], Finset.nodup_toList _⟩

lemma sides_card (ne : x ≠ y) :
    Nat.card I = (sides P x y).pins.length + 2 := by
  have : Finset.univ = (x :: y :: (sides P x y).members).toFinset := by
    ext i; simp [sides]; tauto
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, this,
    List.toFinset_card_of_nodup (sides_nodup ne)]
  simp [Row.pins]

private lemma firm (ne : x ≠ y) (a b : Job I p)
    (hr : QSlot.Regular X (a :: b :: (sides P x y).pins))
    (he : Expected (RΓ X) (a :: b :: (sides P x y).pins)) :
    Firm X (a :: b :: (sides P x y).pins) := by
  refine ⟨hr, fun D => hr.concentrated_iff.mpr ?_⟩
  have h := he.le D
  rw [sides_card (P := P) ne, List.length_cons, List.length_cons, sub_self] at h
  exact h

variable [LengthInf C] [HasColimitsOfShape (Cut ℝ) C]
variable [HasExactColimitsOfShape (Cut ℝ) C]

variable (eco : Eco X c) (ne : x ≠ y)
include eco ne

private lemma firm_forest (a b : Job I p) (f : MarkedForest (a :: b :: (sides P x y).pins)) :
    Firm X (a :: b :: (sides P x y).pins) :=
  firm ne _ _ (eco.regular f) (eco.price.frame.forest .seam f)

lemma firm_rectangle (a b : Axe p) :
    Firm X (unaryCut x a :: unaryCut y b :: (sides P x y).pins) := by
  obtain ⟨hx,hd⟩ := List.nodup_cons.mp (sides_nodup (P := P) ne)
  refine firm_forest eco ne _ _ ?_
  exact ((((sides P x y).oriented 0).cons (.mark ⟨_,rfl⟩) (List.nodup_cons.mp hd).1).cons
    (.mark ⟨_,rfl⟩) hx).forest

lemma firm_strip (b : Axe p) (ck : E.val.Compact) :
    Firm X (seamCut x y E :: unaryCut y b :: (sides P x y).pins) := by
  obtain ⟨hx,hd⟩ := List.nodup_cons.mp (sides_nodup (P := P) ne)
  refine firm_forest eco ne _ _ ?_
  exact ((((sides P x y).oriented (fun i => if i=x then 1 else 0)).cons
    (.mark ⟨_,rfl⟩) (List.nodup_cons.mp hd).1).cons
    (.edge y (by simp [ne.symm]) ⟨_,.of_edge ck,rfl⟩) hx).forest

lemma firm_dyad (h : Dyad F E Q) :
    Firm X (seamCut x y E :: seamCut x y Q :: (sides P x y).pins) := by
  let r := sides P x y
  have ok (l : List (Job I p)) (hl : l.Sublist r.pins) :
      Expected (RΓ X) (seamCut x y E :: seamCut x y Q :: l) := by
    obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.mp hl
    refine eco.bonus.expected_of_free ((x :: y :: t).toFinset : Set I) ?_ ?_
    · have nd : (x :: y :: t).Nodup :=
        (sides_nodup ne).sublist ((ht.cons_cons _).cons_cons _)
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
      simp
    intro i hi
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact (eco.bonus.free_rule (h.ruleX ne)).subperm
        (((List.nil_sublist _).cons_cons _).cons_cons _).subperm
    · exact (eco.bonus.free_rule (h.ruleY ne)).subperm
        (((List.nil_sublist _).cons_cons _).cons_cons _).subperm
    · apply (eco.bonus.free_mark i (stamp (r.d i))).mem
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))
  refine firm ne _ _ (eco.sheaf.regular (.of_sublist ?_)) (ok _ (.refl _))
  intro l hl
  cases hl with
  | cons _ hq =>
    exact (firm_strip (P := P) eco ne 0 h.ck').regular.clean _
      (hq.trans ((List.sublist_cons_self ..).cons_cons _)).subperm
  | cons_cons _ he =>
    cases he with
    | cons _ ht =>
      exact (firm_strip (P := P) eco ne 0 h.ck).regular.clean _
        ((ht.trans (List.sublist_cons_self ..)).cons_cons _).subperm
    | cons_cons _ ht => exact (ok _ ht).ge

variable [SubobjectComplete C]

private lemma price (P : Box I p) (a b : Job I p)
    (h : Firm X (a :: b :: (sides P x y).pins)) :
    elen ((Γ (QSlot X (a :: b :: (sides P x y).pins))).obj D) =
      factor c P x y * ENNReal.ofReal
        (a.val.width x * b.val.width y + b.val.width x * a.val.width y -
          (a.val.seam x y).cross (b.val.seam x y)) := by
  obtain ⟨D,rfl⟩ : ∃ D', D = D' + a.val + b.val := ⟨D-b.val-a.val, by abel⟩
  classical
  have ea := eco.agrees (sides P x y)
  rw [show (sides P x y).active.toFinsetᶜ = {x,y} by ext; simp [sides],
    show (sides P x y).active.toFinset = (Finset.univ.erase x).erase y by
      ext; simp [sides]; tauto] at ea
  rw [← ENNReal.ofReal_toReal (a := elen _) (eco.price.ok_slot h.regular _),
    factor, ← ENNReal.ofReal_mul (show 0 ≤ c * ∏ i ∈ (Finset.univ.erase x).erase y, mass (P.d i).val from ea.nonneg)]
  congr 1
  refine (eco.price.len_slot_of_concentrated h.regular (h.concentrated _)).trans ?_
  rw [ea.isLES.euler_cons, ea.isLES.euler_cons, ea.isLES.euler_cons,
    add_sub_cancel_right, add_sub_right_comm _ b.val a.val,
    add_sub_cancel_right, add_sub_cancel_right]
  rw [ea.rr_pair ne, ea.rr_pair ne, ea.rr_pair ne, ea.rr_pair ne]
  rw [← mul_sub, ← mul_sub, ← mul_sub]
  congr 1
  simp [Seam.rrEnergy_eq, Profile.energy_add]
  rw [Profile.BV.cross_add_left (Seam.bv _) (Seam.bv _) (Seam.bv _)]
  ring

lemma price_rectangle (P : Box I p) (a b : Axe p) :
    elen ((Γ (QSlot X (unaryCut x a :: unaryCut y b :: (sides P x y).pins))).obj D) =
      factor c P x y * (em a * em b) := by
  rw [price eco ne P _ _ (firm_rectangle eco ne _ _)]
  simp [ne, ne.symm, em, ENNReal.ofReal_mul (map_nonneg _ a.property)]

lemma price_strip (P : Box I p) (b : Axe p) (ck : E.val.Compact) :
    elen ((Γ (QSlot X (seamCut x y E :: unaryCut y b :: (sides P x y).pins))).obj D) =
      factor c P x y * (em E * em b) := by
  rw [price eco ne P _ _ (firm_strip eco ne b ck)]
  simp [ne, em, ENNReal.ofReal_mul (map_nonneg _ E.property)]

/-- Length of a two-edge contact, every twist, including spectators. -/
lemma price_dyad (P : Box I p) (h : Dyad F E Q) :
    elen ((Γ (QSlot X (seamCut x y E :: seamCut x y Q :: (sides P x y).pins))).obj D) =
      factor c P x y * ENNReal.ofReal (E.val.contact Q.val) := by
  rw [price eco ne P _ _ (firm_dyad eco ne h)]
  simp [ne]
  rw [show mass (rev Q.val) = Q.val.nu by exact Profile.mu_transpose _,
    show mass (rev E.val) = E.val.nu by exact Profile.mu_transpose _]
  rfl

end

/-! ## Anchored slots: transport across padding -/

section

namespace High

def sail (p : Primes) (r : ℝ) : Axe p :=
  cutMap (ordinary _) ⟨Pole.band 0 r, Pole.band_nonneg 0 r⟩

lemma sail_apart (r : ℝ) {a : Axe p} (h : Stone a) : apart (sail p r).val a.val := by
  obtain ⟨b,pin,le⟩ := h
  apply Apart.symm
  rw [← abs_of_nonneg a.property] at le
  refine RefinedPole.apart_of_abs_le _ le ?_
  rintro (x|z)
  · exact .inr (Pole.band_inl ..)
  · exact .inl (pin _)

lemma sail_mass (r : ℝ) : mass (sail p r).val = r⁺ :=
  (RefinesPole.mass_ordinary ..).trans (by simp)

variable [Fintype I]

def haul (s : Finset I) (r : ℝ) : T I p :=
  ∑ i ∈ s, (unaryCut i (sail p r)).val

omit [Fintype I] in
lemma haul_le (s : Finset I) (r : ℝ) (D : T I p) : D ≤ D + haul s r :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Subtype.property _))

lemma wide (D : T I p) :
    ∀ᶠ r in atTop, (D + haul Finset.univ r).Wide := by
  obtain ⟨w,_,hw⟩ := D.exists_wideWith_gain 0
  filter_upwards [eventually_ge_atTop w] with r hr
  apply hw
  · simp [Twist.Null,haul]
  · classical
    intro i
    simp [haul,Finset.sum_apply,Twist.width_unary,sail_mass]
    exact hr.trans (le_posPart r)

lemma lofty (D : T I p) (L) :
    ∀ᶠ r in atTop, Corners L (D + haul Finset.univ r) Twist.Wide := by
  induction L generalizing D with
  | nil => simpa using wide D
  | cons a l ih =>
    filter_upwards [ih D, ih (D-a.val)] with r h k
    exact (Corners.cons _).mpr ⟨h, by rwa [add_sub_right_comm]⟩

variable {X : Sh I (T I p) C} {c : ℝ} {P : Box I p} {L : List (Job I p)}

structure Anchored (X : Sh I (T I p) C) (L : List (Job I p)) : Prop where
  regular : QSlot.Regular X L
  bound (i : I) : ∃ a, Stone a ∧ QSlot.Killed (QSlot X L) (unaryCut i a)

variable [LinearOrder I] [LengthInf C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

-- This construction, in particular sq, lofty, Anchored.sail_isIso and
-- Anchored.isIso, copies/adapts Absolute/Eco (corners through breeze_iso),
-- here using time band anchors instead of west pole padding.
private lemma sq {Z : Type*} [Category* Z] [HasZeroMorphisms Z]
    {A B D E : Z} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ E} {b : D ⟶ E}
    (s : IsPullback t l r b) (hl : l = 0) (hr : r = 0) : IsIso t := by
  have e : 𝟙 B ≫ r = 0 ≫ b := by rw [hr,zero_comp,comp_zero]
  refine ⟨s.lift _ _ e, s.hom_ext ?_ ?_, s.lift_fst ..⟩
  · rw [Category.assoc, s.lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, s.lift_snd, comp_zero,hl,comp_zero]

variable (eco : Eco X c)
include eco

lemma Anchored.sail_isIso (h : Anchored X L) (i : I) (r : ℝ) (D : T I p) :
    IsIso ((Γ (QSlot X L)).map (stepR D (unaryCut i (sail p r)))) := by
  obtain ⟨a,ha,k⟩ := h.bound i
  have b := h.regular.crt eco.sheaf (eco.price.frame.cr i (sail_apart r ha))
  let f := (QSlot X L).map (stepR D (unaryCut i (sail p r)))
  have : IsIso f := sq (b.1 D) (k.eq_zero _ le_rfl) (k.eq_zero _ le_rfl)
  exact inferInstanceAs (IsIso ((sections I C).map f))

lemma Anchored.isIso (h : Anchored X L) (s : Finset I) (r : ℝ)
    {D E} (le : D ≤ E) (e : E = D + haul s r) :
    IsIso ((Γ (QSlot X L)).map (homOfLE le)) := by
  induction s using Finset.induction_on generalizing E with
  | empty =>
    simp [haul] at e
    subst E
    exact inferInstanceAs (IsIso ((Γ (QSlot X L)).map (𝟙 D)))
  | @insert i s hi ih =>
    have e' : E = D + haul s r + (unaryCut i (sail p r)).val := by
      rw [e, haul, Finset.sum_insert hi, add_comm (unaryCut ..).val, ← add_assoc]
      rfl
    clear e
    subst E
    have m := ih (haul_le s r D) rfl
    have n := h.sail_isIso eco i r (D + haul s r)
    rw [show homOfLE le = homOfLE (haul_le s r D) ≫ stepR _ _ from rfl, Functor.map_comp]
    infer_instance

lemma anchors_box (active : P.active = univ) :
    Anchored X P.pins :=
  ⟨eco.pins P, fun _ => ⟨_, stone_stamp _, QSlot.killed X (P.pin_mem (by simp [active]))⟩⟩

variable {x y : I} {a b : Axe p} {E Q : Cut Seam} {F : Level}

omit eco [LengthInf C] [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] in
private lemma anchors {A B : Job I p} (reg : Firm X (A :: B :: (sides P x y).pins))
    (ha : Stone a) (hb : Stone b)
    (hx : QSlot.Killed (QSlot X (A :: B :: (sides P x y).pins)) (unaryCut x a))
    (hy : QSlot.Killed (QSlot X (A :: B :: (sides P x y).pins)) (unaryCut y b)) :
    Anchored X (A :: B :: (sides P x y).pins) := by
  refine ⟨reg.regular, fun i => ?_⟩
  by_cases ex : i = x
  · exact ⟨a,ha,ex.symm ▸ hx⟩
  by_cases ey : i = y
  · exact ⟨b,hb,ey.symm ▸ hy⟩
  exact ⟨stamp (P.d i), stone_stamp _, QSlot.killed X (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ ((sides P x y).pin_mem (by simp [sides,ex,ey]))))⟩

lemma anchors_rectangle (ne : x ≠ y) (ha : Stone a) (hb : Stone b) :
    Anchored X (unaryCut x a :: unaryCut y b :: (sides P x y).pins) :=
  anchors (firm_rectangle eco ne ..) ha hb (QSlot.killed X (by simp)) (QSlot.killed X (by simp))

omit eco in
lemma stone_guard (R S : Rx) : Stone (guard p F R S) :=
  ⟨⟨_,leastGuard_nonneg F R S⟩,leastGuard_pin F R S,le_rfl⟩

private lemma annex {A B B' r : Job I p} (h : (phaseBonus p).Rule A B' r) (le : B ≤ B') :
    QSlot.Killed (QSlot X (A :: B :: L)) r := by
  refine (eco.bonus.killed_pair eco.sheaf h).res ?_
  simp only [List.forall_mem_cons]
  exact ⟨QSlot.killed X (by simp), (QSlot.killed X (by simp)).mono le, by simp⟩

lemma anchors_strip (ne : x ≠ y) (hb : Stone b) (ck : E.val.Compact) :
    Anchored X (seamCut x y E :: unaryCut y b :: (sides P x y).pins) := by
  obtain ⟨a,pin,le⟩ := hb
  obtain ⟨F,lvl,al⟩ := (E.val.eventually_atLevel.and a.val.eventually_atLevel).exists
  exact anchors (firm_strip eco ne b ck) (stone_guard _ _) ⟨a,pin,le⟩
    (annex eco (guard_pin ne ck lvl a pin al) (map_rel (Twist.unaryHom y) le))
    (QSlot.killed X (by simp))

lemma anchors_dyad (ne : x ≠ y) (h : Dyad F E Q) :
    Anchored X (seamCut x y E :: seamCut x y Q :: (sides P x y).pins) :=
  anchors (firm_dyad eco ne h) (stone_guard _ _) (stone_guard _ _)
    (annex eco (h.ruleX ne) le_rfl) (annex eco (h.ruleY ne) le_rfl)

end High

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
