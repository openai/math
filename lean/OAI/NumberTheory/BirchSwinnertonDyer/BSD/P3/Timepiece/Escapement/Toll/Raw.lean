module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Spectators

/-!
# Global costs via high sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} [Fintype I] {p : Primes}
variable {C : Type*} [Category* C] [Abelian C]

open Limits
variable [LengthInf C] [SubobjectComplete C]
variable {X : Sh I (T I p) C} {c : ℝ} {P : Box I p} {D : T I p}
variable {x y : I}

namespace High

open Eco Subobject
open scoped Topology

def join (X : Sh I (T I p) C) (D : T I p) (L : List (Job I p)) :=
  ⨆ a ∈ L, seed X D a

def raw (X : Sh I (T I p) C) (D : T I p) (L : List (Job I p)) : ℝ≥0∞ :=
  edefect ⊤ (join X D L)

variable {L K : List (Job I p)} {a : Job I p}

omit [LengthInf C] [SubobjectComplete C] in
lemma early {s t : T I p} (hs : s ≤ D) (ht : t ≤ D) (le : s ≤ t) :
    imageSubobject ((Γ X).map (homOfLE hs)) ≤ imageSubobject ((Γ X).map (homOfLE ht)) := by
  rw [← show homOfLE le ≫ homOfLE ht = homOfLE hs from rfl, Functor.map_comp,
    Subobject.image_comp, ← push_top ((Γ X).map (homOfLE ht))]
  exact push_mono _ le_top

omit [LengthInf C] [SubobjectComplete C] in
lemma past {t : T I p} (hs : t ≤ D) (a : Job I p) (le : t ≤ D - a.val) :
    imageSubobject ((Γ X).map (homOfLE hs)) ≤ seed X D a :=
  early hs _ le

omit [LengthInf C] in
lemma reaches (h : ∃ b ∈ L, b ≤ a) : seed X D a ≤ join X D L := by
  obtain ⟨b,hb,le⟩ := h
  exact le_iSup₂_of_le b hb (past _ b (sub_le_sub_left (show b.val ≤ a.val from le) D))

omit [LengthInf C] in
lemma join_cons : join X D (a :: L) = seed X D a ⊔ join X D L := by
  apply eq_of_forall_ge_iff; simp [join]

omit [LengthInf C] in
lemma join_append : join X D (L ++ K) = join X D L ⊔ join X D K := by
  apply eq_of_forall_ge_iff; simp [join, or_imp, forall_and]

lemma raw_zero (D : T I p) (L) : raw X D (0 :: L) = 0 := by
  unfold raw
  rw [join_cons]
  apply edefect_of_le
  apply le_sup_of_le_left
  suffices imageSubobject ((Γ X).map (𝟙 D)) ≤ seed X D 0 by
    rwa [(Γ X).map_id, image_eq_top_iff.mpr (inferInstance : Epi (𝟙 ((Γ X).obj D)))] at this
  apply past; simp

omit [LengthInf C] [SubobjectComplete C] in
lemma across (a b f : Job I p) (le : f ≤ a + b) :
    (seed X (D-a.val) b).push (QSlot.inc (Γ X) a D) ≤ seed X D f := by
  rw [seed, ← Subobject.image_comp, QSlot.inc, QSlot.inc, ← Functor.map_comp]
  refine past _ f ?_
  rw [← sub_add_eq_sub_sub]
  exact sub_le_sub_left (show f.val ≤ _ from le) D

lemma split (D : T I p) (a b) (L : List (Job I p)) :
    raw X D ((a+b) :: L) ≤ raw X D (a :: L) + raw X (D-a.val) (b :: L) := by
  unfold raw
  rw [join_cons (a := a)]
  refine (edefect_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [join_cons (a := a+b), edefect_sup_of_le _ le_sup_right, join_cons]
  refine le_trans ?_ (edefect_push_le (QSlot.inc (Γ X) a D) ⊤ _)
  rw [push_top, push_sup]
  refine edefect_mono le_rfl (sup_le_sup (across a b _ le_rfl) ?_)
  unfold join
  simp only [push_iSup]
  exact iSup₂_mono fun z _ => across a z z (show z.val ≤ a.val + z.val from le_add_of_nonneg_left a.property)

def wind : Ultrafilter ℝ := Ultrafilter.of atTop

def money (X : Sh I (T I p) C) (D : T I p) (L : List (Job I p)) : ℝ≥0∞ :=
  (wind.map (fun r => raw X (D + haul Finset.univ r) L)).lim

lemma climb (D : T I p) (L) :
    Tendsto (fun r => raw X (D + haul Finset.univ r) L) wind (𝓝 (money X D L)) :=
  (wind.map _).le_nhds_lim

lemma read {m : ℝ≥0∞} (h : ∀ᶠ r in atTop, raw X (D + haul Finset.univ r) L = m) :
    money X D L = m :=
  tendsto_nhds_unique_of_eventuallyEq (climb D L) tendsto_const_nhds (Ultrafilter.of_le _ h)

lemma coin_split (D : T I p) (L) (a b) :
    money X D ((a+b) :: L) ≤ money X D (a :: L) + money X (D-a.val) (b :: L) := by
  apply le_of_tendsto_of_tendsto' (climb ..) ((climb ..).add (climb ..))
  intro r
  have := split (X := X) (D+haul Finset.univ r) a b L
  rw [add_sub_right_comm] at this
  exact this

lemma weak (h : ∀ t ∈ K, ∃ s ∈ L, s ≤ t) :
    money X D L ≤ money X D K :=
  le_of_tendsto_of_tendsto' (climb ..) (climb ..)
    (fun _ => edefect_mono le_rfl (iSup₂_le fun _ ht => reaches (h _ ht)))

lemma same (h : ∀ t, t ∈ L ↔ t ∈ K) : money X D L = money X D K :=
  le_antisymm (weak fun t ht => ⟨_, (h t).mpr ht, le_rfl⟩)
    (weak fun t ht => ⟨_, (h t).mp ht, le_rfl⟩)

variable [LinearOrder I] [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable (eco : Eco X c)
include eco

lemma insert {a b r : Job I p}
    (hr : QSlot.Regular X [a,b]) (hk : QSlot.Killed (QSlot X [a,b]) r)
    (ha : ∃ s ∈ L, s ≤ a) (hb : ∃ s ∈ L, s ≤ b) :
    money X D L ≤ money X D (r :: L) := by
  refine le_of_tendsto_of_tendsto (climb ..) (climb ..) (Ultrafilter.of_le _ ?_)
  filter_upwards [lofty D [a,b]] with n h
  unfold raw
  rw [join_cons]
  refine edefect_mono le_rfl (sup_le ?_ le_rfl)
  refine (killed_seed hk).trans ?_
  rw [eco.kernel_drop hr h]
  refine iSup₂_le fun z hz => ?_
  simp at hz
  rcases hz with rfl|rfl
  · exact reaches ha
  · exact reaches hb

lemma quotient (hr : QSlot.Regular X L) (h : Corners L D Twist.Wide) :
    raw X D (K ++ L) = edefect ⊤ ((join X D K).push (drop X L D)) := by
  have epi := (eco.projection hr h).epi
  have t : (⊤ : Subobject _).push (drop X L D) = ⊤ := by
    rw [push_top, image_eq_top_iff]
    exact epi
  unfold raw
  rw [join_append, ← t, edefect_push, pull_push, eco.kernel_drop hr h, sup_comm]
  rfl

-- Cf. Breeze.push_seed and up_ideal: images transport in a commuting
-- square whose source transition (at bottom of cut) is epi.
omit eco [LengthInf C] [SubobjectComplete C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C] in
private lemma transport {U V W Z : C} (f : U ⟶ V) (g : W ⟶ Z)
    (u : U ⟶ W) (v : V ⟶ Z) (h : f ≫ v = u ≫ g) (t : Epi u) :
    (imageSubobject f).push v = imageSubobject g := by
  rw [← Subobject.image_comp,h,Subobject.image_comp,image_eq_top_iff.mpr t,push_top]

/-- Evaluate the fee intrinsically: colength on sections of the slot,
imposing any additional list of cuts. -/
lemma contact (h : Anchored X L) (D : T I p) (K) :
    money X D (K ++ L) = raw (QSlot X L) D K := by
  apply read
  filter_upwards [lofty D L, (eventually_all_finite K.finite_toSet).mpr
    (fun a _ => lofty (D-a.val) L)] with n hi los
  let E := D + haul Finset.univ n
  have le : D ≤ E := haul_le ..
  have := h.isIso eco _ _ le rfl
  rw [quotient eco h.regular hi, raw,
    ← edefect_push_of_mono ((Γ (QSlot X L)).map (homOfLE le)) ⊤ _, push_top,
    image_eq_top_iff.mpr inferInstance]
  congr 1
  simp only [join, push_iSup]
  refine iSup_congr fun a => iSup_congr fun ha => Eq.trans (b := seed (QSlot X L) E a) ?_ (Eq.symm ?_)
  · refine transport _ _ (drop X L (E-a.val)) _ (NatTrans.naturality _ _) ?_
    apply (eco.projection h.regular _).epi
    unfold E
    rw [add_sub_right_comm]
    exact los a ha
  · have le' := sub_le_sub_right le a.val
    have := h.isIso eco Finset.univ n le' (add_sub_right_comm ..)
    refine transport _ _ ((Γ (QSlot X L)).map (homOfLE le')) _ ?_ inferInstance
    rw [QSlot.inc,QSlot.inc,← Functor.map_comp,← Functor.map_comp]
    rfl

lemma global (h : Anchored X L) (D : T I p) :
    money X D L = elen ((Γ (QSlot X L)).obj D) :=
  (contact eco h D []).trans (by simp [raw, join, esize_top])

lemma box (h : P.active = univ) (D : T I p) (K) :
    money X D (K ++ P.pins) = edefect ⊤ (⨆ a ∈ K, (book X).ideal P D a) := by
  rw [contact eco (anchors_box eco h)]
  simp only [Ledger.ideal,Ledger.inc,book.up]
  rfl

end High
open High (money)

variable [LinearOrder I]

def register (X : Sh I (T I p) C) (c : ℝ) (P : Box I p) (x y : I) : Schedule I p where
  x := x
  y := y
  c := factor c P x y
  fee D L := money X D (L ++ (sides P x y).pins)

variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

lemma valid (eco : Eco X c) (P : Box I p) (ne : x ≠ y) : Valid (register X c P x y) := by
  constructor
  · exact ne
  · exact ENNReal.ofReal_ne_top
  · intro D L K h
    refine High.weak ?_
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨s,hs,le⟩ := h t ht
      exact ⟨s,List.mem_append_left _ hs,le⟩
    · exact ⟨t,List.mem_append_right _ ht,le_rfl⟩
  · intro D L
    exact High.read (Eventually.of_forall (fun _ => High.raw_zero ..))
  · intro D L a b
    exact High.coin_split ..
  · intro a b r h D L ha hb
    exact High.insert eco (eco.bonus.regular_pair eco.sheaf h)
      (eco.bonus.killed_pair eco.sheaf h)
      (ha.imp fun _ ⟨h,l⟩ => ⟨List.mem_append_left _ h,l⟩)
      (hb.imp fun _ ⟨h,l⟩ => ⟨List.mem_append_left _ h,l⟩)
  · intro i a b h D L ha hb
    -- The Chinese remainder case, as in Breeze, Eco.crt.
    have kills : SlotAcyclic (RΓ X) [unaryCut i a, unaryCut i b] := eco.bonus.cr i h
    have reg : QSlot.Regular X [unaryCut i a, unaryCut i b] :=
      eco.sheaf.regular (.pair eco.bonus.toInertia.ge
        (eco.bonus.clean_cut _).nonneg (eco.bonus.clean_cut _).nonneg kills.nonneg)
    exact High.insert eco reg (eco.sheaf.killed_qslot reg (kills.guard 0))
      (ha.imp fun _ ⟨m,l⟩ => ⟨List.mem_append_left _ m,l⟩)
      (hb.imp fun _ ⟨m,l⟩ => ⟨List.mem_append_left _ m,l⟩)
  · intro D a b ha hb
    exact (High.global eco (High.anchors_rectangle (P := P) eco ne ha hb) D).trans
      (price_rectangle eco ne P a b)
  · intro D b E hb ck
    exact (High.global eco (High.anchors_strip (P := P) eco ne hb ck) D).trans
      (price_strip eco ne P b ck)
  · intro D F E Q h
    exact (High.global eco (High.anchors_dyad (P := P) eco ne h) D).trans
      (price_dyad eco ne P h)

lemma realize (eco : Eco X c) (active : P.active = univ) (x y : I) (K : List (Job I p)) :
    let g := register X c P x y
    g.fee D (K ++ [g.X (stamp (P.d x)), g.Y (stamp (P.d y))]) =
      edefect ⊤ (⨆ a ∈ K, (book X).ideal P D a) := by
  change money X D ((K ++ [pin x (P.d x), pin y (P.d y)]) ++ (sides P x y).pins) = _
  rw [← High.box eco active]
  refine High.same (fun t => ?_)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append]
  refine or_congr Iff.rfl ?_
  simp [Row.mem_pins, sides, active]
  constructor
  · rintro (rfl|rfl|⟨i,_,rfl⟩) <;> exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    by_cases ix : i = x
    · exact .inl (by rw [ix])
    by_cases iy : i = y
    · exact .inr (.inl (by rw [iy]))
    exact .inr (.inr ⟨i,⟨ix,iy⟩,rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
