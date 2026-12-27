module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.BonusRules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place

/-!
# Finite boxes from a priced refined frame

We begin constructing a concrete sound ledger. The ledger objects are the sections
of the pin slots for the active axes. Here are the definitions and basic lemmas,
including pad-isomorphism for any regular slot killed by a pin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat
open scoped Cut Classical ENNReal

variable {I : Type} {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
variable [Fintype I]

abbrev MarkedForest : List (Cut (T I p)) → Prop :=
  Twist.EdgeForest (fun s => s.val.Capped)

def stamp (f : Stop p) : Cut (RefinedPole p) :=
  ⟨RefinedPole.ofDuration f, map_nonneg _ f.property⟩

namespace Row
variable (P : Box I p)

def members : List I := P.active.toFinset.toList

@[simp] lemma mem_members {i} : i ∈ P.members ↔ i ∈ P.active := by simp [members]

def pins : List (Cut (T I p)) :=
  P.members.map fun i => pin i (P.d i)

lemma mem_pins {e} : e ∈ P.pins ↔ ∃ i ∈ P.active, pin i (P.d i) = e := by simp [pins]

lemma pin_mem {i} (hi : i ∈ P.active) : pin i (P.d i) ∈ P.pins :=
  P.mem_pins.mpr ⟨i,hi,rfl⟩

lemma internal {e} (he : e ∈ P.pins) : Internal P.active e := by
  obtain ⟨i, hi, rfl⟩ := P.mem_pins.mp he
  exact .pin hi

lemma oriented (r : I → ℕ) :
    Oriented Twist.MarkPred (Twist.EdgePred fun s => s.val.Capped) r P.pins P.members :=
  ⟨Finset.nodup_toList _, by
    unfold pins; simp; exact fun i _ => .mark ⟨stamp _,rfl⟩⟩

lemma forest : MarkedForest P.pins := (P.oriented 0).forest

/-- The folio read at this row in degree D. -/
abbrev page (D : T I p) : Folio (T I p) := ⟨P.pins, D⟩

variable {P} {Q : Box I p}

lemma page_mono (h : P ≤ Q) {D E} (d : D ≤ E) : P.page D ≤ Q.page E := by
  refine Folio.le_of_part d fun e he => ?_
  obtain ⟨i,hi,rfl⟩ := P.mem_pins.mp he
  exact ⟨_, Q.pin_mem (h.1 hi), pin_mono (h.2 hi)⟩

end Row

variable {P Q : Box I p} {D E : T I p}
variable (X : Sh I (T I p) C)

/-- Finite slot ledger. -/
abbrev book : Ledger I p (Stop p) C where
  obj P D := (P.page D).val X
  tr h d := Folio.restrict X (Row.page_mono h d)
  tr_id _ _ := Folio.Sends.res_self _
  tr_comp _ _ _ _ := Folio.Sends.res_comp _ _

lemma book.up (P : Box I p) (d : D ≤ E) :
    (book X).up P d = (Γ (QSlot X P.pins)).map (homOfLE d) :=
  (Folio.sends X (Row.page_mono (le_refl P) d)).res_of_deg

section
variable {S : Set I} {r : ℝ}

def breeze (S : Set I) (r : ℝ) : T I p :=
  ∑ i ∈ S.toFinset, pad i r

lemma breeze_le (hr : 0 ≤ r) (S : Set I) (D : T I p) : D ≤ D + breeze S r :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => pad_nonneg hr))

@[simp] lemma breeze_seam : (breeze S r : T I p).seam = 0 := by
  simp [breeze,pad_apply]

@[simp] lemma breeze_width (i) :
    (breeze S r : T I p).width i = if i ∈ S then r else 0 := by
  simp [breeze,pad_apply,Finset.sum_apply,Twist.width_unary]

omit [Fintype I] in
lemma Good.width (hd : Good S D) {i} (hi : i ∉ S) : D.width i = wid D i :=
  (Twist.width_congr (D := D) (E := Twist.rectangle D.pole) rfl (hd.seam hi)).trans
    (Twist.width_rectangle ..)

open Filter

lemma Good.wide (hd : Good S D) : ∀ᶠ r in atTop, (D + breeze S r).Wide := by
  obtain ⟨w,_,hw⟩ := D.exists_wideWith_gain 0
  filter_upwards [eventually_ge_atTop w] with r hr
  let E := D + breeze S r
  have seam {i} (hi : i ∈ Sᶜ) (j) : E.seam i j = 0 := by simp [E, hd.seam hi]
  have h₁ : E.BigOn Sᶜ 0 := by
    refine (Twist.bigOn_iff_of_null (fun i hi j _ => by simp [seam hi])).mpr ?_
    intro i hi
    simpa [E,hd.width hi, show i ∉ S from hi] using hd.nn hi
  have h := hw (Twist.rectangle (fun _ => westPole r)) (.rectangle _) (by simp [hr])
  have h₂ : E.BigOn S 0 :=
    (h.bigOn S).mono_width (by simp [E]) (fun i hi => by simp [E,hi])
  change E.BigOn univ 0
  simpa using h₁.union h₂ disjoint_compl_left (fun i hi j _ => seam hi _)

lemma Good.corners (hd : Good S D) {ps} (hp : ∀ e ∈ ps, Internal S e) :
    ∀ᶠ r in atTop, Corners ps (D + breeze S r) Twist.Wide := by
  induction ps generalizing D with
  | nil => simpa using hd.wide
  | cons e ps ih =>
    simp only [List.forall_mem_cons] at hp
    filter_upwards [ih hd hp.2, ih (hd.lower hp.1) hp.2] with r h k
    rw [Corners.cons]
    exact ⟨h, by rwa [add_sub_right_comm]⟩

end

variable [LinearOrder I] [LengthInf C] [HasColimitsOfShape (Cut ℝ) C]

structure Eco (c : ℝ) : Prop where
  sheaf : ((atlas (RefinedPole p)).rays I Seam).IsSheaf X
  price : Priced X (LocalLen.gauge C) c
  bonus : IsFrame 0 0 (phaseBonus p).Rule (RΓ X)
  nn : 0 ≤ c

variable [HasExactColimitsOfShape (Cut ℝ) C]

namespace Eco
variable {X} {c : ℝ} (h : Eco X c)
include h

lemma regular {ps} (hf : MarkedForest ps) : QSlot.Regular X ps :=
  h.sheaf.regular (h.price.frame.forest_clean .seam hf)

lemma pins (P : Box I p) : QSlot.Regular X P.pins :=
  h.regular P.forest

section
omit h
private lemma sq {Z : Type*} [Category* Z] [HasZeroMorphisms Z]
    {A B D E : Z} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ E} {b : D ⟶ E}
    (s : IsPullback t l r b) (hl : l = 0) (hr : r = 0) : IsIso t := by
  have e : 𝟙 B ≫ r = 0 ≫ b := by rw [hr,zero_comp,comp_zero]
  refine ⟨s.lift _ _ e, s.hom_ext ?_ ?_, s.lift_fst ..⟩
  · rw [Category.assoc, s.lift_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, s.lift_snd, comp_zero,hl,comp_zero]

end

variable {ps : List (Cut (T I p))} {i : I} {f : Stop p}

lemma pad_iso {r : ℝ} (hr : 0 ≤ r) (a : QSlot.Regular X ps)
    (k : QSlot.Killed (QSlot X ps) (pin i f)) (D) :
    IsIso ((Γ (QSlot X ps)).map (homOfLE
      (show D ≤ D + pad i r from le_add_of_nonneg_right (pad_nonneg hr)))) := by
  let g : Cut (RefinedPole p) := ⟨westPole r,map_nonneg _ hr⟩
  have n : apart g.1 (stamp f).1 :=
    (RefinedPole.apart_ofDuration_right _ _).mpr (Apart.zero_left _)
  have ha := (a.crt h.sheaf (h.price.frame.cr i n)).1
  have : IsIso ((QSlot X ps).map (stepR D (unaryCut i g))) :=
    sq (ha D) (k.eq_zero _ le_rfl) (k.eq_zero _ le_rfl)
  exact inferInstanceAs
    (IsIso ((sections I C).map ((QSlot X ps).map (stepR D (unaryCut i g)))))

lemma breeze_iso {r : ℝ} (hr : 0 ≤ r) (a : QSlot.Regular X ps) {S : Set I}
    (k : ∀ i ∈ S, ∃ f, QSlot.Killed (QSlot X ps) (pin i f)) (D) :
    IsIso ((Γ (QSlot X ps)).map (homOfLE (breeze_le hr S D))) := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    have e : D + breeze ∅ r = D := by simp [breeze]
    exact inferInstanceAs (IsIso ((Γ (QSlot X ps)).map (eqToHom e.symm)))
  | @insert i S hi _ ih =>
    have := ih (fun j hj => k j (mem_insert_of_mem _ hj))
    obtain ⟨g,hg⟩ := k i (mem_insert _ _)
    have := h.pad_iso hr a hg (D + breeze S r)
    have e : D + breeze (insert i S) r = D + breeze S r + pad i r := by
      simp [breeze,hi]; abel
    let m := homOfLE (breeze_le hr S D)
    let n := homOfLE (show D + breeze S r ≤ D + breeze S r + pad i r
      from le_add_of_nonneg_right (pad_nonneg hr))
    rw [show homOfLE (breeze_le hr (insert i S) D) = m ≫ n ≫ eqToHom e.symm from
      Subsingleton.elim .., Functor.map_comp, Functor.map_comp]
    infer_instance

end Eco
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
