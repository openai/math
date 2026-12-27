module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadMove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Motion action

A motion admitting some pin acts on the scalar band over AQ.
For any fixed widths paying, wire action compatible with restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Log P2 SharedCat Proj.Hom

variable {C : Context} (B : Bead C) {τ : ℕ}
variable {P Q P' Q' : Width}

lemma fee_mono (p : P ≤ P') (q : Q ≤ Q') :
    fee P' Q ≤ fee P Q' :=
  sub_le_sub (Pole.uniform_le.mpr q) (Pole.uniform_le.mpr p)

lemma Pays.enlarge {B : Bead C} {m} (pay : B.Pays m P' Q)
    (p : P ≤ P') (q : Q ≤ Q') : B.Pays m P Q' :=
  pay.mono (fee_mono p q)

private theorem wire_monic : Sat.Monic B.wire := (C.R.binary_sWire B.axis).monic
attribute [local instance] wire_monic

theorem more_ride {m} (pay : B.Pays m P' Q) (le : P ≤ P') :
    B.moreWire le ≫ B.ride m P' Q = B.ride m P Q :=
  congrArg (·.raw) (Motion.app_pre pay (homOfLE (Pole.uniform_le.mpr le)))

theorem ride_more {m} (pay : B.Pays m P Q) (le : Q ≤ Q') :
    B.ride m P Q ≫ B.moreWire le = B.ride m P Q' :=
  congrArg (·.raw) (Motion.app_post pay (homOfLE (Pole.uniform_le.mpr le)))

abbrev raise (hp : B.roofS ≤ P) (τ) := B.rise 1 (B.reaches hp) τ

lemma restrict_raise (hp : B.roofS ≤ P) (τ) :
    B.restrictS P τ ≫ (B.raise hp τ).rational = (B.takeS hp τ).rational :=
  B.file_rise B.bookS hp τ

abbrev operator (τ) := (B.S τ).rational ⟶ (B.S τ).rational

def acts (P Q : Width) (m : B.Move) (a : B.operator τ) : Prop :=
  B.restrictS P τ ≫ a = (B.ride m P Q).rational ≫ B.restrictS Q τ

lemma acts_iff (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    {m} (pay : B.Pays m P Q) (a : B.operator τ) :
    B.acts P Q m a ↔
      a ≫ (B.raise hq τ).rational = (B.raise hp τ).rational ≫ (B.turn hp hq ht m).rational := by
  have := B.restrictS_epi hp ht
  unfold acts
  rw [← cancel_mono (B.raise hq τ).rational, Category.assoc, Category.assoc,
    restrict_raise, ← rational_comp,
    ← B.take_turn hp hq ht m pay, rational_comp,
    ← B.restrict_raise, Category.assoc, cancel_epi]

lemma acts_unique (hp : B.roofS ≤ P) (ht : Small τ)
    {m} {a b : B.operator τ} (h : B.acts P Q m a) (k : B.acts P Q m b) :
    a = b :=
  have := B.restrictS_epi hp ht
  (cancel_epi _).mp (h.trans k.symm)

lemma acts_enlarge (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q)
    {m} (pay : B.Pays m P' Q) (le : P ≤ P') (ge : Q ≤ Q') {a : B.operator τ}
    (h : B.acts P' Q m a) : B.acts P Q' m a := by
  unfold acts at *
  rw [← B.moreWire_restrict hp le, Category.assoc, h,
    ← B.moreWire_restrict hq ge, ← Category.assoc,
    ← rational_comp, B.more_ride pay, ← Category.assoc, ← rational_comp,
    B.ride_more (pay.enlarge le le_rfl) ge]

def proposal (τ : ℕ) (m : B.Move) (a : B.operator τ) : Prop :=
  ∃ P Q, B.roofS ≤ P ∧ B.roofS ≤ Q ∧ B.Pays m P Q ∧ B.acts P Q m a

lemma proposal_unique (ht : Small τ) {m a b}
    (h : B.proposal τ m a) (k : B.proposal τ m b) : a = b := by
  obtain ⟨_,Q,hp,hq,p,h⟩ := h
  obtain ⟨_,Q',hp',hq',p',k⟩ := k
  exact B.acts_unique le_rfl ht (Q := Q ⊔ Q')
    (B.acts_enlarge le_rfl hq p hp le_sup_left h)
    (B.acts_enlarge le_rfl hq' p' hp' le_sup_right k)

/-- Action. Use for motions admitting some uniform fee, and
small multiplicities (one or two). -/
def enact (m : B.Move) (τ : ℕ) : (B.S τ).rational ⟶ (B.S τ).rational :=
  Classical.epsilon (B.proposal τ m)

lemma act_unique (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    {m} (pay : B.Pays m P Q) {a} (h : B.acts P Q m (τ := τ) a) : B.enact m τ = a := by
  have u : B.proposal τ m a := ⟨P,Q,hp,hq,pay,h⟩
  exact B.proposal_unique ht (Classical.epsilon_spec ⟨a,u⟩) u

lemma act_raise (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    {m} (pay : B.Pays m P Q) :
    B.enact m τ ≫ (B.raise hq τ).rational =
      (B.raise hp τ).rational ≫ (B.turn hp hq ht m).rational := by
  apply (IsIso.eq_comp_inv _).mp
  exact B.act_unique hp hq ht pay ((B.acts_iff hp hq ht pay _).mpr
    ((IsIso.eq_comp_inv _).mp rfl))

lemma restrict_act (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    {m} (pay : B.Pays m P Q) :
    B.restrictS P τ ≫ B.enact m τ = (B.ride m P Q).rational ≫ B.restrictS Q τ :=
  (B.acts_iff hp hq ht pay _).mpr (B.act_raise hp hq ht pay)


lemma ride_one (P) : B.ride 1 P P = 𝟙 _ := by
  rw [ride, Motion.app_one le_rfl]
  exact congrArg (·.raw) (B.wire.map_id _)

lemma ride_zero (P Q) : B.ride 0 P Q = 0 := by rw [ride, Motion.app_zero]; rfl

lemma ride_add {m n} (h : B.Pays m P Q) (k : B.Pays n P Q) :
    B.ride (m+n) P Q = B.ride m P Q + B.ride n P Q :=
  congrArg (·.raw) (Motion.app_add h k)

lemma ride_mul {m n} (h : B.Pays m P Q) (k : B.Pays n Q Q') :
    B.ride (n*m) P Q' = B.ride m P Q ≫ B.ride n Q Q' :=
  congrArg (·.raw) (Motion.app_mul k h)

lemma pays_one (P) : B.Pays 1 P P :=
  Motion.Admits.one.mono (sub_nonneg.mpr le_rfl)

lemma pays_mul {m n} (h : B.Pays m P Q) (k : B.Pays n Q Q') :
    B.Pays (n*m) P Q' :=
  (k.mul h).mono (sub_add_sub_cancel ..).le

lemma act_one (ht : Small τ) : B.enact 1 τ = 𝟙 _ :=
  B.act_unique le_rfl le_rfl ht (B.pays_one _) (by
    rw [acts, ride_one, rational_id, Category.id_comp, Category.comp_id])

lemma act_zero (ht : Small τ) : B.enact 0 τ = 0 :=
  B.act_unique le_rfl le_rfl ht Motion.Admits.zero (by
    rw [acts, ride_zero, rational_zero, Limits.zero_comp, Limits.comp_zero])

def Fit (m : B.Move) : Prop :=
  ∃ e : Width, m.Admits (totalPole e)

namespace Fit

variable {B} {m n : B.Move}

lemma of_pin {e : Pole} (he : e.IsPin) (hm : m.Admits e) :
    B.Fit m :=
  ⟨_, hm.mono (Pole.le_uniform_baseMax he)⟩

lemma of_pays (h : B.Pays m P Q) : B.Fit m :=
  ⟨Q-P, by rw [totalPole, Pole.uniform_sub]; exact h⟩

open Filter

lemma eventually (h : B.Fit m) (P) : ∀ᶠ Q in atTop, B.Pays m P Q := by
  obtain ⟨e, he⟩ := h
  filter_upwards [eventually_ge_atTop (e + P)] with Q ge
  refine he.mono (le_sub_iff_add_le.mpr ?_)
  have := Pole.uniform_le.mpr ge
  rwa [Pole.uniform_add] at this

lemma zero : B.Fit 0 := ⟨0, .zero⟩

lemma one : B.Fit 1 :=
  of_pays (B.pays_one B.roofS)

lemma neg (hm : B.Fit m) : B.Fit (-m) :=
  let ⟨e,k⟩ := hm; ⟨e, k.neg⟩

lemma add (hm : B.Fit m) (hn : B.Fit n) : B.Fit (m+n) := by
  obtain ⟨_,p,q⟩ := ((hm.eventually B.roofS).and (hn.eventually B.roofS)).exists
  exact of_pays (p.add q)

lemma mul (hm : B.Fit m) (hn : B.Fit n) : B.Fit (m*n) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hn
  exact ⟨x+y, by
    rw [totalPole, Pole.uniform_add]; exact hx.mul hy⟩

end Fit

def fitRing : Subring B.Move where
  carrier := {m | B.Fit m}
  zero_mem' := Fit.zero
  one_mem' := Fit.one
  neg_mem' := Fit.neg
  add_mem' := Fit.add
  mul_mem' := Fit.mul

open Filter

lemma Fit.wide {B : Bead C} {m} (h : B.Fit m) (P) :
    ∀ᶠ Q in atTop, B.roofS ≤ Q ∧ B.Pays m P Q :=
  (eventually_ge_atTop _).and (h.eventually P)

lemma act_add (ht : Small τ) {m n} (hm : B.Fit m) (hn : B.Fit n) :
    B.enact (m+n) τ = B.enact m τ + B.enact n τ := by
  obtain ⟨_, ⟨hq,p⟩, q⟩ := ((hm.wide B.roofS).and (hn.eventually B.roofS)).exists
  refine B.act_unique le_rfl hq ht (p.add q) ?_
  rw [acts, Preadditive.comp_add, B.restrict_act le_rfl hq ht p,
    B.restrict_act le_rfl hq ht q, B.ride_add p q, rational_add, Preadditive.add_comp]

lemma act_mul (ht : Small τ) {m n} (hm : B.Fit m) (hn : B.Fit n) :
    B.enact (m*n) τ = B.enact n τ ≫ B.enact m τ := by
  obtain ⟨Q,hq,p⟩ := (hn.wide B.roofS).exists
  obtain ⟨U,hu,q⟩ := (hm.wide Q).exists
  refine B.act_unique le_rfl hu ht (B.pays_mul p q) ?_
  rw [acts, ← Category.assoc, B.restrict_act le_rfl hq ht p,
    Category.assoc, B.restrict_act hq hu ht q,
    B.ride_mul p q, rational_comp, Category.assoc]

def action (ht : Small τ) : B.fitRing →+* End (B.S τ).rational where
  toFun m := B.enact m τ
  map_zero' := B.act_zero ht
  map_one' := B.act_one ht
  map_add' m n := B.act_add ht m.property n.property
  map_mul' m n := B.act_mul ht m.property n.property

lemma act_commute (ht : Small τ) {m n} (hm : B.Fit m) (hn : B.Fit n) (e : Commute m n) :
    B.enact m τ ≫ B.enact n τ = B.enact n τ ≫ B.enact m τ := by
  rw [← B.act_mul ht hn hm, ← B.act_mul ht hm hn, e.eq]

end BSD.P4.Bead

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Log P2 SharedCat Scroll
variable (C : Context) (s : Spec) (w : Wrd Unit)
variable {P : Width}

abbrev bandShortDesk (P) :=
  (Γmap (shortSheaf C s w)).app ((master C).twist P)

def bandShort (P) :=
  (bandRep C s w P 2).send (bandRep C s w P 1) (bandShortDesk C s w P)

lemma rel_bandShort (P) :
    (bandRep C s w P 2).Rel (bandRep C s w P 1)
      (bandShortDesk C s w P) (bandShort C s w P) :=
  (bandRep C s w P 2).rel_send ..

lemma bandShort_elevate (hp : nominal C ≤ P) :
    elevate C s w hp 2 ≫ bandShort C s w P = (family C s).short w ≫ elevate C s w hp 1 := by
  have a := (rel_elevate C s w hp 2).comp (rel_bandShort C s w P)
  rw [bandShortDesk, NatTrans.go_naturality] at a
  exact a.unique ((hub_short C s w).comp (rel_elevate C s w hp 1))

lemma π_shortSheaf : (tray C s w 2).π ≫ shortSheaf C s w = (tray C s w).π :=
  QSlot.π_res ..

namespace Book
variable {C s w} (A : Book C s w)

lemma take_short (hp : eaves C s w ≤ P) :
    A.take hp 2 ≫ bandShort C s w P = A.take hp 1 := by
  have a := (A.rel_take hp 2).comp (rel_bandShort C s w P)
  erw [bandShortDesk, ← NatTrans.comp_app, ← Γmap_comp, π_shortSheaf] at a
  exact a.unique (A.rel_take hp 1)

lemma restrict_short (hp : eaves C s w ≤ P) :
    A.restrict P 2 ≫ (hubQ C).map ((family C s).short w) = A.restrict P 1 := by
  have h := (eaves_nominal C s w).trans hp
  have := elevate_iso C s w h 1
  rw [← cancel_mono ((hubQ C).map (elevate C s w h 1)), A.restrict_elevate hp,
    Category.assoc, ← CategoryTheory.Functor.map_comp, ← bandShort_elevate,
    CategoryTheory.Functor.map_comp, ← Category.assoc, A.restrict_elevate hp,
    ← CategoryTheory.Functor.map_comp, A.take_short]

end Book

variable {C} (B : Bead C)

lemma restrictS_short (hp : B.roofS ≤ P) :
    B.restrictS P 2 ≫ B.shortS.rational = B.restrictS P :=
  congrArg (fun u => u.raw B.x) (B.bookS.restrict_short hp)

lemma act_short {m} (hm : B.Fit m) :
    B.enact m 2 ≫ B.shortS.rational = B.shortS.rational ≫ B.enact m 1 := by
  obtain ⟨Q,hq,p⟩ := (hm.wide B.roofS).exists
  have := B.restrictS_epi le_rfl (Or.inr rfl)
  rw [← cancel_epi (B.restrictS B.roofS 2),
    ← Category.assoc, B.restrict_act le_rfl hq (.inr rfl) p,
    Category.assoc, B.restrictS_short hq,
    ← Category.assoc, B.restrictS_short le_rfl,
    B.restrict_act le_rfl hq (.inl rfl) p]

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
