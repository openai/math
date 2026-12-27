module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TranslationPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Market

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Origin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SoundPlus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.GridPlus

/-!
# Calibrating phase events by window locations and the reference origin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open Common.Hodge SharedCat QSlot P2
open scoped ENNReal NNReal Cut
variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
local notation "Q[" n "," B "]" => R.apply _ (M.palettePlus n (AxBlock.s B))
set_option quotPrecheck false in
local notation "X[" n "," B "]" => ((M.fplus n).mat B)
local notation "T" => Twist I (RefinedPole p) Seam


lemma beacon : (M.sounder n B).Beacon := by
     let := Fintype.ofFinite I
     generalize S : M.sounder n B = s
     clear S
     revert s
     rw [Nat.card_eq_fintype_card]
     exact (M.fplus_priced n B).beacon

lemma phaseSetting : PhaseSetting X[n,B] Q[n,B] :=
  (M.sounder n B).phaseSetting (M.setting n B)

lemma hasFlame : ∃ E : PhaseEvents p X[n,B], E.Measured Q[n,B] :=
  (M.phaseSetting n B).exists_phaseEvents (M.beacon n B)

def flame : PhaseEvents p X[n,B] :=
  (M.hasFlame n B).choose

lemma flame_measured : (M.flame n B).Measured Q[n,B] :=
  (M.hasFlame n B).choose_spec

open Origin Mirror Grid

variable {B}
variable {J K : Type} [Finite J] [Finite K] [LinearOrder J] [LinearOrder K]
variable {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

lemma interp_right (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D)
    (hd : Disjoint B.s C.s) {u} (hc : Concentrated X[n,C] u)
    (i : I) (f : Poly p) :
    (((M.fplus n).stack a b h k hd).right hc).TowerRel
      (interp M n B i f) (interp M n D (a i) f) := by
  apply eval_rel _ (M.window_stack_right n a b h k hd hc i) _
    (Txn.TowerRel.one ..) Txn.TowerRel.add
    Txn.TowerRel.neg Txn.TowerRel.mul
  intro x
  exact CatCenter.Resp.towerRel (M.kappa_right (C := C) n _ _ _) _ _ _


lemma pinned_duration [Subsingleton I] (i : I) (d : Cut (Duration p)) :
    Pinned (.finite (ratPlace p)) [(durationPin i d : Cut T)] := by
  obtain ⟨k,h⟩ := exists_durationPin_le_expPin_nat (S := Seam) i d
  have h := h.trans (expPin_le_window ..)
  rw [durationPin_eq,window_eq_unary, Sounder.windowPole_pinCut] at h
  have aux (f g : Cut (RefinedPole p)) (h : unaryCut i f ≤ (unaryCut i g : Cut T)) : f ≤ g :=
    (Twist.unary_le_unary (S := Seam) i f.val g.val).mp h
  exact Pinned.single i (stroke d) ⟨_,aux _ _ h⟩

omit [LinearOrder I] in
private lemma probe_zero {F G : Type*} [Category* F] [Category* G] [Abelian F] [Abelian G]
    {X : Sh I T F} {ps qs} (Q : F ⥤ G) [Q.Additive] {l : Live X ps qs} {a : TowerEnd X ps}
    (h : TowerEnd.slot qs l a = 0) (t : T) : TowerEnd.probe Q qs l t a = 0 := by
  change (TowerEnd.probe Q qs l t a).coeHom = 0
  rw [TowerEnd.probe_coeHom,TowerEnd.gamma_coeHom,h]
  simp

lemma transfer (a : Unit ↪ K) (d : Cut (Duration p))
    {s : TowerEnd X[n,D.part a] [window p () 1]}
    {t : TowerEnd X[n,D] [window p (a ()) 1]}
    (hr : ∀ {u} (hc : Concentrated X[n,D.part (other a)] u),
      (((M.fplus n).stack a (other a) (D.part_sub _) (D.part_sub _)
        (D.part_disjoint (disjoint_other a))).right hc).TowerRel s t)
    (hs : TowerEnd.slot _ (live_expPin_iff.mp (live_duration d)) s = 0) :
    TowerEnd.slot _ (live_expPin_iff.mp (live_duration d)) t = 0 := by
  rw [← _root_.map_zero (TowerEnd.slot _ (live_expPin_iff.mp (live_duration d)))]
  apply (M.setting n D).slot_ext_high ((M.phaseSetting n D).regular_duration _ d)
  refine Eventually.of_forall (fun v => ?_)
  rw [_root_.map_zero (TowerEnd.probe ..)]
  refine (M.traces n a (other a) (D.part_sub _) (D.part_sub _)
    (D.part_disjoint (disjoint_other a)) (cover_other a) _).vanish (pinned_duration () d)
      ?_ ((M.sounder n _).regular _) ((M.sounder n _).regular _) ?_ hr
      (live_expPin_iff.mp (live_duration d)) (live_expPin_iff.mp (live_duration d)) ?_ v
  · simp only [List.map_cons,List.map_nil,Twist.joinMap_cut₁,durationPin_eq,Twist.extCut_unary]
  · simp only [List.map_cons,List.map_nil,Twist.joinMap_cut₁,Twist.extCut_window]
  · exact probe_zero _ hs

variable (B)


section generic

omit [Finite I] [LinearOrder I] in
def shiftTower {C : Type*} [Category* C] [Preadditive C] [HasCokernels C] {X : T ⥤ C} (i : I) :
    TowerEnd X [window p i 1] →+* TowerEnd X [expPin p i 1] :=
  TowerEnd.restrict (fun _ => live_expPin_iff.mp)

private lemma split_ann {C : Type*} [Category* C] [Preadditive C] {A B : C}
    {f : A ⟶ B} {g : B ⟶ A} {e a : End A} {b : End B} (h : f ≫ g = e) (r : f ≫ b = a ≫ f)
    (z : b = 0) : e * a = 0 := by
  rw [End.mul_def,← h,← Category.assoc,← r,z]
  change (f ≫ (0 : _ ⟶ _)) ≫ g = (0 : _ ⟶ _)
  simp

lemma piece_zero {N : Type*} [Category* N] [Preadditive N] {X : Sh I T (Obj N)}
    (E : PhaseEvents p X) {i : I} (a : TowerEnd X [expPin p i 1]) (d : Cut (Duration p))
    {s} (hs : MeasurableSet s)
    (h : TowerEnd.slot _ (live_duration (Duration.piece s d)) a = 0) :
    TowerEnd.slot _ (live_duration d) (E.event i s * a) = 0 := by
  have k := killed X (List.mem_cons_self (a := durationPin i (Duration.piece s d)) (l := []))
  have r : Restr X [durationPin i d] [durationPin i (Duration.piece s d)] := by
    simpa [Restr] using k.mono ((durationPin i).monotone' (Duration.piece_le ..))
  obtain ⟨g,e,-⟩ := split_slot (E.event i s) (live_duration d) r (by
      rintro t _ hp; obtain rfl := List.mem_singleton.mp hp
      exact (E.shaded i).kill hs d _ _ (killed _ List.mem_cons_self) t)
    ((E.shaded i).slot_one hs _ k)
  rw [map_mul]
  exact split_ann e (TowerEnd.res_slot a _ _ _ r) h

end generic


def flick (i : I) : WindowActions p (TowerEnd X[n,B] [expPin p i 1]) :=
  (M.windowActs n B i).map (shiftTower i)

def cap (i : I) : AInf p →+* TowerEnd X[n,B] [expPin p i 1] :=
  (shiftTower i).comp ((CatCenter.tower _ _).comp (M.kappa n B))

open Phase SpinTuple Set TopologicalSpace

lemma room_zero (i : I) {U} (hU : IsOpen U) {f : Poly p} (h : Pass U f)
    {s} (hs : MeasurableSet s) (ok : ∀ᵐ q, q ∈ s → ∀ x, phase x = q → x ∈ U) :
    (M.flame n B).event i s * eval (M.flick n B i) (M.cap n B i) f = 0 := by
  let a : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have eq : eval (M.flick n B i) (M.cap n B i) f =
      shiftTower i (interp M n B i f) := eval_map (M.windowActs n B i)
        ((CatCenter.tower _ _).comp (M.kappa n B)) (shiftTower i) f
  simp only [eq]
  apply duration_ext
  intro d
  rw [_root_.map_zero (TowerEnd.slot ..)]
  apply piece_zero _ _ _ hs
  apply M.transfer n a (Duration.piece s d) (s := interp M n (B.part a) () f)
  · intro u hc; exact M.interp_right n _ _ _ _ _ hc () f
  · refine M.origin n (B.part a) (isOpen_room hU) h.localTest _ ?_ _
    filter_upwards [ok, Duration.supported_cut s d.val] with q ok hd hn
    exact hd (fun h => hn (mem_room.mpr (ok h)))


variable {S : Type*} [Ring S]

def Lit (E : Events (Phase p) S) (X : WindowActions p S) (κ : AInf p →+* S) : Prop :=
  X.Laws ∧ ∀ {U}, IsOpen U → ∀ {f}, Pass U f → ∀ {s}, MeasurableSet s →
    (∀ᵐ q, q ∈ s → ∀ x, phase x = q → x ∈ U) → E s * eval X κ f = 0

lemma lit (i : I) : Lit ((M.flame n B).event i) (M.flick n B i) (M.cap n B i) :=
  ⟨(M.broadcast n B i rfl).laws.map _, fun {_} hu {_} h {_} => M.room_zero n B i hu h⟩

namespace Lit
variable {E : Events (Phase p) S} {X : WindowActions p S} {κ : AInf p →+* S}

private lemma same {a b : S} (h : a * (1 - b) = 0) (k : (1 - a) * b = 0) : a = b := by
  rw [mul_sub,mul_one,sub_eq_zero] at h
  rw [sub_mul,one_mul,sub_eq_zero] at k
  exact h.trans k.symm

lemma place (L : Lit E X κ) (v : Clopens (PhasePlace p)) :
    E (Phase.place ⁻¹' v) = X.place v := by
  have key (v : Clopens (PhasePlace p)) :
      E ((Phase.place ⁻¹' v)ᶜ) * X.place v = 0 := by
    rw [← eval_place κ v]
    exact L.2 (v.isClosed.isOpen_compl.preimage (by fun_prop)) (pass_place v)
      (v.isOpen.measurableSet.preimage measurable_place).compl
      (Eventually.of_forall (by rintro _ h x rfl; simpa using h))
  apply same
  · rw [← L.1.place_compl]
    simpa using key vᶜ
  · rw [← E.compl (v.isOpen.measurableSet.preimage measurable_place)]
    exact key v

lemma time [TopologicalSpace S] [T2Space S] (L : Lit E X κ)
    (e : E.IsCountablyAdditive) (a : X.time.IsCountablyAdditive) :
    E.push _ measurable_time = X.time := by
  apply (e.push _ _).ext a (borel_eq_generateFrom_Iic ℝ)
  rintro _ ⟨t,rfl⟩
  rw [Events.push_apply _ _ _ measurableSet_Iic]
  apply same
  · rw [← X.time.compl measurableSet_Iic,← eval_clock κ]
    refine L.2 (isClosed_closure.isOpen_compl.preimage (by fun_prop)) (pass_clock _)
      (measurableSet_Iic.preimage measurable_time) ?_
    filter_upwards [ae_time_ne 0, ae_time_ne t]
    rintro q hz ht (h : q.time ≤ t) x rfl
    simpa [← x.time hz] using (lt_of_le_of_ne h ht)
  · rw [← E.compl (measurableSet_Iic.preimage measurable_time),← eval_clock κ]
    refine L.2 (isClosed_closure.isOpen_compl.preimage (by fun_prop)) (pass_clock _)
      (measurableSet_Iic.preimage measurable_time).compl ?_
    filter_upwards [ae_time_ne 0]
    rintro q hz h x rfl
    simpa [← x.time hz] using h

lemma tag_on (L : Lit E X κ) (a b : k0 p) {s} (hs : MeasurableSet s)
    (h : ∀ᵐ q, q ∈ s → q.adjust • b = a) :
    E s * X.t (tag a) = E s * κ (tag b) := by
  rw [← sub_eq_zero,← mul_sub,← eval_res]
  refine L.2 ((isClopen_smul a b).isOpen.preimage (by fun_prop)) (pass_res a b) hs ?_
  filter_upwards [ae_time_ne 0,h]
  rintro q hz ha hq x rfl
  change x.2.2 • a = b
  rw [← ha hq,x.residue hz]

end Lit

lemma time_flick (i : I) :
    ((M.flame n B).event i).push _ measurable_time = (M.flick n B i).time := by
  let := TowerEnd.rank Q[n,B] X[n,B] [window p i 1]
  let := TowerEnd.rank Q[n,B] X[n,B] [expPin p i 1]
  have r := (M.phaseSetting n B).regular_exp i 1
  have := (M.setting n B).t2 r
  exact (M.lit n B i).time ((M.flame_measured n B).event_countable i)
    ((M.broadcast n B i rfl).countable.map _ ((M.setting n B).continuous_restrict r _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
