module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Print
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Performance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Arrangement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.PrePost

/-!
# A reader for strict positive delay

Specialize Dawn audibility with viewers in PM modulo one scalar
time. After this further quotient each inter-state elementary wire
is simply zero. Thus arbitrary id/0 labels by state give a reader.
-/

noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 Dawn P4.Snake Perf Motion
open P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [HasZeroMorphisms C]

lemma advance_append {F G : T ⥤ C} {d e}
    (h : Sat.Credit G (e-d)) (f : Sat F G d) (a : G ⟶ G) :
    (f.append a).advance e = (f.advance e).append a := by
  obtain ⟨p, hp, r⟩ := h.witness f
  symm
  apply h.eq_of_refines _ hp
  intro x y l
  exact ⟨(r x y l).le, by rw [Sat.append_app,Category.assoc,← a.naturality,(r x y l).eq_assoc,
    Sat.append_app]⟩

end

/-! ## Binary readouts -/

section

variable {I : Type*}
    {P Q : Type*} [Category.{0} P] [Category.{0} Q] [Preadditive P] [Preadditive Q]
    (F : P ⥤ Q) [F.Additive]

abbrev watcher : Viewer P where
  Q := Q
  L := F
  R := F

abbrev sw {C : Type*} [Category* C] [HasZeroMorphisms C] (b : Bool) (x : C) : x ⟶ x :=
  if b then 𝟙 x else 0

lemma goes_left {x y : P} {f : x ⟶ y}
    (h : (watcher F).Respects (𝟙 _) 0 f) : F.map f = 0 :=
  (Category.id_comp _).symm.trans (h.symm.trans (comp_zero ..))

lemma goes_right {x y : P} {f : x ⟶ y}
    (h : (watcher F).Respects 0 (𝟙 _) f) : F.map f = 0 :=
  (Category.comp_id _).symm.trans (h.trans (zero_comp ..))

lemma sw_comm {C : Type*} [Category* C] [HasZeroMorphisms C] {x y : C}
    (f : x ⟶ y) (b b' : Bool) (h : b=b' ∨ f = 0) :
    f ≫ sw b' y = sw b x ≫ f := by
  rcases h with rfl|rfl
  · unfold sw; split <;> simp
  · simp

lemma follows {X Y : Chart I ⥤ Obj P} (b) (f : X ⟶ Y) :
    (watcher F).Follows (sw b _) (sw b _) f :=
  sw_comm ((watcher F).ll.map f) b b (.inl rfl)

/-- A killed scalar over coefficients is killed over the observations. -/
lemma change_center (z : CatCenter P) (kill : ∀ x, F.map (z.app x) = 0) (x : Obj P) :
    (Obj.change F).map ((Obj.center P z).app x) = 0 := by
  ext t : 3
  change x.obj.map ((ObjLinear.center P z).app ((TestAb.restrict F).obj t)) = 0
  rw [← x.obj.map_zero]
  congr 1
  ext r : 3
  change t.obj.map (F.map (z.app r)) = 0
  rw [kill,t.obj.map_zero]

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {X Y : Sh I T (Obj P)}

lemma follows_paid (z : CatCenter P) (kill : ∀ x, F.map (z.app x) = 0)
    {d e} (h : Sat.Credit Y (e-d))
    (lead : Sat X Y d)
    (paid : ∃ g, lead = Sat.append g (Sh.scalar Y (Obj.center P z)))
    {x y} (l : x+e ≤ y) (b b' : Bool) :
    (watcher F).Follows (sw b _) (sw b' _) ((lead.advance e).app _ _ l) := by
  obtain ⟨g,rfl⟩ := paid
  rw [advance_append h, Sat.append_app]
  have k : (watcher F).ll.map ((Sh.scalar Y (Obj.center P z)).app y) = 0 :=
    NatTrans.ext (funext (fun _ => change_center F z kill _))
  exact sw_comm ((watcher F).ll.map ((g.advance e).app x y l ≫
      (Sh.scalar Y (Obj.center P z)).app y)) b b'
    (.inr (by rw [Functor.map_comp,k,comp_zero]))

variable [Finite I] [LinearOrder I] {t : T} {x : P}

omit [AddCommGroup T] [IsOrderedAddMonoid T]
lemma sees (p : Seal X t x) (b) :
    (watcher F).Sees p (sw b _) (sw b _) := by
  unfold Viewer.Sees Viewer.sectionsLabel sw
  split
  · erw [CategoryTheory.Functor.map_id,Category.id_comp,Iso.hom_inv_id]
    exact .id _
  · erw [Functor.map_zero,zero_comp,comp_zero]
    exact .zero ..

lemma reads (g : Glint X t x) : (watcher F).Reads g 0 0 := by
  refine ⟨0,0, ?_, sees F g.hat false, by rw [Viewer.Respects,comp_zero,zero_comp]⟩
  refine ⟨⟨0,0,?_,?_,?_,?_⟩⟩ <;> erw [comp_zero,zero_comp]

end

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ} (E : Era e T q) (o : Voice)
  {σ τ : State T (o.axes T)} {w : Edge ℝ}

abbrev trackPM := Grid.pm ((stage E.zone).region o)

lemma allowance : (E.trackPM o).Allows T.δ := Combo.allowed ..

abbrev filter := (E.trackPM o).cool (E.allowance o)

/-! ## The delay on each elementary wire -/

lemma earlyPhase (l : Live (o.axes T) w) :
    Phase.Ready Grid.rail (E.X.cross o l) (E.X.fee w) (.exp (fun _ => -T.δ)) := by
  refine ⟨⟨Lin.const _ _, (fun _ => T.δ), ?_, ?_⟩, (E.bank.ready o l).paid⟩
  · intro j
    rw [cross_seam, times_mul _ _ (E.X.place j).len_pos]
    intro x hx
    obtain ⟨lo,hi⟩ := timing T w hx
    exact ⟨lo,hi.trans_lt (by linarith [T.pos,T.fast])⟩
  · exact Phase.Fits.const _ (T.δ + -T.δ) (fun _ => by simp)

lemma advancePhase (l : Live (o.axes T) w) (τ : State T (o.axes T)) :
    ∃ g, (E.bank.player o).phase τ l = Sat.append g
      ((E.trackPM o).timeSh _ (E.allowance o)) :=
  ⟨_, ((E.earlyPhase o l).exp_time (E.bank.ready o l) (E.allowance o)
    (fun _ => neg_add_cancel T.δ)
    (E.X.valid_word o τ) (Phase.forced_single _ _ (E.X.cuts_cross o l))).symm⟩

lemma earlyLead (r : Run w σ τ) :
    ∃ g, (E.bank.player o).lead r = Sat.append g
      ((E.trackPM o).timeSh _ (E.allowance o)) := by
  obtain ⟨g,k⟩ := E.advancePhase o r.live τ
  rw [Player.lead,k,Sat.comp_append]
  exact ⟨_,rfl⟩

abbrev touch (n : ℤ) {s : Finset ℝ} : State T s → Bool
  | .vac => true
  | .neg (a := a) _ => decide (note T 1 a = n)
  | _ => false

def heater (n : ℤ) :
    (E.bank.player o).Reader (watcher (E.filter o)) where
  act σ _ _ := sw (touch n σ) _
  inc _ _ _ _ := follows ..
  π _ _ _ _ _ := follows ..
  wire r _ :=
    follows_paid _ ((E.trackPM o).timeScalar (E.allowance o))
      ((E.trackPM o).cool_time (E.allowance o))
      ((E.bank.player o).credit _ _) _ (E.earlyLead o r) _ _ _

/-! ## Warmth of the factorization components -/

variable (X : Combo T (stage E.zone))
  (g : E.bank.orchestra.Flash X.track)

lemma heard {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) (m) :
    g.Heard (E.heater .a m) ha eq (sw (decide (n=m)) _) := by
  subst n
  exact sees _ _ _

set_option maxHeartbeats 100000 in
public lemma cozy {f : X.track.factors}
    (h : Orchestra.Flash.Audible.{1} g f) : X.Cozy f where
  delta {n} u v := by
    obtain ⟨a,ha,i⟩ := u
    obtain ⟨b,hb,j⟩ := v
    have k := h.delta (E.heater .a n) ha i hb j
      (E.heard X g ha i n) (E.heard X g hb j n)
    rw [decide_eq_false (by omega : ¬ (n+1 = n)), decide_eq_true (rfl : n=n)] at k
    exact ((E.trackPM .a).heated_iff ..).mpr (goes_right _ k)
  co u i := by
    obtain ⟨a,ha,j⟩ := u
    have k := h.co (E.heater .ba 0) ha j i (sees _ _ true) (reads _ _)
    exact ((E.trackPM .ba).heated_iff ..).mpr (goes_left _ k)
  ev u i := by
    obtain ⟨a,ha,j⟩ := u
    have k := h.ev (E.heater .al 0) ha j i (reads _ _) (sees _ _ true)
    exact ((E.trackPM .al).heated_iff ..).mpr (goes_right _ k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era
