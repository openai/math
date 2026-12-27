module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Central
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TowerSetting

/-!
# Relay for measured phase systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.CategoryTheory CategoryTheory Limits _root_.MeasureTheory MeasureTheory Filter
open SharedCat SharedCat.QSlot P2

universe h
variable {p : Nat.Primes}
variable {I J : Type} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
section
open scoped Cut

variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X : Sh I T C} {Y : Sh J U D} {F : C ⥤ D} [F.Additive] {τ : TMap T U}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.natRel_shade (R : Txn F τ X Y)
    {a b : Cut T} {u v : Cut U} {e : X ⟶ X} {g : Y ⟶ Y}
    (h : Shade a b e) (k : Shade u v g)
    (s : CartSq Y (τ.cut a) v) (t : CartSq Y u (τ.cut b)) :
    R.NatRel R e g :=
  NatTrans.congr_app ((h.sections.map F).natural_tmap k.sections τ
    s.sections t.sections R.iso.hom)


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.towerRel_shade (R : Txn F τ X Y)
    {ps vs} {e : TowerEnd X ps} {g : TowerEnd Y vs}
    (h : ∀ qs rs (_ : Regular Y rs) (l : Live X ps qs) (r : Live Y vs rs),
      ∃ a b u v, Shade a b (TowerEnd.slot qs l e) ∧ Shade u v (TowerEnd.slot rs r g) ∧
        CartSq (QSlot Y rs) (τ.cut a) v ∧ CartSq (QSlot Y rs) u (τ.cut b)) :
    R.TowerRel e g := by
  intro qs rs _ hr l r T _
  obtain ⟨_,_,_,_,h,k,s,t⟩ := h qs rs hr l r
  exact T.natRel_shade h k s t
end

variable {M N : Type*} [Category.{h} M] [Category.{h} N] [Preadditive M] [Preadditive N]
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}
variable {Y : Sh J (Twist J (RefinedPole p) Seam) (Obj N)}
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
variable [LengthInf A] [LengthInf B]
variable {P : Obj M ⥤ A} {Q : Obj N ⥤ B}
variable {F : Obj M ⥤ Obj N}
variable {τ : TMap (Twist I (RefinedPole p) Seam) (Twist J (RefinedPole p) Seam)}


lemma PhaseSetting.event_rel (S : PhaseSetting Y Q) [F.Additive]
    (R : Txn F τ X Y) {i : I} {j : J}
    {E : Events (Phase p) (TowerEnd X [expPin p i 1])}
    {E' : Events (Phase p) (TowerEnd Y [expPin p j 1])}
    (H : Shaded E) (K : Shaded E') (h : ∀ d, τ.cut (durationPin i d) = durationPin j d)
    (s) : R.TowerRel (E s) (E' s) := by
  by_cases hs : MeasurableSet s
  · apply R.towerRel_shade
    intro qs rs hr l r
    obtain ⟨u,hu⟩ := exists_duration qs l
    obtain ⟨v,hv⟩ := exists_duration rs r
    refine ⟨_,_,_,_,H hs u qs l hu, K hs v rs r hv, ?_, ?_⟩
    · rw [h]; exact S.cart_piece j rs hr s u v
    · rw [h]; exact S.cart_piece j rs hr s v u
  · rw [Events.not_measurable E hs, Events.not_measurable E' hs]
    exact .zero R _ _


open PhaseActions

variable [P.Additive] [Q.Additive]

lemma PhaseEvents.Measured.relay
    {E : PhaseEvents p X} {E' : PhaseEvents p Y} {R : Txn F τ X Y}
    (S : E.Measured P) (S' : E'.Measured Q)
    (sound : R.Sound ((atlas (RefinedPole p)).rays I Seam)
      ((atlas (RefinedPole p)).rays J Seam) P Q)
    (ι : I ↪ J) (h : ∀ i d, τ.cut (durationPin i d) = durationPin (ι i) d) :
    E.Relay E' ι R := by
  have := sound.carries.add
  have he i := S'.toPhaseSetting.event_rel R (E.shaded i) (E'.shaded (ι i)) (h i)
  refine ⟨he, ?_⟩
  intro K _ a s
  let := TowerEnd.rank P X (axes p a)
  let := TowerEnd.rank Q Y (axes p (a.trans ι))
  refine ((S.joint_countable a).pair (S'.joint_countable (a.trans ι))).all
    MeasurableSpace.pi_eq_generateFrom_projections
    (fun x => R.TowerRel x.1 x.2) (.zero ..) ?_ ?_ ?_ ?_ s
  · rintro _ ⟨k,t,ht,rfl⟩
    change R.TowerRel (E.joint a ((fun f => f k) ⁻¹' t))
      (E'.joint (a.trans ι) ((fun f => f k) ⁻¹' t))
    rw [E.joint_event a k ht, E'.joint_event (a.trans ι) k ht]
    exact (he (a k) t).widen _ _
  · exact fun _ => Txn.TowerRel.sub (.one R _ _)
  · exact fun _ _ => Txn.TowerRel.mul
  · exact fun f b hf h => (sound.isClosed _ _).mem_of_tendsto hf (Eventually.of_forall h)


variable {n m : ℕ} {L : PhaseActions p n X}
    {V : (i : I) → WindowActions p (TowerEnd X [window p i 1])}

lemma PhaseActions.Rephased.relay {L' : PhaseActions p m Y} {R : Txn F τ X Y}
    {W : (j : J) → WindowActions p (TowerEnd Y [window p j 1])}
    (ha : L.Rephased V) (hb : L'.Rephased W)
    (S : L.toPhaseEvents.Measured P) (S' : L'.toPhaseEvents.Measured Q)
    (hm : m ≤ n)
    (sound : R.Sound ((atlas (RefinedPole p)).rays I Seam)
      ((atlas (RefinedPole p)).rays J Seam) P Q)
    (ι : I ↪ J) (h : ∀ i d, τ.cut (durationPin i d) = durationPin (ι i) d)
    (ht : ∀ i x, R.TowerRel ((V i).t x) ((W (ι i)).t x)) :
    L.Relay L' ι R :=
  letI := sound.carries.add
  PhaseActions.relay_of_place hm ha hb (S.relay S' sound ι h) ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
