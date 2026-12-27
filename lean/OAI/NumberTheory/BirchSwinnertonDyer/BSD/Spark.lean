module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PaneStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WindowPort.Receives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-! # Passing the tests on uniform panes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace Filter Topology

namespace BSD
open P2 P3 Jump SharedCat
open scoped NNReal Cut RankMetric ERankMetric

variable {p : Nat.Primes} {d : ℝ≥0} {n : ℕ}

namespace P3.WindowHub
open Marker Common.Hodge

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

open FM in
private lemma kerAlgebra {X Y U V : C} {a : X ⟶ Y} {b : Y ⟶ U} {c : Y ⟶ V}
    (h : kernelSubobject b ⊓ imageSubobject a ≤ kernelSubobject c) :
    KerLE (a ≫ b) (a ≫ c) := by
  intro T x hx
  apply ap_ext
  intro y
  rw [ap_zero, ap_comp, ap_comp, ← mem_kernelSubobject]
  apply FM.le_iff.mp h
  rw [mem_inf,mem_kernelSubobject,mem_imageSubobject]
  exact ⟨by rw [← ap_comp, ← ap_comp,hx,ap_zero],⟨_, rfl⟩⟩

variable (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] {X Y Z : C}


private lemma map_ker {f : X ⟶ Y} {g : X ⟶ Z} (h : KerLE f g) :
    KerLE (P.map f) (P.map g) := by
  rw [kerLE_iff,← cancel_epi (kernelComparison f P),kernelComparison_comp_ι_assoc,
    ← P.map_comp,h _ _ (kernel.condition f),P.map_zero,comp_zero]

variable [Length C] [LengthInf D]

lemma spark (cont : Continuous (P.mapEndRingHom X))
    {Y' : Endpt p d → C} (a : ∀ q, X ⟶ Y' q)
    {H : WindowHub p} (A : WindowActions p (End X)) (rep : H.Rep A)
    (stamp : A.Stamp n d)
    (place : ∀ s, (A.place s).coeHom ≫ a (.sector sᶜ) = 0)
    (tail : ℝ → Subobject X)
    (reb : n = 1 → A.Rebound d tail)
    (e : ∀ (c : ℝ≥0) (hc : c ≤ d), tail c ≤ kernelSubobject (a (.short c hc)))
    (q : Endpt p d) :
    H.Score n q (A.marker.map (P.mapEndRingHom X)) (P.map (a q)) := by
  obtain ⟨φ,hφ,rfl⟩ := rep
  apply (score_iff ((P.mapEndRingHom X).comp φ) (cont.comp hφ) rfl).mpr
  intro f g test
  change KerLE (P.map (φ f).coeHom) (P.map (φ g).coeHom ≫ P.map (a q))
  rw [← P.map_comp]
  apply map_ker P
  cases test with
  | full v =>
    rw [(stamp_iff_vanish H.acts φ).mp stamp g v,End.coeHom_zero,zero_comp]
    exact kerLE_zero _
  | place s =>
    rw [_root_.map_zero, End.coeHom_zero,zero_kerLE]
    exact place s

  | rebound hn he b B hb =>
    rw [map_mul, End.coeHom_mul]
    exact kerAlgebra ((reb hn b B _ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr he) hb).trans (e _ he))

end
end P3.WindowHub

namespace P2.Realization
open Log Marker

variable (R : Realization)

lemma continuous_testIn {m : ℕ} (X Y : R.TestCat m) :
    Continuous fun f : X ⟶ Y => (R.testIn m).map f := by
  apply continuous_iff_continuousAt.mpr
  intro f
  have ht := tendsto_iff_rk.mp (tendsto_id (α := X ⟶ Y) (x := 𝓝 f))
  rw [ContinuousAt,tendsto_iff_erk]
  simp only [← Functor.map_sub]
  simp only [testIn_map,test_erk]
  simpa using ENNReal.tendsto_ofReal (ht.mul_const (testLog m))

/-- The test endpoint as a pane. -/
def endDate (b : ℝ) : Endpt p d → Pane (.finite (ratPlace p))
  | .full => date p b d
  | .sector s => (date p b d).trim s
  | .short e _ => date p b e


lemma trim_date (b : ℝ) (s : Clopens (PhasePlace p)) :
    ((date p b d).trim s).depth = Pole.wsector s d := by
  classical
  ext z
  rw [Pane.trim_depth,date_depth p b d (NNReal.coe_nonneg d),Pole.mul_apply]
  cases z with
  | inl w =>
    rw [Pole.window_inl,Pole.wsector_inl]
    split
    · next h =>
        have := Pole.sector_lab _ s (⟨w,h⟩ : PhasePlace p)
        simp only [PlaceOver.lab] at this
        rw [this]; split <;> simp
    · simp
  | inr => simp


lemma filed_endDate {I S : Type*} [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] (τ : TMap Pole (Twist I Pole S))
    (i : I) (lin : τ.lin = Twist.unaryHom i)
    {b : ℝ} {t : Pole} (h : ∀ u : PlaceOver (.finite (ratPlace p)), t u.lab = -b)
    (q : Endpt p d) :
    (endDate b q).Filed τ t (q.cut i) := by
  constructor
  · intro u _
    cases q <;> simp [h u,endDate,date]
  · apply Subtype.ext
    rw [TMap.coe_cut,lin,Pane.coe_cut]
    cases q with
    | full =>
      rw [endDate,date_depth p b d d.2]
      rfl
    | sector s =>
      rw [endDate,trim_date]
      rfl
    | short e _ =>
      rw [endDate,date_depth p b e e.2]
      rfl


variable [R.World] (x : ℝ)

abbrev paneProbe (m : ℕ) [NeZero m] :=
  RawOver.forget (R.palette.atSet {x}) ⋙ R.eval.obj (CoeffMod.cyc m)



variable (n)

local notation "P0" => RawOver.forget (R.palette.atSet (singleton x)) ⋙ R.bitTest (p.val ^ n)
local notation "P" => R.paneProbe x (p.val ^ n)

def sparks (S : Pane (.finite (ratPlace p))) : Ops Qbar (End ((P).obj (S.obj (R.sWire x)))) :=
  (R.pMarker p x).map (((P).mapEndRingHom _).comp (R.smallPane x S))

lemma sparks_eval (S : Pane (.finite (ratPlace p))) (f) :
    ((R.sparks n x S).eval f).coeHom =
      (P).map (R.smallPane x S ((R.pMarker p x).eval f)).coeHom := by
  rw [sparks,Ops.eval_map]
  rfl

private lemma splace (S : Pane (.finite (ratPlace p))) (s) :
    (R.panePlace x n S s).coeHom ≫ (P0).map (S.move (S.trim sᶜ) (R.sWire x)) = 0 := by
  change (P0).map (S.mask _ _) ≫ (P0).map (S.proj _ _) = _
  rw [← Functor.map_comp,Pane.mask,Category.assoc,(Pane.sums (R.binary_sWire x) S s).lr,comp_zero,Functor.map_zero]


/-- Sparks: pane operators at the section-date profile pass all tests. -/
lemma spark (H : WindowHub p) (h : View.Serves (R.TestCat 2) H)
    (b : ℝ) (q : Endpt p d) :
    H.Score n q (R.sparks n x (date p b d))
      ((P).map ((date p b d).move (endDate b q) (R.sWire x))) := by
  obtain ⟨A,r,m,c,s,u⟩ := R.paneStamp x n H h b d d.2
  change H.Score n q ((R.paneMarker x n (date p b d)).map ((R.testIn 2).mapEndRingHom _))
    ((R.testIn 2).map ((P0).map _))
  rw [← m]
  exact WindowHub.spark _ (R.continuous_testIn _ _) (fun k =>
    (P0).map ((date p b d).move (endDate b k) (R.sWire x)))
    A r s (fun s => by rw [c]; exact R.splace ..) _ u (fun _ _ => le_rfl) q

end P2.Realization

namespace P2.Realization.WindowPort
open Log TowerEnd

variable {R : Realization} [R.World] {x : ℝ}
    {I : Type} [Finite I] {i : I}
    {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] [SeamFlip G]
    {τ : TMap Pole (Twist I Pole G)}
    {C : Type*} [Category* C] [Abelian C]
    {X : Sh I (Twist I Pole G) C}
    (L : R.WindowPort p x X [window p i 1])
    {F : RawOver (R.palette.atSet {x}) ⥤ C} [F.Additive]
    (w : Through F τ (R.sWire x) X)
    (rel : ∀ c (f : Sat (R.sWire x) (R.sWire x) c), w.Rel f (L.transfer.app f))
include rel

lemma flash_small {S : Pane (.finite (ratPlace p))} {t : Pole}
    {z} (live : QSlot.Live X [window p i 1] [z])
    (h : S.Filed τ t z) (a : R.pSmall p x) :
    F.map (R.smallPane x S a).coeHom ≫ w.flash S t z =
      w.flash S t z ≫
        (gamma _ live (τ t) (L.pFan a)).coeHom := by
  obtain ⟨c,hc,f,rfl⟩ := exists_ofSat a
  have k : S.Filed τ (t+c) z := by
    refine ⟨fun u hu => ?_,h.eq⟩
    rw [Pole.add_apply,h.aligned u hu,show c u.lab = 0 from hc.zero u,add_zero]
  have le := le_add_of_nonneg_right (a := t) hc.nonneg
  have := w.iso_go h k le

  rw [← cancel_mono ((P2.Γ (QSlot X [z])).go (τ.monotone le)),
    Category.assoc,Category.assoc,w.flash_go h k le,R.smallPane_ofSat,
    (rel c f).onPane_flash h k subset_rfl le_rfl]
  congr 1
  rw [Sat.Γ_app]
  rw [(L.simulates f hc).app live,Functor.map_comp]
  rfl


omit rel in
lemma pass {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {F : A ⥤ B} {P : B ⥤ D} {Q : A ⥤ D}
    (η : Q ≅ F ⋙ P)
    {U V : A} {Y Z : B}
    (e : F.obj U ≅ Y) (e' : F.obj V ≅ Z)
    (f : U ⟶ V) (g : Y ⟶ Z)
    (h : F.map f ≫ e'.hom = e.hom ≫ g) :
    P.map g ≫ (η.app _ ≪≫ P.mapIso e').inv =
      (η.app _ ≪≫ P.mapIso e).inv ≫ Q.map f := by
  rw [Iso.comp_inv_eq,Category.assoc,eq_comm,Iso.inv_comp_eq]
  change Q.map f ≫ η.hom.app V ≫ P.map e'.hom =
    (η.hom.app U ≫ P.map e.hom) ≫ P.map g
  erw [η.hom.naturality_assoc,Functor.comp_map,← P.map_comp,h,P.map_comp,Category.assoc]

/-- Base case: twist with uniform top on the wire. -/
theorem receives_uniform
    (lin : τ.lin = Twist.unaryHom i)
    (P : C ⥤ R.sat.RAb) [P.Additive]
    (η : R.paneProbe x (p.val ^ n) ≅ F ⋙ P)
    (H : WindowHub p) (h : View.Serves (R.TestCat 2) H)
    (b : ℝ) (t : Pole) (ht : ∀ u : PlaceOver (.finite (ratPlace p)), t u.lab = -b) :
    L.Receives P H n (τ t) := by
  intro d q

  have h₁ : (date p b d).Filed τ t (window p i d) := filed_endDate τ i lin ht (.full (d := d))
  have h₂ := filed_endDate τ i lin ht q
  refine WindowHub.Score.of_square
    (η.app _ ≪≫ P.mapIso (w.flashIso h₁)).inv
    (η.app _ ≪≫ P.mapIso (w.flashIso h₂)).inv ?_ ?_ (R.spark n x H h b q)
  · intro f
    rw [sparks_eval,symbols_eval,probe_coeHom]
    exact pass η _ _ _ _ (L.flash_small w rel (window_live X p i d) h₁ _)
  · exact pass η _ _ _ _ (w.move_flash_shrink h₁ h₂ _ (Set.subset_univ _))

end P2.Realization.WindowPort
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
