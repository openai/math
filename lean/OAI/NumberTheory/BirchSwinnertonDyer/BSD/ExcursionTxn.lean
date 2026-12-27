module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Excursion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Results
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TowerSetting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TranslationSteps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RefinedPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat BSD.P2 BSD.P3.Patch QSlot

namespace BSD

universe v

variable {I J : Type} [Finite I] [Finite J]
variable {T U : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {M N : Type*} [Category.{v} M] [Preadditive M] [Category.{v} N] [Preadditive N]
variable {X : Sh I T (Obj M)} {Y : Sh J U (Obj N)}
variable {a d : Cut T} {b e : Cut U}
variable {f : TowerEnd X [a]} {g : TowerEnd Y [b]}

namespace P3.Patch.Excursion

variable (p : Excursion f d) {ps qs : List (Cut T)} (hp : Live X [a] ps)

@[reassoc]
lemma out_sections_res (r : Restr X ps qs) (x y : T) (h) :
    (Γmap (QSlot.res X _ _ r)).app x ≫ (p.out (hp.res r)).Γ.app x y h =
      (p.out hp).Γ.app x y h ≫ (Γmap (QSlot.res X _ _ r)).app y := by
  have h := congrArg (sections I _).map (p.out_res hp r x y h)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

lemma out_sections_same (x : T) (h : x + -d.val ≤ x) :
    (p.out hp).Γ.app x x h = (Γmap (TowerEnd.slot ps hp f)).app x := by
  rw [← p.exact]
  rfl

end P3.Patch.Excursion

namespace P2.Txn

/-- For the larger slot, the kernel of increase is invisible in any
slot that restricts from the smaller one. -/
private theorem increase_cancel
    {n k : ℕ} (hk : Regular Y (level [b] k)) {qs : List (Cut U)}
    (r : Restr Y (level [b] n) qs)
    (r' : Restr Y (level [b] (n+k)) qs)
    {x y : U} (xy : x ≤ y) (bound : y ≤ x + (k • b).val)
    {W : Obj N} {α β : W ⟶ (Γ (QSlot Y (level [b] (n+k)))).obj x}
    (h : α ≫ (Γ _).map (homOfLE xy) = β ≫ (Γ _).map (homOfLE xy)) :
    α ≫ (Γmap (res Y _ _ r')).app x =
    β ≫ (Γmap (res Y _ _ r')).app x := by
  have st : Stripe x (x + (k • b).val) (level [b] n)
      (level [b] (n + k)) (level [b] k) :=
    Stripe.tail rfl (add_nsmul b n k).symm
  have i := st.sections_mono hk
  have j₁ : Step Y x (level [b] (n+k)) x (level [b] n) :=
    Step.self.mpr (Restr.level _ _ (Nat.le_add_right n k))
  have j₂ : Step Y x (level [b] n) x qs := Step.self.mpr r
  suffices h' : α ≫ j₁.sections = β ≫ j₁.sections by
    have := h' =≫ j₂.sections
    rw [Category.assoc, Category.assoc, Step.sections_trans, Step.sections_res] at this
    exact this
  rw [← cancel_mono st.fst.step.sections, Category.assoc, Category.assoc,
    Step.sections_trans, Step.sections_map]
  have := h =≫ (Γ _).map (homOfLE bound)
  simpa [← Functor.map_comp] using this

variable [LinearOrder I] [LinearOrder J]
variable {F : Obj M ⥤ Obj N} {τ : TMap T U} {S : Txn F τ X Y}

/-- Coherent translations correspond under a transaction. As in
`TowerRel`, the assertion is for all comparisons descended to regular
slots. Also includes existence of such comparisons for corresponding
regular slots. -/
structure ExcursionRel (S : Txn F τ X Y) (p : Excursion f d)
    (q : Excursion g e) : Prop where
  descends {ps qs} (hp : Regular X ps) (hq : Regular Y qs)
    (cuts : ∀ c, c ∈ qs ↔ c ∈ ps.map τ.cut) :
      S.Descends ps qs
  rel {ps qs} (hp : Regular X ps) (hq : Regular Y qs)
    (lp : Live X [a] ps) (lq : Live Y [b] qs)
    {R : Txn F τ (QSlot X ps) (QSlot Y qs)}
    (hR : S.NatRel R (π _ _) (π _ _)) :
      R.Rel R (p.out lp) (q.out lq)

variable {W V : Type}
variable [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [IsDirectedOrder V]
variable {r : RayData I W T} {s : RayData J V U}
variable {A B : Type*}
variable [Category* A] [Abelian A] [LengthInf A] [Category* B] [Abelian B] [LengthInf B]
variable {P : Obj M ⥤ A} {Q : Obj N ⥤ B}

theorem Sound.excursionRel (sd : S.Sound r s P Q)
    (ha : Regular X [a]) (hb : Regular Y [b]) (cut : τ.cut a = b)
    (dom : ∃ k : ℕ, d ≤ k • a)
    (fee : Fee τ τ (-d.val) (-e.val))
    (fg : S.TowerRel f g)
    (p : Excursion f d) (q : Excursion g e) :
    S.ExcursionRel p q := by
  have := sd.carries.left
  have := sd.carries.right
  have mx : IsPMat r X := sd.src.mat (regular_nil _)
  have my : IsPMat s Y := sd.dst.mat (regular_nil _)
  constructor
  · intro ps qs
    exact S.descends sd.rays mx.toIsWeak my.toIsWeak mx.conc_high
  intro ps qs hp hq lp lq R hR
  -- Choose a level `n` so both slots restrict from it, and a larger
  -- level `n+k` with extra room for the translation.
  obtain ⟨n, r₁, r₂⟩ := common_level lp lq
  obtain ⟨k, kdom⟩ := dom
  have r₁' := (Restr.level _ _ (n.le_add_right k)).trans r₁
  have r₂' := (Restr.level _ _ (n.le_add_right k)).trans r₂
  have hp' := sd.src.regular_level ha (n+k)
  have hq' := sd.dst.regular_level hb (n+k)
  have lp' := Live.level X [a] (n+k)
  have lq' := Live.level Y [b] (n+k)
  obtain ⟨R', hR'⟩ := S.descends sd.rays mx.toIsWeak my.toIsWeak mx.conc_high
    hp' hq' (by simp [level_singleton, cut])
  have hr := natRel_res mx hp' hR' hR r₁' r₂'
  refine rel_high sd.rays (sd.dst.mat hq).toIsWeak fee ?_
  filter_upwards [sd.src.epi hp] with x hx
  have xy : x + -d.val ≤ x := add_le_of_nonpos_right (neg_nonpos.mpr d.2)
  have bound : τ x ≤ τ (x + -d.val) + (k • b).val := by
    rw [← cut, ← map_nsmul, TMap.coe_cut, ← τ.add]
    apply τ.monotone
    calc
      x = x + -d.val + d.val := by simp
      _ ≤ _ := add_le_add_right (show d.val ≤ _ from kdom) _
  have res_epi : Epi ((Γmap (res X _ _ r₁')).app x) := by
    rw [← gamma_pi_res r₁'] at hx
    exact epi_of_epi ((Γmap (π X _)).app x) _
  -- It suffices to precompose with (the image of) the restriction.
  -- Both paths lift to the larger comparison, and we now need agreement
  -- of those lifts after restriction.
  rw [← cancel_epi (F.map ((Γmap (res X _ _ r₁')).app x)),
    ← F.map_comp_assoc, p.out_sections_res lp' r₁', F.map_comp_assoc,
    hr.comm, hr.comm_assoc, q.out_sections_res lq' r₂',
    ← Category.assoc, ← Category.assoc]
  -- In turn this follows from agreement after increasing back to
  -- the original twist. But then it is the ordinary intertwining!
  apply increase_cancel (sd.dst.regular_level hb k) r₂ r₂' (τ.monotone xy) bound
  rw [Category.assoc, Category.assoc, ← R'.naturality xy, ← F.map_comp_assoc,
    Sat.post, Sat.post, p.out_sections_same, q.out_sections_same]
  exact fg hp' hq' lp' lq' hR' x

end P2.Txn
end BSD

namespace BSD.P3.Refinement

open _root_.MeasureTheory MeasureTheory Common.Hodge

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable (B : AxBlock (Axis z) I)
variable (i : I) (v : SimpleFunc (Phase p) (TiltInt p)) (hv : ∀ᵐ q, v q ≠ 0)

private lemma regular : Regular ((M.fplus n).mat B) [expPin p i 1] :=
  ((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _

omit [Finite I] [LinearOrder I] in
lemma excursion_dom :
    ∃ k : ℕ, durationPin (S := Seam) i (Duration.valuationCut v) ≤ k • expPin p i 1 := by
  simpa only [← map_nsmul, nsmul_one] using
    exists_durationPin_le_expPin_nat (S := Seam) i (Duration.valuationCut v)

/-- The coherent translation (`out`) realizing the Teichmüller phase action,
for any simple, a.e.-nonzero tilt-integer parameter. -/
def excursion (hv : ∀ᵐ q, v q ≠ 0) :
    Excursion ((M.phaseActions n B).act i (v.map (WInt.teich p n)))
      (durationPin i (Duration.valuationCut v)) :=
  Classical.choice (LevelDuration.excursion ((M.phaseActions n B).duration i v hv)
    (regular_singleton.mp (regular M n B i)) (excursion_dom i v))

variable {n B} {C : AxBlock (Axis z) J}

private theorem excursionRel
    {m : ℕ} {F τ} {S : Txn F τ ((M.fplus n).mat B) ((M.fplus m).mat C)}
    (sd : S.Sound ((atlas (RefinedPole p)).rays I Seam)
      ((atlas (RefinedPole p)).rays J Seam) (R.apply _ _) (R.apply _ _))
    {a : I ↪ J}
    (h : (M.phaseActions n B).Relay (M.phaseActions m C) a S)
    (cut : ∀ d, τ.cut (durationPin i d) = durationPin (a i) d) :
    S.ExcursionRel (M.excursion n B i v hv) (M.excursion m C (a i) v hv) := by
  apply sd.excursionRel (regular M n B i) (regular M m C (a i)) (cut _) (excursion_dom i v)
  · rw [Txn.fee_iff, ← cut, map_neg]; exact le_rfl
  · have e := h.act_reduce i (v.map (WInt.teich p n))
    have hv' : (v.map (WInt.teich p n)).map (WInt.reduce h.le) = v.map (WInt.teich p m) := by
      ext x; simp
    rwa [hv'] at e

theorem excursion_red {m : ℕ} (h : m ≤ n) :
    (M.redTxn h B).ExcursionRel (M.excursion n B i v hv) (M.excursion m B i v hv) :=
  excursionRel M i v hv (M.sound_red h B) (M.phase_red h B) (fun _ => rfl)

variable (n)

theorem excursion_grow (a : I ↪ J) (h : B.Sub a C) :
    ((M.fplus n).grow a h).ExcursionRel
      (M.excursion n B i v hv) (M.excursion n C (a i) v hv) :=
  excursionRel M i v hv (M.sound_grow n a h) (M.phase_grow n a h)
    (fun d => Subtype.ext (Twist.extend_unary a i (RefinedPole.ofDuration d.val)))

variable {D : AxBlock (Axis z) K}
variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D)
  (hd : Disjoint B.s C.s)

/-- Exact translation respects the external product with a concentrated spectator. -/
theorem excursion_stack_right {t} (c : Concentrated ((M.fplus n).mat C) t) :
    (((M.fplus n).stack a b h k hd).right c).ExcursionRel
      (M.excursion n B i v hv) (M.excursion n D (a i) v hv) :=
  excursionRel M i v hv (M.sound_stack_right n a b h k hd c)
    (M.phase_stack_right n a b h k hd c)
    (fun d => Subtype.ext (Twist.extend_unary a i (RefinedPole.ofDuration d.val)))

theorem excursion_stack_left {t} (c : Concentrated ((M.fplus n).mat B) t) (j : J) :
    (((M.fplus n).stack a b h k hd).left c).ExcursionRel
      (M.excursion n C j v hv) (M.excursion n D (b j) v hv) :=
  excursionRel M j v hv (M.sound_stack_left n a b h k hd c)
    (M.phase_stack_left n a b h k hd c)
    (fun d => Subtype.ext (Twist.extend_unary b j (RefinedPole.ofDuration d.val)))

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
