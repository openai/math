module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Skyline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Detector injection by perfection

A finite-pin increase makes the marker reading the last map in
a split exact sequence. Back at the detector, the induced injection
splits by perfection: in each realization its kernel vanishes,
by the pullback square for disjoint increases and the dark bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

section
variable {A B : Type*} [Category* A] [Abelian A] [Category* B]
    {x y z : A}

private def ApartRows (f : x ⟶ z) (g : y ⟶ z) :=
  ∀ {t} (a : t ⟶ x) (b : t ⟶ y), a ≫ f = b ≫ g → a = 0

private lemma apart_rows {t : A} {i : t ⟶ x} {k : t ⟶ y}
    {f : x ⟶ z} {g : y ⟶ z} (h : IsPullback i k f g) (n : IsZero t) :
    ApartRows f g := by
  intro _ a b e
  rw [← h.lift_fst a b e, n.eq_of_tgt (h.lift a b e) 0, zero_comp]

private lemma ApartRows.iso {F G : B ⥤ A} {x y z : B} {f : x ⟶ z} {g : y ⟶ z}
    (h : ApartRows (F.map f) (F.map g)) (e : G ≅ F) :
    ApartRows (G.map f) (G.map g) := by
  intro _ a b l
  rw [← cancel_mono (e.hom.app x), zero_comp]
  apply h _ (b ≫ e.hom.app y)
  rw [Category.assoc, Category.assoc, ← e.hom.naturality, ← e.hom.naturality,
    ← Category.assoc,l,Category.assoc]

private lemma ApartRows.mono {t : A} {f : x ⟶ z} {g : y ⟶ z} {p : z ⟶ t}
    (h : ApartRows f g) (k : IsSES g p) : Mono (f ≫ p) :=
  Preadditive.mono_of_cancel_zero _ fun a e =>
    h _ _ (k.lift_f (a ≫ f) (by rwa [Category.assoc])).symm

end

namespace Job

/-- The finite increase, disjoint from our marker cut. -/
lemma clear_cut (d : j.Wide D) (s : Span b.u) :
    ∃ E, D ≤ E ∧ j.Wide (j.before E s) ∧
      ∃ p q : Cut (Ctrl b.u Pole),
        j.before D s + (unaryCut j.x p).val = D ∧
        j.before D s + (unaryCut j.x q).val = j.before E s ∧
        D + (unaryCut j.x q).val = E ∧ apart p.val q.val := by
  let v : Place ℚ := .finite (ratPlace ⟨2, Nat.prime_two⟩)
  let q : Cut (Ctrl b.u Pole) := ⟨heftPole b.u v s.val, map_nonneg _ s.2⟩
  refine ⟨_,le_add_of_nonneg_right (unaryCut j.x q).2, ?_, ?_⟩
  · refine d.wideWith.change ?_ ?_
    · intro i _ k _
      simp [before, unaryCut, iarch_eq]
    · intro i _
      simp [before, unaryCut, q, iarch_eq, Twist.width_unary, width_heft, mass_heftPole]
  · unfold before
    rw [iarch_eq,archMark_eq]
    exact ⟨_,q,sub_add_cancel ..,by abel,rfl,fun i =>
      RefinesPole.apart_pinCut Pole (show .infinite ratInf ≠ v by simp [v])
        ⟨_, s.2 i⟩ ⟨_, s.2 i⟩⟩

omit [Finite I] [LinearOrder I] in
lemma erl (j : Job R M n b I S) (D s) : j.before D s ≤ D :=
  sub_le_self _ (iarch j.x s).2

end Job

namespace Kit

variable {X C} (z : Kit X C j)

omit [Finite I] [LinearOrder I] in
private abbrev way (d : j.Wide D) (e : j.Wide E) (l : D ≤ E) :
    (⟨_,d⟩ : j.Wides) ⟶ ⟨_,e⟩ := homOfLE l

private abbrev jump (d : j.Wide D) (e : j.Wide E) (l : D ≤ E) :
    (z.near.tie d).rep ⟶ (z.near.tie e).rep :=
  without_expected_type z.canvas.map (way d e l)

private lemma jump_ap (d : j.Wide D) (e : j.Wide E) (l : D ≤ E) :
    (z.near.tie d).ap (z.near.tie e) (z.jump d e l) = j.pq.hop (wi l) :=
  without_expected_type z.p_hop (way d e l)

private lemma nook (d : j.Wide D) (detect : j.Detect D s) :
    ∃ E, ∃ l : D ≤ E, ∃ w : j.Wide (j.before E s),
      ApartRows ((reps _).map (z.jump d w.now l)) ((reps _).map (z.jump w w.now (j.erl E s))) := by
  obtain ⟨_,l,w,p,q,h,k,n,a⟩ := Job.clear_cut d s
  refine ⟨_,l,w,?_⟩
  obtain ⟨_,_,o,f⟩ := z.ceiling
  change ApartRows ((z.canvas ⋙ reps _).map (way d w.now l))
    ((z.canvas ⋙ reps _).map (way w w.now (j.erl _ s)))
  refine ApartRows.iso ?_ o.Γiso.symm
  exact without_expected_type apart_rows
      (pullback_Γ (f.cr j.x a) h k n
        (homOfLE (j.erl D s))
        (homOfLE (k ▸ le_add_of_nonneg_right (unaryCut j.x q).2))
        (homOfLE l) (homOfLE (j.erl _ s)))
      (Job.dark_wire f detect.dark)

lemma read_lsm (d : j.Wide D) (h : s ≤ z.time) (detect : j.Detect D s) :
    (z.near.tie d).LSM (j.pmark X C d s) (j.pq.hop (rd ..)) := by
  obtain ⟨E,l,w,m⟩ := z.nook d detect
  have e := w.now
  obtain ⟨p,a⟩ := z.read e h
  have k : (z.near.tie w).LSES (z.near.tie e) (j.pmark X C e s)
      (j.pq.hop (wi (j.erl E s))) (j.pq.hop (rd ..)) :=
    ⟨w.pq_ses (sub_add_cancel ..),z.near.rise w e (j.erl E s),z.read_lse e h w⟩
  have : IsSplitMono (z.jump d e l ≫ p) :=
    (mono_reps_iff _).mp (by
      rw [Functor.map_comp]
      exact m.mono (k.finger (z.jump_ap w e (j.erl E s)) a))
  refine Rig.LSM.of_comp ?_ (z.read d h) (j.pm_inc X C d e (mi j.x l s))
  rw [Trail.hop_hop]
  have v := (z.near.tie d).lsm_ap (j.pmark X C e s) (z.jump d e l ≫ p)
  rwa [Rig.ap_comp _ (z.near.tie e),a,z.jump_ap d e l,Trail.hop_hop] at v

lemma pixel (d : j.Wide D) (h : s ≤ z.time) :
    z.near.Pixel d s (j.pmark X C d s) :=
  ⟨z.read d h, fun k => z.read_lsm d h (by rwa [Job.Detect,add_comm]), z.read_lse d h⟩

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
