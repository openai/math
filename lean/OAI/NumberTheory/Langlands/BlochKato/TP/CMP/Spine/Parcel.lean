module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Dial
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Obs

/-!
# Principal parts at a star: compactness and exact coefficients
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

open Function Filter

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}
variable (P : Finset VPlace)

abbrev parcel (M X) := (J.fil M X).P P
abbrev payment (M X) := (J.curve M X).mkP P ((J.fil M X).mer P)
abbrev bundle (M X d) := (J.fil M X).stack P ((J.fil M X).mer P) d

abbrev postage (f : M →+ N) (X) :=
  (J.fil M X).proj (J.fil N X) P (J.act f X)

lemma paid (f : M →+ N) (X) (x) :
    J.postage P f X (J.payment P M X x) =
    J.payment P N X (fun v => (J.act f X).loc v (x v)) := by
  apply Curve.Fil.proj_mk
  intro z m
  apply (J.fil _ _).mem_mer.mpr
  intro v n
  rw [← Curve.Hom.comm]
  exact J.act_tail _ _ _ _ ((J.fil _ _).mem_mer.mp m v n)

lemma post_id (M : Coef) X x : J.postage P (AddMonoidHom.id M) X x = x := by
  obtain ⟨y,rfl⟩ := Curve.mkP_surj x
  rw [J.paid,J.act_id]; rfl

lemma post_comp (g : N →+ O) (f : M →+ N) X x :
    J.postage P (g.comp f) X x = J.postage P g X (J.postage P f X x) := by
  obtain ⟨y,rfl⟩ := Curve.mkP_surj x
  rw [J.paid,J.paid,J.paid,J.act_comp]; rfl

lemma post_add (f g : M →+ N) X x :
    J.postage P (f+g) X x = J.postage P f X x + J.postage P g X x := by
  obtain ⟨y,rfl⟩ := Curve.mkP_surj x
  rw [J.paid,J.paid,J.paid,J.act_sum, ← map_add]; rfl

abbrev latchPost (M X d) :
    (paperSlot (S:=S) M X d).cycles 0 →ₗ[S.E.R] ∀ v : ↥P, J.air M X v (d v) :=
  (J.fil M X).onTails P d ∘ₗ ((J.on M X).cycleEquiv d).toLinearMap

lemma bundle_ses (ne : P.Nonempty) {d} (here : Here P d)
    (h : (paperSlot (S:=S) M X d).Van 1) :
    SES (J.latchPost P M X d) (J.bundle P M X d) where
  inj := ((J.on M X).good.onTails_inj ne).comp ((J.on M X).cycleEquiv d).injective
  ex y := by
    refine ((J.fil _ _).stack_exact rfl here y).trans ?_
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := ((J.on ..).cycleEquiv _).surjective x
      exact ⟨z,rfl⟩
    · rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩
  surj x := ((J.on ..).prefix_exact here x).mp (h.elim _ _)

lemma no_office (h : ¬ P.Nonempty) (M X) : Subsingleton (J.parcel P M X) :=
  haveI : IsEmpty ↥P := ⟨fun v => h ⟨_,v.prop⟩⟩
  Curve.mkP_surj.subsingleton

private def confetti (f : M →+ N) (X) (d : Holes) :=
  Obs.batch fun v : ↥P => J.colorize f X v (d v)

private lemma confetti_latch (f : M →+ N) (X d x) :
    J.confetti P f X d (J.latchPost P M X d x) =
      J.latchPost P N X d ((edition f X d).cycles 0 x) := by
  funext v
  refine Subtype.ext ?_
  change (J.act f X).loc v ((J.curve M X).ev v ((J.on M X).cycleRead d x)) = _
  rw [Curve.Hom.comm, (J.sync_map f X).cycle (J.on ..) (J.on ..) (J.edition_over f X d)]
  rfl

private lemma bundle_confetti (f : M →+ N) (X d x) :
    J.postage P f X (J.bundle P M X d x) = J.bundle P N X d (J.confetti P f X d x) :=
  J.paid P f X (fun v => (x v).val)

variable (r : Radiance S)
include r

lemma pane_length (M X) {d} (here : Here P d) :
    S.E.length (J.parcel P M X ⧸ (J.bundle P M X d).range) ≠ ⊤ := by
  have eq := ((J.on M X).prefix_exact here).linearMap_ker_eq
  unfold bundle
  rw [←eq, S.E.length_equiv (LinearMap.quotKerEquivRange _)]
  exact ne_top_of_le_ne_top ((r.shine M (X.forest K) _).finite 1) (S.E.length_submodule_le _)

private lemma sale (ne : P.Nonempty) (M X) :
    ∀ᶠ t : ℝ in atBot,
      let d := Finsupp.single ne.choose t
      (paperSlot (S:=S) M X d).Pure 0 ∧ SES (J.latchPost P M X d) (J.bundle P M X d) := by
  obtain ⟨T,h,_⟩ := (r.power M).bounds_test X
  filter_upwards [eventually_le_atBot (-T)] with t l
  have p := h (Finsupp.single ne.choose t) (by simpa)
  exact ⟨p,J.bundle_ses P ne (fun w n =>
    Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem ne.choose_spec n).symm)
    (p _ (by decide))⟩

lemma parcel_stone (M X) : S.E.Stone (J.parcel P M X) := by
  by_cases ne : P.Nonempty
  · obtain ⟨_,_,h⟩ := (J.sale P r ne M X).exists
    refine (Point.Stone.pi (fun _ => J.air_stone r _ _ _ _)).of_ker _ h.surj ?_
    rw [h.ex.linearMap_ker_eq]
    exact (r.solid M (X.forest K) _).linear_range _
  · have := J.no_office P ne M X
    exact Point.Stone.subsingleton

private lemma parcel_ses (ne : P.Nonempty) (X) :
    Spools.PreservesSES (fun M => Ob.of _ (J.parcel P M X))
      (fun f => J.postage P f X) := by
  intro M N O f g i e u
  obtain ⟨t,⟨a,l⟩,⟨_,m⟩,_,k⟩ := ((J.sale P r ne M X).and
    ((J.sale P r ne N X).and (J.sale P r ne O X))).exists
  let d := Finsupp.single ne.choose t
  have air : SES (J.confetti P f X d) (J.confetti P g X d) :=
    Obs.bulk fun v => J.ses_air r f g i e u X v _
  exact Obs.grid (r.ses (X.forest K) f g i e u a) air l m k
    (J.confetti_latch P f X d) (J.confetti_latch P g X d)
    (J.bundle_confetti P f X d) (J.bundle_confetti P g X d)

lemma post_exact (f : M →+ N) (g : N →+ O) (X) (e : Exact f g) :
    Exact (J.postage P f X) (J.postage P g X) := by
  by_cases n : P.Nonempty
  · exact (J.parcel_ses P r n X).exact
      (fun g f => LinearMap.ext (J.post_comp P g f X)) f g e
  · exact fun _ => ⟨fun _ => ⟨0,(J.no_office P n N X).elim ..⟩,
      fun _ => (J.no_office P n O X).elim ..⟩

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
