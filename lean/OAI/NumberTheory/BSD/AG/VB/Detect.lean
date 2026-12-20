module
public import OAI.NumberTheory.BSD.AG.VB.Germ
public import OAI.NumberTheory.BSD.AG.VB.Minor
public import OAI.NumberTheory.BSD.AG.Rel.Detect
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Fiber tests for vector bundles

* Surjective / split injective loci open, with local splittings.
* `DetectZero` and `DetectClosed` API.
* Field tests for `Inj`, `Surj`, `Bij` and `SES`.
* Ranks, stalk tests, lifting and descent.
-/

@[expose] public section
noncomputable section

/-! ### Splitting loci -/

namespace OAI.NumberTheory.BSD.AG.VB
open Filter Topology

variable {X : Space} {E F G : VB X} {p : Point X} {f : E.RawLin F}

namespace HomAt

theorem toMatrix (hf : HomAt p f) :
    LinearMap.toMatrix (E.vecBasis p p) (F.vecBasis p p) (f p) =
      (LinearMap.toMatrix (Pi.basisFun _ _) (Pi.basisFun _ _) (stalkRaw p f)).map (Germ.eval p) := by
  ext i j
  rw [LinearMap.toMatrix_apply, vecBasis_apply, ← stalkEval_germ (E.regAt_vec p j),
    ← stalkEval_stalkRaw hf, Matrix.map_apply, LinearMap.toMatrix_apply, germ_vec,
    Pi.basisFun_apply, Pi.basisFun_repr, vecBasis, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_repr, stalkEval_apply, LinearEquiv.symm_apply_apply]

theorem splitInj_iff (hf : HomAt p f) :
    SplitInj (f p) ↔ SplitInj (stalkRaw p f) :=
  (splitInj_iff_minor_map Germ.isUnit_iff hf.toMatrix).symm

theorem surjective_iff (hf : HomAt p f) :
    Function.Surjective (f p) ↔ Function.Surjective (stalkRaw p f) := by
  rw [← splitSurj_iff, ← splitSurj_iff]
  exact (splitSurj_iff_minor_map Germ.isUnit_iff hf.toMatrix).symm

theorem local_left (hf : HomAt p f) (h : SplitInj (f p)) :
    ∃ r : F.RawLin E, HomAt p r ∧ ∀ᶠ q in 𝓝 p, (r q).comp (f q) = LinearMap.id := by
  obtain ⟨a, ha⟩ := hf.splitInj_iff.mp h
  obtain ⟨r, hr, rfl⟩ := stalkRaw_surj a
  rw [← stalkRaw_comp hr hf, ← stalkRaw_id] at ha
  exact ⟨r, hr, (stalkRaw_eq (hr.comp hf) (E.id.atFiber p)).mp ha⟩

theorem local_right (hf : HomAt p f) (h : Function.Surjective (f p)) :
    ∃ s : F.RawLin E, HomAt p s ∧ ∀ᶠ q in 𝓝 p, (f q).comp (s q) = LinearMap.id := by
  obtain ⟨a, ha⟩ := SplitSurj.of_projective (hf.surjective_iff.mp h)
  obtain ⟨s, hs, rfl⟩ := stalkRaw_surj a
  rw [← stalkRaw_comp hf hs, ← stalkRaw_id] at ha
  exact ⟨s, hs, (stalkRaw_eq (hf.comp hs) (F.id.atFiber p)).mp ha⟩

theorem eventually_splitInj (hf : HomAt p f) (h : SplitInj (f p)) :
    ∀ᶠ q in 𝓝 p, SplitInj (f q) := by
  obtain ⟨r, _, hr⟩ := hf.local_left h
  exact hr.mono fun q hq => ⟨_, hq⟩

theorem eventually_surjective (hf : HomAt p f) (h : Function.Surjective (f p)) :
    ∀ᶠ q in 𝓝 p, Function.Surjective (f q) := by
  obtain ⟨s, _, hs⟩ := hf.local_right h
  exact hs.mono fun q hq => LinearMap.surjective_of_comp_eq_id _ _ hq

theorem eventually_bijective (hf : HomAt p f) (h : Function.Bijective (f p)) :
    ∀ᶠ q in 𝓝 p, Function.Bijective (f q) := by
  filter_upwards [hf.eventually_splitInj (.of_bijective h), hf.eventually_surjective h.2]
    with q hi hs
  exact ⟨hi.injective, hs⟩

theorem of_splitInj_comp (hf : HomAt p f) (h : SplitInj (f p)) {g : G.RawLin E}
    (hg : HomAt p (rawComp f g)) : HomAt p g := by
  obtain ⟨r, hr, he⟩ := hf.local_left h
  exact (hr.comp hg).congr <| he.mono fun q hq => by
    change ((r q).comp (f q)).comp (g q) = _
    rw [hq, LinearMap.id_comp]

theorem of_comp_surjective (hf : HomAt p f) (h : Function.Surjective (f p)) {g : F.RawLin G}
    (hg : HomAt p (rawComp g f)) : HomAt p g := by
  obtain ⟨s, hs, he⟩ := hf.local_right h
  exact (hg.comp hs).congr <| he.mono fun q hq => by
    change (g q).comp ((f q).comp (s q)) = _
    rw [hq, LinearMap.comp_id]

theorem act_iff (hf : HomAt p f) (h : SplitInj (f p)) {s : E.Raw} :
    F.RegAt p (rawAct f s) ↔ E.RegAt p s := by
  refine ⟨fun hs => ?_, hf.act⟩
  obtain ⟨r, hr, he⟩ := hf.local_left h
  exact (hr.act hs).congr <| he.mono fun q hq =>
    LinearMap.congr_fun hq (evalRaw q s)

end HomAt

namespace Hom

theorem isOpen_splitInj (f : E ⟶ᵥ F) :
    IsOpen {p | SplitInj (f.fiber p)} :=
  isOpen_iff_mem_nhds.mpr fun p => (f.atFiber p).eventually_splitInj

theorem isOpen_surjective (f : E ⟶ᵥ F) :
    IsOpen {p | Function.Surjective (f.fiber p)} :=
  isOpen_iff_mem_nhds.mpr fun p => (f.atFiber p).eventually_surjective

theorem isOpen_bijective (f : E ⟶ᵥ F) :
    IsOpen {p | Function.Bijective (f.fiber p)} :=
  isOpen_iff_mem_nhds.mpr fun p => (f.atFiber p).eventually_bijective

variable {f : E ⟶ᵥ F}

def Bij.iso (h : f.Bij) : E ≃ᵥ F :=
  let e p := LinearEquiv.ofBijective (f.fiber p) (h p)
  let r : F.RawLin E := fun p => (e p).symm
  have hr p : (f.fiber p).comp (r p) = LinearMap.id :=
    LinearMap.ext ((e p).apply_symm_apply)
  have he : rawComp f.fiber r = F.id.fiber := funext hr
  { hom := f
    inv := ⟨r, fun p => (f.atFiber p).of_splitInj_comp (.of_bijective (h p))
      (he.symm ▸ F.id.atFiber p)⟩
    inv_hom := ext_apply fun p => (e p).symm_apply_apply
    hom_inv := ext hr }

@[simp] theorem Bij.iso_hom (h : f.Bij) : h.iso.hom = f := rfl

theorem bij_iff_iso : f.Bij ↔ ∃ e : E ≃ᵥ F, e.hom = f :=
  ⟨fun h => ⟨h.iso, rfl⟩, by rintro ⟨e, rfl⟩; exact e.bij⟩

end Hom
end OAI.NumberTheory.BSD.AG.VB

/-! ### Ext on test sets -/

namespace OAI.NumberTheory.BSD.AG.DetectZero
open Filter Topology

variable {X : Space} {p : Point X} {D : Set (Point X)} (h : DetectZero D)
include h

section
variable {L : Line X} {s t : Val X}

theorem line_eq (hs : L.RegAt p s) (ht : L.RegAt p t)
    (he : ∀ᶠ q in 𝓝 p, q ∈ D → s q.x = t q.x) : s p.x = t p.x :=
  (((L.frame p)⁻¹).isUnit.map (Val.eval p.x)).mul_right_inj.mp <|
    h.eq hs ht (he.mono fun q hq hd => by simp [hq hd])

theorem line_ext (hs : L.Section s) (ht : L.Section t)
    (he : ∀ p ∈ D, s p.x = t p.x) : s = t :=
  Val.ext _ _ fun x => h.line_eq (hs ⟨_, x⟩) (ht _) (.of_forall he)

theorem line_Γ_ext {s t : L.Γ} (he : ∀ p ∈ D, L.eval p s = L.eval p t) : s = t :=
  Subtype.ext (h.line_ext s.isSection t.isSection he)

end

open VB
variable {E F : VB X} {s t : E.Raw}

theorem vb_eq (hs : E.RegAt p s) (ht : E.RegAt p t)
    (he : ∀ᶠ q in 𝓝 p, q ∈ D → evalRaw q s = evalRaw q t) :
    evalRaw p s = evalRaw p t := by
  apply (E.frameFiber p p).symm.injective
  rw [← evalRaw_coords, ← evalRaw_coords]
  funext i
  refine h.eq (regAt_iff_coords.mp hs i) (regAt_iff_coords.mp ht i) ?_
  exact he.mono fun q hq hd => congrFun (show evalRaw q _ = evalRaw q _ from
    by rw [evalRaw_coords, evalRaw_coords, hq hd]) i

theorem vb_ext (hs : E.Section s) (ht : E.Section t)
    (he : ∀ p ∈ D, evalRaw p s = evalRaw p t) : s = t :=
  raw_ext fun p => h.vb_eq (hs p) (ht p) (.of_forall he)

theorem vb_Γ_ext {s t : E.Γ} (he : ∀ p ∈ D, E.eval p s = E.eval p t) : s = t :=
  Subtype.ext (h.vb_ext s.isSection t.isSection he)

theorem hom_eq {f g : E.RawLin F} (hf : HomAt p f) (hg : HomAt p g)
    (he : ∀ᶠ q in 𝓝 p, q ∈ D → f q = g q) : f p = g p :=
  E.fiber_ext p fun _ hs => h.vb_eq (hf.act hs) (hg.act hs)
    (he.mono fun q hq hd => by rw [evalRaw_rawAct, evalRaw_rawAct, hq hd])

theorem hom_ext {f g : E ⟶ᵥ F} (he : ∀ p ∈ D, f.fiber p = g.fiber p) : f = g :=
  VB.Hom.ext fun p => h.hom_eq (f.atFiber p) (g.atFiber p) (.of_forall he)

end OAI.NumberTheory.BSD.AG.DetectZero

/-! ### Open criteria on test sets -/

namespace OAI.NumberTheory.BSD.AG
open Filter Topology

variable {X : Space} {E F G : VB X} {p : Point X} {D : Set (Point X)}

namespace DetectClosed
open VB

/-- For an open condition near p, truth near p on the test set implies truth at p. -/
theorem local_test (h : DetectClosed D) {P : Point X → Prop}
    (hP : ∀ᶠ q in 𝓝 p, P q → ∀ᶠ q' in 𝓝 q, P q')
    (hD : ∀ᶠ q in 𝓝 p, q ∈ D → P q) : P p := by
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp (hP.and hD)
  have : U ⊆ interior {q | P q} :=
    h.subset ho isOpen_interior fun q ⟨hq, hd⟩ =>
      mem_interior_iff_mem_nhds.mpr ((hU hq).1 ((hU hq).2 hd))
  exact interior_subset (this hp)

variable {f : E.RawLin F}

theorem splitInj (h : DetectClosed D) (hf : HomAt p f)
    (hi : ∀ᶠ q in 𝓝 p, q ∈ D → SplitInj (f q)) : SplitInj (f p) :=
  h.local_test (hf.eventually.mono fun _ hq => hq.eventually_splitInj) hi

theorem surjective (h : DetectClosed D) (hf : HomAt p f)
    (hs : ∀ᶠ q in 𝓝 p, q ∈ D → Function.Surjective (f q)) : Function.Surjective (f p) :=
  h.local_test (hf.eventually.mono fun _ hq => hq.eventually_surjective) hs

theorem bijective (h : DetectClosed D) (hf : HomAt p f)
    (hb : ∀ᶠ q in 𝓝 p, q ∈ D → Function.Bijective (f q)) : Function.Bijective (f p) :=
  h.local_test (hf.eventually.mono fun _ hq => hq.eventually_bijective) hb

end DetectClosed

namespace VB

theorem finrank_fiber (E : VB X) (p : Point X) :
    Module.finrank p.R (E.Fiber p) = E.rank :=
  Module.finrank_fintype_fun_eq_card _

theorem finrank_stalk (E : VB X) (p : Point X) :
    Module.finrank (Germ p) (E.Stalk p) = E.rank :=
  Module.finrank_fintype_fun_eq_card _

theorem split_ses {f : E.Fiber p →ₗ[p.R] F.Fiber p} {g : F.Fiber p →ₗ[p.R] G.Fiber p}
    (h : g.comp f = 0)
    (hf : SplitInj f) (hg : Function.Surjective g)
    (hle : F.rank ≤ E.rank + G.rank) : LinSES f g :=
  .of_finrank_le h hf hg (by simpa only [finrank_fiber] using hle)

end VB

variable {f : E ⟶ᵥ F} {g : F ⟶ᵥ G}

namespace DetectClosed
open VB

theorem linSES (h : DetectClosed D) {f : E.RawLin F} {g : F.RawLin G}
    (hf : HomAt p f) (hg : HomAt p g) (h0 : (g p).comp (f p) = 0)
    (he : ∀ᶠ q in 𝓝 p, q ∈ D → LinSES (f q) (g q)) : LinSES (f p) (g p) := by
  refine VB.split_ses h0
    (h.splitInj hf (he.mono fun q hq hd => (hq hd).splitInj))
    (h.surjective hg (he.mono fun q hq hd => (hq hd).surj)) ?_
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp he
  obtain ⟨q, ⟨hq, _⟩, hd⟩ := h U ho _ isClosed_univ ⟨p, hp, trivial⟩
  simpa only [VB.finrank_fiber] using (hU hq hd).finrank_eq.le

theorem inj (h : DetectClosed D) (hi : ∀ p ∈ D, SplitInj (f.fiber p)) : f.Inj :=
  fun p => (h.splitInj (f.atFiber p) (.of_forall hi)).injective

theorem surj (h : DetectClosed D) (hs : ∀ p ∈ D, Function.Surjective (f.fiber p)) : f.Surj :=
  fun p => h.surjective (f.atFiber p) (.of_forall hs)

theorem bij (h : DetectClosed D) (hb : ∀ p ∈ D, Function.Bijective (f.fiber p)) : f.Bij :=
  fun p => h.bijective (f.atFiber p) (.of_forall hb)

theorem ses (h : DetectClosed D) (h0 : g.comp f = 0)
    (he : ∀ p ∈ D, LinSES (f.fiber p) (g.fiber p)) : VB.SES f g :=
  VB.ses_iff.mpr fun p => h.linSES (f.atFiber p) (g.atFiber p)
    (congrArg (fun k => k.fiber p) h0) (.of_forall he)

theorem ses_of_detectZero (h : DetectClosed D) (hD : DetectZero D)
    (he : ∀ p ∈ D, LinSES (f.fiber p) (g.fiber p)) : VB.SES f g :=
  h.ses (hD.hom_ext fun p hd => (he p hd).comp_zero) he

end DetectClosed
end OAI.NumberTheory.BSD.AG

/-! ### Field points -/

namespace OAI.NumberTheory.BSD.AG
variable {X : Space}

theorem Point.inseparable_map (p : Point X) (S : LR) (i : p.R →+* S) [IsLocalHom i] :
    Inseparable p (⟨S, X.map i p.x⟩ : Point X) := by
  let f := test p.x
  have he : f.point ⟨p.R, RingHom.id _⟩ = p := by simp [Hom.point, f]
  refine inseparable_iff_forall_isOpen.mpr fun U hU => ⟨fun hp => ?_, fun hq => ?_⟩
  · obtain ⟨s, hs, h⟩ := isOpen_point_iff.mp hU f _ (he.symm ▸ hp)
    exact h ⟨S, i⟩ ((show IsUnit s from hs).map i)
  · obtain ⟨s, hs, h⟩ := isOpen_point_iff.mp hU f ⟨S, i⟩ hq
    rw [← he]
    exact h _ ((isUnit_map_iff i s).mp hs)

theorem detectClosed_of_inseparable {D : Set (Point X)}
    (h : ∀ p, ∃ q ∈ D, Inseparable p q) : DetectClosed D := by
  rintro U hU Z hZ ⟨p, hu, hz⟩
  obtain ⟨q, hd, he⟩ := h p
  exact ⟨q, ⟨(he.mem_open_iff hU).mp hu, (he.mem_closed_iff hZ).mp hz⟩, hd⟩

def fieldPoints (X : Space) : Set (Point X) :=
  {p | ∃ (K : Type) (_ : Field K) (x : X (.of K)), p = ⟨.of K, x⟩}

theorem detectClosed_field (X : Space) : DetectClosed (fieldPoints X) := by
  apply detectClosed_of_inseparable
  intro p
  have he := p.inseparable_map (.of (IsLocalRing.ResidueField p.R)) (IsLocalRing.residue p.R)
  exact ⟨_, ⟨_, inferInstance, _, rfl⟩, he⟩

namespace VB

variable {E F G : VB X} {p : Point X}
variable {f : E ⟶ᵥ F} {g : F ⟶ᵥ G}

namespace Hom

theorem inj_of_field (h : ∀ (K : Type) [Field K] (x : X (.of K)),
    Function.Injective (f.fiber ⟨.of K, x⟩)) : f.Inj := by
  apply (detectClosed_field X).inj
  rintro _ ⟨K, _, x, rfl⟩
  exact SplitInj.of_field (K := K) (h K x)

theorem surj_of_field (h : ∀ (K : Type) [Field K] (x : X (.of K)),
    Function.Surjective (f.fiber ⟨.of K, x⟩)) : f.Surj := by
  apply (detectClosed_field X).surj
  rintro _ ⟨K, _, x, rfl⟩
  exact h K x

theorem bij_of_field (h : ∀ (K : Type) [Field K] (x : X (.of K)),
    Function.Bijective (f.fiber ⟨.of K, x⟩)) : f.Bij := by
  apply (detectClosed_field X).bij
  rintro _ ⟨K, _, x, rfl⟩
  exact h K x

end Hom

theorem SES.of_field (h0 : g.comp f = 0) (h : ∀ (K : Type) [Field K] (x : X (.of K)),
    LinSES (f.fiber ⟨.of K, x⟩) (g.fiber ⟨.of K, x⟩)) : SES f g := by
  apply (detectClosed_field X).ses h0
  rintro _ ⟨K, _, x, rfl⟩
  exact h K x

open Filter Topology

theorem HomAt.splitInj {f : E.RawLin F} (hf : HomAt p f)
    (h : ∀ᶠ q in 𝓝 p, Function.Injective (f q)) : SplitInj (f p) := by
  refine (detectClosed_field X).splitInj hf (h.mono ?_)
  rintro _ hi ⟨K, _, x, rfl⟩
  exact SplitInj.of_field (K := K) hi

namespace Hom

theorem Inj.split (h : f.Inj) (p) : SplitInj (f.fiber p) :=
  (f.atFiber p).splitInj (.of_forall h)

theorem Surj.split (h : f.Surj) (p) : SplitSurj (f.fiber p) :=
  .of_projective (h p)

theorem Inj.local_left (h : f.Inj) (p) :
    ∃ r : F.RawLin E, HomAt p r ∧ ∀ᶠ q in 𝓝 p, (r q).comp (f.fiber q) = LinearMap.id :=
  (f.atFiber p).local_left (h.split p)

theorem Surj.local_right (h : f.Surj) (p) :
    ∃ s : F.RawLin E, HomAt p s ∧ ∀ᶠ q in 𝓝 p, (f.fiber q).comp (s q) = LinearMap.id :=
  (f.atFiber p).local_right (h p)

/-! ### Ranks -/

theorem Inj.rank_le (h : f.Inj) (p : Point X) : E.rank ≤ F.rank := by
  simpa only [finrank_fiber] using (h.split p).finrank_le

theorem Surj.rank_le (h : f.Surj) (p : Point X) : F.rank ≤ E.rank := by
  simpa only [finrank_fiber] using LinearMap.finrank_le_finrank_of_surjective (h p)

theorem Bij.rank_eq (h : f.Bij) (p : Point X) : E.rank = F.rank :=
  (h.inj.rank_le p).antisymm (h.surj.rank_le p)

theorem Inj.bij (h : f.Inj) (hle : F.rank ≤ E.rank) : f.Bij :=
  fun p => (h.split p).bijective (by simpa only [finrank_fiber] using hle)

theorem Surj.bij (h : f.Surj) (hle : E.rank ≤ F.rank) : f.Bij :=
  fun p => OrzechProperty.bijective_of_surjective_of_finrank_le _ (h p)
    (by simpa only [finrank_fiber] using hle)

end Hom

theorem Iso.rank_eq (e : E ≃ᵥ F) (p : Point X) : E.rank = F.rank :=
  e.bij.rank_eq p

theorem SES.rank_eq (h : SES f g) (p : Point X) : F.rank = E.rank + G.rank := by
  simpa only [finrank_fiber] using (h.fiber p).finrank_eq

theorem SES.of_rank_le (h : g.comp f = 0) (hf : f.Inj) (hg : g.Surj)
    (hle : F.rank ≤ E.rank + G.rank) : SES f g :=
  ses_iff.mpr fun p => split_ses (congrArg (fun k => k.fiber p) h) (hf.split p) (hg p) hle

theorem IsZero.rank_eq (h : E.IsZero) (p : Point X) : E.rank = 0 := by
  have := h p
  rw [← E.finrank_fiber p, Module.finrank_eq_zero_of_subsingleton]

theorem isZero_of_rank (h : E.rank = 0) : E.IsZero := by
  have := Fintype.card_eq_zero_iff.mp h
  exact .of_isEmpty

/-! ### Stalk tests -/

namespace Hom

theorem splitInj_stalk (f : E ⟶ᵥ F) (p : Point X) :
    SplitInj (f.stalk p) ↔ SplitInj (f.fiber p) :=
  (f.atFiber p).splitInj_iff.symm

theorem surjective_stalk (f : E ⟶ᵥ F) (p : Point X) :
    Function.Surjective (f.stalk p) ↔ Function.Surjective (f.fiber p) :=
  (f.atFiber p).surjective_iff.symm

theorem bijective_stalk (f : E ⟶ᵥ F) (p : Point X) :
    Function.Bijective (f.stalk p) ↔ Function.Bijective (f.fiber p) :=
  ⟨fun h => ⟨((f.splitInj_stalk _).mp (.of_bijective h)).injective,
      (f.surjective_stalk _).mp h.surjective⟩,
   fun h => ⟨((f.splitInj_stalk _).mpr (.of_bijective h)).injective,
      (f.surjective_stalk _).mpr h.surjective⟩⟩

theorem Inj.split_stalk (h : f.Inj) (p) : SplitInj (f.stalk p) :=
  (f.splitInj_stalk _).mpr (h.split p)

theorem Inj.stalk (h : f.Inj) (p) : Function.Injective (f.stalk p) :=
  (h.split_stalk p).injective

theorem Surj.stalk (h : f.Surj) (p) : Function.Surjective (f.stalk p) :=
  (f.surjective_stalk _).mpr (h p)

end Hom

theorem SES.stalk (h : SES f g) (p) : LinSES (f.stalk p) (g.stalk p) :=
  .of_finrank_le (by rw [← Hom.comp_stalk, h.comp_zero, Hom.zero_stalk])
    (h.inj.split_stalk p) (h.surj.stalk p) (by simp only [finrank_stalk]; exact (h.rank_eq p).le)

theorem ses_iff_stalk : SES f g ↔ ∀ p, LinSES (f.stalk p) (g.stalk p) := by
  refine ⟨SES.stalk, fun h => ses_iff.mpr fun p => ?_⟩
  have he : g.comp f = 0 := Hom.stalk_ext fun q => by
    rw [Hom.comp_stalk, Hom.zero_stalk]
    exact (h q).comp_zero
  exact split_ses (congrArg (fun k => k.fiber p) he)
    ((f.splitInj_stalk _).mp (h p).splitInj)
    ((g.surjective_stalk _).mp (h p).surj)
    (by simpa only [finrank_stalk] using (h p).finrank_eq.le)

/-! ### Lift through an injection; descend through a surjection -/

variable {D : Set (Point X)}

namespace HomAt

theorem exists_lift {f : E.RawLin F} {k : G.RawLin F} (hf : HomAt p f)
    (hi : SplitInj (f p)) (hD : DetectZero D) (hk : HomAt p k)
    (hle : ∀ᶠ q in 𝓝 p, q ∈ D → (k q).range ≤ (f q).range) :
    ∃ a : G.Fiber p →ₗ[p.R] E.Fiber p, (f p).comp a = k p := by
  obtain ⟨r, hr, he⟩ := hf.local_left hi
  refine ⟨_, hD.hom_eq (hf.comp (hr.comp hk)) hk ?_⟩
  filter_upwards [he, hle] with q he hle hd
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, hu⟩ := hle hd ⟨v, rfl⟩
  change f q (r q (k q v)) = _
  have huu : r q (f q u) = u := LinearMap.congr_fun he u
  rw [← hu, huu]

theorem exists_desc {f : E.RawLin F} {k : E.RawLin G} (hf : HomAt p f)
    (hs : Function.Surjective (f p)) (hD : DetectZero D) (hk : HomAt p k)
    (hle : ∀ᶠ q in 𝓝 p, q ∈ D → (f q).ker ≤ (k q).ker) :
    ∃ a : F.Fiber p →ₗ[p.R] G.Fiber p, a.comp (f p) = k p := by
  obtain ⟨s, ht, he⟩ := hf.local_right hs
  refine ⟨_, hD.hom_eq ((hk.comp ht).comp hf) hk ?_⟩
  filter_upwards [he, hle] with q he hle hd
  refine LinearMap.ext fun v => ?_
  change k q (s q (f q v)) = _
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
  apply hle hd
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact LinearMap.congr_fun he _

theorem mem_range {f : E.RawLin F} {t : F.Raw} (hf : HomAt p f)
    (hi : SplitInj (f p)) (hD : DetectZero D) (ht : F.RegAt p t)
    (hm : ∀ᶠ q in 𝓝 p, q ∈ D → evalRaw q t ∈ (f q).range) :
    evalRaw p t ∈ (f p).range := by
  obtain ⟨r, hr, he⟩ := hf.local_left hi
  refine ⟨_, hD.vb_eq (hf.act (hr.act ht)) ht ?_⟩
  filter_upwards [he, hm] with q he hm hd
  obtain ⟨u, hu⟩ := hm hd
  have huu : r q (f q u) = u := LinearMap.congr_fun he u
  rw [evalRaw_rawAct, evalRaw_rawAct, ← hu, huu]

end HomAt

namespace Hom

theorem Inj.act_iff (hf : f.Inj) {s : E.Raw} :
    F.RegAt p (f.act s) ↔ E.RegAt p s :=
  (f.atFiber p).act_iff (hf.split p)

theorem Inj.mem_range (hf : f.Inj) (t : F.Γ) :
    t ∈ f.Γ.range ↔ ∀ p, F.eval p t ∈ (f.fiber p).range := by
  constructor
  · rintro ⟨s, rfl⟩ p
    exact ⟨_, (f.eval_Γ s).symm⟩
  · intro h
    choose u hu using fun p => LinearMap.mem_range.mp (h p)
    have he : f.act (pack u) = t.val := raw_ext hu
    refine ⟨⟨pack u, fun p => hf.act_iff.mp ?_⟩, ?_⟩
    · rw [he]; exact t.isSection p
    · apply Subtype.ext
      rw [Γ_val]; exact he

theorem Inj.mem_range_of_detect (hf : f.Inj) (hD : DetectZero D) {t : F.Γ}
    (hm : ∀ p ∈ D, F.eval p t ∈ (f.fiber p).range) : t ∈ f.Γ.range :=
  (hf.mem_range t).mpr fun p => (f.atFiber p).mem_range (hf.split p) hD (t.isSection p) (.of_forall hm)

theorem Inj.exists_lift_of_detect (hf : f.Inj) (hD : DetectZero D) (k : G ⟶ᵥ F)
    (hle : ∀ p ∈ D, (k.fiber p).range ≤ (f.fiber p).range) :
    ∃ a, f.comp a = k := by
  choose a ha using fun p =>
    (f.atFiber p).exists_lift (hf.split p) hD (k.atFiber p) (.of_forall hle)
  have e : rawComp f.fiber a = k.fiber := funext ha
  exact ⟨⟨a, fun p => (f.atFiber p).of_splitInj_comp (hf.split p) (by rw [e]; exact k.atFiber p)⟩, ext ha⟩

theorem Surj.exists_desc_of_detect (hf : f.Surj) (hD : DetectZero D) (k : E ⟶ᵥ G)
    (hle : ∀ p ∈ D, (f.fiber p).ker ≤ (k.fiber p).ker) :
    ∃ a : F ⟶ᵥ G, a.comp f = k := by
  choose a ha using fun p =>
    (f.atFiber p).exists_desc (hf p) hD (k.atFiber p) (.of_forall hle)
  have e : rawComp a f.fiber = k.fiber := funext ha
  exact ⟨⟨a, fun p => (f.atFiber p).of_comp_surjective (hf p) (by rw [e]; exact k.atFiber p)⟩, ext ha⟩

private theorem dz : DetectZero (X := X) Set.univ :=
  fun _ _ _ _ h p hp => h p ⟨hp, trivial⟩

theorem Inj.exists_lift (hf : f.Inj) (k : G ⟶ᵥ F)
    (hle : ∀ p, (k.fiber p).range ≤ (f.fiber p).range) :
    ∃ a, f.comp a = k :=
  hf.exists_lift_of_detect dz k (fun p _ => hle p)

theorem Surj.exists_desc (hf : f.Surj) (k : E ⟶ᵥ G)
    (hle : ∀ p, (f.fiber p).ker ≤ (k.fiber p).ker) :
    ∃ a : F ⟶ᵥ G, a.comp f = k :=
  hf.exists_desc_of_detect dz k (fun p _ => hle p)

end Hom

/-! ### SES universal properties -/

namespace SES
variable {H : VB X} (h : SES f g)
include h

theorem Γ_exact : Function.Exact f.Γ g.Γ := by
  intro s
  constructor
  · intro hs
    exact (h.inj.mem_range s).mpr fun p => (h.exact p _).mp (by rw [← g.eval_Γ, hs, map_zero])
  · rintro ⟨t, rfl⟩
    rw [← LinearMap.comp_apply, ← Hom.comp_Γ, h.comp_zero, Hom.zero_Γ]; rfl

theorem exists_lift (k : H ⟶ᵥ F) (hk : g.comp k = 0) : ∃ a, f.comp a = k := by
  apply h.inj.exists_lift
  rintro p _ ⟨u, rfl⟩
  exact (h.exact p _).mp (congrArg (fun m => m.fiber p u) hk)

theorem exists_desc (k : F ⟶ᵥ H) (hk : k.comp f = 0) : ∃ a : G ⟶ᵥ H, a.comp g = k := by
  apply h.surj.exists_desc
  intro p y hy
  obtain ⟨u, rfl⟩ := (h.exact p y).mp hy
  exact congrArg (fun m => m.fiber p u) hk

def lift (k : H ⟶ᵥ F) (hk : g.comp k = 0) : H ⟶ᵥ E :=
  (h.exists_lift k hk).choose

@[simp] theorem comp_lift (k : H ⟶ᵥ F) (hk : g.comp k = 0) :
    f.comp (h.lift k hk) = k :=
  (h.exists_lift k hk).choose_spec

def desc (k : F ⟶ᵥ H) (hk : k.comp f = 0) : G ⟶ᵥ H :=
  (h.exists_desc k hk).choose

@[simp] theorem desc_comp (k : F ⟶ᵥ H) (hk : k.comp f = 0) :
    (h.desc k hk).comp g = k :=
  (h.exists_desc k hk).choose_spec

end SES
end VB
end OAI.NumberTheory.BSD.AG
