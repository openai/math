module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Tuning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat

/-!
# Concrete comparisons

* Chord: evaluation commutes with the diagrams.
* `Concert.local_play`: arbitrary Laurent station, even on local-only
  coefficients.
* `Concert.levels`: the rational compact evaluation on passage to the
  limit over prefixes.
* `Concert.pact`: consequently the integral compact comparison.

The comparison range is that of `Reaches`, `Levels`, so applies to all
partial fibers and is unrestricted away from the coefficient prime
and infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

open Opposite Plumb P3.Raw Spiral

variable {C : Context} (D : Sheet C) (e : ℕ ↪o ℝ)
variable {p : Nat.Primes} {S : Finset Nat.Primes}

lemma play_natural {n m : Node} {X : Station n} {Y : Station m} (r : Route X Y) :
    D.CW.map r.ambient ≫ play D e Y =
      play D e X ≫ limMap (coilMap D e r) := by
  apply limit.hom_ext; intro i
  rw [Category.assoc, play_π, Category.assoc, limMap_π, ← Category.assoc, play_π]
  exact (r.eval_natural D _).symm

lemma play_square {n m : Node} {X : Station n} {Y : Station m} (r : Route X Y)
    {U V : CochainComplex (Curr C) ℤ}
    {a : Axis Pro.const (coil D e X) U} {b : Axis Pro.const (coil D e Y) V}
    {f : U ⟶ V} (h : a.Square b (coilMap D e r) f) :
    D.CW.map r.ambient ≫ (play D e Y ≫ b.hom) =
      (play D e X ≫ a.hom) ≫ (Pro.const.mapHomologicalComplex _).map f :=
  h.listen (play_natural D e r)

lemma chord (S : Finset Nat.Primes) : Chord (signal D e S) where
  arch N := play_natural D e ((rational S).locRoute N (SPlace.arch S))
  fin N q := play_natural D e ((rational S).locRoute N (SPlace.rat q q.prop))
  natG f := play_natural D e (gRoute f)
  natB f := play_natural D e (lRoute f (SPlace.arch S))
  natL f q := play_natural D e (lRoute f (SPlace.rat q q.prop))

namespace Concert
open Filter

variable (live : ∀ i, e i ∈ C.model.axes)

include live in
lemma prefix_comparison (two : ⟨2, Nat.prime_two⟩ ∈ S) {m : ℕ} (hm : 0 < m) :
    (rational S).Comparison D (block e m) :=
  rational_comparison two D (block_subset e live m)
    (Finset.card_pos.mp (by simpa))

abbrev Away (p : Nat.Primes) (v : Place ℚ) : Prop :=
  ∃ q : FPlace ℚ, v = Place.finite q ∧ q.p ≠ p

abbrev dualityPrime : Nat.Primes := ⟨2,Nat.prime_two⟩
abbrev test := rational {dualityPrime}

include live in
lemma standard (v : Place ℚ) (M : FRep (GalAbs v.Completion))
    (h : Admissible {p} M.obj) :
    Reaches (play D e (test.anyL v M)) (Away p v) := by
  have c m (hm : 0 < m) : test.Comparison D (block e m) :=
    prefix_comparison D e live (Finset.mem_singleton_self _) hm
  refine .of_tail (limit.isLimit _) _ (fun i hi => ?_) ⟨3,?_⟩
  · refine (eventually_ge_atTop (i.toNat + 3)).mono (fun m hm => ?_)
    erw [play_π,quasiIsoAt_iff_isIso_homologyMap]
    rcases hi with hi|⟨q,rfl,hq⟩
    · exact ((c m (by omega)).any_eval v M).iso i (by unfold localRange; rw [card_block]; omega)
    · have co := (h.coprime (mt Finset.mem_singleton.mp hq)).symm
      exact (test.isIso_anyAlpha_iff ..).mp (((c m (by omega)).coprime q M co).iso i (by rw [card_block]; omega))
  · erw [play_π]; exact ((c 3 (by decide)).any_eval v M).mono 2 (by simp [localRange])

include live in
theorem local_play (v : Place ℚ) {T : Type} [Group T] [TopologicalSpace T]
    (r : Dial v.loc T) (N : FRep T) (h : Admissible {p} N.obj) :
    Reaches (play D e ((ratLaur v).station r N)) (Away p v) := by
  let X := (ratLaur v).station r N
  let M := N.res r.hom
  let f : Route X (test.anyL v M) := (ratLaur v).toStd r (test.ref.loc_injective v) N
  let g : Route (test.anyL v M) X := (ratLaur v).ofStd r (test.ref.loc_injective v) N
  have : IsIso (coilMap D e g) :=
    ⟨coilMap D e f, by rw [← coilMap_trans]; exact coilMap_refl ..,
      by rw [← coilMap_trans]; exact coilMap_refl ..⟩
  have eq := play_natural D e g
  have eg : g.ambient = 𝟙 X.ambient := Route.refl_ambient (X := X)
  erw [eg, D.CW.map_id, Category.id_comp] at eq
  erw [eq]
  exact .comp (standard D e live v M h) (.of_quasi inferInstance)

section

variable (N : FRep (GalS ℚ S)) (m : ℕᵒᵖ)

abbrev J := block e m.unop

def eval :
    (Plumb.map D.PW).obj ((ambient S ℤ (Ref.canon ℚ)).obj N.obj) ⟶ (score D e N).diagram.obj m where
  G := (rational S).meroEval D (J e m) N
  B := (rational S).laurentEval D (J e m) N (SPlace.arch S)
  L q := (rational S).laurentEval D (J e m) N (SPlace.rat q q.prop)
  arch := (rational S).meroEval_locAt D (J e m) N (SPlace.arch S)
  fin q := (rational S).meroEval_locAt D (J e m) N (SPlace.rat q q.prop)

def cover : Cover ((score D e N).diagram.obj m) where
  T := (rational S).places D (J e m) N
  b := ((rational S).placesParts D (J e m) N).π (SPlace.arch S)
  l q := ((rational S).placesParts D (J e m) N).π (SPlace.rat q q.prop)
  f := (rational S).loc D (J e m) N
  fb := (rational S).loc_π D (J e m) N (SPlace.arch S)
  fl q := (rational S).loc_π D (J e m) N (SPlace.rat q q.prop)
  split := Cover.isIso_split (SPlace.ratEquiv S) _
    ((rational S).placesParts D (J e m) N).π (limit.isLimit _)

/-- Compact support comparison, identifying double and single fiber. -/
lemma quasi_C (i : ℤ) (h : IsIso ((rational S).alpha D (J e m) N i)) :
    QuasiIsoAt (eval D e N m).C i := by
  have t : QuasiIsoAt ((rational S).eval D (J e m) N) i :=
    (quasiIsoAt_iff_isIso_homologyMap ..).mpr
      (((rational S).isIso_alpha_iff ..).mp h)
  exact (ambientCover (Ref.canon ℚ) N.obj).quasiIsoAt_C
    (cover D e N m) D.PW (eval D e N m) ((rational S).placesEval D (J e m) N)
    ((rational S).meroEval_loc D (J e m) N)
    ((rational S).placesEval_π D (J e m) N (SPlace.arch S))
    (fun q => (rational S).placesEval_π D (J e m) N (SPlace.rat q q.prop)) i t

lemma ring_proj :
    (chord D e S).ring N ≫ (tip (score D e N).diagram).π.app m =
      eval D e N m :=
  Plumb.hom_ext (play_π D e ((rational S).M N) m)
    (play_π D e ((rational S).L N (SPlace.arch S)) m)
    (fun q => play_π D e ((rational S).L N (SPlace.rat q q.prop)) m)

end

private lemma through {A : Type*} [Category* A] [Abelian A]
    [HasLimitsOfShape ℕᵒᵖ A] [HasExactLimitsOfShape ℕᵒᵖ A]
    {X : Plumb S A} {Y : ℕᵒᵖ ⥤ Plumb S A}
    (f : X ⟶ (tip Y).pt)
    (h : ∀ i, ∀ᶠ m in atTop, QuasiIsoAt (f ≫ (tip Y).π.app (op m)).C i) :
    QuasiIso f.C :=
  ⟨fun i => axis_tail ((ends_tip Y).atPort .C) f.C i
    ((h i).mono fun m hm => by rwa [Plumb.comp_C] at hm)⟩

variable (two : ⟨2,Nat.prime_two⟩ ∈ S)

include live two in
theorem compact (N : FRep (GalS ℚ S)) (h : Admissible S N.obj) :
    QuasiIso ((chord D e S).ring N).C := by
  refine through _ (fun i => (eventually_gt_atTop i.toNat).mono (fun m hm => ?_))
  rw [ring_proj]
  exact quasi_C D e N (op m) i
    (((prefix_comparison D e live two (m := m) (by omega)).compact N h).iso i (by rw [card_block]; omega))

include live two in
theorem levels (hp : p ∈ S) (N : FRep (GalS ℚ S)) (h : Admissible {p} N.obj) :
    Levels ((chord D e S).ring N) p := by
  have hl (v : Place ℚ) :
      Reaches (play D e ((rational S).L N v)) (Away p v) :=
    local_play D e live v ((rational S).locDial v) N h
  exact ⟨compact D e live two N (h.mono (Finset.singleton_subset_iff.mpr hp)),
    (hl (SPlace.arch S)).mono False.elim,
    fun q => (hl (SPlace.rat q q.prop)).mono fun h => ⟨ratPlace q, rfl, h⟩⟩

lemma primary {G : Type} [Group G] [TopologicalSpace G] (N : FRep G)
    (n : ℕ) (h : ∀ x : N.obj, p.val ^ n • x = 0) :
    Admissible {p} N.obj :=
  KilledBy.admissible h ((SupportedOn.prime (Finset.mem_singleton_self p)).pow n)

include live two in
theorem pact (hp : p ∈ S) (u : Spread p D.W) :
    Nonempty (Pact (signal D e S) u) :=
  (chord D e S).pact u hp
    (fun N n h => levels D e live two hp N (primary _ n h))

include live two in
/-- The strict endpoint effect (in the single-fiber presentation). Thus for
e.g. m = 2 the restriction from three vertices to two in degree two is monic
with image exactly the image of alpha. This image is strictly smaller than
the endpoint cohomology, even though cohomology has stabilized at the next
prefix. -/
theorem endpoint (N : FRep (GalS ℚ S)) (h : Admissible S N.obj) (nontrivial : Nontrivial N.obj)
    {m k : ℕ} (hm : 0 < m) (hk : m < k) :
    let s := homologyMap ((rational S).compactOmit D (block_mono e hk.le) N) m
    let α j := (rational S).alpha D (block e j) N m
    α k ≫ s = α m ∧ IsIso (α k) ∧ Mono s ∧ Vast Pro.const s := by
  intro s α
  have w : α k ≫ s = α m := (rational S).alpha_omit ..
  have la (j) (hj : 0 < j) := (prefix_comparison D e live two hj).compact N h
  have top : IsIso (α k) := (la k (hm.trans hk)).iso _ (by rw [card_block]; omega)
  have bot : Mono (α m) := (la m hm).mono _ (by rw [card_block])
  have eq : s = inv (α k) ≫ α m := by rw [← w,IsIso.inv_hom_id_assoc]
  refine ⟨w, top, by rw [eq]; infer_instance, ?_⟩
  have v : Vast Pro.const (α m) := by
    have vv := (rational_partitions S).vast D (block_subset e live m)
      (Finset.card_pos.mp (by simpa)) N h nontrivial
    rw [card_block] at vv
    exact vv
  intro R
  obtain ⟨Q,lq,xq,t,et,ht⟩ := v R
  exact ⟨Q,lq,xq,t,et,by rw [eq, Category.assoc, ht, comp_zero]⟩

end Concert
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
