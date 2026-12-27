module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.RealFill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-! # Local properties of the test slots -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Shore
open P2 Wide SharedCat Sound

variable {R : Realization} (X : Shore R) (p : Nat.Primes)
variable (S : Set (Place ℚ)) (v : Place ℚ)
open Adic Splice Subobject

section

private abbrev stagger (t : ℝ) :=
  Wide.pushFamily R.eval (fun _ => X.toTide.canPush _ t)

private lemma steady (t : ℝ) : WStrict (stagger X t) := pushFamily_strict ..

private lemma seq_wses (t : ℝ) (C : ShortComplex (ModuleCat ℤ)) (h : C.ShortExact) :
    WSES ((stagger X t).map C.f) ((stagger X t).map C.g) :=
  pushNat_wses _ _ _ (fun A => (h.map_of_exact (R.eval.flip.obj A)).ses)

lemma flat_horizon [Nonempty S] (t) : FlatTower p.val (X.horizon p S t) :=
  (powerTower_flat p).map' ((steady X t).mero S) (fun i j =>
    ((seq_wses X t _ ((powerTower_flat p).shortExact i j)).mapM S).shortExact)

lemma flat_swell (t) : FlatTower p.val (X.swell p v t) :=
  (powerTower_flat p).map' (stagger X t ⋙ takeBand _ v ⋙ Band.laurent _) (fun i j =>
    ((seq_wses X t _ ((powerTower_flat p).shortExact i j)).mapL v).shortExact)

lemma flat_foam (k t) : FlatTower p.val (X.foam p v k t) :=
  (powerTower_flat p).map' (((steady X t).band v).jet k) (fun i j =>
    ((seq_wses X t _ ((powerTower_flat p).shortExact i j)).mapJ v k).shortExact)

lemma flat_bay [Nonempty S] : FlatTower p.val (X.bay p S) :=
  flat_pool _ _ (X.flat_horizon p S)

lemma flat_wave : FlatTower p.val (X.wave p v) :=
  flat_pool _ _ (X.flat_swell p v)

lemma flat_reef : FlatTower p.val (X.reef p v) :=
  flat_pool _ _ (X.flat_foam p v 0)

end

lemma shingle_mono {r s : ℝ} (h : r ≤ s) (d) (n) :
    X.shingle p v r d n ≤ X.shingle p v s d n := by
  rw [shingle, shingle, ← X.waveι_comm p v n h, push_comp]
  exact push_mono _ <| push_le_iff_le_pull.mpr
    (Band.Hom.mapL_depth _ (((X.test p n).fits h v).refl _))

lemma shingle_anti (t) (n) : Antitone (fun d => X.shingle p v t d n) :=
  fun _ _ e => push_mono _ (Band.depth_anti _ e)

namespace Buoyant
variable {X p} (b : X.Buoyant p)
include b

omit b in
private lemma fill_iso {C : Type*} [Category* C] [Abelian C] {A B : C}
    {U : ℕ → Subobject A} (h : Fill U) (f : A ⟶ B) [IsIso f] :
    Fill (fun i => (U i).push f) := by
  change Fill (fun i => (U i).push (asIso f).hom)
  simp_rw [push_iso]
  exact h.pull_of_mono _ 0 (by rw [image_eq_top_iff.mpr inferInstance]; exact le_top)

lemma shoal : Shoal p (X.shingle p v) where
  flat := X.flat_wave p v
  paved r d := by
    refine ⟨_, X.flat_foam p v d r, (X.jetNet p v d).app r ≫ X.waveι p v r, ?_⟩
    intro n
    change Mono ((((X.test p n).X r).band v).jetι d ≫ (X.waveι p v r).app n) ∧
      imageSubobject ((((X.test p n).X r).band v).jetι d ≫ (X.waveι p v r).app n) = _
    have := b.waveι_iso v r
    exact ⟨inferInstance, image_comp ..⟩
  mono h d n := X.shingle_mono p v h d n
  anti t _ _ e n := X.shingle_anti p v t n e
  fill r n := by
    have := b.waveι_iso v r
    exact fill_iso (Band.fill_depth _ Nat.mono_cast (fun x =>
      (exists_nat_gt x).imp (fun _ => le_of_lt))) ((X.waveι p v r).app n)

lemma submerge_range {v : Place ℚ} (e : v ≠ .finite p) (t) (n) :
    imageSubobject ((X.submerge p v).app n) = X.shingle p v t 0 n := by
  have := b.reefι_iso e t
  rw [shingle, Band.depth, ← image_comp, ← push_top, ← push_top, ← X.reefι_submerge,
    push_comp]
  rw [show Subobject.push ((X.reefι p v t).app n) ⊤ = ⊤ from
    (push_top _).trans (image_eq_top_iff.mpr inferInstance)]

private lemma shingle_still_le {v : Place ℚ} (e : v ≠ .finite p) {r s : ℝ}
    (h : r ≤ s) (d) (n) :
    X.shingle p v r d n = X.shingle p v s d n := by
  have u := (b n h).away e
  have := u.jet_iso d
  rw [shingle, shingle, ← X.waveι_comm p v n h, push_comp]
  congr 1
  rw [Band.depth, Band.depth, ← image_comp, ← push_top,
    Band.Hom.jetι_mapL _ (u.fits.refl d), push_comp,
    push_top, image_eq_top_iff.mpr inferInstance, push_top]

lemma shingle_still {v : Place ℚ} (e : v ≠ .finite p) (r s d) (n) :
    X.shingle p v r d n = X.shingle p v s d n := by
  rcases le_total r s with h|h
  · exact b.shingle_still_le e h d n
  · exact (b.shingle_still_le e h d n).symm

open FM

private lemma ferries_set {S T : Set (Place ℚ)} [Finite T] (h : T ⊂ S)
    (r) (d : T → ℝ) (n) :
    Ferries (fun i : T => (X.loc p S i).app n) (fun i => X.shingle p i r (d i) n) := by
  let W := (X.test p n).X r
  have f : Ferries (fun i : T => W.loc S i)
      (fun i => (W.band i).depth (d i)) := by
    unfold Ferries
    convert! W.epi_cutParts_of_ssubset h d using 1
    refine Pi.hom_ext _ _ (fun i => ?_)
    rw [Pi.lift_comp_π, W.cutParts_π]
  rw [ferries_iff] at f ⊢
  intro y
  have a (v) := b.waveι_iso v r
  choose z hz using fun i : T => surjective_ap ((X.waveι p i r).app n) (y i)
  obtain ⟨x,hx⟩ := f z
  refine ⟨ap ((X.bayι p S r).app n) x,fun i => ?_⟩
  rw [shingle, mem_push]
  refine ⟨_, hx i, ?_⟩
  rw [map_sub, hz, ← ap_comp, ← ap_comp, bayι_loc]

lemma ferries {ι : Type} [Finite ι] {S : Set (Place ℚ)}
    (q : ι → Place ℚ) (hq : Function.Injective q) (h : Set.range q ⊂ S)
    (r) (d : ι → ℝ) (n) :
    Ferries (fun i => (X.loc p S (q i)).app n) (fun i => X.shingle p (q i) r (d i) n) := by
  let e := Equiv.ofInjective q hq
  have : Finite (Set.range q) := Finite.of_equiv _ e
  rw [ferries_iff]
  intro y
  obtain ⟨x,hx⟩ := ferries_iff.mp (b.ferries_set h r (d ∘ e.symm) n)
    (e.piCongrLeft (fun i : Set.range q => El ((X.wave p i).obj n)) y)
  refine ⟨x,fun i => ?_⟩
  simpa only [Equiv.piCongrLeft_apply_apply, Function.comp_apply,
    Equiv.symm_apply_apply] using! hx (e i)

lemma displays {S T : Set (Place ℚ)} (hp : .finite p ∈ S)
    (r : ℝ) (d : T → ℝ) (n)
    {A B : R.sat.RAb} (α : (X.bay p S).obj n ⟶ B) (x : A ⟶ B) [Mono α] [Mono x]
    (h : imageSubobject x = (((X.test p n).X r).window S T d).push
      ((X.bayι p S r).app n ≫ α))
    {ι : Type} (q : ι → T) (hq : Function.Surjective q) :
    Displays (fun i => (X.loc p S (q i)).app n)
      (fun i => X.shingle p (q i) r (d (q i)) n) α x := by
  have := b.bayι_iso hp r
  have ww (v) := b.waveι_iso v r
  let U := ⨅ i : T, (X.shingle p i r (d i) n).pull ((X.loc p S i).app n)
  have e : imageSubobject x = U.push α := by
    rw [h, push_comp]
    congr 1
    apply pull_injective ((X.bayι p S r).app n)
    rw [pull_push_of_mono, show U = ⨅ i : T, _ from rfl, pull_iInf]
    refine iInf_congr fun i => ?_
    rw [← pull_comp, bayι_loc, pull_comp, shingle, pull_push_of_mono]
  refine ⟨inferInstance,fun {Y} y => ?_⟩
  have u (z : Y ⟶ (X.bay p S).obj n) : U.Factors z ↔
      ∀ i, (X.shingle p (q i) r (d (q i)) n).Factors (z ≫ (X.loc p S (q i)).app n) := by
    simp only [← image_le_iff, U, le_iInf_iff, image_comp, push_le_iff_le_pull]
    exact hq.forall
  change (MonoOver.mk x).Factors y ↔ _
  rw [← mk_factors_iff, ← imageSubobject_mono, e, Subobject.push, imageSubobject_mono,
    mk_factors_iff]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z ≫ U.arrow, Category.assoc .., (u _).mp ?_⟩
    rw [← image_le_iff, image_comp]
    exact (push_mono _ le_top).trans (push_arrow_top _).le
  · rintro ⟨z,rfl,g⟩
    refine ⟨U.factorThru z ((u z).mpr g),?_⟩
    exact factorThru_arrow_assoc U z ((u z).mpr g) α

end Buoyant
end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
