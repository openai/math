module

public import OAI.NumberTheory.Langlands.CFT.World
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import OAI.NumberTheory.Langlands.RamificationIndices
import OAI.NumberTheory.Langlands.CFT.World.System.Seed
import OAI.NumberTheory.Langlands.CFT.Arch
import OAI.NumberTheory.Langlands.CFT.Unram

/-!
# Local class formation

Constructed using finite unramified extensions as references.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Local

open Langlands

open Function World

/-- Elementary existence of unramified extensions. -/
@[expose] public def References : Prop :=
  ∀ (K : world.Obj) [IsUltrametricDist (world.F K)] (n : ℕ), 0 < n →
    ∃ (M : world.Obj) (_ : IsUltrametricDist (world.F M)) (u : Emb K M),
      u.IsGalois ∧ ramIndex (world.F K) (world.F M) = 1 ∧ u.degree = n

variable {K L : world.Obj}

private theorem cont (f : Emb K L) : Continuous f.hom := f.valid

private theorem ultra (f : Emb K L) :
    IsUltrametricDist (world.F K) ↔ IsUltrametricDist (world.F L) :=
  f.hom.ultra_iff (cont f)

private theorem arch (h : ¬ IsUltrametricDist (world.F K)) : IsArch (world.F K) :=
  (LocalFld.dichotomy _).resolve_right h

open scoped Classical in
private def R : system.SeedRel :=
  fun {K _} f y x => if _ : IsUltrametricDist (world.F K)
    then Unram (f := f.hom) y x
    else orderOf y = orderOf x

variable {f : Emb K L}

private theorem zpow {y x} (hy : R f y x) (l : ℤ) :
    R f (y ^ l) (x ^ l) := by
  unfold R at *
  split at hy <;> rename_i h
  · rw [dite_eq_left h]
    exact hy.zpow l
  · rw [dite_eq_right h]
    exact order_zpow_eq hy l

private theorem scale (hb : system.Bound)
    (hf : f.IsGalois) {y x} (hy : R f y x)
    {K' L' : world.Obj} {g : Emb K' L'} (hg : g.IsGalois)
    (i : Emb K K') (j : Emb L L') (sq : j.comp f = g.comp i) :
    R g (system.res hf g i j sq y) (x ^ i.degree) := by
  unfold R at *
  split at hy <;> rename_i h
  · have hk := (ultra i).mp h
    rw [dite_eq_left hk]
    exact hy.restrict hf g.hom (cont i) (cont j) (congrArg Emb.hom sq)
  · rw [dite_eq_right ((ultra i).not.mp h)]
    have := arch h
    exact arch_scale hb hf hg i j sq hy

private theorem exists_seed (hpw : PowerLaw) (refs : References)
    (hf : f.IsGalois) :
    ∃ (M : world.Obj) (u : Emb K M) (_ : u.IsGalois) (y : system.H u),
      R u y (mfrac f.degree) := by
  by_cases h : IsUltrametricDist (world.F K)
  · obtain ⟨M, _, u, hu, hr, hd⟩ := refs K _ f.degree_pos
    obtain ⟨y, hy⟩ := unram_exists (cont u) hu hr
    exact ⟨M, u, hu, y, by erw [R, dite_eq_left h, ← hd]; exact hy⟩
  · have := arch h
    obtain ⟨y, hy⟩ := arch_exists hpw (cont f) hf
    exact ⟨L, f, hf, y, by erw [R, dite_eq_right h]; exact hy⟩

private theorem ord_uniq (hb : system.Bound) (refs : References)
    (hf : f.IsGalois) {y y' x} (hy : R f y x) (hy' : R f y' x) :
    orderOf y = orderOf x ∧ y = y' := by
  rw [R] at hy hy'
  by_cases h : IsUltrametricDist (world.F K)
  · rw [dite_eq_left h] at hy hy'
    obtain ⟨M, _, u, hu, hr, hd⟩ := refs K _ f.degree_pos
    obtain ⟨N, v, j, k, hv, ej, ek⟩ := common f u
    obtain ⟨-, I, hi, hI⟩ := reference (cont u) hu (br_bound hb (cont u) hu) hr
    have := (ultra f).mp h
    have := (ultra v).mp h
    have cmp {z : system.H f} (hz : Unram (f := f.hom) z x) :
        ∃ w : system.H u, I w = x ∧ system.infl hu v k ek w = system.infl hf v j ej z := by
      obtain ⟨w, hw, he⟩ := hz.compare (cont f) hf (cont u) hu hr hd (cont v) hv
        (cont j) (congrArg Emb.hom ej) (cont k) (congrArg Emb.hom ek)
      exact ⟨w, hI _ _ hw, he⟩
    obtain ⟨w, hw, ew⟩ := cmp hy
    obtain ⟨w', hw', ew'⟩ := cmp hy'
    obtain rfl : w = w' := hi (hw.trans hw'.symm)
    have inj := system.infl_injective j ej hf hv (hb j (Emb.tower hv _ _ ej))
    have inj' := system.infl_injective k ek hu hv (hb k (Emb.tower hv _ _ ek))
    refine ⟨?_, inj (ew.symm.trans ew')⟩
    erw [← orderOf_injective _ inj y, ← ew, orderOf_injective _ inj', ← hw,
      orderOf_injective I hi]
    rfl
  · rw [dite_eq_right h] at hy hy'
    have := arch h
    exact ⟨hy, arch_unique hb (cont f) hf (hy.trans hy'.symm)⟩

private theorem seeds (hpw : PowerLaw) (refs : References) :
    system.Seeds R where
  zpow _ _ _ hy := zpow hy
  order hf _ _ hy := (ord_uniq (bound hpw) refs hf hy hy).1
  unique hf _ _ _ hy hy' := (ord_uniq (bound hpw) refs hf hy hy').2
  infl {K} _ _ _ hf _ _ hy _ hu j e := by
    have h := scale (bound hpw) hf hy hu (.id _) j e
    have hd : (Emb.id K).degree = 1 := RingHom.degree_id
    rw [hd, pow_one] at h
    exact h
  abundant hf i := by
    obtain ⟨M, u, hu, y, hy⟩ := exists_seed hpw refs hf
    exact ⟨M, u, hu, y, hy, fun g hg j sq => scale (bound hpw) hu hy hg i j sq⟩

open scoped Classical in
private def invs (D : system.WithSeeds R) : LocalInvFamily :=
  fun f => if cf : Continuous f then D.I (emb cf) else 1

public theorem formation (hpw : PowerLaw) (refs : References) : LocalFormation := by
  have s := seeds hpw refs
  obtain ⟨D⟩ := s.exists_withSeeds (bound hpw)
  refine LocalFormation.of_exists ⟨invs D, ?_, ?_, ?_⟩
  · intro A B _ _ _ _ f hf cf
    erw [invs, dite_eq_left cf]
    exact D.invariant (f := emb cf) hf
  · intro A B A' B' _ _ _ _ _ _ _ _ f hf cf g hg cg i ci j cj sq x
    erw [invs, dite_eq_left cg, invs, dite_eq_left cf]
    exact D.res s (f := emb cf) (g := emb cg) hf hg (emb ci) (emb cj) (Emb.ext sq) x
  · intro A B _ _ _ _ ha _ f hf cf t ht χ hχ a
    erw [invs, dite_eq_left cf]
    refine D.of_seed (f := emb cf) hf ?_
    erw [R, dite_eq_left (show IsUltrametricDist (world.F (obj A)) from ha)]
    refine ⟨χ, χ t, ur_of_inertia cf hf ?_ χ ?_, a, rfl, rfl⟩
    · simpa only [FrobPow, pow_one] using ht
    · intro g hg
      exact hχ g (by simpa only [FrobPow, pow_zero, pow_one] using hg)

end OAI.NumberTheory.Langlands.CFT.Local
