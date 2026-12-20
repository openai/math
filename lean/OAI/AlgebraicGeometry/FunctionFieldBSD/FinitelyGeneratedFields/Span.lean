module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.PrimeClass

/-!
# Spanning low support cohomology by prime classes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations TopologicalSpace Filter Topology
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport


lemma trim {X : Scheme.{0}} [NoetherianSpace X] {S : Set X} (hS : IsClosed S)
    {x : X} (hx : Maximal (· ∈ S) x) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, y ∈ S → y ∈ closure ({x} : Set X) := by
  obtain ⟨T,hT,cl,irr,rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  suffices ev : ∀ᶠ y in 𝓝 x, ∀ t ∈ T, y ∈ t → y ∈ closure ({x} : Set X) by
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ev
    exact ⟨⟨_,ho⟩, hx, by rintro y hy ⟨t,ht,h⟩; exact hU hy t ht h⟩
  rw [eventually_all_finite hT]
  intro t ht
  by_cases g : x ∈ t
  · obtain ⟨z,hz⟩ := QuasiSober.sober (irr t ht) (cl t ht)
    have le : x ⤳ z := hx.2 ⟨t,ht,hz.mem⟩ (hz.specializes g)
    exact Eventually.of_forall fun _ hy => specializes_iff_mem_closure.mp
      (le.trans (hz.specializes hy))
  filter_upwards [(cl t ht).isOpen_compl.mem_nhds g] with y ny hy using (ny hy).elim

variable {k : Type} [Field k] [IsAlgClosed k] {r n : ℕ}

lemma localize_open {X Y : Scheme.{0}} (R : Type) [CommRing R]
    {S : Set X} (hS : IsClosed S) (j : Y ⟶ X) [IsOpenImmersion j]

    (i : ℤ) :
    Exact (incl (R := R) (i := i) (show S \ Set.range j ⊆ S from Set.sdiff_subset))
      (EtaleSupport.pull j .rfl) :=
  (localization_open R hS j rfl).exact_mid _

variable [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}]

lemma span (z : KummerRoot n k) (X : SchFT k) [Smooth X.π]
    (P : AddSubgroup (Et.cohom (ZMod n) X.X (2*r))) (S : Closeds X.X)
    (hr : ∀ x ∈ S, r ≤ Order.coheight x)
    (hp : ∀ x ∈ S, ∀ hx, etale.cl z X r (.prime x hx) ∈ P)
    (a : H (ZMod n) (S : Set X.X) (2*r)) :
    EtaleSupport.forget a ∈ P := by
  have : LocalEtaleClass := LocalEtaleClass.assemblyStep
  induction S using WellFounded.induction (show WellFounded ((· < ·) : Closeds X.X → _ → Prop) from wellFounded_lt) with
  | h S ih =>
    by_cases h : ∀ x ∈ S, (↑(r+1 : ℕ)) ≤ Order.coheight x
    · rw [(vanishing z X.π S.isClosed h (by omega)).elim a 0, map_zero]
      exact P.zero_mem
    push Not at h
    obtain ⟨x,g,hx⟩ := h
    have e : Order.coheight x = ↑r :=
      le_antisymm ((ENat.lt_add_one_iff (by simp)).mp (by simpa using hx)) (hr x g)
    have hm : Maximal (· ∈ S) x := ⟨g, fun y hy le => by
      by_contra gt
      exact hx.not_ge (by simpa using ((add_le_add_left (hr y hy) 1).trans
        (Order.coheight_add_one_le (le.lt_of_not_ge gt))))⟩
    obtain ⟨U,hU,h⟩ := trim S.isClosed hm
    have hxU : x ∈ Set.range U.ι := U.range_ι.ge hU
    have sub : closure ({x} : Set X.X) ⊆ S :=
      closure_minimal (Set.singleton_subset_iff.mpr g) S.isClosed
    have eU : U.ι ⁻¹' closure {x} = U.ι ⁻¹' (S : Set X.X) :=
      (Set.preimage_mono sub).antisymm (fun y => h y.1 y.2)
    obtain ⟨b,hb⟩ := (restriction_bij z X.π e U.ι hxU eU).2 (EtaleSupport.pull U.ι .rfl a)
    obtain ⟨c,hc⟩ := (localize_open _ S.isClosed U.ι _ (a - incl sub b)).mp
      (by rw [map_sub,pull_incl,hb,sub_self])
    rw [← sub_add_cancel a (incl sub b), ← hc,map_add,forget_incl,forget_incl]
    apply P.add_mem
    · refine ih ⟨_, S.isClosed.sdiff U.ι.isOpenEmbedding.isOpen_range⟩ ?_
        (fun y hy => hr y hy.1) (fun y hy => hp y hy.1) c
      exact lt_of_le_not_ge Set.sdiff_subset (fun H => (H g).2 hxU)
    · obtain ⟨m,rfl⟩ := (LocalEtaleClass.existence z X r x e).2.1.2 b
      dsimp
      rw [← ZMod.intCast_zmod_cast m, Int.cast_smul_eq_zsmul,map_zsmul]
      apply P.zsmul_mem
      rw [← etale.cl_prime z X _ _ e]
      exact hp x g e

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
