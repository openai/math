module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Notes
import all OAI.NumberTheory.Langlands.BlochKato.TP.Arcs
public import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# Notes project onto Selmer at saturation

Repeating a portion of the `Arcs.bound` argument; using some of its
private lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

namespace Notes
open Module Function FRep

variable [PeriodRings]
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S : Finset (Place ℚ)} {s : Arcs p ι κ} {v : ↥S}

abbrev fixed (s : Arcs p ι κ) (u : Place ℚ) : Submodule ℚ_[p] s.X :=
  (s.X.galRes u.loc).ρ.invariants

/-- The kernel of projection is supported only at w, and its y entry
there identifies the kernel with w-invariants. -/
structure Tuned (w : ↥S) (π : Notes s v →ₗ[ℚ_[p]] s.sel) : Prop where
  projects (x) : ∃ z : s.X.Z1, (∀ g, z g = c s v g x) ∧ s.X.mkH1 z = (π x).val
  surj : Surjective π
  quiet (x) : π x = 0 → Silent s v w x ∧ y s v w x ∈ fixed s w
  hears (u : fixed s w) : ∃! x, π x = 0 ∧ y s v w x = u.val

lemma Tuned.unique {w : ↥S} {π π' : Notes s v →ₗ[ℚ_[p]] s.sel}
    (h : Tuned w π) (h' : Tuned w π') : π = π' := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨z,hz,e⟩ := h.projects x
  obtain ⟨z',hz',e'⟩ := h'.projects x
  rw [← e, ← e', Z1.ext z z' (fun g => by rw [hz,hz'])]

variable (hs : s.On) (hv : v.val = (pSpot p).toPlace)

private def associated : Notes s v →ₗ[ℚ_[p]] s.sel :=
  let g : Notes s v →ₗ[ℚ_[p]] s.X.Z1 := {
    toFun x := s.coc x.val
    map_add' _ _ := Z1.ext _ _ (fun _ => rfl)
    map_smul' _ _ := Z1.ext _ _ (fun _ => rfl) }
  (s.X.mkH1 ∘ₗ g).codRestrict s.sel fun x => s.sel_mem hs (hv ▸ v.prop) x.val

variable {w : ↥S} (hw : w.val = archSpot)

include hw in
private lemma quiet {x} (hx : associated hs hv x = 0) :
    Silent s v w x ∧ y s v w x ∈ fixed s w := by
  have hp : (pSpot p).toPlace ∈ S := hv ▸ v.prop
  have hc : s.X.mkH1 (s.coc x.val) = 0 := congrArg Subtype.val hx
  have ht := (s.spot hs hp x.val).2 hc
  obtain ⟨a, ha⟩ := (mkH1_eq_zero _).mp hc
  have hi (u : ↥S) : y s v u x - a ∈ fixed s u := by
    apply (Representation.mem_invariants _ _).mpr
    intro g
    change s.X.ρ (u.val.loc.galMap g) (_ - a) = _
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← ha]
    simpa [ht] using! (s.prim x.val u.val u.prop g).symm
  have hf (q : FinPlace ℚ) (h : q.toPlace ∈ S) : y s v ⟨_, h⟩ x = a := by
    have hb : fixed s q = ⊥ :=
      Submodule.finrank_eq_zero.mp ((s.X.loc q).homDim_one.symm.trans (hs.vanishes q))
    exact sub_eq_zero.mp (show _ ∈ (⊥ : Submodule ℚ_[p] s.X) from hb ▸ hi ⟨_,h⟩)
  obtain rfl : a = 0 := by
    rw [← hf (pSpot p) hp, show (⟨_,hp⟩ : ↥S) = v from Subtype.ext hv.symm]
    exact x.at_base
  refine ⟨⟨ht, fun g => ?_, ?_⟩, by simpa using hi w⟩
  · simpa using! ha g
  · rintro ⟨u,h⟩ hne
    cases u with
    | finite q => exact hf q h
    | infinite q =>
      obtain rfl : q = default := Subsingleton.elim ..
      exact False.elim (hne (Subtype.ext hw.symm))

omit [PeriodRings] in
private lemma rank_loss {K A D : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] (f : A →ₗ[K] D) :
    finrank K A ≤ finrank K D + finrank K f.ker := by
  by_cases h : FiniteDimensional K A
  · rw [← f.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (Submodule.finrank_le _) _
  · rw [finrank_of_not_finite h]
    exact Nat.zero_le _

omit [PeriodRings] in
private lemma space_le :
    finrank ℚ_[p] (s.space S) ≤ Fintype.card ι + finrank ℚ_[p] (Notes s v) := by
  rw [(equivalence s v).finrank_eq, ← finrank_pi (R := ℚ_[p])]
  exact rank_loss (answer s v)

/-- The saturated arithmetic result we need. -/
structure Pitch (s : Arcs p ι κ) (v w : ↥S) : Prop where
  finite_notes : FiniteDimensional ℚ_[p] (Notes s v)
  finite_sel : FiniteDimensional ℚ_[p] s.sel
  finrank_notes : finrank ℚ_[p] (Notes s v) = s.height + s.plus
  tuned : ∃ π : Notes s v →ₗ[ℚ_[p]] s.sel, Tuned w π

omit [PeriodRings] in
private lemma linear {K A D Y : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup Y] [Module K Y]
    (π : A →ₗ[K] D) (y : A →ₗ[K] Y) (F : Submodule K Y) [FiniteDimensional K F]
    (h : ∀ x, π x = 0 → y x ∈ F)
    (hi : ∀ x, π x = 0 → y x = 0 → x = 0)
    (hl : finrank K D + finrank K F ≤ finrank K A) :
    FiniteDimensional K A ∧ finrank K A = finrank K D + finrank K F ∧
      Surjective π ∧ ∀ u : F, ∃! x, π x = 0 ∧ y x = u.val := by
  obtain ⟨pr,hpr⟩ := (LinearMap.id : F →ₗ[K] F).exists_extend
  let g := π.prod (pr ∘ₗ y)
  have e x (hx : π x = 0) : (g x).2.val = y x := by
    have t := DFunLike.congr_fun hpr (⟨y x, h x hx⟩ : F)
    exact congrArg Subtype.val t
  have hg : Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hπ := congrArg Prod.fst hx
    exact hi x hπ (by rw [← e x hπ, hx]; rfl)
  have fd := FiniteDimensional.of_injective g hg
  rw [← finrank_prod] at *
  have he := Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective hg) hl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hg
  refine ⟨fd, he, fun d => ?_, fun u => ?_⟩
  · obtain ⟨x,hx⟩ := hs (d,0)
    exact ⟨x, congrArg Prod.fst hx⟩
  · obtain ⟨x,hx⟩ := hs (0,u)
    have hπ := congrArg Prod.fst hx
    refine ⟨x, ⟨hπ, by rw [← e x hπ, hx]⟩, fun z hz => hg ?_⟩
    rw [hx]; exact Prod.ext hz.1 (Subtype.ext ((e z hz.1).trans hz.2))

include hs hv hw

theorem pitch (hsat : s.height + s.plus + Fintype.card ι = finrank ℚ_[p] (s.space S)) :
    Pitch s v w := by
  have := hs.finite
  have dim : finrank ℚ_[p] (fixed s w) = s.plus := by
    rw [hw]; exact (s.X.galRes archSpot.loc).homDim_one.symm
  have hl : s.height + finrank ℚ_[p] (fixed s w) ≤ finrank ℚ_[p] (Notes s v) := by
    rw [dim]
    have h := space_le (s := s) (v := v)
    omega
  have h0 (x : Notes s v) (hx : associated hs hv x = 0) (hy : y s v w x = 0) : x = 0 := by
    have h := (quiet hs hv hw hx).1
    refine vanish x h.1 h.2.1 fun u => ?_
    by_cases hu : u = w
    · rwa [hu]
    exact h.2.2 _ hu
  obtain ⟨fd,he,hsur,k⟩ :=
    linear (associated hs hv) (y s v w) (fixed s w) (fun _ hx => (quiet hs hv hw hx).2) h0 hl
  change finrank ℚ_[p] (Notes s v) = s.height + finrank ℚ_[p] (fixed s w) at he
  rw [dim] at he
  exact ⟨fd, hs.finite, he, associated hs hv,
    fun x => ⟨s.coc x.val, fun _ => rfl, rfl⟩, hsur, fun _ => quiet hs hv hw, k⟩

end Notes
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
