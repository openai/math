module

public import OAI.NumberTheory.Langlands.CFT.Low

/-! Low degree cohomology of a short exact sequence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G A B C : Type} [Group G] [CommGroup A] [CommGroup B] [CommGroup C]

/-- Short exact sequence of G-modules. -/
structure ShortExact (α : Act G A) (β : Act G B) (γ : Act G C)
    (i : A →* B) (p : B →* C) : Prop where
  equivariant_i : Equivariant α β (.id _) i
  equivariant_p : Equivariant β γ (.id _) p
  injective : Injective i
  surjective : Surjective p
  exact (b : B) : p b = 1 ↔ ∃ a, i a = b

namespace ShortExact

variable {α : Act G A} {β : Act G B} {γ : Act G C}
  {i : A →* B} {p : B →* C} (s : ShortExact α β γ i p)

include s

theorem comp (a : A) : p (i a) = 1 :=
  (s.exact _).mpr ⟨a, rfl⟩

private theorem principal_lift (ha : VanH1 α)
    (x : G → B) (hx : IsCrossed β x) (h : ∀ g, p (x g) = 1) :
    ∃ a : A, principal β (i a) = x := by
  choose y hy using fun g => (s.exact _).mp (h g)
  obtain ⟨a, h⟩ := ha y (by
    intro g k
    apply s.injective
    have he : i (α g (y k)) = _ := s.equivariant_i g (y k)
    rw [hy, map_mul, he, hy, hy, hx])
  refine ⟨a, funext fun g => ?_⟩
  rw [principal_apply, ← hy, h, map_div, ← s.equivariant_i]
  rfl

/-- Lift an invariant through a kernel with vanishing H¹. -/
theorem lift_invariant (ha : VanH1 α)
    (c : C) (hc : ∀ g, γ g c = c) :
    ∃ b, p b = c ∧ ∀ g, β g b = b := by
  obtain ⟨b, rfl⟩ := s.surjective c
  obtain ⟨a, h⟩ := s.principal_lift ha _ (isCrossed_principal β b) (by
    intro g
    have he : p (β g b) = _ := s.equivariant_p g b
    rw [principal_apply, map_div, he, hc, div_self'])
  refine ⟨b / i a, by rw [map_div, s.comp, div_one], fun g => ?_⟩
  rw [← div_eq_one, ← principal_apply, map_div, h, div_self']
  rfl

private theorem adjust (hc : VanH1 γ)
    (x : G → B) (hx : zmap _ _ _ _ s.equivariant_p (delta β x) = 1) :
    ∃ b : B, ∀ g, p ((x / principal β b) g) = 1 := by
  rw [zmap_delta, ← isCrossed_iff_delta] at hx
  obtain ⟨c, hc⟩ := hc _ hx
  obtain ⟨b, rfl⟩ := s.surjective c
  refine ⟨b, fun g => ?_⟩
  have he : p (β g b) = _ := s.equivariant_p g b
  rw [Pi.div_apply, map_div, div_eq_one, principal_apply, map_div, he]
  exact hc g

theorem vanH1 (ha : VanH1 α) (hc : VanH1 γ) : VanH1 β := by
  intro x hx
  obtain ⟨b, hb⟩ := s.adjust hc x (by rw [(isCrossed_iff_delta ..).mp hx, map_one])
  obtain ⟨a, ha⟩ := s.principal_lift ha _ (hx.div (isCrossed_principal β b)) hb
  refine ⟨i a * b, fun g => ?_⟩
  rw [← principal_apply, map_mul, ha, div_mul_cancel]

theorem zcomp (z : Z2 α) :
    zmap _ _ _ _ s.equivariant_p (zmap _ _ _ _ s.equivariant_i z) = 1 :=
  Subtype.ext (funext fun _ => funext fun _ => s.comp _)

theorem H2_comp (z : H2 α) :
    H2.map _ _ _ _ s.equivariant_p (H2.map _ _ _ _ s.equivariant_i z) = 1 := by
  obtain ⟨z, rfl⟩ := H2.mk_surjective α z
  rw [H2.map_mk, H2.map_mk, s.zcomp, map_one]

private theorem zinj : Injective (zmap _ _ _ _ s.equivariant_i) := by
  intro z w h
  exact Subtype.ext (funext fun g => funext fun k => s.injective
    (congrArg (fun z : Z2 β => z.val g k) h))

theorem H2_injective (hc : VanH1 γ) : Injective (H2.map _ _ _ _ s.equivariant_i) := by
  refine (injective_iff_map_eq_one _).mpr fun d hd => ?_
  obtain ⟨z, rfl⟩ := H2.mk_surjective α d
  rw [H2.map_mk, H2.mk_eq_one] at hd
  obtain ⟨x, hx⟩ := hd
  obtain ⟨b, hb⟩ := s.adjust hc x (by rw [hx, s.zcomp])
  choose y hy using fun g => (s.exact _).mp (hb g)
  refine (H2.mk_eq_one ..).mpr ⟨y, s.zinj ?_⟩
  rw [zmap_delta]
  change delta β (fun g => i (y g)) = _
  rw [funext hy, map_div, delta_principal, div_one, hx]

end ShortExact

end OAI.NumberTheory.Langlands.CFT
