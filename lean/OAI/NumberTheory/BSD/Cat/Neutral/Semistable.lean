module

import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.BSD.C03.Strict

public import OAI.NumberTheory.BSD.C03.Sat

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B D E : A.Bundle} {s : ℝ} {X Y : B.Cut}

theorem semistable_iff_price (B : A.Bundle) (s : ℝ) :
    B.Semistable s ↔ B.mass = s * B.rank ∧ ∀ X, B.Good X → B.price X ≤ s * len X := by
  simp only [Semistable, deg_le_coe]

theorem Semistable.mass_eq (h : B.Semistable s) : B.mass = s * B.rank := h.1

theorem Semistable.deg_le (h : B.Semistable s) (X : B.Cut) :
    B.deg X ≤ ↑(s * len X) := h.2 X

theorem Semistable.price_le (h : B.Semistable s) (hX : B.Good X) :
    B.price X ≤ s * len X :=
  B.deg_le_coe.mp (h.deg_le X) hX

theorem Semistable.dlen_le (h : B.Semistable s) (U : B.obj.Cut) :
    A.dlen U ≤ s * len U := by
  refine (B.dlen_le_price U).trans ?_
  simpa only [len_generic] using h.price_le (B.good_generic U)

theorem semistable_iff_dlen (B : A.Bundle) (s : ℝ) :
    B.Semistable s ↔ A.degree B.obj = s * B.obj.vol ∧ ∀ U : B.obj.Cut, A.dlen U ≤ s * len U := by
  rw [vol_obj]
  refine ⟨fun h => ⟨h.1, h.dlen_le⟩, fun h => ?_⟩
  refine (B.semistable_iff_price s).mpr ⟨h.1, fun X hX => ?_⟩
  rw [← B.len_sat hX]
  exact h.2 (B.sat X)

namespace Semistable

theorem of_injective (h : B.Semistable s) {f : D.obj ⟶ₒ B.obj} (hf : Injective f)
    (hm : D.mass = s * D.rank) : D.Semistable s := by
  rw [semistable_iff_dlen, vol_obj]
  refine ⟨hm, fun U => ?_⟩
  have e := h.dlen_le (f.map U)
  rwa [A.dlen_map_of_injective hf, Obj.Hom.len_map_of_injective hf] at e

theorem viaIso (h : B.Semistable s) (e : B.obj ≅ₒ D.obj) : D.Semistable s :=
  h.of_injective e.symm.bijective.1 (by
    rw [mass, ← A.degree_iso e, ← D.vol_obj, ← e.vol_eq, B.vol_obj]
    exact h.1)

theorem iso (h : B.Semistable s) (e : B ≅ᵦ D) : D.Semistable s := h.viaIso e.obj

theorem transport (h : B.Semistable s) {Z : A.G.Obj} (e : B.fiber ≅ₒ Z) :
    (B.transport e).Semistable s := h.iso (B.transportIso e)

private theorem step (h : B.Semistable s) {T : A.C.Obj} (f : T ⟶ₒ B.obj) (U : T.Cut)
    (hk : A.dlen (U ⊓ f.ker) ≤ s * len (U ⊓ f.ker)) : A.dlen U ≤ s * len U := by
  rw [← A.dlen_rank f U, ← f.rank U, mul_add]
  exact add_le_add (h.dlen_le _) hk

theorem extension (h₁ : B.Semistable s) (h₂ : E.Semistable s)
    {f : B.obj ⟶ₒ D.obj} {g : D.obj ⟶ₒ E.obj} (hs : f.Short g) : D.Semistable s := by
  rw [semistable_iff_dlen]
  constructor
  · rw [← A.degree_short hs, hs.vol, mul_add]
    rw [(B.semistable_iff_dlen _ |>.mp h₁).1, (E.semistable_iff_dlen _ |>.mp h₂).1]
  intro U
  apply h₂.step g
  have e : f.map (f.comap U) = U ⊓ g.ker := by
    rw [Obj.Hom.map_comap, show f.range = g.ker from hs.exact, inf_comm]
  rw [← e, A.dlen_map_of_injective hs.injective, Obj.Hom.len_map_of_injective hs.injective]
  exact h₁.dlen_le _

theorem prod (h : B.Semistable s) (k : D.Semistable s) : (B ×ᵦ D).Semistable s := by
  refine h.extension k (f := B.obj.inl D.obj) (g := B.obj.snd D.obj)
    ⟨inl_injective, ?_, fun d => ⟨(0,d), rfl⟩⟩
  change (B.obj.inl D.obj).range = (B.obj.snd D.obj).ker
  ext x

  rw [Obj.Hom.mem_range, Obj.Hom.mem_ker]
  exact ⟨by rintro ⟨_,rfl⟩; rfl, fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩

theorem pi {ι : Type} [Finite ι] {B : ι → A.Bundle} (h : ∀ i, (B i).Semistable s) :
    (Bundle.pi B).Semistable s := by
  classical
  let := Fintype.ofFinite ι
  rw [semistable_iff_dlen, vol_obj]
  constructor
  · change (Bundle.pi B).mass = _
    rw [mass_pi, rank_pi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  suffices aux : ∀ (S : Finset ι) (U : (Bundle.pi B).obj.Cut),
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → x = 0) → A.dlen U ≤ s * len U by
    exact fun U => aux Finset.univ U fun x _ hx => funext fun i => hx i (Finset.mem_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro U hu
    have e : U = ⊥ := bot_unique fun x hx => Obj.Cut.mem_bot.mpr
      (hu x hx fun i hi => (Finset.notMem_empty i hi).elim)
    simp [e]
  | @insert i S _ ih =>
    intro U hu
    apply (h i).step (eval B i).obj
    apply ih
    rintro x ⟨hx,hk⟩ he
    apply hu x hx
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hk
    · exact he _ hj

theorem sub (h : B.Semistable s) (hX : B.deg X = ↑(s * len X)) :
    (B.sub X (B.deg_eq_coe.mp hX).1).Semistable s := by
  apply h.of_injective (B.sat X).incl_injective
  rw [mass_sub, rank_sub, (B.deg_eq_coe.mp hX).2]

theorem quot (h : B.Semistable s) (hX : B.deg X = ↑(s * len X)) :
    (B.quot X (B.deg_eq_coe.mp hX).1).Semistable s := by
  obtain ⟨g,p⟩ := B.deg_eq_coe.mp hX
  rw [semistable_iff_dlen, vol_obj]
  constructor
  · change (B.quot X g).mass = _
    rw [mass_quot, rank_quot, h.1, p, mul_sub]
  let U := B.sat X
  intro V
  change U.quot.Cut at V
  let W := U.proj.comap V
  have hlen := U.proj.rank W
  have hk : W ⊓ U.proj.ker = U := by
    rw [inf_eq_right.mpr (show U.proj.ker ≤ W from U.proj.comap_mono bot_le)]
    simp
  have hm : U.proj.map W = V := by
    dsimp [W]
    rw [Obj.Hom.map_comap, Obj.Hom.range_eq_top.mpr U.proj_surjective, top_inf_eq]
  rw [hk, hm, show len U = len X from g.len_sat] at hlen
  have he := h.dlen_le W
  rw [← hlen, mul_add] at he
  dsimp [W] at he
  rwa [A.dlen_proj_comap, show A.dlen U = s * len X from p, add_le_add_iff_right] at he

theorem deg_generic_eq_of_dlen {U : B.obj.Cut} (h : B.Semistable s)
    (hU : A.dlen U = s * len U) :
    B.deg (B.generic U) = ↑(s * len (B.generic U)) := by
  refine (h.deg_le _).antisymm ?_
  rw [len_generic, ← hU]
  exact B.dlen_le_deg _

theorem saturated {U : B.obj.Cut} (h : B.Semistable s)
    (hU : A.dlen U = s * len U) : TF U.quot := by
  rw [B.saturated_iff, hU, ← B.len_generic U]
  exact h.price_le (B.good_generic U)

end Semistable

theorem Iso.semistable_iff (e : B ≅ᵦ D) : B.Semistable s ↔ D.Semistable s :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

theorem Iso.neutral_iff (e : B ≅ᵦ D) : B.Neutral ↔ D.Neutral :=
  e.semistable_iff

theorem neutral_iff (B : A.Bundle) :
    B.Neutral ↔ B.mass = 0 ∧ ∀ X, B.deg X ≤ 0 := by
  simp only [Neutral, Semistable, zero_mul, WithBot.coe_zero]

namespace Neutral

theorem mass_zero (h : B.Neutral) : B.mass = 0 := (B.neutral_iff.mp h).1

theorem deg_nonpos (h : B.Neutral) (X : B.Cut) : B.deg X ≤ 0 :=
  (B.neutral_iff.mp h).2 X

theorem price_nonpos (h : B.Neutral) (X : B.Cut) : B.price X ≤ 0 := by
  by_cases g : B.Good X
  · simpa only [zero_mul] using h.price_le g
  · exact (B.price_of_not_good g).le

theorem dlen_nonpos (h : B.Neutral) (U : B.obj.Cut) : A.dlen U ≤ 0 := by
  simpa only [zero_mul] using h.dlen_le U

theorem viaIso (h : B.Neutral) (e : B.obj ≅ₒ D.obj) : D.Neutral :=
  Semistable.viaIso h e

theorem iso (h : B.Neutral) (e : B ≅ᵦ D) : D.Neutral := Semistable.iso h e

theorem transport (h : B.Neutral) {Z : A.G.Obj} (e : B.fiber ≅ₒ Z) :
    (B.transport e).Neutral := Semistable.transport h e

theorem prod (h : B.Neutral) (k : D.Neutral) : (B ×ᵦ D).Neutral := Semistable.prod h k

theorem pi {ι : Type} [Finite ι] {B : ι → A.Bundle} (h : ∀ i, (B i).Neutral) :
    (Bundle.pi B).Neutral := Semistable.pi h

theorem extension (h₁ : B.Neutral) (h₂ : E.Neutral)
    {f : B.obj ⟶ₒ D.obj} {g : D.obj ⟶ₒ E.obj} (hs : f.Short g) : D.Neutral :=
  Semistable.extension h₁ h₂ hs

theorem clear_bot (h : B.Neutral) : B.Clear ⊥ := ⟨h, B.deg_bot⟩

theorem clear_top (h : B.Neutral) : B.Clear ⊤ :=
  ⟨h, by rw [deg_top, h.mass_zero, WithBot.coe_zero]⟩

theorem clear_iff_nonneg (h : B.Neutral) : B.Clear X ↔ 0 ≤ B.deg X :=
  ⟨fun g => g.2.ge, fun hX => ⟨h, (h.deg_nonpos X).antisymm hX⟩⟩

end Neutral

theorem isClosed_clear (B : A.Bundle) : IsClosed {X | B.Clear X} := by
  by_cases h : B.Neutral
  · simp only [h.clear_iff_nonneg]
    exact B.deg_closed 0
  simp [Clear, h]

namespace Clear

theorem neutral (h : B.Clear X) : B.Neutral := h.1

theorem deg_zero (h : B.Clear X) : B.deg X = 0 := h.2

theorem good (h : B.Clear X) : B.Good X := (B.deg_eq_zero.mp h.2).1

theorem price_zero (h : B.Clear X) : B.price X = 0 := (B.deg_eq_zero.mp h.2).2

private theorem opt (h : B.Clear X) : B.deg X = ↑(0 * len X) := by
  rw [h.deg_zero, zero_mul, WithBot.coe_zero]

theorem sub (h : B.Clear X) : (B.sub X h.good).Neutral :=
  h.neutral.sub h.opt

theorem quot (h : B.Clear X) : (B.quot X h.good).Neutral :=
  h.neutral.quot h.opt

theorem sup (h : B.Clear X) (k : B.Clear Y) : B.Clear (X ⊔ Y) := by
  apply h.neutral.clear_iff_nonneg.mpr
  refine le_trans ?_ (add_le_of_nonpos_right (h.neutral.deg_nonpos (X ⊓ Y)))
  simpa only [h.deg_zero, k.deg_zero, add_zero] using B.deg_super X Y

theorem inf (h : B.Clear X) (k : B.Clear Y) : B.Clear (X ⊓ Y) := by
  apply h.neutral.clear_iff_nonneg.mpr
  refine le_trans ?_ (add_le_of_nonpos_left (h.neutral.deg_nonpos (X ⊔ Y)))
  simpa only [h.deg_zero, k.deg_zero, add_zero] using B.deg_super X Y

theorem sat_sup (h : B.Clear X) (k : B.Clear Y) :
    B.sat (X ⊔ Y) = B.sat X ⊔ B.sat Y := by
  symm
  rw [B.sup_sat_eq_iff h.good k.good, h.price_zero, k.price_zero, (h.sup k).price_zero,
    (h.inf k).price_zero]

end Clear

namespace Hom

variable (f : B ⟶ᵦ D)

private theorem exact_bounds (h : B.Semistable s) (k : D.Semistable s) :
    A.dlen f.obj.range = s * len f.obj.range ∧ A.dlen f.obj.ker = s * len f.obj.ker := by
  have sum_eq : A.dlen f.obj.range + A.dlen f.obj.ker =
      s * len f.obj.range + s * len f.obj.ker := by
    have vol : len f.obj.range + len f.obj.ker = B.obj.vol := by
      simpa using f.obj.rank ⊤
    rw [A.dlen_range_add_ker, ← mul_add, vol, vol_obj]
    exact h.1
  have x := k.dlen_le f.obj.range
  have y := h.dlen_le f.obj.ker
  exact ⟨x.antisymm (le_of_add_le_add_right (sum_eq.ge.trans (add_le_add le_rfl y))),
    y.antisymm (le_of_add_le_add_left (sum_eq.ge.trans (add_le_add x le_rfl)))⟩

theorem deg_ker_semistable (h : B.Semistable s) (k : D.Semistable s) :
    B.deg f.fiber.ker = ↑(s * len f.fiber.ker) := by
  rw [← f.generic_ker]
  exact h.deg_generic_eq_of_dlen (f.exact_bounds h k).2

theorem deg_range_semistable (h : B.Semistable s) (k : D.Semistable s) :
    D.deg f.fiber.range = ↑(s * len f.fiber.range) := by
  rw [← f.generic_range]
  exact k.deg_generic_eq_of_dlen (f.exact_bounds h k).1

theorem clear_ker (h : B.Neutral) (k : D.Neutral) : B.Clear f.fiber.ker :=
  ⟨h, by rw [f.deg_ker_semistable h k, zero_mul, WithBot.coe_zero]⟩

theorem clear_range (h : B.Neutral) (k : D.Neutral) : D.Clear f.fiber.range :=
  ⟨k, by rw [f.deg_range_semistable h k, zero_mul, WithBot.coe_zero]⟩

end Hom

theorem Clear.map (h : B.Clear X) (f : B ⟶ᵦ D) (k : D.Neutral) :
    D.Clear (f.fiber.map X) := by
  have e := (f.comp (B.incl X h.good)).clear_range h.sub k
  rw [Hom.comp_fiber, incl_fiber, ← Obj.Hom.map_top, Obj.Hom.comp_map] at e
  simpa using e

theorem Clear.comap (h : B.Clear X) (f : D ⟶ᵦ B) (k : D.Neutral) :
    D.Clear (f.fiber.comap X) := by
  have e := ((B.proj X h.good).comp f).clear_ker k h.quot
  rw [Hom.comp_fiber, proj_fiber, ← Obj.Hom.comap_bot, Obj.Hom.comp_comap] at e
  simpa using e

theorem Hom.isStrict_semistable (f : B ⟶ᵦ D) (h : B.Semistable s) (k : D.Semistable s) :
    f.IsStrict := k.saturated (f.exact_bounds h k).1

theorem Clear.prod {Z : D.Cut} (h : B.Clear X) (k : D.Clear Z) :
    (B ×ᵦ D).Clear (X.prod Z) :=
  ⟨h.neutral.prod k.neutral, by rw [deg_prod, h.deg_zero, k.deg_zero, add_zero]⟩

theorem Clear.pi {ι : Type} [Finite ι] {B : ι → A.Bundle} {X : ∀ i, (B i).Cut}
    (h : ∀ i, (B i).Clear (X i)) : (Bundle.pi B).Clear (Obj.Cut.pi X) := by
  refine ⟨Neutral.pi fun i => (h i).neutral, ?_⟩
  let := Fintype.ofFinite ι
  rw [deg_pi]
  exact Finset.sum_eq_zero fun i _ => (h i).deg_zero

end OAI.NumberTheory.BSD.AC.Bundle
