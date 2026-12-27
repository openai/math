module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import Mathlib.CategoryTheory.Filtered.Connected


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.Depth.Lv

variable {D : Type*} [Category* D] [Abelian D]
  {X Y : D} {p : X ⟶ X} {q : Y ⟶ Y} {m : image p ⟶ image q}

/-- Comparison conclusion: surjective; kernel consists of sections
locally killed by a power, i.e. is the join of the kernels of powers. -/
structure Detected (m : image p ⟶ image q) : Prop where
  epi : Epi m
  kernel_le_iff : ∀ {S}, kernelSubobject m ≤ S ↔
    ∀ n : ℕ, kernelSubobject (image.ι p ≫ End.of p ^ n) ≤ S

namespace Detected

private theorem fixed (hp : p ≫ p = p) : image.ι p ≫ p = image.ι p := by
  rw [← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

theorem iso (h : Detected m) (hp : p ≫ p = p) : IsIso m := by
  rw [isIso_iff_mono_and_epi, ← Subobject.kernel_eq_bot_iff, ← le_bot_iff, h.kernel_le_iff]
  refine ⟨fun n => ?_, h.epi⟩
  have : image.ι p ≫ End.of p ^ n = image.ι p := by
    induction n with
    | zero => exact comp_id _
    | succ n ih => rw [pow_succ', End.mul_def, ← assoc, ih, fixed hp]
  rw [this, le_bot_iff, Subobject.kernel_eq_bot_iff]
  infer_instance

theorem zero (h : Detected m) (hp : p = 0) : q = 0 := by
  have hι : image.ι p = 0 := by
    rw [← cancel_epi (factorThruImage p), image.fac, comp_zero]
    exact hp
  have hid : 𝟙 (image p) = 0 := by rw [← cancel_mono (image.ι p), id_comp, zero_comp, hι]
  have := h.epi
  have hq : image.ι q = 0 := by
    rw [← cancel_epi m, comp_zero, ← id_comp (m ≫ _), hid, zero_comp]
  exact (image.fac q).symm.trans (by rw [hq, comp_zero])

private theorem killed {u : X ⟶ Y} (w : m ≫ image.ι q = image.ι p ≫ u)
    (hq : q ≫ q = q) (com : p ≫ u = u ≫ q) (n : ℕ) :
    kernelSubobject (image.ι p ≫ End.of p ^ n) ≤ kernelSubobject m := by
  have : (image.ι p ≫ End.of p ^ n) ≫ u = m ≫ image.ι q := by
    induction n with
    | zero => rw [pow_zero, End.one_def, comp_id, w]
    | succ n ih =>
      rw [pow_succ', End.mul_def, ← assoc, assoc, com, ← assoc, ih, assoc, fixed hq]
  refine (kernelSubobject_comp_le _ u).trans ?_
  rw [this, kernelSubobject_comp_mono]

variable {A : ℕ ⥤ D} {c : Cocone A} (p : ∀ n, A.obj n ⟶ A.obj n) {q : c.pt ⟶ c.pt}

theorem of_steps [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D]
    (hc : IsColimit c)
    (com : ∀ n, p n ≫ c.ι.app n = c.ι.app n ≫ q)
    (step : ∀ n, ∃ s, A.map (homOfLE (Nat.le_succ n)) ≫ s = p n ∧
                       s ≫ A.map (homOfLE (Nat.le_succ n)) = p (n+1))
    (hq : q ≫ q = q)
    {m : image (p 0) ⟶ image q}
    (w : m ≫ image.ι q = image.ι (p 0) ≫ c.ι.app 0) :
    Detected m := by
  -- Lower through n stages.
  have run (n : ℕ) : ∃ s,
      A.map (homOfLE (Nat.zero_le n)) ≫ s = End.of (p 0) ^ n ∧
      s ≫ c.ι.app 0 ≫ q = c.ι.app n ≫ q ∧
      p n ≫ s = s ≫ p 0 := by
    induction n with
    | zero =>
      exact ⟨𝟙 _, (comp_id _).trans (A.map_id 0),
        id_comp _, (comp_id _).trans (id_comp _).symm⟩
    | succ n ih =>
      obtain ⟨s, l, r, h⟩ := ih
      obtain ⟨t, a, b⟩ := step n
      refine ⟨t ≫ s, ?_, ?_, ?_⟩
      · rw [show homOfLE (Nat.zero_le (n+1)) = homOfLE (Nat.zero_le n) ≫
            homOfLE (Nat.le_succ n) from rfl,
          A.map_comp, assoc, reassoc_of% a, h, ← assoc, l, pow_succ', End.mul_def]
      · erw [assoc, r, ← c.w (homOfLE (Nat.le_succ n)), ← assoc, ← assoc, b,
          com, assoc, hq]
      · rw [assoc, ← h, ← b, assoc, reassoc_of% a]
  constructor
  · -- After lowering apply once more: a representative at the chosen stage, in the image.
    have lift (n : ℕ) : ∃ e, e ≫ m = c.ι.app n ≫ factorThruImage q := by
      obtain ⟨s, -, h, -⟩ := run n
      refine ⟨s ≫ factorThruImage (p 0), ?_⟩
      erw [← cancel_mono (image.ι q), assoc, w, assoc, image.fac_assoc, com, h,
        assoc, image.fac]
    constructor
    intro Z f g e
    rw [← cancel_epi (factorThruImage q)]
    apply hc.hom_ext
    intro n
    obtain ⟨t, h⟩ := lift n
    erw [← assoc, ← assoc _ _ g, ← h, assoc, assoc, e]
  · intro S
    refine ⟨fun h n => (killed w hq (com 0) n).trans h, fun h => ?_⟩
    -- Exactness of filtered colimit reduces to classes killed at some stage.
    have := IsFiltered.isConnected ℕ
    refine (kernelSubobject_comp_le m (image.ι q ≫
      (colimit.isoColimitCocone ⟨c, hc⟩).inv)).trans ?_
    rw [SharedCat.kernelSubobject_colimit_le_iff
      (fun n => image.ι (p 0) ≫ A.map (homOfLE (Nat.zero_le n)))]
    · intro n
      obtain ⟨s, hs, -⟩ := run n
      refine (kernelSubobject_comp_le _ s).trans ?_
      rw [assoc, hs]
      exact h n
    · intros
      rw [assoc, ← A.map_comp]
      rfl
    · intro n
      rw [assoc, colimit.w]
      erw [← assoc m, w, assoc, colimit.isoColimitCocone_ι_inv ⟨c, hc⟩]

end Detected
end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
