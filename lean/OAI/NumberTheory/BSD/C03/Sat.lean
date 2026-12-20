module

public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C03.TFree

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC}

/-! ## Generic cuts

Here we derive the compatibilities directly from preservation of all
arrow ranks (to keep imports slim).
-/

section generic

variable (B : A.Bundle)

@[simp] theorem generic_bot : B.generic ⊥ = ⊥ := by
  apply (eq_of_len_eq bot_le _).symm
  rw [len_generic, Obj.Cut.len_bot, Obj.Cut.len_bot]

@[simp] theorem generic_top : B.generic ⊤ = ⊤ :=
  eq_of_len_eq le_top ((B.len_generic _).trans B.vol_obj)

variable {B} {D : A.Bundle}

theorem Hom.gap_map_generic (f : B ⟶ᵦ D) (U : B.obj.Cut) (V : D.obj.Cut) :
    gap (f.fiber.map (B.generic U)) (D.generic V) = gap (f.obj.map U) V := by
  have hU : B.link.relCut U (B.generic U) := rfl
  have hV : D.link.relCut V (D.generic V) := rfl
  have e := (D.link.rel_proj hV).comp (f.comm.comp (B.link.rel_incl hU))
  rw [Obj.Hom.gap_map_eq_rk, Obj.Hom.gap_map_eq_rk, Eq.symm e]
  exact A.rk_η_link _ _ _

theorem Hom.generic_map (f : B ⟶ᵦ D) (U : B.obj.Cut) :
    D.generic (f.obj.map U) = f.fiber.map (B.generic U) := by
  have h := f.gap_map_generic U (f.obj.map U)
  rw [gap_self, gap_eq_zero] at h
  refine (eq_of_len_eq h ?_).symm
  rw [len_generic]
  simpa [gap_eq] using f.gap_map_generic U ⊥

theorem Hom.generic_comap (f : B ⟶ᵦ D) (V : D.obj.Cut) :
    B.generic (f.obj.comap V) = f.fiber.comap (D.generic V) := by
  have e (U) := f.gap_map_generic U V
  simp_rw [Obj.Hom.gap_map] at e
  have h := e (f.obj.comap V)
  rw [gap_self, gap_eq_zero] at h
  refine eq_of_len_eq h ?_
  have ht := e ⊤
  rw [generic_top, gap_of_ge le_top, gap_of_ge le_top, len_top, len_top,
      B.vol_obj] at ht
  rw [len_generic]
  exact sub_right_inj.mp ht.symm

theorem Hom.generic_ker (f : B ⟶ᵦ D) : B.generic f.obj.ker = f.fiber.ker := by
  simpa using f.generic_comap ⊥

theorem Hom.generic_range (f : B ⟶ᵦ D) : D.generic f.obj.range = f.fiber.range := by
  simpa using f.generic_map ⊤

variable (B)

@[simp] theorem gap_generic (U V : B.obj.Cut) :
    gap (B.generic U) (B.generic V) = gap U V := by
  simpa using B.id.gap_map_generic U V

theorem generic_le_generic_iff {U V : B.obj.Cut} :
    B.generic U ≤ B.generic V ↔ gap U V = 0 := by
  rw [← gap_eq_zero, gap_generic]

@[gcongr] theorem generic_mono : Monotone B.generic :=
  fun _ _ h => B.generic_le_generic_iff.mpr (gap_of_le h)

theorem generic_inf (U V : B.obj.Cut) :
    B.generic (U ⊓ V) = B.generic U ⊓ B.generic V := by
  refine eq_of_len_eq (le_inf (B.generic_mono inf_le_left) (B.generic_mono inf_le_right)) ?_
  have h := B.gap_generic U V
  rw [gap_eq, gap_eq, len_generic] at h
  rw [len_generic, sub_right_inj.mp h]

theorem generic_sup (U V : B.obj.Cut) :
    B.generic (U ⊔ V) = B.generic U ⊔ B.generic V := by
  symm
  refine eq_of_len_eq (sup_le (B.generic_mono le_sup_left) (B.generic_mono le_sup_right)) ?_
  have h := B.gap_generic U V
  rw [gap_eq_sup, gap_eq_sup, len_generic] at h
  rw [len_generic, sub_left_inj.mp h]

theorem generic_gen_map (D : A.Bundle) (f : B.obj ⟶ₒ D.obj) (U : B.obj.Cut) :
    D.generic (f.map U) = (B.gen D f).map (B.generic U) :=
  (B.ofObj D f).generic_map U

theorem generic_gen_comap (D : A.Bundle) (f : B.obj ⟶ₒ D.obj) (V : D.obj.Cut) :
    B.generic (f.comap V) = (B.gen D f).comap (D.generic V) :=
  (B.ofObj D f).generic_comap V

end generic

/-! ## Saturation -/

section sat

variable (B : A.Bundle) {U V : B.obj.Cut} {X Y : B.Cut}

theorem generic_le_iff (h : TF V.quot) :
    B.generic U ≤ B.generic V ↔ U ≤ V :=
  B.generic_le_generic_iff.trans h.le_iff_gap.symm

theorem generic_inj (h : TF U.quot) (k : TF V.quot) :
    B.generic U = B.generic V ↔ U = V := by
  rw [le_antisymm_iff, B.generic_le_iff k, B.generic_le_iff h, ← le_antisymm_iff]

@[simp] theorem generic_close (U : B.obj.Cut) : B.generic (A.close U) = B.generic U :=
  le_antisymm (B.generic_le_generic_iff.mpr (A.gap_close_self U)) (B.generic_mono (A.le_close U))

@[simp] theorem good_generic (U : B.obj.Cut) : B.Good (B.generic U) :=
  ⟨_, A.free_quot_close U, B.generic_close U⟩

theorem good_iff : B.Good X ↔ ∃ U, B.generic U = X :=
  ⟨fun h => ⟨_, B.generic_sat h⟩, by rintro ⟨U,rfl⟩; exact B.good_generic U⟩

@[simp] theorem good_bot : B.Good ⊥ :=
  B.good_iff.mpr ⟨_, B.generic_bot⟩

@[simp] theorem good_top : B.Good ⊤ :=
  B.good_iff.mpr ⟨_, B.generic_top⟩

theorem sat_of_not_good (h : ¬B.Good X) : B.sat X = ⊥ := by
  rw [sat, dite_eq_right h]

theorem free_quot_sat (X : B.Cut) : TF (B.sat X).quot := by
  by_cases h : B.Good X
  · exact B.free_sat_quot h
  · rw [B.sat_of_not_good h]
    exact B.free.quot_bot

theorem sat_eq (h : TF U.quot) (e : B.generic U = X) : B.sat X = U := by
  rw [← B.generic_inj (B.free_quot_sat _) h, B.generic_sat ⟨_,h,e⟩, e]

theorem sat_generic (h : TF U.quot) : B.sat (B.generic U) = U :=
  B.sat_eq h rfl

theorem sat_generic_eq (U : B.obj.Cut) : B.sat (B.generic U) = A.close U :=
  B.sat_eq (A.free_quot_close _) (B.generic_close U)

@[simp] theorem sat_generic_iff : B.sat (B.generic U) = U ↔ TF U.quot := by
  rw [sat_generic_eq, A.close_eq_self_iff]

@[simp] theorem sat_bot : B.sat ⊥ = ⊥ :=
  B.sat_eq B.free.quot_bot B.generic_bot

@[simp] theorem sat_top : B.sat ⊤ = ⊤ :=
  B.sat_eq (TF.quot_top _) B.generic_top

theorem len_sat (h : B.Good X) : len (B.sat X) = len X := by
  rw [← B.len_generic, B.generic_sat h]

theorem le_sat_iff (h : B.Good X) : U ≤ B.sat X ↔ B.generic U ≤ X := by
  rw [← B.generic_le_iff (B.free_quot_sat _), B.generic_sat h]

theorem le_sat_generic (U : B.obj.Cut) : U ≤ B.sat (B.generic U) :=
  (B.le_sat_iff (B.good_generic U)).mpr le_rfl

theorem sat_le_sat (h : B.Good X) (k : B.Good Y) : B.sat X ≤ B.sat Y ↔ X ≤ Y := by
  rw [B.le_sat_iff k, B.generic_sat h]

theorem sat_inj (h : B.Good X) (k : B.Good Y) : B.sat X = B.sat Y ↔ X = Y := by
  rw [← B.generic_inj (B.free_quot_sat _) (B.free_quot_sat _),
      B.generic_sat h, B.generic_sat k]

theorem sat_mono (k : B.Good Y) (h : X ≤ Y) : B.sat X ≤ B.sat Y := by
  by_cases g : B.Good X
  · exact (B.sat_le_sat g k).mpr h
  · rw [B.sat_of_not_good g]; exact bot_le

theorem sat_inf (h : B.Good X) (k : B.Good Y) :
    B.sat (X ⊓ Y) = B.sat X ⊓ B.sat Y :=
  B.sat_eq ((B.free_quot_sat X).quot_inf (B.free_quot_sat Y))
    (by rw [generic_inf, B.generic_sat h, B.generic_sat k])

theorem sat_sup (h : B.Good X) (k : B.Good Y) :
    B.sat (X ⊔ Y) = A.close (B.sat X ⊔ B.sat Y) :=
  B.sat_eq (A.free_quot_close _)
    (by rw [generic_close, generic_sup, B.generic_sat h, B.generic_sat k])

variable {B} {D : A.Bundle}

theorem Good.generic_sat (h : B.Good X) : B.generic (B.sat X) = X := B.generic_sat h

theorem Good.len_sat (h : B.Good X) : len (B.sat X) = len X := B.len_sat h

theorem Good.inf (h : B.Good X) (k : B.Good Y) : B.Good (X ⊓ Y) := by
  rw [← h.generic_sat, ← k.generic_sat, ← generic_inf]
  exact B.good_generic _

theorem Good.sup (h : B.Good X) (k : B.Good Y) : B.Good (X ⊔ Y) := by
  rw [← h.generic_sat, ← k.generic_sat, ← generic_sup]
  exact B.good_generic _

theorem Good.map (h : B.Good X) (f : B ⟶ᵦ D) : D.Good (f.fiber.map X) := by
  rw [← h.generic_sat, ← f.generic_map]
  exact D.good_generic _

theorem Good.comap (h : B.Good X) (f : D ⟶ᵦ B) : D.Good (f.fiber.comap X) := by
  rw [← h.generic_sat, ← f.generic_comap]
  exact D.good_generic _

namespace Hom

variable (f : B ⟶ᵦ D) {Z : D.Cut}

@[simp] theorem good_ker : B.Good f.fiber.ker := B.good_iff.mpr ⟨_, f.generic_ker⟩

@[simp] theorem good_range : D.Good f.fiber.range := D.good_iff.mpr ⟨_, f.generic_range⟩

theorem sat_comap (h : D.Good Z) :
    B.sat (f.fiber.comap Z) = f.obj.comap (D.sat Z) :=
  B.sat_eq ((D.free_quot_sat Z).quot_comap f.obj)
    (by rw [f.generic_comap, h.generic_sat])

theorem sat_map_eq (h : B.Good X) :
    D.sat (f.fiber.map X) = A.close (f.obj.map (B.sat X)) :=
  D.sat_eq (A.free_quot_close _) (by rw [generic_close, f.generic_map, h.generic_sat])

theorem map_sat_le (h : B.Good X) : f.obj.map (B.sat X) ≤ D.sat (f.fiber.map X) := by
  rw [f.sat_map_eq h]
  exact A.le_close _

theorem map_le_sat_iff (h : B.Good X) (k : D.Good Z) :
    f.obj.map (B.sat X) ≤ D.sat Z ↔ f.fiber.map X ≤ Z := by
  rw [D.le_sat_iff k, f.generic_map, h.generic_sat]

@[simp] theorem sat_ker : B.sat f.fiber.ker = f.obj.ker :=
  B.sat_eq (D.free.quot_ker f.obj) f.generic_ker

theorem range_le_sat : f.obj.range ≤ D.sat f.fiber.range := by
  rw [← f.generic_range]
  exact D.le_sat_generic _

theorem good_map_iff (hf : Injective f.fiber) : D.Good (f.fiber.map X) ↔ B.Good X :=
  ⟨fun h => by
    rw [← Obj.Hom.comap_map_of_injective hf X]
    exact h.comap f,
   fun h => h.map f⟩

theorem good_comap_iff (hf : Surjective f.fiber) :
    B.Good (f.fiber.comap Z) ↔ D.Good Z :=
  ⟨fun h => by
    rw [← Obj.Hom.map_comap_of_surjective hf Z]
    exact h.map f,
   fun h => h.comap f⟩

end Hom

end sat

/-! ## Prices -/

variable (B : A.Bundle) {X Y : B.Cut} {U : B.obj.Cut}

theorem price_def (X : B.Cut) : B.price X = A.dlen (B.sat X) := rfl

@[simp] theorem price_bot : B.price ⊥ = 0 := by simp [price_def]

@[simp] theorem price_top : B.price ⊤ = B.mass := by simp [price_def, mass]

@[simp] theorem deg_bot : B.deg ⊥ = 0 := by simp [B.deg_eq B.good_bot]

@[simp] theorem deg_top : B.deg ⊤ = B.mass := by simp [B.deg_eq B.good_top]

theorem deg_of_not_good (h : ¬B.Good X) : B.deg X = ⊥ :=
  (B.deg_eq_bot X).mpr h

theorem price_of_not_good (h : ¬B.Good X) : B.price X = 0 := by
  rw [price_def, B.sat_of_not_good h, dlen_bot]

theorem Good.deg_eq {B : A.Bundle} {X : B.Cut} (h : B.Good X) :
    B.deg X = B.price X := B.deg_eq h

theorem deg_le_price (X : B.Cut) : B.deg X ≤ B.price X := by
  by_cases h : B.Good X
  · exact h.deg_eq.le
  · rw [B.deg_of_not_good h]; exact bot_le

theorem coe_le_deg {c : ℝ} : ↑c ≤ B.deg X ↔ B.Good X ∧ c ≤ B.price X := by
  by_cases h : B.Good X
  · simp [h.deg_eq, h]
  · simp [B.deg_of_not_good h, h]

theorem deg_le_coe {c : ℝ} : B.deg X ≤ ↑c ↔ (B.Good X → B.price X ≤ c) := by
  by_cases h : B.Good X
  · simp [h.deg_eq, h]
  · simp [B.deg_of_not_good h, h]

theorem deg_eq_coe {c : ℝ} : B.deg X = ↑c ↔ B.Good X ∧ B.price X = c := by
  by_cases h : B.Good X
  · simp [h.deg_eq, h]
  · simp [B.deg_of_not_good h, h, eq_comm]

theorem deg_eq_zero : B.deg X = 0 ↔ B.Good X ∧ B.price X = 0 :=
  B.deg_eq_coe

theorem price_generic_eq (U : B.obj.Cut) :
    B.price (B.generic U) = A.dlen (A.close U) := by
  rw [price_def, sat_generic_eq]

theorem price_generic (h : TF U.quot) : B.price (B.generic U) = A.dlen U := by
  rw [price_def, B.sat_generic h]

theorem deg_generic (h : TF U.quot) : B.deg (B.generic U) = A.dlen U := by
  rw [(B.good_generic U).deg_eq, B.price_generic h]

theorem dlen_le_price (U : B.obj.Cut) : A.dlen U ≤ B.price (B.generic U) := by
  rw [price_generic_eq]
  exact A.dlen_le (A.le_close U) (A.len_close U).symm

theorem dlen_le_deg (U : B.obj.Cut) : ↑(A.dlen U) ≤ B.deg (B.generic U) :=
  B.coe_le_deg.mpr ⟨B.good_generic U, B.dlen_le_price U⟩

theorem saturated_iff : TF U.quot ↔ B.price (B.generic U) ≤ A.dlen U := by
  refine ⟨fun h => (B.price_generic h).le, fun h => ?_⟩
  rw [price_generic_eq] at h
  exact A.close_eq_self_iff.mp
    (A.eq_of_dlen (A.le_close U) (A.len_close U).symm h).symm

theorem price_sub_dlen (e : B.generic U = X) :
    B.price X - A.dlen U = A.degree (U.interval (B.sat X)) := by
  subst X
  exact (A.degree_interval_of_le (B.le_sat_generic U)).symm

theorem sup_sat_le (h : B.Good X) (k : B.Good Y) :
    B.sat X ⊔ B.sat Y ≤ B.sat (X ⊔ Y) := by
  rw [B.sat_sup h k]
  exact A.le_close _

theorem vol_excess (h : B.Good X) (k : B.Good Y) :
    ((B.sat X ⊔ B.sat Y).interval (B.sat (X ⊔ Y))).vol = 0 := by
  rw [B.sat_sup h k, Obj.Cut.vol_interval, A.gap_close_self]

theorem price_excess (h : B.Good X) (k : B.Good Y) :
    B.price (X ⊔ Y) + B.price (X ⊓ Y) - (B.price X + B.price Y) =
      A.degree ((B.sat X ⊔ B.sat Y).interval (B.sat (X ⊔ Y))) := by
  rw [A.degree_interval_of_le (B.sup_sat_le h k)]
  simp only [price_def]
  rw [B.sat_inf h k, ← A.dlen_mod (B.sat X), add_sub_add_right_eq_sub]

theorem price_super (h : B.Good X) (k : B.Good Y) :
    B.price X + B.price Y ≤ B.price (X ⊔ Y) + B.price (X ⊓ Y) := by
  rw [← sub_nonneg, B.price_excess h k]
  exact A.degree_nonneg (B.vol_excess h k)

theorem deg_super (X Y : B.Cut) :
    B.deg X + B.deg Y ≤ B.deg (X ⊔ Y) + B.deg (X ⊓ Y) := by
  by_cases h : B.Good X
  · by_cases k : B.Good Y
    · rw [h.deg_eq, k.deg_eq, (h.sup k).deg_eq, (h.inf k).deg_eq,
          ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
      exact B.price_super h k
    · simp [B.deg_of_not_good k]
  · simp [B.deg_of_not_good h]

theorem sup_sat_eq_iff (h : B.Good X) (k : B.Good Y) :
    B.sat X ⊔ B.sat Y = B.sat (X ⊔ Y) ↔
    B.price X + B.price Y = B.price (X ⊔ Y) + B.price (X ⊓ Y) := by
  simp only [price_def]
  rw [B.sat_inf h k, ← A.dlen_mod, add_left_inj, B.sat_sup h k]
  exact ⟨congrArg A.dlen, fun e => A.eq_of_dlen (A.le_close _) (A.len_close _).symm e.ge⟩

/-! ## Metric requirements -/

theorem price_bdd : ∃ M, ∀ X, B.price X ≤ M := by
  obtain ⟨M,h⟩ := A.degree_bdd B.free
  exact ⟨M, fun X => h (B.sat X)⟩

theorem deg_bdd : ∃ M : ℝ, ∀ X, B.deg X ≤ ↑M := by
  obtain ⟨M,h⟩ := B.price_bdd
  exact ⟨M, fun X => B.deg_le_coe.mpr fun _ => h X⟩

theorem deg_closed (c : ℝ) : IsClosed {X | ↑c ≤ B.deg X} := by
  let S := {x | ∃ U : B.obj.Cut, TF U.quot ∧ A.η.cut U = x ∧ c ≤ A.degree U.sub}
  have he : {X | ↑c ≤ B.deg X} = B.fiberIso.symm.hom.map ⁻¹' S := by
    ext X
    change ↑c ≤ B.deg X ↔ ∃ U, _
    constructor
    · intro h
      obtain ⟨hx,hc⟩ := B.coe_le_deg.mp h
      refine ⟨B.sat X, B.free_quot_sat X, ?_, hc⟩
      conv => rhs; rw [← hx.generic_sat]
      exact (B.fiberIso.symm_hom_map _).symm
    · rintro ⟨U,-,he,hc⟩
      have hu : B.generic U = X := by
        change B.fiberIso.hom.map (A.η.cut U) = X
        rw [he, Obj.Iso.hom_symm_map]
      rw [← hu]
      exact (WithBot.coe_le_coe.mpr hc).trans (B.dlen_le_deg U)
  rw [he]
  exact (A.degree_closed B.free c).preimage B.fiberIso.symm.hom.continuous_map

end Bundle
end OAI.NumberTheory.BSD.AC
