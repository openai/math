module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortCriterion
public import OAI.CategoryTheory.Langlands.AntiEquivA.AntiSb

/-!
# Degree reversal and short exact sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {P Q : R.G}

def cutEquiv (P : R.G) : Sb P ≃o (Sb (r.g P))ᵒᵈ := r.anti.cutEquiv P

theorem cut_ker (f : Mor P Q) : r.cut f.ker = (r.g.map f).range :=
  r.anti.cut_ker f

theorem cut_range (f : Mor P Q) : r.cut f.range = (r.g.map f).ker :=
  r.anti.cut_range f

theorem cut_push (f : Mor P Q) (X : Sb P) :
    r.cut (f.push X) = (r.g.map f).pull (r.cut X) :=
  r.anti.cut_push f X

theorem cut_pull (f : Mor P Q) (X : Sb Q) :
    r.cut (f.pull X) = (r.g.map f).push (r.cut X) :=
  r.anti.cut_pull f X

theorem cut_le_cut {X Y : Sb P} : r.cut X ≤ r.cut Y ↔ Y ≤ X :=
  r.anti.cut_le_cut

theorem symm_cut_cut (X : Sb P) :
    r.symm.cut (r.cut X) = (r.bounce P).hom.push X :=
  r.anti.symm_cut_cut X

theorem cut_surjective : Function.Surjective (r.cut (P := P)) :=
  r.anti.cut_surjective

theorem cut_injective : Function.Injective (r.cut (P := P)) :=
  r.anti.cut_injective

@[simp] theorem cut_bot : r.cut (⊥ : Sb P) = ⊤ :=
  r.anti.cut_bot

@[simp] theorem cut_top : r.cut (⊤ : Sb P) = ⊥ :=
  r.anti.cut_top

@[simp] theorem cut_inf (X Y : Sb P) : r.cut (X ⊓ Y) = r.cut X ⊔ r.cut Y :=
  r.anti.cut_inf X Y

@[simp] theorem cut_sup (X Y : Sb P) : r.cut (X ⊔ Y) = r.cut X ⊓ r.cut Y :=
  r.anti.cut_sup X Y

theorem rank_cut (X : Sb P) : S.rank (r.cut X).obj = R.rank P - R.rank X.obj := by
  have e : S.rank (r.g X.quot) = S.rank (r.cut X).obj := S.rank_iso (r.anti.cutObjIso X)
  rw [← e, r.rank, R.rank_exact X.short]
  exact (add_sub_cancel_left ..).symm

variable (A B : R.Bundle)

theorem monic_map_iff (f : Mor A.obj B.obj) :
    (r.map A B f).Monic ↔ (A.map B f).Epic := by
  rw [← (r.bundle B).monic_map_iff (r.bundle A), map_map]
  exact r.anti.monic_iff

theorem d_bounce (X : A.Cut) :
    (r.symm.bundle (r.bundle A)).d ((r.bounce A.gen).hom.push X) = A.d X := by
  let A' := r.symm.bundle (r.bundle A)
  rw [← (r.fits_bounce A).map_lift_hom]
  exact A.d_push A' (A.satMono_of_isIso A' (r.bounceBundle A).hom_isIso) X

private theorem le_d_cut (X : A.Cut) :
    A.d X - ↑A.deg ≤ (r.bundle A).d (r.cut X) := by
  by_cases h : A.Rational X
  · have hm := (r.monic_map_iff A h.quotBundle (A.sat X).proj).mpr
      (A.epic_map h.quotBundle (A.sat X).proj_epic)
    have hd := (r.bundle A).deg_le_d_fiber (r.map A h.quotBundle (A.sat X).proj).range
    rw [S.deg_range_of_monic hm,
      (r.bundle h.quotBundle).fiber_range, map_map, h.quotBundle_map] at hd
    rw [h.d_eq_subbundle, ← EReal.coe_sub, ← neg_sub, ← h.quotBundle_deg,
      ← r.deg_bundle]
    exact hd
  · rw [Bundle.d_eq_bot.mpr h]
    simp

theorem d_cut (X : A.Cut) :
    (r.bundle A).d (r.cut X) = A.d X - ↑A.deg := by
  refine le_antisymm ?_ (le_d_cut ..)
  have h := le_d_cut r.symm (r.bundle A) (r.cut X)
  rw [symm_cut_cut, d_bounce, deg_bundle, EReal.coe_neg,
    show ∀ x y : EReal, x - -y = x + y from fun x y => congrArg (x + ·) (neg_neg y)] at h
  exact (EReal.le_sub_iff_add_le (by simp) (by simp)).mpr h

theorem rational_cut (X : A.Cut) :
    (r.bundle A).Rational (r.cut X) ↔ A.Rational X := by
  rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot, d_cut]
  change A.d X + -↑A.deg ≠ ⊥ ↔ _
  simp [EReal.add_eq_bot_iff]

private theorem sub_eq {x : EReal} {a b : ℝ} :
    x - ↑a = (b : EReal) ↔ x = ↑(b + a) :=
  ⟨fun h => by rw [EReal.coe_add, ← h, EReal.sub_add_cancel],
   fun h => by rw [h, EReal.coe_add, EReal.add_sub_cancel_right]⟩

theorem satMono_map (f : Mor A.obj B.obj) :
    (r.map A B f).SatMono ↔ f.Epic := by
  rw [(r.bundle B).satMono_iff_degree (r.bundle A), A.epic_iff_degree B,
    map_map, ← cut_ker, d_cut, deg_bundle, sub_eq,
    show -B.deg + A.deg = A.deg - B.deg by rw [sub_eq_add_neg, add_comm]]
  exact and_congr r.anti.monic_iff .rfl

theorem epic_map (f : Mor A.obj B.obj) :
    (r.map A B f).Epic ↔ f.SatMono := by
  rw [(r.bundle B).epic_iff_degree (r.bundle A), A.satMono_iff_degree B,
    map_map, ← cut_range, d_cut, deg_bundle, deg_bundle, sub_eq,
    show -B.deg - -A.deg + B.deg = A.deg by abel]
  exact and_congr r.anti.epic_iff .rfl

theorem short_map (C : R.Bundle) (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    ShortExactA (r.map B C g) (r.map A B f) ↔ ShortExactA f g := by
  rw [(r.bundle C).short_iff_fiber (r.bundle B) (r.bundle A), A.short_iff_fiber B C,
    map_map, map_map, satMono_map, epic_map]
  exact and_congr r.anti.short_iff and_comm

theorem ses_map (C : R.Bundle) (i : Mor A.gen B.gen) (p : Mor B.gen C.gen) :
    Bundle.SES (r.bundle C) (r.bundle B) (r.bundle A) (r.g.map p) (r.g.map i) ↔
      Bundle.SES A B C i p := by
  constructor
  · rintro ⟨g, f, eg, ef, h⟩
    obtain ⟨f', rfl⟩ := (r.integral_iff A B i).mp ⟨f, ef⟩
    obtain ⟨g', rfl⟩ := (r.integral_iff B C p).mp ⟨g, eg⟩
    rw [← map_map] at ef eg
    refine ⟨_, _, rfl, rfl, (r.short_map A B C f' g').mp ?_⟩
    rwa [← (r.bundle B).map_injective (r.bundle A) ef,
      ← (r.bundle C).map_injective (r.bundle B) eg]
  · rintro ⟨f, g, rfl, rfl, h⟩
    exact ⟨_, _, r.map_map B C g, r.map_map A B f, (r.short_map A B C f g).mpr h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
