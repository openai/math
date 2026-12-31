module

public import OAI.NumberTheory.Langlands.TranslatesDefs
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.TranslatesScalar
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Matrix coefficients and descent

Elementary API and a descent criterion: for a semisimple representation whose
character lies over `k`, to descend it suffices to find a **single** nonzero
matrix coefficient over `k` (also for relevant subrepresentations).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} [Field k] [Field l] {G : Type} [Group G]

/-- A matrix coefficient, not a linear combination. -/
def HasCoefficient (X : FRep k G) (f : G → k) : Prop :=
  ∃ v : X, ∃ L : Module.Dual k X, ∀ g, L (X.ρ g v) = f g

namespace HasCoefficient

variable {X Y : FRep k G} {f f' : G → k}

lemma zero (X : FRep k G) : X.HasCoefficient 0 := ⟨0, 0, fun _ => rfl⟩

lemma iso (h : X.HasCoefficient f) (e : X.Iso Y) : Y.HasCoefficient f := by
  obtain ⟨v, L, hv⟩ := h
  obtain ⟨e⟩ := e
  refine ⟨e v, L ∘ₗ e.symm.toLinearMap, fun g => ?_⟩
  change L (e.symm _) = _
  have : (Y.ρ g) (e v) = e (X.ρ g v) := (e.isIntertwining _ _ g v).symm
  rw [this]
  simp [hv]

lemma prod (h : X.HasCoefficient f) (h' : Y.HasCoefficient f') :
    (X.prod Y).HasCoefficient (f + f') :=
  let ⟨v, L, hv⟩ := h
  let ⟨w, M, hw⟩ := h'
  ⟨(v, w), L.coprod M, fun g => congrArg₂ (· + ·) (hv g) (hw g)⟩

lemma of_prod (h : (X.prod Y).HasCoefficient f) :
    ∃ a b, X.HasCoefficient a ∧ Y.HasCoefficient b ∧ a + b = f := by
  obtain ⟨⟨v, w⟩, L, h⟩ := h
  refine ⟨fun g => L (X.ρ g v, 0), fun g => L (0, Y.ρ g w),
    ⟨v, L ∘ₗ LinearMap.inl .., fun _ => rfl⟩, ⟨w, L ∘ₗ LinearMap.inr .., fun _ => rfl⟩, ?_⟩
  funext g
  rw [Pi.add_apply, ← map_add, ← h]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

lemma map (h : X.HasCoefficient f) (σ : k →+* l) :
    (X.map σ).HasCoefficient (σ ∘ f) := by
  obtain ⟨v, L, hv⟩ := h
  let M : X →ₛₗ[σ] l :=
    { toFun x := σ (L x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨X.toMap σ v, (X.isBC_toMap σ).lift M, fun g => ?_⟩
  rw [ρ_toMap, IsBC.lift_apply]
  exact congrArg σ (hv g)

lemma of_translate (h : FiniteTranslates f) : (translateRep h).HasCoefficient f :=
  ⟨h.vec, h.ev 1, h.ev_one_ρ_vec⟩

end HasCoefficient

lemma HasCoefficient.dim_pos {X : FRep k G} {f : G → k}
    (h : X.HasCoefficient f) (hf : f ≠ 0) : 0 < X.dim := by
  rw [X.dim_pos_iff]
  obtain ⟨v, L, hv⟩ := h
  refine ⟨v, 0, fun he => hf (funext fun g => ?_)⟩
  simp [← hv, he]

private lemma exists_positive {X : FRep l G} {σ : k →+* l} {f : G → l}
    (hx : X.Semisimple) (h : X.HasCoefficient f) (hf : f ≠ 0) (hr : ∀ g, f g ∈ Set.range σ) :
    ∃ Z : FRep k G, (Z.map σ).Embeds X ∧ 0 < (Z.map σ).dim := by
  choose a ha using hr
  have eq : σ ∘ a = f := funext ha
  subst f
  obtain ⟨v, L, h⟩ := h
  have ht := FiniteTranslates.of_coeff X v L h
  have he := translateRep_map ((finiteTranslates_map σ).mp ht) σ
  exact ⟨_, he.embeds.trans ((translateRep_subquotient X v L h ht).embeds hx),
    he.dim.symm ▸ (HasCoefficient.of_translate ht).dim_pos hf⟩

lemma descend_of_coefficient {X : FRep l G} (σ : k →+* l) (hx : X.Semisimple)
    (hc : ∀ g, X.char g ∈ Set.range σ)
    (coef : ∀ Y : FRep l G, Y.Embeds X → 0 < Y.dim → (∀ g, Y.char g ∈ Set.range σ) →
      ∃ f, Y.HasCoefficient f ∧ f ≠ 0 ∧ ∀ g, f g ∈ Set.range σ) :
    ∃ Z : FRep k G, (Z.map σ).Iso X := by
  induction X using dim_induction with
  | step X ih =>
    rcases X.dim.eq_zero_or_pos with h|h
    · exact ⟨0, (iso_zero_iff _).mpr (by simp) |>.trans ((X.iso_zero_iff).mpr h).symm⟩
    obtain ⟨_, hf, hn, hr⟩ := coef X (.refl _) h hc
    obtain ⟨Z, he, hd⟩ := exists_positive hx hf hn hr
    obtain ⟨Y, s⟩ := he.exists_ses
    have i := s.split hx
    have ey : Y.Embeds X :=
      Embeds.trans (ses_prod ..).embeds ((prod_comm ..).trans i.symm).embeds
    have cy (g) : Y.char g ∈ Set.range σ := by
      rw [← add_sub_cancel_left ((Z.map σ).char g) (Y.char g)]
      exact σ.range.sub_mem (by simpa [s.char] using hc g) ⟨_, (Z.char_map σ g).symm⟩
    obtain ⟨T, ht⟩ := ih Y (by rw [s.dim]; omega) (ey.semisimple hx) cy
      (fun U eu => coef U (eu.trans ey))
    exact ⟨Z.prod T, (map_prod_iso ..).trans (((Iso.refl _).prod ht).trans i.symm)⟩

end OAI.NumberTheory.Langlands.FRep
