module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.ClearP
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light

/-!
# Torch: rational Light
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF Filter

variable (p : ℕ)

lemma clear_away {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalization.Away (p:A) B] (h : Function.Injective (algebraMap A B)) :
    ClearP p (algebraMap A B) := by
  refine ⟨h,fun b => ?_⟩
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj (p:A) b
  exact ⟨n,a,by rw [← e,map_natCast,mul_comm]⟩

variable [Fact p.Prime]

abbrev Torch := Steps (Ray p) (AQ p)
abbrev ignite : Light p →+* Torch p := Steps.mapRing (incQ p)

lemma clear_inc : ClearP p (incQ p) := clear_away p Witt.Laurent.of_injective

lemma torch_unit : IsUnit (p : Torch p) := by
  let f := (Steps.constant (X := Ray p)).comp (incQ p)
  rw [← map_natCast f]
  exact (IsLocalization.Away.algebraMap_isUnit (S := AQ p) (p : AinfC p)).map
    (Steps.constant (X := Ray p))

lemma torch_clear : ClearP p (ignite p) where
  inj _ _ e := Steps.ext fun x => (clear_inc p).inj (congrArg (Steps.eval x) e)
  clear b := by
    have : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Set.range b, ∃ a, (p : AQ p)^n * y = incQ p a :=
      (eventually_all_finite b.step.finite_range).mpr fun y _ => (clear_inc p).eventually_clear y
    obtain ⟨n,e⟩ := this.exists
    choose! a ha using e
    exact ⟨n,b.map a,Steps.ext fun x => ha _ (Set.mem_range_self x)⟩

variable {p} {V : Type} [AddCommGroup V]

abbrev torch (a : Act (Light p) V) (hp : IsUnit (p : AddMonoid.End V)) : Act (Torch p) V :=
  (torch_clear p).act a hp

lemma torch_apply (a : Act (Light p) V) (hp) (r) :
    torch a hp (ignite p r) = a r :=
  (torch_clear p).act_apply a hp r

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
