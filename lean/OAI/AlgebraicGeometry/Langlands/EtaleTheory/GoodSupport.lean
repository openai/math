module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.GoodPush
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Closed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata

/-! # Extension by zero preserves goodness -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function CategoryTheory NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} {S : Site} {X Y : Spc} {f : X ⟶ Y}

lemma Sh.controlled_supported [S.Geo] {I : Type*} {F : I → Sh S Y}
    (h : Immersion f) (s : ∀ i, (F i).Supported f)
    (c : Controlled ℓ (fun i => (F i).pull f)) : Controlled ℓ F := by
  refine Stratified.cut h c.stratified (Stratified.of_forall ?_)
  intro Z u e
  refine ⟨Beat.all _ _,fun i => quiet_zero (fun p => s i _ (fun x => e p.loc ?_))⟩
  simpa only [Site.Pt.loc_map] using x.loc

namespace Tower

variable {T : Tower ℓ} (z : ∀ n, Subsingleton (T.obj n))
include z

lemma subsingleton_lim : Subsingleton T.lim :=
  ⟨fun _ _ => lim.ext' (fun n => (z n).allEq ..)⟩

lemma finiteLevels_zero : T.FiniteLevels :=
  fun n => by have := z n; infer_instance

variable [Fact ℓ.Prime]

lemma fg_zero : T.FG := by
  have := subsingleton_lim z
  exact inferInstanceAs (Module.Finite ℤ_[ℓ] T.lim)

lemma subsingleton_Q : Subsingleton T.Q := by
  have := subsingleton_lim z
  exact Q_zero_of_finite T

end Tower

namespace Adic

variable [Fact ℓ.Prime] {A A' : Adic ℓ S X} {B C : Adic ℓ S Y}

section
variable [S.Geo]

lemma Supported.good (s : B.Supported f) (h : Immersion f) (b : (B.pull f).Good) :
    B.Good where
  control := Sh.controlled_supported h s b.control
  finite p := by
    by_cases e : p.Hit f
    · obtain ⟨q,rfl⟩ := e; exact b.finite q
    · exact Tower.finiteLevels_zero (fun n => s n p e)
  fg p := by
    by_cases e : p.Hit f
    · obtain ⟨q,rfl⟩ := e; exact b.fg q
    · exact Tower.fg_zero (fun n => s n p e)

lemma Extension.good (s : B.Extension f A) (h : Immersion f) (a : A.Good) : B.Good :=
  s.support.good h (a.iso s.iso.symm)

lemma Good.extend (a : A.Good) (h : Immersion f) (e : S.Embedded f) : (A.extend e).Good :=
  (A.extension e).good h a

lemma Good.cut (b : B.Good) (h : Immersion f) (c : S.Chart f) : (B.cut c).Good :=
  (B.cut_extension c).good h (b.pull f)

end

lemma Supported.Q (s : B.Supported f) (p) (e : ¬p.Hit f) : Subsingleton (B.pt p).Q :=
  Tower.subsingleton_Q (fun n => s n p e)

lemma Supported.iso_Q (s : B.Supported f) (t : C.Supported f)
    {g : B.Hom C} (i : (g.pull f).QIso) : g.QIso := by
  intro p
  by_cases e : p.Hit f
  · obtain ⟨q,rfl⟩ := e; exact i q
  · exact ⟨fun _ _ _ => (s.Q p e).allEq ..,fun _ => ⟨0,(t.Q p e).allEq ..⟩⟩

lemma Hom.QIso.extend (e : S.Embedded f) {g : A.Hom A'} (i : g.QIso) :
    (g.extend e).QIso := by
  apply (A.supported_extend e).iso_Q (A'.supported_extend e)
  intro p
  refine (((A'.bijective_unextend e).Q p).of_comp_iff' _).mp ?_
  change Function.Bijective (((A'.unextend e).pt p).Q.comp (((g.extend e).pull f).pt p).Q)
  rw [← comp_pt_Q,g.unextend]
  exact i.comp (A.bijective_unextend e).Q p

end Adic

section
variable [IsScheme Y] {X' Y' : Spc} [IsScheme Y']
  {v : X' ⟶ X} {g : X' ⟶ Y'} {u : Y' ⟶ Y}

lemma IntegralBC.adic [IntegralBC] (h : IntegralMap f) (A : Adic ℓ etale X) : A.BC f :=
  fun _ => integral h _

lemma IntegralBC.acyclic_adic [IntegralBC] (h : IntegralMap f) (A : Adic ℓ etale X) :
    (A.image f 0).AcyclicAdjoint f (A.review f) :=
  fun _ => acyclic h _

lemma IntegralBC.base_adic [IntegralBC] (h : IntegralMap f) (A : Adic ℓ etale X)
    (sq : IsPullback v g f u) (i) : (A.base f u v g sq.w i).Bijective :=
  fun _ => base h _ sq i

variable [ProperBC] [Fact ℓ.Prime]

lemma ProperBC.adic (h : Proper f) (inv : InvertibleOn Y ℓ) (A : Adic ℓ etale X) : A.BC f :=
  fun _ => bc h (A.killed _) inv

lemma ProperBC.base_adic (h : Proper f) (inv : InvertibleOn Y' ℓ) (A : Adic ℓ etale X)
    (sq : IsPullback v g f u) (i) : (A.base f u v g sq.w i).Bijective :=
  fun _ => base h (A.killed _) sq inv i

end
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
