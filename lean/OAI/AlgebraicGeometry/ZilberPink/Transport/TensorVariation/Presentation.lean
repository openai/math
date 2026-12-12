module

import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index
public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TensorExcitation
public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Constant

/-!
CenteredVariation presentation of every powered sail.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

def VariationTuple.Above (O : VariationTuple) (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ j, (O.t j).E ≤ E

def VariationTuple.Still (O : VariationTuple) (φ : ℂ →+* ℂ) : Prop :=
  ∀ j (x : (O.t j).E), φ x = x

def VariationTuple.Pin (O : VariationTuple) (z : ℂ) : Prop :=
  ∃ j, (O.t j).Pin z

namespace Scale
open Nonstandard

section
variable [M : World] [Arith M] (S : Scale)

structure ParameterField (O : ★ VariationTuple) : Prop where
  above : ☆(O.Above ⬡(S.D))
  still (p : S.Pick) : ☆(O.Still (⬡(p.aut)).toRingHom)
  pin (z : ★ ℂ) : ☆(O.Pin z) → z ∈ S.K

def BoundedPresentation [Current] {n} (x : S.PhaseSection n) : Prop :=
  ∃ (O : ★ VariationTuple) (V : ★(TensorPresentation O n.α)) (d : ★ ℕ),
    S.ParameterField O ∧ Standard d ∧ ☆(V.CenteredVariation d) ∧
    ∀ v : S.Visitor, ☆(V.Hit (⬡(v.p.aut)).toRingHom ⬡(v.phase.s) ⬡(v.phase.τ) ⬡(x v))

end

lemma habitat_join :
    ∀ᵂ M, ∀ {S : Scale} {O P}, S.ParameterField O → S.ParameterField P → S.ParameterField ☆(O.join P) := by
  eventually M =>
  intro S O P o p
  constructor
  · transfer [o.above,p.above]
    exact fun | .inl j => ‹O.Above _› j | .inr j => ‹P.Above _› j
  · intro q
    transfer [o.still q,p.still q]
    exact fun | .inl j => ‹O.Still _› j | .inr j => ‹P.Still _› j
  · intro z h
    have : ☆(O.Pin z) ∨ ☆(P.Pin z) := by
      transfer [h]
      rcases h with ⟨(j|j),h⟩
      · exact .inl ⟨j,h⟩
      · exact .inr ⟨j,h⟩
    exact this.elim (o.pin z) (p.pin z)

lemma habitat_limb :
    ∀ᵂ M, ∀ {S : Scale} {n} {f : Fl n} {a : ★(Arc f.B)}, S.Rooted f →
      (∀ z : ★ ℂ, ☆(a.Pin z) → z ∈ S.K) → S.ParameterField ☆(f.limb a) := by
  eventually M =>
  intro S n f a r h
  have e := r.over; unfold Over at e
  constructor
  · transfer [e]; exact fun _ => e.1
  · rintro ⟨i,p⟩
    transfer [e]; exact fun _ => e.2 _ p
  · intro z j
    have : ☆(a.Pin z) ∨ ☆(f.Pin z) := by
      transfer [j]
      exact j.choose_spec
    exact this.elim (h z) (r.pin z)

variable [Current]

lemma veneerGloss_unit :
    ∀ᵂ M, ∀ (S : Scale) (n : ★ FI), Finite (★(n.α)) →
      S.BoundedPresentation (PhaseSection.unit S n) := by
  eventually M =>
  intro S n hn
  have := ‡indexWorld
  refine ⟨☆(VariationTuple.empty),☆(TensorPresentation.unit VariationTuple.empty n.α), Ix.card n+1,
    ⟨?_,?_,?_⟩,((Ix.finite_iff n).mp hn).add standard_one,?_,?_⟩
  · transfer; exact fun j => Empty.elim j
  · intro; transfer; exact fun j => Empty.elim j
  · intro z h; exfalso; transfer [h]; exact Empty.elim h.choose
  · transfer; exact TensorPresentation.bright_unit _
  · intro; transfer; exact TensorPresentation.unit_hit ..

lemma veneerGloss_sum :
    ∀ᵂ M, ∀ {S : Scale} {n m} {x : S.PhaseSection n} {y : S.PhaseSection m},
      S.BoundedPresentation x → S.BoundedPresentation y → S.BoundedPresentation (x.sum y) := by
  eventually M =>
  rintro S n m x y ⟨O,V,d,o,ds,v,s⟩ ⟨P,W,e,p,es,w,t⟩
  refine ⟨☆(O.join P), ☆(V.sum W), d+e+1, ‡habitat_join o p, (ds.add es).add standard_one, ?_, fun z => ?_⟩
  · transfer [v,w]; exact v.sum w
  · specialize s z; specialize t z; transfer [s,t]; exact s.sum t

lemma veneerGloss_tensor :
    ∀ᵂ M, ∀ {S : Scale} {n m} {x : S.PhaseSection n} {y : S.PhaseSection m},
      S.BoundedPresentation x → S.BoundedPresentation y → S.BoundedPresentation (x.tensor y) := by
  eventually M =>
  rintro S n m x y ⟨O,V,d,o,ds,v,s⟩ ⟨P,W,e,p,es,w,t⟩
  refine ⟨☆(O.join P), ☆(V.tensor W), d+e+d*e, ‡habitat_join o p, (ds.add es).add (ds.mul es), ?_, fun z => ?_⟩
  · transfer [v,w]; exact v.tensor w
  · specialize s z; specialize t z; transfer [s,t]; exact s.tensor t

lemma veneerGloss_atom :
    ∀ᵂ M, ∀ {S : Scale} {n} {f : Fl n} {x y : S.PhaseSection n},
      S.Rooted f → S.SeedSection f x → S.SeedSection f y →
      S.BoundedPresentation (x.tensor y.dual) ∧ S.BoundedPresentation (x.dual.tensor y) := by
  eventually M =>
  rintro S n f x y r ⟨a,p,h⟩ ⟨b,q,i⟩
  obtain ⟨d,s,u⟩ := r.ready
  let O := ☆((f.limb a).join (f.limb b))
  have o : S.ParameterField O := by
    convert ‡habitat_join (‡habitat_limb r p) (‡habitat_limb r q) using 1
    unfold O; transfer; rfl
  obtain ⟨V,W,e⟩ : ∃ V W : ★(TensorPresentation ((f.limb a).join (f.limb b)) (n.α × n.α)),
      ☆(∀ t : f.Ready d, V = t.front a b ∧ W = t.back a b) := by
    transfer [u]; exact ⟨u.front a b,u.back a b,fun _ => ⟨rfl,rfl⟩⟩
  have sd : Standard ☆(SeedFamily.Ready.fee d) := by
    rw [show ☆(SeedFamily.Ready.fee d) = (d*d+1)^(d*d) + (d+2)*(d*d) + d*d + d + d + 2 by
      transfer; rfl]
    have m := s.mul s
    have p := ‡standard_pow (m.add standard_one) m
    have t : Standard 2 := by simpa using standard_natCast 2
    exact ((((p.add ((s.add t).mul m)).add m).add s).add s).add t
  dsimp [O] at *
  refine ⟨⟨☆((f.limb a).join (f.limb b)), ☆V,_,o,sd,?_,fun v => ?_⟩, ⟨☆((f.limb a).join (f.limb b)), ☆W,_,o,sd,?_,fun v => ?_⟩⟩
  · transfer [u,e]; rw [(e u).1]; exact u.bright_front ..
  · specialize h v; specialize i v; transfer [u,e,h,i]
    rw [(e u).1]
    exact (u.side_hit a h).tensor (u.side_hit b i).dual
  · transfer [u,e]; rw [(e u).2]; exact u.bright_back ..
  · specialize h v; specialize i v; transfer [u,e,h,i]
    rw [(e u).2]
    exact (u.side_hit a h).dual.tensor (u.side_hit b i)

private theorem burnish :
    ∀ᵂ M, ∀ {S : Scale} {n} {x : S.PhaseSection n},
      S.Powered x → S.BoundedPresentation x ∧ S.BoundedPresentation x.dual := by
  eventually M =>
  intro S n x h
  induction h with
  | unit n hn =>
    rw [show (PhaseSection.unit S n).dual = PhaseSection.unit S n by funext; transfer; exact Smooth.dual_unit]
    exact and_self_iff.mpr (‡veneerGloss_unit S n hn)
  | @atom n f x y r a b =>
    rw [show (x.tensor y.dual).dual = x.dual.tensor y by
      funext v
      have h := ‡regular_borne r a v
      have i := ‡regular_borne r b v
      transfer [h,i]; rw [Smooth.dual_tensor _ _ h i.dual,Smooth.dual_dual]]
    exact ‡veneerGloss_atom r a b
  | @sum n m x y _ _ h i =>
    rw [show (x.sum y).dual = x.dual.sum y.dual by funext; transfer; exact Smooth.dual_sum ..]
    exact ⟨‡veneerGloss_sum h.1 i.1, ‡veneerGloss_sum h.2 i.2⟩
  | @tensor n m x y a b h i =>
    rw [show (x.tensor y).dual = x.dual.tensor y.dual by
      funext v
      transfer [‡regular_powered a v, ‡regular_powered b v]
      exact Smooth.dual_tensor _ _ ‹_› ‹_›]
    exact ⟨‡veneerGloss_tensor h.1 i.1, ‡veneerGloss_tensor h.2 i.2⟩
  | @dual n x _ h =>
    rw [show x.dual.dual = x by funext; transfer; exact Smooth.dual_dual ..]
    exact h.symm

theorem boundedPresentation :
    ∀ᵂ M, ∀ {S : Scale} {n} {x : S.PhaseSection n},
      S.Powered x → S.BoundedPresentation x := by
  eventually M =>
  exact fun h => (‡burnish h).1

end Scale

end OAI.AlgebraicGeometry.ZilberPink.Transport
