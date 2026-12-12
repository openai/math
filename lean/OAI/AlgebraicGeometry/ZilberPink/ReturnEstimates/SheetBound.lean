module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnPoints
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sheet

/-!
# A sheet on the area, in budget
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period Nonstandard

theorem lay :
    ∀ᵂ M, ∀ {s}, Strong ⟨s,s⟩ → ∀ {i : Ix}, StdArity i →
      ∀ {A : InternalSystem}, LimitedSafe A →
        ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
          ☆(InArea A.X π j r x) → RootPay ⟨s,s⟩ r → Pays ⟨s,s⟩ x →
            ∃ d, s d ∧ 1 ≤ d ∧
              ☆(∃ g, r.Sheet x d g ∧
                Set.MapsTo g (r.globe x d) (area A.X π j r x)) := by
  eventually M =>
  rintro s gl i hi A ⟨c,hc,safe⟩ π j r x setup size pay
  obtain ⟨d,hd,⟨sz,l⟩,big⟩ := (((‡RootPay.request size).and
    (‡Pays.load gl hi pay)).and (Request.degree gl.toSound
      (gl.wide.max (gl.wide.ofNat 10) (gl.wide.standard hi)))).uniform gl.wide
  obtain ⟨ten,n⟩ := max_le_iff.mp big
  have e := gl.raise hd (by positivity) hc
  have p := gl.pow hd (by positivity) 80
  refine ⟨_,gl.wide.add e (gl.wide.add (gl.wide.add p gl.wide.one) p), ?_, ?_⟩
  · transfer [ten]
    norm_num at ten
    exact le_add_of_nonneg_of_le (by positivity)
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  · transfer [setup,safe,ten,n,sz,l]
    exact setup.lay (safe j) (by simpa using ten)
      (by rwa [Nat.card_eq_fintype_card]) sz l

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
