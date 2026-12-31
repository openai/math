module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WhiskersAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.HomeTargets
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Conflict

/-!
# Extending the catalyst and scalar rooms by phase amalgamation

Auxiliary Lynx bridge. Port the play inequality into the manuscript's
phase framework, so it can feed a construction by room operations,
not just scalar price estimates.

* `Fold` / `Scalar` / `Register`: Interpret rational scalar prices as
  heights in a scalar room on the canopy (all sites). Its coupons are
  "sheets": finitely supported tensors on mark coordinates. Price an
  arbitrary sheet by the scalar price of its finite display; prove
  representation-independence and laws by finite coordinatization.

* Let H be the two-site catalyst room. To license H in our scalar room we check
  conflict inequalities for every deal in H, Q carrying g to P
  carrying f. Q and P are pencils: arrays of linear forms. Use common
  square of frame labels j=(j₁,j₂) for Q and i=(i₁,i₂) for P.

* `Shift`: By linearity of the deal, a single restriction takes
      ∑ⱼ Qⱼ(s) • label(j,g) to ∑ᵢ Pᵢ(s) • label(i,f)
  for every coefficient-space scalar substitution s. Prepend frame
  columns (to encode j), postcompose with frame rows (to read out i).
  Thus for g', f' (g and f each padded by a unit) we find
  local gates b, a (encode, restrict, decode at that site)
  giving matrix relations:
      ∑ⱼ Qⱼ(s) • (b(i₁,j₁),a(i₂,j₂)) ⋅ g' = Pᵢ(s) • f'.

* `Conflict`: Conflict test at a scalar-room environment z (sheet
  substitution). For s above plug z and then read at spectator
  coordinate d. The pencil evaluations Q(z), P(z) thus relate by
  those same matrix gates, fixing the spectators:
      ∑ⱼ Q(z)ⱼd • (b(i₁,j₁),a(i₂,j₂)) ⋅ g' = P(z)ᵢd • f'.

* `Grid`: Play inequality applies to exactly this relation: tensor
  Q(z) at no extra cost with all-ones vectors indexed by output i,
  which we both keep (as spectators) and pass locally to the gates
  (this duplication is mere padding). Conclude
      price(P(z)) × height(f) ≤ price(Q(z)) × height(g)
  in multiplicative prices; unit padding doesn't affect heights.

* So the finite conflict criterion and amalgamation via price
  phases yield a common room, still quoting all original scalar
  prices (transport through the homomorphism). We assume these
  gluing results here; `Closure` supplies them from P9 `Price`.

Compare locally at lines 5381–5444: deals vs evaluations; duality;
common dominating phase; amalgamate to jointly price scalar tensors
and arrows. But with changed inputs (play bound instead of analyzing
block residuals), here over trivially valued rationals, and we reverse
the roles: deals **in the catalyst room** bound evaluations in the
scalar room. This is natural because we want to price scalar tensors
on the whole canopy while using duality on the pair. Evaluations
with arbitrary spectator positions let us price on that whole canopy;
we don't have to start with an endpoint phase already supporting
those prices. Exactly this direction is encapsulated in the manuscript's
own finite conflict criterion (lines 2052–2117).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price Price.Counter
open Tensor
open scoped Classical

variable {X : Type}
variable {p : Tensor.Price X ℚ}

private lemma quotes (hp : p.Law .trivial) :
    Quote p (register (scalar_law hp)) := by
  intro I _ F m h t
  have r : Displays F (fun i => narrow (m i)) := fun x i j => h x i j
  change total (scalar p) (∑ i, ofQ (t i) • (Cash.model k (world X)).mark (m i)) = _
  simp only [Cash.model_mark]
  change total (scalar p) (fold (fun i => narrow (m i)) (fun i => ofQ (t i))) = _
  rw [total_fold _ r, scalar_eval]
  simp

/- We don't need mark coupons to be mapped strictly by the homomorphism.
Their finite linear combinations still have the same prices. -/
private lemma quote_map {C D : Room k (world X)}
    (q : Quote p C) (f : C.Hom D) : Quote p D := by
  intro I _ F m h t
  symm
  rw [← q F m h t, ← f.preserves]
  apply D.h_bill_eq
  apply Pre.bill_lin (f.note_map_mark m (fun _ => Set.subset_univ _))
  intro _ _ _ _ _ e
  simp only [map_sum, map_smul, e]

theorem derive (phase : ∀ {X : Type} {r : Finset X} {t : Set X}
    (H : Room k (r : Set X)) (C : Room k t),
    Active t r → ((r : Set X) ∩ t).Nonempty → FiniteConflict H C ∧ Amalgamation H C) :
    WhiskersAPI := by
  intro X p hp s H x y ne cases play
  obtain ⟨r, rfl⟩ : ∃ r : Finset X, s = r := by
    refine ⟨{x.val, y.val}, ?_⟩
    ext z
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      exact (cases ⟨z, hz⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact x.property
      · exact y.property
  let C := register (scalar_law hp)
  obtain ⟨conflict, amalg⟩ := phase H C
    ⟨⟨_, x.property⟩, Set.subset_univ _⟩ ⟨_, x.property, Set.mem_univ _⟩
  have ok : H.Compatible C := conflict.mpr fun _ ht _ _ _ deal z =>
    conflict_bound hp ne cases play ht.1 ht.2 deal z
  have both : ∃ D : Room k ((r : Set X) ∪ Set.univ), H.Embeds D ∧ C.Embeds D := by
    obtain ⟨D, h, c, -⟩ := amalg.strong.mp (amalg.weak.mpr ok)
    exact ⟨D, h, c⟩
  rw [Set.union_univ] at both
  obtain ⟨D, ⟨f, -⟩, g, -⟩ := both
  exact ⟨D, ⟨f⟩, quote_map (quotes hp) g⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
