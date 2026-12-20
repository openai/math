module
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Path
public import OAI.NumberTheory.EllipticRank.Apex.Relay.Crowd

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Ping
variable {f g : A.Wire → E.Ω → Dig} {d ρ a : ℝ}

lemma paths (z : A.Z) :
    sum f z = ∑ᶠ p : Paths A z, proj (A.sz z) (f (.inl p.1.1) * f (.inr p.1.2)) := by
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp_rw [sum,finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun p : A.X × A.Y => A.edge p.1 p.2 z) _ (by simp)
    (fun p => proj (A.sz z) (f (.inl p.1) * f (.inr p.2)))

lemma Typed.live (hf : Typed f) (live : τ.Live G (wire f)) :
    τ.Live G (gate f) := by
  refine Live.pi fun z => ?_
  change τ.Live G (sum f z)
  rw [paths]
  exact live_fin fun p => proj_live _ ((hf _).color.mul (hf _).color)
    (live.map (fun s => s _ * s _))

lemma Typed.sub (hf : Typed f) (hg : Typed g) :
    Typed (f-g) := fun i => (hf i).sub (hg i)

def fee (E : Studio ι) (i : A.Wire) :=
  (A.color i).mass * Real.log 2 * (E.D / E.Z)

lemma Typed.cheap (hf : Typed f) (i) : Cheap (f i) (fee E i) := by
  simpa [fee,Nat.card_eq_fintype_card, Dig,ZMod.card] using Cheap.typed (hf i)

lemma Typed.pack (hf : Typed f) : Cheap (wire f) (cap E A) :=
  Cheap.pi hf.cheap

/-- Recover gate g-bits with bump by tapping difference inputs higher.
Products subtract to cross terms; each uses a difference bit with share at least `a`. -/
lemma recover (hf : Typed f) (hg : Typed g) (pos : 0 < a)
    (r : A.Range a (1-a)) (le : ρ ≤ 1) :
    τ.May (tap (gate g) (d+ρ))
      (tap (wire f) d + tap (wire g) d +
        tap (gate f) (d+ρ) + tap (wire f - wire g) (d+1/a)) := by
  apply may
  simp only [tap, Realm.has_add, Realm.has_tap]
  rintro S ⟨⟨⟨l,m⟩,o⟩,n⟩
  change S.Held (wire (f-g)) _ at n
  suffices e : S.Held (gate f - gate g) (d+ρ) by
    simpa using o.sub e
  refine .pi fun z => ?_
  change S.Held (sum f z - sum g z) _
  let := Fintype.ofFinite (Paths A z)
  rw [paths,paths,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_sub_distrib]
  refine .sum fun t _ => ?_
  apply (proj_sub _ ((hf _).color.mul (hf _).color)
    ((hg _).color.mul (hg _).color)).holds
  let x : A.Wire := .inl t.1.1
  let y : A.Wire := .inr t.1.2
  rw [show f x * f y - g x * g y = f x * (f-g) y + (f-g) x * g y by
    rw [Pi.sub_apply,Pi.sub_apply]; ring]
  have h := hf.sub hg
  apply (proj_add _ ((hf _).color.mul (h _).color)
    ((h _).color.mul (hg _).color)).symm.holds
  refine ((l.map (· x)).product_vert (n.map (· y)) (hf x) (h y) ?_).add
    ((n.map (· x)).product_vert (m.map (· y)) (h x) (hg y) ?_)
  all_goals
    intro p hp q hq hz e
    obtain ⟨lo,hi⟩ := r _ _ _ t.2 p hp q hq hz e
    change p none + q none = 1 at e
    apply le_trans (add_le_add le_rfl le)
    field_simp
    linarith only [lo,hi,e, congrArg (fun t => d * a * t) e]

end Ping
end OAI.NumberTheory.EllipticRank.Apex
