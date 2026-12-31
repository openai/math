module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Cost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Lifting

/-!
# Paying for two conditions
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {α : Type} {S T : Set (Endo W)}

theorem k_pair [Countable α] (x : Tu W α) {Y} (a : Kpt Y)
    (ne : (hit x Y).Nonempty) :
    ∃ p q, Pairing (hit x Y) p q :=
  pairing x (theory Y) (fun _ => ⟨fun h _ b => b h,a.separated _⟩) ne

private theorem hit_mul (t : Token S) {p} (hp : p ∈ hit t.x t.Y) (m : Endo W) :
    m*p ∈ hit t.x t.Y :=
  t.kpt.orb_sub hp ⟨m,rfl⟩

private theorem step (t : Token S)
    {p q} (c : Pairing (hit t.x t.Y) p q) (u : Token {m | m*p ∈ T}) :
    cost (S ∩ T) ≤ price (orb t.x) t.Y + price (orb u.x) u.Y := by
  obtain ⟨a,b,lift⟩ := c.lift u.x
  let y := Sum.elim t.x a
  obtain ⟨Y,k,h,out⟩ := u.outcomes (p • y)
  suffices solve : hit y Y ⊆ S ∩ T by
    apply le_trans (pay y k solve)
    refine (price_triangle _ _ _).trans (add_le_add ?_ h)
    rw [← cost_hit _ (k_orb _)]
    refine pay _ t.kpt (fun m hm => ?_)
    obtain ⟨z,rfl,_⟩ := c.surj m hm q c.snd
    exact ⟨z,rfl⟩
  intro m hm
  obtain ⟨r,hr,e⟩ := out (m • y) hm
  have h₀ : m ∈ hit t.x t.Y := by
    have eq : m • t.x = (r*p) • t.x :=
      funext fun i => congrFun e.symm (Sum.inl i)
    change m • t.x ∈ t.Y
    rw [eq]; exact hit_mul t c.fst r
  refine ⟨t.solve h₀,?_⟩
  obtain ⟨n,rfl,_,g⟩ := lift m h₀ _ (hit_mul t c.snd r) r
    (funext fun i => congrFun e.symm (Sum.inr i)) rfl
  exact u.solve (show n • u.x ∈ u.Y from g.symm ▸ (show r • u.x ∈ u.Y from hr))

theorem trans (S T : Set (Endo W)) :
    cost (S ∩ T) ≤ cost S + ⨆ p ∈ S, cost {m | m*p ∈ T} := by
  conv => rhs; rw [cost,ENNReal.iInf_add]
  refine le_iInf fun t => ?_
  rcases (hit t.x t.Y).eq_empty_or_nonempty with e|ne
  · rw [← cost_hit _ t.kpt,e,cost_empty,top_add]
    exact le_top
  obtain ⟨p,q,c⟩ := k_pair _ t.kpt ne
  suffices cost (S ∩ T) ≤ price (orb t.x) t.Y + cost {m | m*p ∈ T} from
    this.trans (add_le_add le_rfl (le_iSup₂_of_le p (t.solve c.fst) le_rfl))
  conv => rhs; rw [cost,ENNReal.add_iInf]
  exact le_iInf (step t c)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
