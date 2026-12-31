module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Smith

/-!
# Strike deterministic coins uniformly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Filter

def Smith.Valued {B : Bench} {R : Graded B.N Grade} (x : Smith R) :=
  ∀ r, 0 ≤ r → B.rank (x.aux r) = r

variable {I : Type} {M : Machine I}
variable (p : Forge M) (x : ∀ i, Smith (M.R i))
variable (P : I → LoomPlan) (t : ℕ)

@[instance_reducible]
def strike (F : Face) : p.Box := fun i =>
  let c := (Mold.fit (P i) t F p.blueprint).capsule p.blueprint (x i)
  { c with spark := fun j _ => c.spark j () }

variable {s : Station I} {r : Roles I} {g : Guard M} {P}

lemma strike_ready
    (h : LoomPlan.Sound P s r) (xs : s.F.supports p.x) (xp : 0 ≤ p.x)
    (a : ∀ᶠ i in s.U.f, (x i).Valued)
    (v : ∀ᶠ i in s.U.f, ∀ d A, Forge.Chip p.x p.mark (s.K i) s.F
      (p.footprint P t s.F i) (p.maxRef P i) A →
      p.Valid g i (p.maxRef P i) d ((x i).coin A)) :
    p.Ready s g r (strike p x P t s.F) := by
  refine ⟨Forge.usage_footprint h p t, Forge.grows_max h p, ?_⟩
  filter_upwards [a, v, (h.reaches t).supplies (p:=p.blueprint) xs xp] with i ai vi z
  have b := z _ le_rfl
  exact ⟨b.chip_ok, b.disj, fun j d => vi d _ (b.chip_ok j),
    b.anchor_inside, b.anchor_disjoint, b.anchor_width, ai _ (by positivity)⟩

lemma strike_disjoint
    (h : LoomPlan.Sound P s r)
    (p' : Forge M) (x' : ∀ i, Smith (M.R i)) {t'} (ne : t ≠ t') :
    ∀ᶠ i in s.U.f,
      Disjoint (strike p x P t s.F i).foot (strike p' x' P t' s.F i).foot :=
  h.inj.mono <| fun i inj => (P i).disjoint_foot inj ne _ _ _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
