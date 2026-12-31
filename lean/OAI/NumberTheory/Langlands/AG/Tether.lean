module

import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.ECy.Cap

/-!
# Cycle transforms

A family of transforms on top cycles over a charted space, e.g. from
a bivariant class on a representable map, or an étale pullback.
The latter need not be representable here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k]

lemma ECy.cap_comm [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ECyAPI k]
    {X Y Z W : Space k} {f : Y ⟶ X} {g : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z}
    {n i j m : ℤ}
    (hx : Charted X) (hy : Charted Y) (hz : Charted Z) (hw : Charted W)
    (hf : PQPRep f) (hg : PQPRep g)
    (hyd : DimLE Y i) (hzd : DimLE Z j) (hwd : DimLE W m) (hd : n + m = i + j)
    {α : Op f} (hα : α.HasDegree (n - i)) {β : Op g} (hβ : β.HasDegree (n - j))
    (s : IsPullback a b f g) (z : ECy X n) :
    cap (α.base s) m (cap β j z) = cap (β.base s.flip) m (cap α i z) := by
  rw [← cap_thenAs hx hz hw hg (hf.base s) hzd hwd hβ (by
    rw [show j - m = n - i by omega]; exact hα.base _) rfl,
      ← cap_thenAs hx hy hw hf (hg.base s.flip) hyd hwd hα (by
    rw [show i - m = n - j by omega]; exact hβ.base _) s.w,
      Op.interchange α β (hf.brep hy hx) (hg.brep hz hx) s s.w rfl]

namespace Cup

variable [BM (Space k)] [ChartChow k]
variable {O O' X X' Y Y' : Space k}
variable {p : O' ⟶ O} {f : X ⟶ O} {f' : X' ⟶ O'}
variable {u : X' ⟶ X} {v : Y' ⟶ Y} {j : Y ⟶ X} {j' : Y' ⟶ X'}
variable {d n n' : ℤ}

abbrev Tether.Transform (X X' : Space k) :=
  ⦃n : ℤ⦄ → (n' : ℤ) → ECy X n →ₗ[ℚ] ECy X' n'

/-- Transforms in pullback squares. -/
structure Tether (p : O' ⟶ O) where
  app {X X' : Space k} {f : X ⟶ O} {f' : X' ⟶ O'} {u : X' ⟶ X}
    (s : IsPullback f' u p f) : Tether.Transform X X'

namespace Tether

lemma app_congr (α : Tether p) {g : X ⟶ O} {g' : X' ⟶ O'}
    (s : IsPullback f' u p f) (t : IsPullback g' u p g) (e : f = g) (e' : f' = g') :
    α.app s = α.app t := by cases e; cases e'; rfl

def base (α : Tether p) (s : IsPullback f' u p f) : Tether u where
  app t := α.app (t.paste_horiz s)

def cap (α : Tether p) : Transform O O' :=
  α.app (.id_horiz p)

lemma cap_base (α : Tether p) (s : IsPullback f' u p f) :
    (α.base s).cap = α.app s :=
  α.app_congr _ _ (Category.id_comp _) (Category.id_comp _)

variable [Biv (Space k)]

/-- Laws comparing two transforms in a pullback square. -/
structure Rule (t : IsPullback j' v u j) (d : ℤ)
    (a : Transform X X') (b : Transform Y Y') : Prop where
  push {n n' : ℤ} (hx : DimLE X n) (hx' : DimLE X' n')
    (hy : DimLE Y n) (hy' : DimLE Y' n') (hn : n - n' = d)
    (hj : PQPProper j) (z : ECy Y n) :
    a n' (ECy.push j z) = ECy.push j' (b n' z)
  pull {n n' : ℤ} (hx : DimLE X n) (hx' : DimLE X' n') (hn : n - n' = d)
    (hj : Etale j) (z : ECy X n) :
    ECy.pull j' (a n' z) = b n' (ECy.pull j z)
  comm {n n' m m' : ℤ} (hx : DimLE X n) (hx' : DimLE X' n')
    (hy : DimLE Y m) (hy' : DimLE Y' m') (hn : n - n' = d) (hm : m - m' = d)
    (hj : PQPRep j) {γ : Op j} (hγ : γ.HasDegree (n - m)) (z : ECy X n) :
    ECy.cap (γ.base t.flip) m' (a n' z) = b m' (ECy.cap γ m z)

/-- Degree `d` and validity for top cycles. -/
structure Valid (α : Tether p) (d : ℤ) : Prop where
  rule {X X' Y Y' : Space k} {f : X ⟶ O} {f' : X' ⟶ O'} {u : X' ⟶ X}
    {j : Y ⟶ X} {j' : Y' ⟶ X'} {v : Y' ⟶ Y}
    (s : IsPullback f' u p f) (t : IsPullback j' v u j)
    (hx : Charted X) (hx' : Charted X') (hy : Charted Y) (hy' : Charted Y') :
    Rule t d (α.app s) (α.app (t.paste_horiz s))

lemma Valid.base {α : Tether p} (h : α.Valid d) (s : IsPullback f' u p f) :
    (α.base s).Valid d where
  rule r t hx hx' hy hy' := by
    have := h.rule (r.paste_horiz s) t hx hx' hy hy'
    rw [α.app_congr _ ((t.paste_horiz r).paste_horiz s)
      (Category.assoc ..).symm (Category.assoc ..).symm] at this
    exact this

lemma Valid.at_cap {α : Tether u} (h : α.Valid d)
    (t : IsPullback j' v u j)
    (hx : Charted X) (hx' : Charted X') (hy : Charted Y) (hy' : Charted Y') :
    Rule t d α.cap (α.app t) := by
  have := h.rule (.id_horiz u) t hx hx' hy hy'
  rw [α.app_congr _ t (Category.comp_id _) (Category.comp_id _)] at this
  exact this

/-- Transform from a bivariant class. -/
def op (α : Op p) : Tether p where
  app s := fun _ m => ECy.cap (α.base s) m

lemma app_op (α : Op p) (s : IsPullback f' u p f) (n' : ℤ) (z : ECy X n) :
    (op α).app s n' z = ECy.cap (α.base s) n' z := rfl

lemma cap_op (α : Op p) (n' : ℤ) (z : ECy O n) :
    (op α).cap n' z = ECy.cap α n' z := by
  rw [cap,app_op,Op.base_id]

omit [Biv (Space k)] in
/-- Transform from an étale map. -/
def etale (p : O' ⟶ O) : Tether p where
  app {_ _ _ _ u} _ n n' := if h : n = n' then h ▸ ECy.pull u else 0

omit [Biv (Space k)] in
lemma app_etale (s : IsPullback f' u p f) (z : ECy X n) :
    (etale p).app s n z = ECy.pull u z := by
  simp [etale]

variable [ChartDimAPI k] [ECyAPI k]

lemma valid_op (hp : PQPRep p) {α : Op p} (hα : α.HasDegree d) :
    (op α).Valid d where
  rule s t hx hx' hy hy' := {
    push := by
      intros _ _ _ hd' _ hyd' hn hj z
      rw [app_op,app_op, ECy.cap_push hx hx' hy hy' (hp.base s) hd' hyd'
        (by rw [hn]; exact hα.base s) hj t, Op.base_base]
    pull := by
      intros _ _ _ hd' hn hj z
      rw [app_op,app_op, ECy.pull_cap hx hx' hy hy' (hp.base s) hd'
        (by rw [hn]; exact hα.base s) hj t, Op.base_base]
    comm := by
      intros _ _ _ _ _ hd' hyd hyd' hn hm hj γ hγ z
      rw [app_op,app_op, ← ECy.cap_comm hx hx' hy hy' (hp.base s) hj hd' hyd hyd'
        (by omega) (by rw [hn]; exact hα.base s) hγ t, Op.base_base] }

lemma valid_etale (hp : Etale p) : (etale p).Valid 0 where
  rule s t hx hx' hy hy' := by
    have hu := ChartedAPI.etale_base hp s
    constructor
    · intros n n' _ _ _ _ hn hj z
      obtain rfl := sub_eq_zero.mp hn
      rw [app_etale,app_etale,ECy.pull_push hj hu t.flip]
    · intros n n' _ _ hn hj z
      obtain rfl := sub_eq_zero.mp hn
      rw [app_etale,app_etale, ← ECy.pull_comp (ChartedAPI.etale_base hj t.flip) hu,
        ← ECy.pull_comp (ChartedAPI.etale_base hu t) hj, t.w]
    · intros n n' m m' _ _ hyd _ hn hm hj γ hγ z
      obtain rfl := sub_eq_zero.mp hn
      obtain rfl := sub_eq_zero.mp hm
      rw [app_etale,app_etale,ECy.pull_cap hx hy hx' hy' hj hyd hγ hu t.flip]

end Tether
end Cup
end OAI.NumberTheory.Langlands.AG
