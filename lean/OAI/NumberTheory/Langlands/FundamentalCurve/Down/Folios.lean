module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Accounting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cloth
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable
import OAI.NumberTheory.Langlands.Sb.Prod

/-! Joining filtrations across a short exact sequence of models. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier

open scoped Ac

variable {G : Ac} [Abel G] [Measured G] {J : Type} (S : Atelier G J) (j : J)
  {X Y Z W : G} (x : S.M X) (y : S.M Y) (z : S.M Z) (w : S.M W)
  {f : Mor X Y} {g : Mor Y Z} {e : IsoA X Y}

abbrev fees : J → Sb X → ℝ := fun j => S.d j x

abbrev Pages := File (S.fees x)

/-- Subobject with a strict filtration. -/
structure Tab (f : Mor X Y) (g : Mor Y Z) (U : Sb X) (K : Sb Y) (V : Sb Z) : Prop where
  pull : f.pull K = U
  push : g.push K = V
  total (j : J) : S.d j y K = S.d j x U + S.d j z V

variable {S x y z w}

theorem Part.pages {q : Sq X Y} (h : S.Part x y q) {U V P} (p : S.Pages y U V P) :
    S.Pages x (q.pull U) (q.pull V) P := by
  apply p.transport q.pull q.pull_mono
  · intro a b _ _ _ c u v
    have eq := q.pull_push_of_mem ((q.lo_le_pull _).trans u) (v.trans (q.pull_le_hi _))
    rw [← eq] at u v
    exact ⟨_,q.pull_le_pull.mp u,q.pull_le_pull.mp v,eq⟩
  · intros; rw [rk_pull,rk_pull]; abel
  · intros; unfold fees; rw [h.pull,h.pull]; abel

namespace Short

variable (h : S.Short S.tr x y z f g)
include h

theorem rank (K : Sb Y) : rk K = rk (f.pull K) + rk (g.push K) := by
  have e := (len G).sb_push_add g K
  rw [← h.exact.range, ← Mor.push_pull, Length.sb_push_monic _ h.sub.monic] at e
  exact e.symm.trans (add_comm ..)

theorem eq {K L : Sb Y} (le : K ≤ L)
    (p : f.pull K = f.pull L) (q : g.push K = g.push L) :
    K = L := by
  apply eq_of_le_of_rk_ge le
  rw [h.rank _ ,h.rank K,p,q]

omit [Measured G] in
theorem bound (U : Sb X) (K : Sb Y) (V : Sb Z)
    (p : f.pull K = U) (q : g.push K = V) (j : J) :
    S.d j y K ≤ S.d j x U + S.d j z V := by
  have b := (h.qu.good.all j).push K
  rwa [← h.exact.range, ← Mor.push_pull, (h.sub.all j).push,p,q,add_comm] at b

variable {U : Sb X} {K : Sb Y} {V : Sb Z} (k : S.Tab x y z f g U K V)
include k

omit [Measured G] in
private theorem left {a : Sb X} (ha : U ≤ a) :
    S.Tab x y z f g a (f.push a ⊔ K) V := by
  have p : f.pull (f.push a ⊔ K) = a := by rw [Mor.pull_sup_push,k.pull,sup_eq_left.mpr ha]
  have q : g.push (f.push a ⊔ K) = V := by
    rw [Mor.push_sup,k.push,← Mor.seq_push,h.exact.seq_eq_zero,Mor.zero_push,bot_sup_eq]
  refine ⟨p,q,fun j => (h.bound _ _ _ p q j).antisymm ?_⟩
  have t := (h.sub.good.all j).det a K
  rw [k.total,k.pull,inf_eq_right.mpr ha] at t
  linear_combination t

omit [Measured G] in
private theorem right {a : Sb Z} (ha : a ≤ V) :
    S.Tab x y z f g U (K ⊓ g.pull a) a := by
  have p : f.pull (K ⊓ g.pull a) = U := by
    rw [Mor.pull_inf,k.pull,← Mor.seq_pull,h.exact.seq_eq_zero,Mor.zero_pull,inf_top_eq]
  have q : g.push (K ⊓ g.pull a) = a := by rw [Mor.push_inf_pull,k.push,inf_eq_right.mpr ha]
  refine ⟨p,q,fun j => (h.bound _ _ _ p q j).antisymm ?_⟩
  have t := (h.qu.good.all j).det K a
  rw [k.total,k.push,sup_eq_left.mpr ha] at t
  linear_combination t

private theorem pages_left {U' P} (p : S.Pages x U U' P) :
    S.Pages y K (f.push U' ⊔ K) P := by
  let r a := f.push a ⊔ K
  have e : r U = K := sup_eq_right.mpr (Mor.push_le_iff.mpr k.pull.ge)
  suffices S.Pages y (r U) (r U') P by rwa [e] at this
  apply p.transport r (fun _ _ ha => sup_le_sup (f.push_mono ha) le_rfl)
  · intro a b ha ab _ c u v
    have A := h.left k ha
    have B := h.left k (ha.trans ab)
    have l := A.pull.ge.trans (f.pull_mono u)
    have s : g.push c = V :=
      ((g.push_mono v).trans_eq B.push).antisymm (A.push.ge.trans (g.push_mono u))
    have C := h.left k (ha.trans l)
    exact ⟨_, l, (f.pull_mono v).trans_eq B.pull, h.eq
      (sup_le (Mor.push_le_iff.mpr le_rfl) (le_sup_right.trans u)) C.pull
        (C.push.trans s.symm)⟩
  · intro a b ha ab _
    dsimp [r]
    have A := h.left k ha
    have B := h.left k (ha.trans ab)
    rw [h.rank (f.push b ⊔ K), h.rank (f.push a ⊔ K),
      A.pull,B.pull,A.push,B.push]
    abel
  · intro a b ha ab _ j
    unfold fees r
    rw [(h.left k ha).total,(h.left k (ha.trans ab)).total]
    abel

private theorem pages_right {V' P} (p : S.Pages z V' V P) :
    S.Pages y (K ⊓ g.pull V') K P := by
  let r a := K ⊓ g.pull a
  have e : r V = K := inf_eq_left.mpr (Mor.push_le_iff.mp k.push.le)
  suffices S.Pages y (r V') (r V) P by rwa [e] at this
  apply p.transport r (fun _ _ ha => inf_le_inf le_rfl (g.pull_mono ha))
  · intro a b _ ab hb c u v
    have A := h.right k (ab.trans hb)
    have B := h.right k hb
    have l := (g.push_mono v).trans_eq B.push
    have s : f.pull c = U :=
      ((f.pull_mono v).trans_eq B.pull).antisymm (A.pull.ge.trans (f.pull_mono u))
    have C := h.right k (l.trans hb)
    exact ⟨_, A.push.ge.trans (g.push_mono u), l,
      (h.eq (le_inf (v.trans inf_le_left) (Mor.push_le_iff.mp le_rfl))
        (s.trans C.pull.symm) C.push.symm).symm⟩
  · intro a b _ ab hb
    dsimp [r]
    have A := h.right k (ab.trans hb)
    have B := h.right k hb
    rw [h.rank (K ⊓ g.pull b), h.rank (K ⊓ g.pull a), A.pull,B.pull,A.push,B.push]
    abel
  · intro a b _ ab hb j
    unfold fees r
    rw [(h.right k hb).total,(h.right k (ab.trans hb)).total]
    abel

theorem pages {U' V' L P Q} (l : S.Tab x y z f g U' L V') (kl : K ≤ L)
    (p : S.Pages x U U' P) (q : S.Pages z V V' Q) :
    S.Pages y K L (P ++ Q) := by
  refine .append (h.pages_left k p) ?_
  have a := h.left k p.le
  have b := h.right l q.le
  rw [show f.push U' ⊔ K = L ⊓ g.pull V from h.eq
    (le_inf (sup_le (Mor.push_le_iff.mpr l.pull.ge) kl)
      (Mor.push_le_iff.mp a.push.le))
    (a.pull.trans b.pull.symm) (a.push.trans b.push.symm)]
  exact h.pages_right l q

end Short

section
omit [Measured G]

private theorem range_double (f : Mor X Y) :
    (bip.map f f).range = f.range.prod f.range := by
  simpa using Sb.push_map_prod (⊤ : Sb X) (⊤ : Sb X) f f

private theorem ker_double (f : Mor X Y) :
    (bip.map f f).ker = f.ker.prod f.ker := by
  simpa using Sb.pull_map_prod (⊥ : Sb Y) (⊥ : Sb Y) f f

variable {j}

theorem Short.double (h : S.Short j x y z f g) :
    S.Short j (S.plus x x) (S.plus y y) (S.plus z z) (bip.map f f) (bip.map g g) := by
  constructor
  · have m : (bip.map f f).Monic := Mor.monic_iff_ker.mpr (by
      rw [ker_double,h.sub.monic.ker,Sb.prod_bot_bot])
    exact (sub_strict m).mpr (h.sub.strict.map h.sub.strict)
  · have e : (bip.map g g).Epic := Mor.epic_iff_range.mpr (by
      rw [range_double,h.qu.epic.range,Sb.prod_top_top])
    exact (qu_strict e).mpr (h.qu.strict.map h.qu.strict)
  · rw [ExactA.iff_range,range_double,ker_double,h.exact.range]

theorem Tab.double {U K V} (h : S.Tab x y z f g U K V) :
    S.Tab (S.plus x x) (S.plus y y) (S.plus z z) (bip.map f f) (bip.map g g)
      (U.prod U) (K.prod K) (V.prod V) where
  pull := by rw [Sb.pull_map_prod,h.pull]
  push := by rw [Sb.push_map_prod,h.push]
  total j := by rw [S.d_plus,S.d_plus,S.d_plus,h.total]; abel

end

/-- Joining files across a strict SES (in top-down applications,
the list here is the reverse order). -/
theorem Short.pages_full (h : S.Short S.tr x y z f g)
    {P Q} (p : S.Pages x ⊥ ⊤ P) (q : S.Pages z ⊥ ⊤ Q) : S.Pages y ⊥ ⊤ (P ++ Q) :=
  h.pages
    ⟨(f.pull_bot).trans h.sub.monic.ker,g.push_bot,fun j => by simp [S.d_bot]⟩
    ⟨f.pull_top,(g.push_top).trans h.qu.epic.range, fun j => (h.all j).total⟩
    bot_le p q

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Four-copy branch filings. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped ENNReal

namespace Atelier

variable {G : Ac} [Abel G] [Measured G] {J : Type}
    (S : Atelier G J) {X : G}

/-- Euler rebate on any interval with zero endpoints. -/
def Pays (x : S.M X) (detect a : J) (cross : ℝ → J) (r : Parcel J → ℝ) : Prop :=
  ∀ {U V P}, S.Pages x U V P →
    (∀ j, S.d j x U = 0) → (∀ j, S.d j x V = 0) →
    Funded P detect a cross r

end Atelier

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable (F : Cloth S A) (j : J) {K L : ∀ W, Sb (A W)}

variable [Measured G]

def quad := S.plus (S.plus (F.m 0) (F.m 0)) (S.plus (F.m 0) (F.m 0))

variable (k : Invariant A K) (l : Invariant A L) (kl : K ≤ L)
include k

omit [Measured G] in
private theorem tab (W u) :
    S.Tab (F.m W) (S.plus (F.m (W + twice u)) (F.m _))
      (F.m _) (pinc A W u) (pquo A (W + twice u) u)
      (K W) ((K _).prod (K _)) (K _) :=
  ⟨(k.stable F.patch).pinc_pull .., (k.stable F.patch).pquo_push ..,
    fun j => by rw [S.d_plus,← F.balance k, two_mul]⟩

omit k [Measured G] in
theorem pencil (W u) :
    S.Short S.tr (F.m W) (S.plus (F.m (W + twice u)) (F.m _))
      (F.m _) (pinc A W u) (pquo A (W + twice u) u) :=
  ⟨F.sub ..,F.qu ..,(F.patch.short W u).exact⟩

include l kl

private theorem pair (W u) {P Q}
    (p : S.Pages (F.m (W + -twice u)) (K _) (L _) P)
    (q : S.Pages (F.m (W + twice u)) (K _) (L _) Q) :
    S.Pages (S.plus (F.m W) (F.m W)) ((K W).prod (K W)) ((L W).prod (L W)) (P ++ Q) := by
  obtain ⟨V,rfl⟩ : ∃ V, W = V + twice u := ⟨_,(sub_add_cancel ..).symm⟩
  rw [add_assoc, add_neg_cancel, add_zero] at p
  exact (F.pencil V u).pages (F.tab k V u) (F.tab l V u)
    (Sb.prod_mono (kl _) (kl _)) p q

private theorem pairs (W u) {P Q}
    (p : S.Pages (S.plus (F.m (W + -twice u)) (F.m (W + -twice u)))
      ((K _).prod (K _)) ((L _).prod (L _)) P)
    (q : S.Pages (S.plus (F.m (W + twice u)) (F.m (W + twice u)))
      ((K _).prod (K _)) ((L _).prod (L _)) Q) :
    S.Pages (S.plus (S.plus (F.m W) (F.m W)) (S.plus (F.m W) (F.m W)))
      (((K _).prod (K _)).prod ((K _).prod (K _)))
      (((L _).prod (L _)).prod ((L _).prod (L _))) (P ++ Q) := by
  obtain ⟨V,rfl⟩ : ∃ V, W = V + twice u := ⟨_,(sub_add_cancel ..).symm⟩
  rw [add_assoc, add_neg_cancel, add_zero] at p
  exact (F.pencil V u).double.pages (F.tab k V u).double (F.tab l V u).double
    (Sb.prod_mono (Sb.prod_mono (kl _) (kl _)) (Sb.prod_mono (kl _) (kl _))) p q

omit k l kl

theorem four (k : F.Flat K) (l : F.Flat L) (kl : K ≤ L)
    {detect a : J} {cross : ℝ → J} {r : Parcel J → ℝ}
    (pay : S.Pays F.quad detect a cross r)
    (u v) {P Q R T}
    (p : S.Pages (F.m (-twice u + -twice v)) (K _) (L _) P)
    (q : S.Pages (F.m (-twice u + twice v)) (K _) (L _) Q)
    (s : S.Pages (F.m (twice u + -twice v)) (K _) (L _) R)
    (t : S.Pages (F.m (twice u + twice v)) (K _) (L _) T) :
    Funded ((P ++ Q) ++ (R ++ T)) detect a cross r := by
  have A := F.pair k.1 l.1 kl (-twice u) v p q
  have B := F.pair k.1 l.1 kl (twice u) v s t
  rw [← zero_add (-twice u)] at A
  rw [← zero_add (twice u)] at B
  apply pay (F.pairs k.1 l.1 kl 0 u A B)
  · intro j
    simp only [quad,S.d_plus, show S.d j (F.m 0) (K 0) = 0 from k.zero j, add_zero]
  · intro j
    simp only [quad,S.d_plus, show S.d j (F.m 0) (L 0) = 0 from l.zero j, add_zero]

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
