module

public import OAI.NumberTheory.Langlands.AbelBipro

public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Through-angle incidence chases

Fix the outer old year (so every static asset of every packet is fixed).
Use angle years i and Washer σᵢ after e.g. any admissible EP or Slot
reading per angle year. We have a junction θ from old cuts into the
rank-ultraproduct of Washer targets, matching fixed signed markers
and matching the Servo-prepared cut of any proposal.

* If we need a proposal also to lie in a high cell, we don't directly
  intersect it with the high cell; rather propose with the complement
  adjoined (`span`), intersect back and use length control (`through`).
* Sail lets us parametrize the proposal by a washable arrow with
  Washer range contained in the proposal. At EP reading it achieves
  the desired rank after projection to the proposal's first coordinate.
  Thus also on slots by orbit dominance. This yields full Washer range
  in the angle limit: `hit`.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter WireSys Topology
open scoped Ac

section

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I}
  {S : WireSys C} {A T : I → WireSys C}
  {θ : S.Junction T} {X Y : C}

theorem squeeze (h : θ.Valid U)
    {p : S.pred X} {a b : ∀ i, (T i).pred X} (ha : θ.rel p a)
    (hle : ∀ᶠ i in U.f, b i ≤ a i) {r : I → ℝ}
    (hr : Tendsto r U.f (𝓝 (rk p))) (hb : ∀ᶠ i in U.f, r i ≤ rk (b i)) :
    θ.rel p b := by
  refine h.close ha ?_
  have e := (h.rank ha).sub hr
  rw [sub_self] at e
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ e
  filter_upwards [hle,hb] with i le lo
  rw [dist_comm, RankPP.dist_eq, RawPP.Length.dist_of_le _ le]
  exact sub_le_sub_left lo _

theorem through (h : θ.Valid U) (σ : ∀ i, (A i).Spec (T i))
    {p q : S.pred X} (hspan : p ⊔ q = ⊤) {a b : ∀ i, (A i).pred X}
    (ha : θ.rel p (fun i => (σ i).sp (a i)))
    (hb : θ.rel q (fun i => (σ i).sp (b i))) :
    θ.rel (p ⊓ q) (fun i => (σ i).sp (a i ⊓ b i)) := by
  have lower := ((h.rank ha).add (h.rank hb)).sub (h.rank (X := X) h.top)
  rw [show _ + _ - _ = rk (p ⊓ q) from sub_eq_iff_eq_add'.mpr
    (hspan ▸ (S.len.sup_add_inf p q).symm)] at lower
  refine squeeze h (h.inf ha hb)
    (Eventually.of_forall fun i => le_inf ((σ i).mono inf_le_left) ((σ i).mono inf_le_right))
    lower (Eventually.of_forall fun i => ?_)
  rw [← (σ i).sp_top, (σ i).rk_sp, (σ i).rk_sp, (σ i).rk_sp, (σ i).rk_sp]
  exact sub_le_iff_le_add'.mpr (((A i).len.sup_add_inf _ _).symm.le.trans
    (add_le_add ((A i).strict.mono le_top) le_rfl))

theorem span (h : θ.Valid U) (σ : ∀ i, (A i).Spec (T i))
    {p H R : S.pred X} (compl : IsCompl H R) (hp : p ≤ H)
    {a b : ∀ i, (A i).pred X}
    (ha : θ.rel (p ⊔ R) (fun i => (σ i).sp (a i)))
    (hb : θ.rel H (fun i => (σ i).sp (b i))) :
    θ.rel p (fun i => (σ i).sp (a i ⊓ b i)) := by
  have e := through h σ (by rw [sup_assoc, compl.symm.sup_eq_top, sup_top_eq]) ha hb
  rwa [sup_inf_assoc_of_le _ hp, compl.symm.inf_eq_bot, sup_bot_eq] at e

theorem hit (h : θ.Valid U)
    {z q : ∀ i, (T i).pred X} {p : S.pred X} (hz : θ.rel p z)
    (hzq : ∀ᶠ i in U.f, q i ≤ z i)
    (f : Mor X Y) (rk_p : rk (S.map f p) = rk p)
    {T₀ : I → WireSys C} {θ₀ : S.Junction T₀} (h₀ : θ₀.Valid U)
    {z₀ : ∀ i, (T₀ i).pred X} (hz₀ : θ₀.rel p z₀)
    (bound : ∀ᶠ i in U.f, rk ((T₀ i).map f (z₀ i)) ≤ rk ((T i).map f (q i))) :
    θ.rel p q := by
  have e := h₀.rank (h₀.map f hz₀)
  rw [rk_p] at e
  exact squeeze h hz hzq e (bound.mono fun i hi => hi.trans ((T i).strict.mono.map_le ..))

end

/-! ## Columns

An elementary fact used for all low cells: a specialization acts entrywise
on a whole biproduct of cuts (as opposed to intersections over shared coordinates).
-/

section

universe u
variable {C : Ac.{u}} {ι : Type u} [Fintype ι] {S T : PP C} {X : ι → C}

@[expose] def bundle (S : PP C) (x : ∀ i, S.pred (X i)) : S.pred (bipro X) :=
  Finset.univ.inf fun i => S.pre (bipro.proj X i) (x i)

theorem proj_bundle (S : PP C) (x : ∀ i, S.pred (X i)) (i : ι) :
    S.map (bipro.proj X i) (bundle S x) ≤ x i :=
  S.map_le_iff.mpr (Finset.inf_le (Finset.mem_univ _))

theorem incl_bundle (S : PP C) (x : ∀ i, S.pred (X i)) (i : ι) :
    S.map (bipro.incl X i) (x i) ≤ bundle S x := by
  refine Finset.le_inf fun j _ => S.map_le_iff.mp ?_
  rw [← S.map_seq]
  by_cases e : i = j
  · subst j; rw [bipro.incl_proj, S.map_aid]
  · rw [bipro.incl_proj_ne _ e, S.map_zero]; exact bot_le

theorem bundle_le {x : ∀ i, S.pred (X i)} {p : S.pred (bipro X)}
    (h : ∀ i, S.map (bipro.incl X i) (x i) ≤ p) : bundle S x ≤ p := by
  have hh (s : Finset ι) :
      S.map (∑ i ∈ s, bipro.proj X i ≫ₐ bipro.incl X i) (bundle S x) ≤ p := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, S.map_zero]; exact bot_le
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine (S.map_add_le ..).trans (sup_le ?_ ih)
      rw [S.map_seq]
      exact (S.map_mono _ (proj_bundle _ _ _)).trans (h i)
  specialize hh Finset.univ
  rwa [← bipro.lift_eq_sum, bipro.lift_proj_id, S.map_aid] at hh

theorem sp_bundle (S T : PP C) (σ : SpMap S.toRawPP T.toRawPP) (x : ∀ i, S.pred (X i)) :
    σ.sp (bundle S x) = bundle T (fun i => σ.sp (x i)) :=
  le_antisymm
    (Finset.le_inf fun i _ => T.map_le_iff.mp (σ.inc _ (proj_bundle S x i)))
    (bundle_le fun i => σ.inc _ (incl_bundle S x i))

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
