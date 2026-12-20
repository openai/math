module
public import OAI.NumberTheory.BSD.C04.LocalEval.Invariant
public import OAI.NumberTheory.BSD.C03.LocalTensor
import OAI.NumberTheory.BSD.Cat.ExactCriteria
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# A bound for contextual tensor costs

If A → B → C is short exact, C killed at d, I the d-tail of a local X, then
w(A ⊗ I)+w(C ⊗ X) ≤ w(B ⊗ X).

For the repaired (additive) envelope E of the cost A ↦ w(A ⊗ I), we prove
also E(A)+w(C ⊗ X) ≤ w(B ⊗ X) if B is killed at d. The envelope
simultaneously saturates by bundle tensoring, and satisfies bundle scaling
exactly. These facts will let us use extremality to obtain a bound that is
especially sharp when X has small midpoint defect.

Also, helpers for refinement of short exact sequences.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.LocalEval
namespace Short

variable {S : Stage} {A B C D E I J : S.Obj}

/-! ## Short exact sequence calculus -/

private theorem mono_factor {f : A ⟶ₒ B} (hf : Injective f)
    {g : I ⟶ₒ B} (h : g.range ≤ f.range) :
    ∃ i : I ⟶ₒ A, f ∘ₒ i = g := by
  have exact : f.LExact f.range.proj := ⟨hf, f.range.ker_proj.symm⟩
  have z := Hom.range_le_ker.mp (h.trans_eq f.range.ker_proj.symm)
  exact ⟨_, exact.comp_lift g z⟩

private theorem epi_factor {f : A ⟶ₒ B} (hf : Surjective f)
    {g : A ⟶ₒ J} (h : f.ker ≤ g.ker) :
    ∃ p : B ⟶ₒ J, p ∘ₒ f = g := by
  have exact : f.ker.incl.RExact f := ⟨f.ker.range_incl, hf⟩
  have z := Hom.range_le_ker.mp (f.ker.range_incl.trans_le h)
  exact ⟨_, exact.desc_comp g z⟩

private theorem inj_of_comp {i : I ⟶ₒ A} {f : A ⟶ₒ B}
    (h : Injective (f ∘ₒ i)) : Injective i :=
  fun _ _ e => h (congrArg f e)

private theorem surj_of_comp {f : A ⟶ₒ B} {p : B ⟶ₒ J}
    (h : Surjective (p ∘ₒ f)) : Surjective p := by
  intro x
  obtain ⟨a, ha⟩ := h x
  exact ⟨f a, ha⟩

private theorem map_inj {f : A ⟶ₒ B} (hf : Injective f) : Injective f.map :=
  (show LeftInverse f.comap f.map from Hom.comap_map_of_injective hf).injective

private theorem comap_inj {f : A ⟶ₒ B} (hf : Surjective f) : Injective f.comap :=
  (show LeftInverse f.map f.comap from Hom.map_comap_of_surjective hf).injective

/-- If k represents the intersection in B with ker g, lift it to a kernel. -/
private theorem kernel {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hf : Injective f)
    {k : I ⟶ₒ B} (hk : Injective k) (hr : k.range = f.range ⊓ g.ker) :
    ∃ i : I ⟶ₒ A, i.LExact (g ∘ₒ f) := by
  obtain ⟨i, e⟩ := mono_factor hf (hr.trans_le inf_le_left)
  rw [← e] at hk hr
  refine ⟨i, inj_of_comp hk, map_inj hf ?_⟩
  rw [← Hom.range_comp, hr, Hom.ker_comp, Hom.map_comap]

private theorem cokernel {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hg : Surjective g)
    {k : B ⟶ₒ J} (hk : Surjective k) (hr : k.ker = g.ker ⊔ f.range) :
    ∃ p : C ⟶ₒ J, (g ∘ₒ f).RExact p := by
  obtain ⟨p, e⟩ := epi_factor hg (le_sup_left.trans_eq hr.symm)
  rw [← e] at hk hr
  refine ⟨p, comap_inj hg ?_, surj_of_comp hk⟩
  rw [← Hom.ker_comp, hr, Hom.range_comp, Hom.comap_map]

private theorem descend_inj {f : A ⟶ₒ B} {g : A ⟶ₒ C} (hf : Surjective f)
    (h : f.ker = g.ker) :
    ∃ b : B ⟶ₒ C, Injective b ∧ b ∘ₒ f = g := by
  obtain ⟨b, hb⟩ := epi_factor hf h.le
  refine ⟨b, Hom.ker_eq_bot.mp (comap_inj hf ?_), hb⟩
  rw [← Hom.ker_comp, hb, Hom.comap_bot, h]

private theorem lift_surj {f : A ⟶ₒ B} {g : C ⟶ₒ B} (hf : Injective f)
    (h : g.range = f.range) :
    ∃ a : C ⟶ₒ A, Surjective a ∧ f ∘ₒ a = g := by
  obtain ⟨a, ha⟩ := mono_factor hf h.le
  refine ⟨a, Hom.range_eq_top.mp (map_inj hf ?_), ha⟩
  rw [← Hom.range_comp, ha, Hom.map_top, h]

private def Splits (A B C : S.Obj) : Prop :=
  ∃ (f : A ⟶ₒ B) (g : B ⟶ₒ C), f.Short g

private theorem two {i : I ⟶ₒ A} {f : A ⟶ₒ C} {p : C ⟶ₒ J}
    (hi : i.LExact f) (hp : f.RExact p) :
    ∃ M : S.Obj, Splits I A M ∧ Splits M C J := by
  obtain ⟨a, ha, e⟩ := lift_surj f.range.incl_injective f.range.range_incl.symm
  refine ⟨_, ⟨i, a, hi.injective,
    (Hom.exact_comp_left f.range.incl_injective).mp ?_, ha⟩,
    f.range.incl, p, f.range.incl_injective, f.range.range_incl.trans hp.exact.range, hp.surjective⟩
  rw [e]; exact hi.exact

private theorem butterfly {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    {a : D ⟶ₒ B} {b : B ⟶ₒ E}
    (h : f.Short g) (h' : a.Short b) :
    ∃ I M N J : S.Obj,
      Splits I A M ∧ Splits N C J ∧ Splits I D N ∧ Splits M E J := by
  let u := f.range ⊓ a.range
  let v := f.range ⊔ a.range
  obtain ⟨_, hi⟩ := kernel (g := b) h.injective u.incl_injective (by
    rw [Cut.range_incl, ← h'.exact.range])
  obtain ⟨_, hp⟩ := cokernel (f := f) h'.surjective v.proj_surjective (by
    rw [Cut.ker_proj, ← h'.exact.range, sup_comm a.range])
  obtain ⟨M, hA, hE⟩ := two hi hp
  obtain ⟨_, hi'⟩ := kernel (g := g) h'.injective u.incl_injective (by
    rw [Cut.range_incl, ← h.exact.range, inf_comm a.range])
  obtain ⟨_, hp'⟩ := cokernel (f := a) h.surjective v.proj_surjective (by
    rw [Cut.ker_proj, ← h.exact.range])
  obtain ⟨N, hD, hC⟩ := two hi' hp'
  exact ⟨_, M, N, _, hA, hC, hD, hE⟩

private theorem assoc {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    {a : D ⟶ₒ A} {b : A ⟶ₒ E}
    (h : f.Short g) (h' : a.Short b) :
    ∃ Q : S.Obj, Splits D B Q ∧ Splits E Q C := by
  let u := (f ∘ₒ a).range
  refine ⟨u.quot, ⟨f ∘ₒ a, u.proj, h.injective.comp h'.injective,
    u.ker_proj.symm, u.proj_surjective⟩, ?_⟩
  obtain ⟨i, hi, ei⟩ := descend_inj (g := u.proj ∘ₒ f) h'.surjective (by
    rw [← h'.exact.range, Hom.ker_comp, Cut.ker_proj,
      show u = _ from Hom.range_comp f a, Hom.comap_map_of_injective h.injective])
  have hu : u ≤ f.range := by
    rw [show u = _ from Hom.range_comp f a]
    exact (f.map_mono le_top).trans_eq (Hom.map_top _)
  obtain ⟨p, hp⟩ := cokernel (f := f) u.proj_surjective h.surjective (by
    rw [← h.exact.range, Cut.ker_proj, sup_eq_right.mpr hu])
  rw [← ei] at hp
  exact ⟨i, p, hi, (Hom.exact_comp_right h'.surjective).mp hp.exact, hp.surjective⟩

public theorem cover {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    {q : D ⟶ₒ B} (h : f.Short g) (hq : Surjective q) :
    ∃ (K J : S.Obj) (i : K ⟶ₒ J) (j : J ⟶ₒ D) (r : J ⟶ₒ A),
      i.Short r ∧ (j ∘ₒ i).Short q ∧ j.Short (g ∘ₒ q) ∧ f ∘ₒ r = q ∘ₒ j := by
  let U := (g ∘ₒ q).ker
  let j := U.incl
  have hj : j.Short (g ∘ₒ q) :=
    ⟨U.incl_injective, U.range_incl, h.surjective.comp hq⟩
  obtain ⟨r, hr, er⟩ := lift_surj (g := q ∘ₒ j) h.injective (by
    rw [Hom.range_comp, hj.exact.range, Hom.ker_comp, Hom.map_comap_of_surjective hq,
      h.exact.range])
  refine ⟨r.ker.sub, _, r.ker.incl, j, r,
    ⟨r.ker.incl_injective, r.ker.range_incl, hr⟩,
    ⟨hj.injective.comp r.ker.incl_injective, ?_, hq⟩, hj, er⟩
  have hk : (q ∘ₒ j).ker = r.ker := by
    rw [← er, Hom.ker_comp, Hom.ker_eq_bot.mpr h.injective, Hom.comap_bot]
  unfold Hom.Exact
  rw [Hom.range_comp, Cut.range_incl, ← hk, Hom.ker_comp, Hom.map_comap, hj.exact.range,
    Hom.ker_comp]
  exact inf_eq_right.mpr ((q.comap_bot).symm.trans_le (q.comap_mono bot_le))

end Short

/-! ## Gap calculation -/

section
variable {S : Stage} (s : Slice S) [s.Law] {A B C : S.Obj}

private theorem len_rexact {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    (hb : s.ok B) (h : f.RExact g) :
    s.len f.range = s.wt B - s.wt C := by
  rw [h.exact.range]
  exact eq_sub_of_add_eq (s.wt_short hb ⟨g.ker.incl_injective, g.ker.range_incl, h.surjective⟩)

private theorem le_rexact {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    (ha : s.ok A) (hb : s.ok B) (h : f.RExact g) :
    s.wt B ≤ s.wt A + s.wt C := by
  rw [← sub_le_iff_le_add, ← len_rexact s hb h,
    ← Hom.map_top, ← s.len_top ha]
  exact s.len_map_le ha ..

private theorem wt_gap {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    (hb : s.ok B) (h : f.RExact g) :
    s.wt C = s.gap ⊤ f.range := by
  rw [s.gap_of_ge le_top, s.len_top hb, len_rexact s hb h, sub_sub_cancel]

private theorem gap_nested (F : AddFun S S) [F.RExact]
    {J K H : S.Obj} {i : K ⟶ₒ J} {j : J ⟶ₒ H}
    {q : H ⟶ₒ B} {p : H ⟶ₒ C}
    (hh : s.ok (F.obj H)) (hb : (j ∘ₒ i).Short q) (hc : j.Short p) :
    s.gap (F.map j).range (F.map (j ∘ₒ i)).range =
      s.wt (F.obj B) - s.wt (F.obj C) := by
  have h : (F.map (j ∘ₒ i)).range ≤ (F.map j).range := by
    rw [F.map_comp, Hom.range_comp]
    exact ((F.map j).map_mono le_top).trans_eq (Hom.map_top _)
  rw [s.gap_of_ge h,
    len_rexact s hh (F.map_rexact hc.rexact),
    len_rexact s hh (F.map_rexact hb.rexact)]
  ring

end

open AC BarePlace

/-! ## Tensor cost -/

variable {P : AC} [P.Tensor] {A B C X Y : P.C.Obj} {w : P.C.Obj → ℝ}

@[expose] public def cost (w : P.C.Obj → ℝ) (X A : P.C.Obj) : ℝ :=
  w (A ⊗ₒ X)

variable {v : P.BarePlace} [v.IsMonoidal] (hw : v.StateLaw w)

section
include hw

public theorem cost_nonneg (hx : v.IsLocal X) (A : P.C.Obj) :
    0 ≤ cost w X A := hw.nonneg (hx.tens' _)

public theorem cost_short (hx : v.IsLocal X) {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    (h : f.Short g) :
    cost w X B ≤ cost w X A + cost w X C :=
  le_rexact hw.slice (hx.tens' _) (hx.tens' _) (h.rexact.tens_id X)

public theorem cost_bundle (hx : v.IsLocal X) (A : P.C.Obj) (D : P.Bundle) :
    cost w X (A ⊗ₒ D.obj) = cost w X A * D.rank :=
  (hw.iso ((A.assoc D.obj X).trans
    (((Iso.refl A).tens (D.obj.braid X)).trans (A.assoc X D.obj).symm))).trans
    (hw.bundle (hx.tens' _) D)

public theorem cost_R (X : P.C.Obj) (t : ℝ) (D : P.Bundle) :
    cost w X (v.R t D) = w ((v.red t).obj X) * D.rank :=
  (hw.iso ((v.redLeft t D.obj X).symm.trans
    ((v.redRight t D.obj X).trans (D.obj.braid _)))).trans
    (hw.bundle (v.isLocal_red ..) D)

public theorem cost_le (ha : v.IsLocal A) (D : P.Bundle)
    (q : D.obj ⟶ₒ X) (hq : Surjective q) :
    cost w X A ≤ w A * D.rank :=
  (hw.slice.wt_le_of_surjective (ha.tens _) _ (Hom.id_tens_surjective hq A)).trans_eq
    (hw.bundle ha D)

private theorem cost_shift (hx : v.IsLocal X) (t : ℝ) (A : P.C.Obj) :
    w (((v.SH t).obj A) ⊗ₒ X) = cost w X A :=
  (hw.iso (v.shiftTens t A X).symm).trans (hw.invariant t (hx.tens' _))

end

/-! ## Transferring tails between tensor factors -/

variable {d : ℝ}

omit [P.Tensor] [v.IsMonoidal] in
private theorem enter_lift (hd : 0 ≤ d)
    {f : A ⟶ₒ B} {g : B ⟶ₒ C} (h : f.Short g) (hc : v.Killed d C) :
    ∃ ℓ : (v.SH (-d)).obj B ⟶ₒ A,
      ℓ ∘ₒ (v.SH (-d)).map f = v.enter (neg_nonpos.mpr hd) A := by
  have hn := neg_nonpos.mpr hd
  have hh : g ∘ₒ v.enter hn B = 0 := by
    rw [← Hom.range_le_ker, ← v.ideal_eq hd]
    exact hc.ideal_le_ker g
  refine ⟨h.lexact.lift _ hh, (Hom.cancel_left h.injective).mp ?_⟩
  rw [← Hom.assoc, Hom.LExact.comp_lift, v.enter_natural]

private theorem enter_range (hd : 0 ≤ d) (B X : P.C.Obj) :
    ((v.enter (neg_nonpos.mpr hd) B) ⊗ₕ X.id).range =
      (B.id ⊗ₕ (v.ideal d X).incl).range := by
  rw [← tensRight_map, ← AddFun.cut_range, ← v.ideal_eq hd, ← v.ideal_tens, v.ideal_tens']
  rfl

private theorem enter_range_comp (hd : 0 ≤ d) (i : A ⟶ₒ B) (X : P.C.Obj) :
    ((i ∘ₒ v.enter (neg_nonpos.mpr hd) A) ⊗ₕ X.id).range =
      (B.id ⊗ₕ (v.ideal d X).incl).map (i ⊗ₕ (v.ideal d X).sub.id).range := by
  rw [← tensRight_map, AddFun.map_comp, Hom.range_comp, tensRight_map, tensRight_map,
    enter_range hd, ← Hom.range_comp, Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp,
    ← Hom.range_comp, Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp]

section
include hw

private theorem cost_tail_gap (hd : 0 ≤ d) (hx : v.IsLocal X)
    {i : A ⟶ₒ B} {r : B ⟶ₒ C} (h : i.Short r) (hb : TF B) :
    cost w (v.ideal d X).sub C =
      hw.slice.gap
        (v.enter (neg_nonpos.mpr hd) B ⊗ₕ X.id).range
        ((i ∘ₒ v.enter (neg_nonpos.mpr hd) A) ⊗ₕ X.id).range := by
  have hx' := (hx.sub (v.ideal d X)).tens' B
  have hi : Injective (B.id ⊗ₕ (v.ideal d X).incl) :=
    Hom.id_tens_injective (Cut.incl_injective _) (AC.Tensor.flat hb)
  rw [enter_range hd, ← Hom.map_top, enter_range_comp hd,
    hw.slice.gap_map_of_injective hx' _ hi]
  exact wt_gap hw.slice hx' (h.rexact.tens_id _)

/-- Context bound, via contraction of the gap between two images. -/
public theorem context_bound (hd : 0 ≤ d) (hx : v.IsLocal X)
    {f : A ⟶ₒ B} {g : B ⟶ₒ C} (h : f.Short g) (hc : v.Killed d C) :
    cost w (v.ideal d X).sub A ≤ cost w X B - cost w X C := by
  obtain ⟨H,hH,q,hq⟩ := P.exists_cover B
  obtain ⟨K,J,i,j,r,ha,hb,hc',-⟩ := Short.cover h hq
  obtain ⟨ℓ,hℓ⟩ := enter_lift hd hc' hc
  have hok := hx.tens' ((v.SH (-d)).obj H)
  have eq := gap_nested hw.slice (X.tensRight.comp (v.SH (-d))) hok hb hc'
  have le := (hw.slice.gap_map_le hok (ℓ ⊗ₕ X.id) _ _).trans_eq eq
  change hw.slice.gap
    ((ℓ ⊗ₕ X.id).map ((v.SH (-d)).map j ⊗ₕ X.id).range)
    ((ℓ ⊗ₕ X.id).map ((v.SH (-d)).map (j ∘ₒ i) ⊗ₕ X.id).range) ≤
    w (((v.SH (-d)).obj B) ⊗ₒ X) - w (((v.SH (-d)).obj C) ⊗ₒ X) at le
  rw [← Hom.range_comp, ← Hom.range_comp,
    Hom.tens_comp_tens, Hom.tens_comp_tens, Hom.id_comp,
    AddFun.map_comp, ← Hom.assoc, hℓ, v.enter_natural,
    cost_shift hw hx, cost_shift hw hx] at le
  exact (cost_tail_gap hw hd hx ha (hH.of_injective j hc'.injective)).trans_le le

end

/-! ## The envelope -/

/-- Finite lower bounds for the repaired cost function. -/
private inductive Claim (w : P.C.Obj → ℝ) (X : P.C.Obj) : P.C.Obj → ℝ → Prop where
| leaf (A : P.C.Obj) : Claim w X A (cost w X A)
| sum {A B C : P.C.Obj} {f : A ⟶ₒ B} {g : B ⟶ₒ C}
    (h : f.Short g) {a c} (ha : Claim w X A a) (hc : Claim w X C c) : Claim w X B (a+c)
| saturate {A : P.C.Obj} (D : P.Bundle) (hD : 0 < D.rank)
    {a} (ha : Claim w X (A ⊗ₒ D.obj) a) : Claim w X A (a / D.rank)

/-- Repair a tensor cost by taking the additive envelope and saturating by bundles. -/
public def envelope (w : P.C.Obj → ℝ) (X A : P.C.Obj) : ℝ :=
  sSup {a | Claim w X A a}

variable {a b c : ℝ}

private theorem env_le (h : ∀ a, Claim w X A a → a ≤ b) :
    envelope w X A ≤ b :=
  csSup_le ⟨_, Claim.leaf A⟩ fun a => h a

include hw

private theorem claim_bdd (D : P.Bundle) (q : D.obj ⟶ₒ X) (hq : Surjective q)
    (h : Claim w X A a) (ha : v.IsLocal A) :
    a ≤ w A * D.rank := by
  induction h with
  | leaf => exact cost_le hw ha D q hq
  | sum h _ _ ih₁ ih₂ =>
    rw [← hw.short ha h, add_mul]
    exact add_le_add (ih₁ (ha.of_injective _ h.injective))
      (ih₂ (ha.of_surjective _ h.surjective))
  | saturate E hE _ ih =>
    rw [div_le_iff₀ hE, mul_right_comm, ← hw.bundle ha E]
    exact ih (ha.tens _)

public theorem envelope_le (D : P.Bundle) (q : D.obj ⟶ₒ X) (hq : Surjective q)
    (ha : v.IsLocal A) :
    envelope w X A ≤ w A * D.rank :=
  env_le fun _ h => claim_bdd hw D q hq h ha

private theorem claim_le (ha : v.IsLocal A) (h : Claim w X A a) :
    a ≤ envelope w X A := by
  obtain ⟨_, hD, q, hq⟩ := P.exists_cover X
  exact le_csSup ⟨_, fun _ h => claim_bdd hw (.mkObj P _ hD) q hq h ha⟩ h

public theorem cost_le_env (ha : v.IsLocal A) :
    cost w X A ≤ envelope w X A := claim_le hw ha (.leaf A)

public theorem envelope_nonneg (hx : v.IsLocal X) (ha : v.IsLocal A) :
    0 ≤ envelope w X A :=
  (cost_nonneg hw hx A).trans (cost_le_env hw ha)

private theorem refine_claim (hx : v.IsLocal X) (h : Claim w X B b)
    {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hs : f.Short g) :
    ∃ a c, Claim w X A a ∧ Claim w X C c ∧ b ≤ a+c := by
  induction h generalizing A C with
  | leaf => exact ⟨_, _, .leaf _, .leaf _, cost_short hw hx hs⟩
  | sum h _ _ ih₁ ih₂ =>
    obtain ⟨_, _, _, _, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, hA⟩, ⟨_, _, hC⟩⟩ := Short.butterfly h hs
    obtain ⟨_, _, hi, hm, hm'⟩ := ih₁ h₁
    obtain ⟨_, _, hn, hj, hj'⟩ := ih₂ h₂
    exact ⟨_, _, .sum hA hi hn, .sum hC hm hj,
      (add_le_add hm' hj').trans_eq (add_add_add_comm ..)⟩
  | saturate D hD _ ih =>
    obtain ⟨_, _, ha, hc, hle⟩ := ih (hs.tens_id D.flat)
    exact ⟨_, _, .saturate D hD ha, .saturate D hD hc,
      (div_le_div_of_nonneg_right hle hD.le).trans_eq (add_div ..)⟩

public theorem envelope_short (hx : v.IsLocal X)
    (hb : v.IsLocal B) {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hs : f.Short g) :
    envelope w X A + envelope w X C = envelope w X B := by
  apply le_antisymm
  · rw [← le_sub_iff_add_le]
    apply env_le
    intro a ha
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    apply env_le
    intro c hc
    rw [le_sub_iff_add_le']
    exact claim_le hw hb (.sum hs ha hc)
  · apply env_le
    intro _ h
    obtain ⟨_, _, ha, hc, hle⟩ := refine_claim hw hx h hs
    exact hle.trans (add_le_add (claim_le hw (hb.of_injective _ hs.injective) ha)
      (claim_le hw (hb.of_surjective _ hs.surjective) hc))

private theorem envelope_iso (hx : v.IsLocal X)
    (ha : v.IsLocal A) (e : A ≅ₒ B) :
    envelope w X A = envelope w X B :=
  letI := v.slice_law _ (envelope_nonneg hw hx) (envelope_short hw hx)
  (Slice.mk v.IsLocal (envelope w X)).wt_iso ha e

private theorem envelope_bundle_le (ha : v.IsLocal A)
    (D : P.Bundle) (hD : 0 < D.rank) :
    envelope w X (A ⊗ₒ D.obj) ≤ envelope w X A * D.rank :=
  env_le fun _ h => (div_le_iff₀ hD).mp (claim_le hw ha (.saturate D hD h))

private theorem bundle_claim (hx : v.IsLocal X) (D : P.Bundle)
    (h : Claim w X A a) (ha : v.IsLocal A) :
    a * D.rank ≤ envelope w X (A ⊗ₒ D.obj) := by
  induction h with
  | leaf =>
    rw [← cost_bundle hw hx]
    exact cost_le_env hw (ha.tens _)
  | sum h _ _ ih₁ ih₂ =>
    rw [← envelope_short hw hx (ha.tens _) (h.tens_id D.flat), add_mul]
    exact add_le_add (ih₁ (ha.of_injective _ h.injective))
      (ih₂ (ha.of_surjective _ h.surjective))
  | @saturate A E hE _ _ ih =>
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    apply (ih (ha.tens _)).trans
    let e := (Obj.assoc A E.obj D.obj).trans
      (((Iso.refl A).tens (Obj.braid E.obj D.obj)).trans (Obj.assoc ..).symm)
    rw [envelope_iso hw hx ((ha.tens _).tens _) e]
    exact envelope_bundle_le hw (ha.tens _) E hE

public theorem envelope_bundle (hx : v.IsLocal X)
    (ha : v.IsLocal A) (D : P.Bundle) :
    envelope w X (A ⊗ₒ D.obj) = envelope w X A * D.rank := by
  rcases D.rank_nonneg.eq_or_lt with hD | hD
  · obtain ⟨_, hE, q, hq⟩ := P.exists_cover X
    rw [← hD, mul_zero]
    refine le_antisymm ((envelope_le hw (.mkObj P _ hE) q hq (ha.tens _)).trans_eq ?_)
      (envelope_nonneg hw hx (ha.tens _))
    rw [hw.bundle ha, ← hD, mul_zero, zero_mul]
  · refine le_antisymm (envelope_bundle_le hw ha D hD) ((le_div_iff₀ hD).mp ?_)
    exact env_le fun _ h => (le_div_iff₀ hD).mpr (bundle_claim hw hx D h ha)

/-- Repaired contextual bound. -/
public theorem envelope_context (hd : 0 ≤ d) (hx : v.IsLocal X)
    {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hs : f.Short g) (hb : v.Killed d B) :
    envelope w (v.ideal d X).sub A ≤ cost w X B - cost w X C := by
  apply env_le
  intro _ h
  induction h generalizing B C with
  | leaf => exact context_bound hw hd hx hs (hb.of_surjective _ hs.surjective)
  | sum h _ _ ih₁ ih₂ =>
    obtain ⟨Q, ⟨_, _, h₁⟩, _, _, h₂⟩ := Short.assoc hs h
    exact (add_le_add (ih₁ h₁ hb)
      (ih₂ h₂ (hb.of_surjective _ h₁.surjective))).trans_eq (sub_add_sub_cancel ..)
  | saturate D hD _ ih =>
    rw [div_le_iff₀ hD, sub_mul, ← cost_bundle hw hx, ← cost_bundle hw hx]
    exact ih (hs.tens_id D.flat) (hb.tens _)

end OAI.NumberTheory.BSD.LocalEval
