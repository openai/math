module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Puncture

/-!
# Valid germs of logarithmic forms; weight

`Weighs` is generated on regular functions, multiplying by ordinary
differentials of regular functions, and multiplying by logarithmic
differentials, counting one weight per logarithmic factor. Only interior
values (`punct`) matter.
`Valid` means having some weight. These form a subring and are stable
under differential. Algebraic and holomorphic cases use the same
constructions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable (D : Boundary X) (v : View R) (x : v.site X)

/-- Being a logarithmic form of weight at most a given integer. -/
inductive Weighs : ℤ → X.Raw → Prop
| zero {m} : Weighs m 0
| fn {m f} : v.Reg f x → 0 ≤ m → Weighs m (X.fn f)
| add {m α β} : Weighs m α → Weighs m β → Weighs m (α+β)
| left_df {m f α} : v.Reg f x → Weighs m α → Weighs m (X.df f * α)
| left_dLog {m f α} :
    D.Clears f (v.atPt x) → Weighs (m-1) α → Weighs m (X.dLog f * α)
| congr {m α β} :
    Weighs m α → X.Match (D.punct v x) β α → Weighs m β

/-- Valid logarithmic form. -/
def Valid (α : X.Raw) (x : v.site X) := ∃ m, D.Weighs v x m α

variable {D v x} {m n : ℤ} {f : X.space.All → ℂ} {α β : X.Raw}

namespace Weighs

lemma valid (h : D.Weighs v x m α) : D.Valid v α x := ⟨_,h⟩

lemma of_vanish (h : X.Match (D.punct v x) α 0) : D.Weighs v x m α :=
  zero.congr h

lemma mono (h : D.Weighs v x m α) (le : m ≤ n) : D.Weighs v x n α := by
  induction h generalizing n with
  | zero => exact .zero
  | fn hf hm => exact .fn hf (hm.trans le)
  | add _ _ ih ik => exact .add (ih le) (ik le)
  | left_df hf _ ih => exact .left_df hf (ih le)
  | left_dLog hf _ ih => exact .left_dLog hf (ih (by omega))
  | congr _ e ih => exact (ih le).congr e

lemma vanish (h : D.Weighs v x m α) (lt : m < 0) : X.Match (D.punct v x) α 0 := by
  induction h with
  | zero => exact .rfl
  | fn _ hm => exact False.elim (lt.not_ge hm)
  | add _ _ ih ik => simpa only [add_zero] using (ih lt).add (ik lt)
  | @left_df m f α _ _ ih =>
    simpa only [mul_zero] using (QP.Match.refl (X.df f)).mul (ih lt)
  | @left_dLog m f α _ _ ih =>
    simpa only [mul_zero] using (QP.Match.refl (X.dLog f)).mul (ih (by omega))
  | congr _ e ih => exact e.trans (ih lt)

lemma eventually (h : D.Weighs v x m α) : ∀ᶠ y in 𝓝 x, D.Weighs v y m α := by
  induction h with
  | zero => exact Eventually.of_forall fun _ => .zero
  | fn hf hm => exact hf.eventually.mono fun _ g => .fn g hm
  | add _ _ ih ik => exact (ih.and ik).mono fun _ a => a.1.add a.2
  | left_df hf _ ih =>
    filter_upwards [hf.eventually, ih] with y h k using .left_df h k
  | left_dLog hf _ ih =>
    filter_upwards [(v.continuous_atPt.tendsto x).eventually hf.eventually, ih]
      with y h k using .left_dLog h k
  | congr _ e ih =>
    filter_upwards [D.punct_persistent v e.eventual, ih] with y h k using k.congr h

lemma one (le : 0 ≤ m) : D.Weighs v x m 1 := by
  rw [← map_one X.fn]; exact .fn .one le

lemma df (hf : v.Reg f x) (le : 0 ≤ m) : D.Weighs v x m (X.df f) := by
  rw [← mul_one (X.df f)]; exact .left_df hf (.one le)

lemma dLog (hf : D.Clears f (v.atPt x)) (le : 1 ≤ m) :
    D.Weighs v x m (X.dLog f) := by
  rw [← mul_one (X.dLog f)]; exact .left_dLog hf (.one (sub_nonneg.mpr le))

lemma fn_mul (h : D.Weighs v x m α) (k : v.Reg f x) : D.Weighs v x m (X.fn f * α) := by
  have commute (β : X.Raw) : X.fn f * β = β * X.fn f := by rw [X.fn_mul, X.mul_fn]
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | fn hf hm => rw [← map_mul]; exact .fn (k.mul hf) hm
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | left_df hf _ ih => rw [← mul_assoc, commute, mul_assoc]; exact .left_df hf ih
  | left_dLog hf _ ih => rw [← mul_assoc, commute, mul_assoc]; exact .left_dLog hf ih
  | congr _ e ih => exact ih.congr ((QP.Match.refl _).mul e)

lemma smul (h : D.Weighs v x m α) (k : v.Reg f x) : D.Weighs v x m (f • α) := by
  rw [← QP.fn_mul]; exact h.fn_mul k

lemma neg (h : D.Weighs v x m α) : D.Weighs v x m (-α) := by
  simpa only [map_neg, map_one, neg_mul, one_mul] using h.fn_mul (.neg .one)

lemma sub (h : D.Weighs v x m α) (k : D.Weighs v x m β) : D.Weighs v x m (α - β) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : D.Weighs v x m α) (k : D.Weighs v x n β) : D.Weighs v x (m+n) (α * β) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | fn hf hm => exact (k.fn_mul hf).mono (by omega)
  | add _ _ ih ik => rw [add_mul]; exact ih.add ik
  | left_df hf _ ih => rw [mul_assoc]; exact .left_df hf ih
  | left_dLog hf _ ih => rw [mul_assoc]; exact .left_dLog hf (ih.mono (by omega))
  | congr _ e ih => exact ih.congr (e.mul .rfl)

lemma sum {ι : Type*} (s : Finset ι) {a : ι → X.Raw}
    (h : ∀ i ∈ s, D.Weighs v x m (a i)) : D.Weighs v x m (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma part_min (h : D.Weighs v x m α) (j : ℤ) :
    D.Weighs v x (min m j) (X.part j α) := by
  induction h generalizing j with
  | zero => rw [map_zero]; exact .zero
  | @fn m f hf hm =>
    rw [(X.deg_fn f).part]
    split
    · exact .fn hf (by omega)
    · exact .zero
  | add _ _ ih ik => rw [map_add]; exact (ih j).add (ik j)
  | @left_df m f α hf _ ih =>
    rw [(X.deg_df f).part_mul]
    exact .left_df hf ((ih _).mono (by omega))
  | @left_dLog m f α hf _ ih =>
    rw [(X.deg_dLog f).part_mul]
    exact .left_dLog hf ((ih _).mono (by omega))
  | congr _ e ih => exact (ih j).congr (e.part _)

lemma part (h : D.Weighs v x m α) (j : ℤ) : D.Weighs v x m (X.part j α) :=
  (h.part_min j).mono (min_le_left ..)

lemma odd (h : D.Weighs v x m α) : D.Weighs v x m (X.odd α) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | fn hf hm => rw [QP.odd_fn]; exact .fn hf hm
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left_df hf _ ih =>
    rw [map_mul, QP.odd_df, neg_mul]
    exact (left_df hf ih).neg
  | left_dLog hf _ ih =>
    rw [map_mul, QP.odd_dLog, neg_mul]
    exact (left_dLog hf ih).neg
  | congr _ e ih => exact ih.congr e.odd

end Weighs

namespace Valid

lemma zero : D.Valid v 0 x := ⟨0, .zero⟩
lemma one : D.Valid v 1 x := ⟨0, .one le_rfl⟩

lemma fn (hf : v.Reg f x) : D.Valid v (X.fn f) x := ⟨0, .fn hf le_rfl⟩
lemma df (hf : v.Reg f x) : D.Valid v (X.df f) x := ⟨0, .df hf le_rfl⟩

lemma dLog (hf : D.Clears f (v.atPt x)) : D.Valid v (X.dLog f) x :=
  ⟨1, .dLog hf le_rfl⟩

lemma add (h : D.Valid v α x) (k : D.Valid v β x) : D.Valid v (α+β) x :=
  let ⟨m,h⟩ := h; let ⟨n,k⟩ := k
  ⟨max m n, (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))⟩

lemma mul (h : D.Valid v α x) (k : D.Valid v β x) : D.Valid v (α*β) x :=
  let ⟨_,h⟩ := h; let ⟨_,k⟩ := k; (h.mul k).valid

lemma neg (h : D.Valid v α x) : D.Valid v (-α) x :=
  let ⟨_,h⟩ := h; h.neg.valid

lemma sub (h : D.Valid v α x) (k : D.Valid v β x) : D.Valid v (α-β) x := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma smul (h : D.Valid v α x) (k : v.Reg f x) : D.Valid v (f • α) x :=
  let ⟨_,h⟩ := h; (h.smul k).valid

lemma congr (h : D.Valid v α x) (e : X.Match (D.punct v x) β α) :
    D.Valid v β x :=
  let ⟨_,h⟩ := h; (h.congr e).valid

lemma sum {ι : Type*} (s : Finset ι) {a : ι → X.Raw}
    (h : ∀ i ∈ s, D.Valid v (a i) x) : D.Valid v (∑ i ∈ s, a i) x :=
  Finset.sum_induction _ (fun α => D.Valid v α x) (fun _ _ => add) zero h

lemma part_weighs (h : D.Valid v α x) (j : ℤ) : D.Weighs v x j (X.part j α) :=
  let ⟨_,h⟩ := h; (h.part_min j).mono (min_le_right ..)

lemma part (h : D.Valid v α x) (j : ℤ) : D.Valid v (X.part j α) x :=
  (h.part_weighs j).valid

lemma odd (h : D.Valid v α x) : D.Valid v (X.odd α) x :=
  let ⟨_,h⟩ := h; h.odd.valid

lemma eventually (h : D.Valid v α x) : ∀ᶠ y in 𝓝 x, D.Valid v α y :=
  let ⟨_,h⟩ := h; h.eventually.mono fun _ a => a.valid

lemma fresh (h : D.Valid v α x) (hx : v.atPt x ∈ D.Inner) : X.Fresh α (v.atPt x) := by
  obtain ⟨m,h⟩ := h
  induction h with
  | zero => exact .zero
  | fn hf _ => exact hf.fiber.fn
  | add _ _ ih ik => exact ih.add ik
  | left_df hf _ ih => exact hf.fiber.df.mul ih
  | left_dLog hf _ ih =>
    exact ((QP.FiberReg.of_algAt hf.algAt).dLog (hf.ne hx)).mul ih
  | congr _ e ih =>
    rw [D.punct_eq _ hx] at e
    exact ih.congr (e.filter_mono (X.thread_le v x))

lemma fresh_punct (h : D.Valid v α x) : ∀ᶠ z in D.punct v x, X.Fresh α z :=
  (D.eventually_punct _).mpr (h.eventually.mono fun _ hy => hy.fresh)

lemma d_d (h : D.Valid v α x) : X.Match (D.punct v x) (X.d (X.d α)) 0 :=
  h.fresh_punct.mono fun _ a => a.d_d

lemma d_mul (h : D.Valid v α x) (k : D.Valid v β x) :
    X.Match (D.punct v x) (X.d (α * β)) (X.d α * β + X.odd α * X.d β) :=
  (h.fresh_punct.and k.fresh_punct).mono fun _ a => a.1.d_mul a.2

end Valid

lemma d_match (e : X.Match (D.punct v x) α β) :
    X.Match (D.punct v x) (X.d α) (X.d β) := by
  refine (D.eventually_punct _).mpr ?_
  filter_upwards [D.punct_persistent _ e.eventual] with y hy hy'
  rw [D.punct_eq _ hy'] at hy
  exact X.d_congr (hy.filter_mono (X.thread_le v y))

lemma d_df (hf : v.Reg f x) :
    X.Match (D.punct v x) (X.d (X.df f)) 0 :=
  (Valid.fn (D := D) hf).d_d

lemma Clears.reg (hf : D.Clears f (v.atPt x)) : v.Reg f x :=
  .of_algAt hf.algAt

lemma Clears.d_dLog (hf : D.Clears f (v.atPt x)) :
    X.Match (D.punct v x) (X.d (X.dLog f)) 0 :=
  let h := hf.reg.eventually_fiber.filter_mono (D.punct_le_nh v x)
  (h.and hf.nz).mono fun _ a => a.1.d_dLog a.2

lemma Valid.d_mul_closed (h : D.Valid v α x) (cl : X.Match (D.punct v x) (X.d α) 0)
    (k : D.Valid v β x) :
    X.Match (D.punct v x) (X.d (α * β)) (X.odd α * X.d β) := by
  refine (h.d_mul k).trans ?_
  simpa only [zero_mul, zero_add] using (cl.mul (QP.Match.refl β)).add
    (QP.Match.refl (X.odd α * X.d β))

lemma Weighs.d (h : D.Weighs v x m α) : D.Weighs v x m (X.d α) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | fn hf hm => rw [QP.d_fn]; exact .df hf hm
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left_df hf h ih =>
    refine Weighs.congr ?_ ((Valid.df hf).d_mul_closed (d_df hf) h.valid)
    rw [QP.odd_df, neg_mul]
    exact (Weighs.left_df hf ih).neg
  | left_dLog hf h ih =>
    refine Weighs.congr ?_ ((Valid.dLog hf).d_mul_closed hf.d_dLog h.valid)
    rw [QP.odd_dLog, neg_mul]
    exact (Weighs.left_dLog hf ih).neg
  | congr _ e ih => exact ih.congr (d_match e)

lemma Valid.d (h : D.Valid v α x) : D.Valid v (X.d α) x :=
  let ⟨_,h⟩ := h; h.d.valid

section Pull
variable {E : Boundary Y} (u : X ⟶ Y)

lemma raw_df {g : Y.space.All → ℂ} (h : v.Reg g (v.map u x)) :
    X.Match (v.nh x) (u.raw (Y.df g)) (X.df (g ∘ u.hom.allApp)) :=
  ((v.map_nh u x).eventually h.eventually_fiber).mono fun _ k => k.raw_df u

lemma raw_dLog {g : Y.space.All → ℂ} (h : v.Reg g (v.map u x)) :
    X.Match (v.nh x) (u.raw (Y.dLog g)) (X.dLog (g ∘ u.hom.allApp)) :=
  ((v.map_nh u x).eventually h.eventually_fiber).mono fun _ k => k.raw_dLog u

lemma Weighs.pull {β : Y.Raw} (h : E.Weighs v (v.map u x) m β)
    (hu : D.Reaches E u (v.atPt x)) :
    D.Weighs v x m (u.raw β) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | fn hg hm => rw [QP.Hom.raw_fn]; exact .fn (hg.comp u) hm
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left_df hg _ ih =>
    rw [map_mul]
    exact (left_df (hg.comp u) ih).congr
      (((raw_df u hg).filter_mono (D.punct_le_nh v x)).mul .rfl)
  | left_dLog hg _ ih =>
    rw [map_mul]
    have hr := hg.reg
    rw [v.atPt_map] at hg
    exact (left_dLog (hg.pull hu) ih).congr
      (((raw_dLog u hr).filter_mono (D.punct_le_nh v x)).mul .rfl)
  | congr _ e ih => exact ih.congr (e.raw u hu.tendsto)

lemma Valid.pull {β : Y.Raw} (h : E.Valid v β (v.map u x))
    (hu : D.Reaches E u (v.atPt x)) : D.Valid v (u.raw β) x :=
  let ⟨_,h⟩ := h; (h.pull u hu).valid

lemma Valid.d_pull {β : Y.Raw} (h : E.Valid v β (v.map u x))
    (hu : D.Reaches E u (v.atPt x)) :
    X.Match (D.punct v x) (X.d (u.raw β)) (u.raw (Y.d β)) :=
  (hu.tendsto.eventually h.fresh_punct).mono fun _ k => k.d_raw u

lemma Weighs.reaches {B : Boundary X} (h : B.Weighs v x m α)
    (k : D.Reaches B (𝟙 X) (v.atPt x)) : D.Weighs v x m α := by
  rw [← QP.Hom.id_raw α]
  apply Weighs.pull _ _ k
  rw [v.map_id]
  exact h

lemma Valid.reaches {B : Boundary X} (h : B.Valid v α x)
    (k : D.Reaches B (𝟙 X) (v.atPt x)) : D.Valid v α x :=
  let ⟨_,h⟩ := h; (h.reaches k).valid

lemma Weighs.of_alg (h : D.Weighs .alg (v.atPt x) m α) : D.Weighs v x m α := by
  induction h with
  | zero => exact .zero
  | fn hf hm => exact .fn (.of_algAt hf) hm
  | add _ _ ih ik => exact ih.add ik
  | left_df hf _ ih => exact .left_df (.of_algAt hf) ih
  | left_dLog hf _ ih => exact .left_dLog hf ih
  | congr _ e ih => exact ih.congr (e.filter_mono (D.punct_le_alg v x))

lemma Valid.of_alg (h : D.Valid .alg α (v.atPt x)) : D.Valid v α x :=
  let ⟨_,h⟩ := h; h.of_alg.valid

lemma Weighs.bc (a : R →+* S) {x : (X.bc a).space.All}
    (h : D.Weighs .alg (X.space.allProj a x) m α) :
    (D.bc a).Weighs .alg x m (X.rawBC a α) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | fn hf hm => rw [QP.rawBC_fn]; exact .fn (Sch.AlgAt.proj a hf) hm
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | left_df hf _ ih =>
    rw [map_mul, QP.rawBC_df]
    exact .left_df (Sch.AlgAt.proj a hf) ih
  | left_dLog hf _ ih =>
    rw [map_mul, QP.rawBC_dLog]
    exact .left_dLog (hf.bc a) ih
  | congr _ e ih => exact ih.congr ((D.punct_bc a x).eventually e.eventual)

lemma Valid.bc (a : R →+* S) {x : (X.bc a).space.All}
    (h : D.Valid .alg α (X.space.allProj a x)) :
    (D.bc a).Valid .alg (X.rawBC a α) x :=
  let ⟨_,h⟩ := h; (h.bc a).valid

end Pull

/-- Empty boundary: ordinary forms, no dLog generator needed. -/
lemma Valid.induct_none (h : (none X).Valid v α x) (P : X.Raw → Prop)
    (fn : ∀ {f}, v.Reg f x → P (X.fn f))
    (add : ∀ {α β}, P α → P β → P (α+β))
    (df : ∀ {f α}, v.Reg f x → P α → P (X.df f * α))
    (congr : ∀ {α β}, P α → X.Match (v.nh x) β α → P β) : P α := by
  suffices ∀ {f}, v.Reg f x → P (X.fn f * α) by
    simpa using this .one
  obtain ⟨m,h⟩ := h
  have e (f : X.space.All → ℂ) (β : X.Raw) :
      X.fn f * β = β * X.fn f := by rw [QP.fn_mul, QP.mul_fn]
  induction h with
  | zero => intros; simpa using fn .zero
  | fn hg _ => intro f hf; rw [← map_mul]; exact fn (hf.mul hg)
  | add _ _ ih ik => intro f hf; rw [mul_add]; exact add (ih hf) (ik hf)
  | left_df hg _ ih =>
    intro f hf; rw [← mul_assoc, e f, mul_assoc]; exact df hg (ih hf)
  | @left_dLog _ g _ hg _ ih =>
    intro f hf
    rw [QP.dLog_eq, ← mul_assoc, ← mul_assoc, ← map_mul, e (f*g⁻¹), mul_assoc]
    exact df hg.reg (ih (hf.mul (hg.reg.inv (hg.ne (mem_inner_none _)))))
  | congr _ he ih =>
    intro f hf
    rw [punct_none] at he
    exact congr (ih hf) ((QP.Match.refl _).mul he)

lemma Weighs.of_none (h : (none X).Valid v α x) (le : 0 ≤ m) : D.Weighs v x m α :=
  h.induct_none _ (fun hf => .fn hf le) Weighs.add left_df
    (fun k e => k.congr (e.filter_mono (D.punct_le_nh v x)))

lemma Valid.of_none (h : (none X).Valid v α x) : D.Valid v α x :=
  ⟨0,.of_none h le_rfl⟩

lemma valid_inner (hx : v.atPt x ∈ D.Inner) :
    D.Valid v α x ↔ (none X).Valid v α x :=
  ⟨fun h => h.reaches (.of_inner hx), Valid.of_none⟩

lemma Weighs.to_none (h : D.Weighs v x m α) (le : m ≤ 0) :
    ∃ β, (none X).Valid v β x ∧ X.Match (D.punct v x) α β := by
  induction h with
  | zero => exact ⟨_, .zero, .rfl⟩
  | fn hf _ => exact ⟨_, .fn hf, .rfl⟩
  | add _ _ ih ik =>
    obtain ⟨_,h,e⟩ := ih le
    obtain ⟨_,k,g⟩ := ik le
    exact ⟨_, h.add k, e.add g⟩
  | left_df hf _ ih =>
    obtain ⟨_,h,e⟩ := ih le
    exact ⟨_, (Valid.df hf).mul h, (QP.Match.refl _).mul e⟩
  | left_dLog _ h _ =>
    refine ⟨_, .zero, ?_⟩
    rw [← mul_zero (X.dLog _)]
    exact (QP.Match.refl _).mul (h.vanish (by omega))
  | congr _ e ih =>
    obtain ⟨_,h,g⟩ := ih le
    exact ⟨_, h, e.trans g⟩

end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
