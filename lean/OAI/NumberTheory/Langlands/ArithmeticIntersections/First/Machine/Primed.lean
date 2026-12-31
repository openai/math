module

public import OAI.NumberTheory.Langlands.Medium
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Calibrated
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.AlbumHeight

/-!
# The price enforces local injectivity

On projecting from a width where a slot is active, the radix-prime
kernel consumes all the loss allowed by the price slope. Thus at a
different prime the local slot survives intact.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

namespace Machine

open scoped _root_.Topology

/-- Closed-end local lengths by approaching from the right. -/
lemma close_length (v : FinPlace (T.K n)) {a b} (hab : a ≤ b)
    (q : Nat.Primes)
    (z : ∀ U, Sb (M.win n v (tape F m U) a b)) {r : ℝ}
    (hi : ∀ U, W.w < U.w → rk (z U) = r ∧
      (((M.win n v).map (rad F m U W (Finsupp.single q (U.w-W.w)))).seg a b).push (z U) =
        z W) :
    rk (z W) = r := by
  let g (t : ℝ) := (b-a) * (m.r F * (t-W.w))
  have h (t : ℝ) (ht : W.w < t) : rk (z W) ≤ r ∧ r ≤ rk (z W) + g t := by
    let U := o.width t
    have hu : U.w = t := width_w (W.nonneg.trans ht.le)
    have hw := ht.trans_eq hu.symm
    obtain ⟨hr,hz⟩ := hi U hw
    let i := Finsupp.single q (U.w-W.w)
    have hop : Hop U.w W.w i := hop_p q hw.le
    have e := (len _).sb_push_add (((M.win n v).map (rad F m U W i)).seg a b) (z U)
    simp only [← Sb.rk_eq] at e
    rw [M.win_kernel hop,hz,hr] at e
    rw [← e]
    refine ⟨le_add_of_nonneg_right (rk_nonneg _),
      add_le_add le_rfl ((rk_mono inf_le_right).trans_eq ?_)⟩
    rw [M.rk_sp _ _ hab,M.index_rank hop.nn,min_eq_right hop.degree_le]
    unfold g i
    rw [Finsupp.degree_single,hu]
  apply le_antisymm (h _ (lt_add_one _)).1
  have c : Continuous g := by unfold g; fun_prop
  have lt : Tendsto (fun t => rk (z W) + g t) (𝓝[>] W.w) (𝓝 (rk (z W))) := by
    have e := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi W.w)
      ((c.tendsto W.w).const_add (rk (z W)))
    simpa [g] using e
  exact ge_of_tendsto lt (eventually_of_mem self_mem_nhdsWithin (fun t ht => (h t ht).2))

end Machine

namespace Machine.Calibrated

private lemma saving {x : M.Slab F m U} {y : M.Slab F m W}
    {q : Nat.Primes} {i : Ix} (j : M.Journal x i y)
    {r : ℝ} (claim : ∀ v : AbovePrime (T.K n) q, ∃ H, r ≤ M.debit x i v.1 0 H)
    (hy : M.h y < ⊤) (cost : M.h x = M.h y + ↑r)
    (v : FinPlace (T.K n)) (hv : v.p ≠ q)
    (a b : ℝ) :
    M.debit x i v a b = 0 := by
  have h := (j.claim_away q claim v hv (b-a)).trans_eq cost
  rw [← EReal.coe_toReal hy.ne (ne_bot_of_le_ne_bot (by simp) (M.h_nonneg y)),
    (EReal.addLECancellable_coe _).add_le_add_iff_left,EReal.coe_le_coe_iff,
    add_le_iff_nonpos_left] at h
  apply le_antisymm _ (M.debit_nonneg ..)
  apply le_trans _ (nonpos_of_mul_nonpos_right h v.toPlace.weight_pos)
  exact (M.shift n).sp_inf_len_mono v x _ (by simp)

variable (cal : M.Calibrated R) (med : M.Medium) (aff : ∀ F, M.Affine F)
include cal med aff

lemma fits_lt (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (hf : f.Step) (hw : f.mass < W.w) :
    R.Fits h v m W f := by
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨U,hu,ap,aq⟩ := ((far_ge (o := o) W.w).and
    ((far_active p f).and (far_active q f))).exists
  let i := Finsupp.single q (U.w-W.w)
  have hop : Hop U.w W.w i := hop_p q hu
  have j := med.toSlots.journal (m := m) hop hf hw.le
  intro a b hab
  have k : M.debit (M.slot F m U f) i v.1 a b = 0 := by
    refine saving j ?_ (cal.finite hf) (aff F m U W f hf (hw.trans_le hu) hw)
      v.1 (q := q) (by rw [v.2]; exact hq.symm) a b
    intro w
    obtain ⟨H,hH⟩ := (cal.loss_ge (m := m) h w hf aq hop.nn hop.degree_le).exists
    exact ⟨H,le_trans (by simp [i]) hH⟩
  rw [debit, cal.sp_active h v hf ap hab] at k
  have e := (len _).sb_push_add (((M.win n v.1).map (rad F m U W i)).seg a b)
    (R.image h v m U f a b)
  simp only [← Sb.rk_eq] at e
  rw [M.win_kernel hop,k,add_zero,(cal.law h v).away hf hab hop.nn
    (Finsupp.single_eq_of_ne hq.symm) (by rw [← hop.sub_degree, sub_add_cancel]),
    (cal.law h v).active hf ap hab] at e
  exact e

lemma fits (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (hf : f.Step) (hw : f.mass ≤ W.w) :
    R.Fits h v m W f := by
  obtain ⟨q,hq⟩ := exists_ne p
  intro a b hab
  refine close_length v.1 hab q (fun U => R.image h v m U f a b) (fun U hu => ?_)
  have hop := hop_p q hu.le
  exact ⟨cal.fits_lt med aff h v hf (hw.trans_lt hu) hab,
    (cal.law h v).away hf hab hop.nn (Finsupp.single_eq_of_ne hq.symm)
      (by rw [Finsupp.degree_single]; linarith)⟩

lemma rowTests (h : F ≤ T.K n) (v : AbovePrime (T.K n) p) :
    M.RowTests h v where
  sends hb hf hg fu fw hab steer := by
    rw [cal.sp_eq h v hf (cal.fits med aff h v hf fu) hab,
      cal.sp_eq h v hg (cal.fits med aff h v hg fw) hab]
    exact (cal.law h v).row hb hf hg hab steer
  mono hb hf fu fw hab plenty := by
    rw [cal.sp_eq h v hf (cal.fits med aff h v hf fu) hab]
    exact (cal.law h v).mono hb hf hab
      (cal.fits med aff h v hf fu) (cal.fits med aff h v hf fw) plenty

lemma loss_eq (h : F ≤ T.K n) (v : AbovePrime (T.K n) p) (hf : f.Step)
    {i : Ix} (hi : 0 ≤ i) (hu : f.mass + i.degree ≤ U.w) :
    ∀ᶠ H in atTop, M.loss m U n v.1 f i H = m.r F * f.moment * i p := by
  let W := o.width (U.w-i.degree)
  have w := le_sub_iff_add_le.mpr hu
  have hop : Hop U.w W.w i :=
    ⟨hi,W.nonneg,(width_w (f.mass_nonneg.trans w)).symm⟩
  have hw := w.trans_eq hop.sub_degree
  have fit : R.Fits h v m U f :=
    cal.fits med aff h v hf (w.trans (sub_le_self _ (Ix.degree_nonneg hi)))
  filter_upwards [eventually_ge_atTop 0,
    (cal.law h v).loss_eq hf fit (cal.fits med aff h v hf hw) hop] with H hH e
  rwa [Machine.loss, cal.sp_eq h v hf fit hH]

lemma full : M.Full where
  toMedium := med
  affine := aff
  tests h v := cal.tests h v _
    (fun _ _ _ le hw => (Profile.mass_le_mass le).trans hw)
    (fun _ _ _ hf hw => cal.fits med aff h v hf hw)
  rowTests := cal.rowTests med aff
  loss_eq h v _ _ _ _ hf hi hw := cal.loss_eq med aff h v hf hi hw

omit aff in
lemma primed : M.Primed :=
  fun h => cal.full med (med.toSlots.affine h)

end Machine.Calibrated
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
