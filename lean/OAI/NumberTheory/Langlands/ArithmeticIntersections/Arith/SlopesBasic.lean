module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Slope bounds and truncation calculus

`Truncates R`: existence of inclusive high truncations at all prices.
Basic functoriality, supporting lines for the call, short exact sequence inequalities.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) {X Y Z : R.C}

theorem net_exact (t : ℝ) {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    R.net t Y = R.net t X + R.net t Z := by
  unfold net
  rw [R.deg_exact h, R.rk_exact h, mul_add]
  exact add_sub_add_comm ..

theorem net_iso (t : ℝ) (e : IsoA X Y) : R.net t X = R.net t Y := by
  rw [net, net, R.deg_iso e, R.rk_iso e]

@[simp] theorem net_zero (t : ℝ) : R.net t 0 = 0 := by simp [net]

theorem net_eq_zero (t : ℝ) (h : IsZeroA X) : R.net t X = 0 :=
  (R.net_iso t h.isoZero).trans (R.net_zero _)

theorem net_antitone (X : R.C) {t u : ℝ} (h : t ≤ u) : R.net u X ≤ R.net t X :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right h (R.rk_nonneg X)) _

theorem net_strict {t u : ℝ} (hX : 0 < R.rk X) (h : t < u) : R.net u X < R.net t X :=
  sub_lt_sub_left (mul_lt_mul_of_pos_right h hX) _

variable {R} {t u : ℝ}

namespace SlopeGE

theorem net_nonneg (h : SlopeGE t X) : 0 ≤ R.net t X := h (IsoA.refl X).hom_epic

theorem epi (h : SlopeGE t X) {f : Mor X Y} (hf : f.Epic) : SlopeGE t Y :=
  fun _ _ hg => h (hf.seq hg)

theorem iso (h : SlopeGE t X) (e : IsoA X Y) : SlopeGE t Y := h.epi e.hom_epic

theorem anti (h : SlopeGE u X) (htu : t ≤ u) : SlopeGE t X :=
  fun _ _ hg => (h hg).trans (R.net_antitone _ htu)

end SlopeGE

namespace SlopeLE

theorem net_nonpos (h : SlopeLE t X) : R.net t X ≤ 0 := h (IsoA.refl X).hom_monic

theorem sub (h : SlopeLE t X) {f : Mor Y X} (hf : f.Monic) : SlopeLE t Y :=
  fun _ _ hg => h (hg.seq hf)

theorem iso (h : SlopeLE t X) (e : IsoA X Y) : SlopeLE t Y := h.sub e.inv_monic

theorem mono (h : SlopeLE t X) (htu : t ≤ u) : SlopeLE u X :=
  fun _ _ hg => (R.net_antitone _ htu).trans (h hg)

end SlopeLE

namespace SlopeLT

theorem net_neg (h : SlopeLT t X) : ¬ IsZeroA X → R.net t X < 0 := h (IsoA.refl X).hom_monic

theorem sub (h : SlopeLT t X) {f : Mor Y X} (hf : f.Monic) : SlopeLT t Y :=
  fun _ _ hg => h (hg.seq hf)

theorem iso (h : SlopeLT t X) (e : IsoA X Y) : SlopeLT t Y := h.sub e.inv_monic

theorem mono (h : SlopeLT t X) (htu : t ≤ u) : SlopeLT u X :=
  fun _ _ hg hz => (R.net_antitone _ htu).trans_lt (h hg hz)

theorem le (h : SlopeLT t X) : SlopeLE t X := by
  intro W f hf
  by_cases hz : IsZeroA W
  · exact (R.net_eq_zero _ hz).le
  exact (h hf hz).le

end SlopeLT

theorem slopeGE_torsion (t : ℝ) (X : R.C) [IsTorsion X] : SlopeGE t X := by
  intro Y f hf
  have := IsTorsion.of_epic hf
  simpa [net] using R.deg_nonneg Y

theorem SlopeGE.orth (h : SlopeGE t X) (h' : SlopeLT t Y) (f : Mor X Y) : f = 0 := by
  have hz : IsZeroA f.range.obj := by
    by_contra! hn
    exact (h f.factor_epic).not_gt (h' f.range.incl_monic hn)
  rw [← f.factor_incl, hz.eq_from f.range.incl, Mor.seq_zero]

theorem SlopeLE.isBundle (h : SlopeLE t X) : IsBundle X := by
  refine isBundle_iff.mpr fun U hu => R.deg_eq_zero.mp ?_
  exact le_antisymm (by simpa [net] using h U.incl_monic) (R.deg_nonneg _)

theorem SlopeLT.isBundle (h : SlopeLT t X) : IsBundle X := h.le.isBundle

theorem SlopeLE.lt (h : SlopeLE t X) (htu : t < u) : SlopeLT u X := by
  intro Y f hf hz
  have := (h.sub hf).isBundle
  have hpos : 0 < R.rk Y :=
    lt_of_le_of_ne (R.rk_nonneg _) (Ne.symm fun e => hz (R.rk_eq_zero_bundle.mp e))
  exact (R.net_strict hpos htu).trans_le (h hf)

/-- A truncation is a subobject separating high and low. -/
structure IsTrunc (t : ℝ) (U : Sb X) : Prop where
  high : SlopeGE t U.obj
  low : SlopeLT t U.quot

namespace IsTrunc

variable {U V : Sb X}

theorem le (h : IsTrunc t U) (hv : SlopeLT t V.quot) : U ≤ V := by
  have := h.high.orth hv (U.incl ≫ₐ V.proj)
  simpa using Mor.range_le_ker_iff.mpr this

theorem unique (h : IsTrunc t U) (hv : IsTrunc t V) : U = V :=
  le_antisymm (h.le hv.low) (hv.le h.low)

theorem eq_trunc (h : IsTrunc t U) : U = R.trunc t X := by
  unfold trunc; split
  · rename_i hh
    exact h.unique ⟨hh.choose_spec.1, hh.choose_spec.2⟩
  · rename_i hn
    exact (hn ⟨U, h.high, h.low⟩).elim

/-- Net bound from high slope. -/
theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeGE.net_le (h : SlopeGE t X) {f : Mor Y X}
    (hf : f.Monic) : R.net t Y ≤ R.net t X := by
  rw [R.net_exact t ⟨hf, f.exact_range, f.range.proj_epic⟩]
  exact le_add_of_nonneg_right (h f.range.proj_epic)

theorem net_le (h : IsTrunc t U) {f : Mor Y X} (hf : f.Monic) :
    R.net t Y ≤ R.net t U.obj := by
  let g := f ≫ₐ U.proj
  let i := g.ker.incl ≫ₐ f
  have e : i ≫ₐ U.proj = 0 := by rw [Mor.seq_assoc]; exact g.exact_ker.seq_eq_zero
  have he := U.short.exact.lift_seq U.incl_monic _ e
  rw [R.net_exact t g.short_factor]
  refine (add_le_of_nonpos_right (h.low.le g.range.incl_monic)).trans ?_
  have hi : i.Monic := g.ker.incl_monic.seq hf
  rw [← he] at hi
  exact h.high.net_le hi.of_seq

end IsTrunc

/-- Lexicographic maximization criterion: first maximize net, then rank. -/
theorem isTrunc_of_max (U : Sb X)
    (h : ∀ V : Sb X, R.net t V.obj ≤ R.net t U.obj)
    (h' : ∀ V : Sb X, R.net t V.obj = R.net t U.obj → R.rk V.obj ≤ R.rk U.obj) :
    IsTrunc t U where
  high := by
    intro Y f hf
    have e := R.net_exact t ⟨f.ker.incl_monic, f.exact_ker, hf⟩
    let i := f.ker.incl ≫ₐ U.incl
    have hi : i.Monic := f.ker.incl_monic.seq U.incl_monic
    have he := h i.range
    rw [← R.net_iso t (hi.iso i.range.incl_monic i.range.range_incl.symm), e] at he
    exact nonneg_of_le_add_right he
  low := by
    intro Y f hf hz
    let p := U.proj ≫ₐ f.range.proj
    have hs₁ : ShortExactA f f.range.proj := ⟨hf, f.exact_range, f.range.proj_epic⟩
    have hs₂ : ShortExactA p.ker.incl p :=
      ⟨p.ker.incl_monic, p.exact_ker, U.proj_epic.seq f.range.proj_epic⟩
    have en : R.net t p.ker.obj = R.net t U.obj + R.net t Y := by
      have := (R.net_exact t hs₂).symm.trans (R.net_exact t U.short)
      rw [R.net_exact t hs₁, ← add_assoc] at this
      exact add_right_cancel this
    have er : R.rk p.ker.obj = R.rk U.obj + R.rk Y := by
      have := (R.rk_exact hs₂).symm.trans (R.rk_exact U.short)
      rw [R.rk_exact hs₁, ← add_assoc] at this
      exact add_right_cancel this
    have hnp : R.net t Y ≤ 0 := (add_le_iff_nonpos_right _).mp (en ▸ h p.ker)
    refine lt_of_le_of_ne hnp fun he => hz ?_
    rw [he, add_zero] at en
    have hr : R.rk Y ≤ 0 := (add_le_iff_nonpos_right _).mp (er ▸ h' _ en)
    have ht := R.rk_eq_zero.mp (le_antisymm hr (R.rk_nonneg _))
    exact R.deg_eq_zero.mp (by simpa [net] using he)

theorem SlopeGE.extension {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p)
    (hX : SlopeGE t X) (hZ : SlopeGE t Z) : SlopeGE t Y := by
  intro W f hf
  let j := i ≫ₐ f
  have he : i ≫ₐ f ≫ₐ j.range.proj = 0 := by
    rw [← Mor.seq_assoc]; exact j.exact_range.seq_eq_zero
  have hepi := hf.seq j.range.proj_epic
  rw [← h.exact.seq_desc h.epic _ he] at hepi
  rw [R.net_exact t j.range.short]
  exact add_nonneg (hX j.factor_epic) (hZ hepi.of_seq)

theorem SlopeLE.extension {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p)
    (hX : SlopeLE t X) (hZ : SlopeLE t Z) : SlopeLE t Y := by
  intro W f hf
  let g := f ≫ₐ p
  have he : (g.ker.incl ≫ₐ f) ≫ₐ p = 0 := by
    rw [Mor.seq_assoc]; exact g.exact_ker.seq_eq_zero
  have hmono := g.ker.incl_monic.seq hf
  rw [← h.exact.lift_seq h.monic _ he] at hmono
  rw [R.net_exact t g.short_factor]
  exact add_nonpos (hX hmono.of_seq) (hZ g.range.incl_monic)


/-- Preimage exact sequence for an epi. -/
theorem cover_preimage {p : Mor X Y} (hp : p.Epic) (U : Sb Y) :
    let S := (p ≫ₐ U.proj).ker
    ∃ (a : Mor p.ker.obj S.obj) (b : Mor S.obj U.obj), ShortExactA a b ∧
      a ≫ₐ S.incl = p.ker.incl ∧ b ≫ₐ U.incl = S.incl ≫ₐ p := by
  intro S
  have e₁ := (p ≫ₐ U.proj).exact_ker.lift_seq S.incl_monic p.ker.incl
    (by rw [← Mor.seq_assoc, Mor.ker_incl_seq, Mor.zero_seq])
  have e₂ := U.short.exact.lift_seq U.incl_monic (S.incl ≫ₐ p)
    (by rw [Mor.seq_assoc]; exact (p ≫ₐ U.proj).exact_ker.seq_eq_zero)
  generalize U.short.exact.lift _ _ _ = b at e₂
  generalize (p ≫ₐ U.proj).exact_ker.lift _ _ _ = a at e₁
  change a ≫ₐ S.incl = _ at e₁
  refine ⟨a, b, ⟨?_, ?_, ?_⟩, e₁, e₂⟩
  · exact Mor.Monic.of_seq (g := S.incl) (by rw [e₁]; exact p.ker.incl_monic)
  · apply (ExactA.seq_mono U.incl_monic).mp
    rw [e₂]
    intro y
    rw [Mor.seq_apply, p.exact_ker, ← e₁]
    simp [S.incl_monic.eq_iff]
  · intro u
    obtain ⟨x, hx⟩ := hp (U.incl u)
    obtain ⟨v, rfl⟩ := (p ≫ₐ U.proj).exact_ker.exists_of_eq_zero (y := x) (by simp [hx])
    exact ⟨v, U.incl_monic (by rw [← Mor.seq_apply, e₂]; simpa using hx)⟩

/-- Truncation pulls back through high kernel. -/
theorem IsTrunc.preimage {p : Mor X Y} (hp : p.Epic) (hp' : SlopeGE t p.ker.obj)
    {U : Sb Y} (h : IsTrunc t U) : IsTrunc t (p ≫ₐ U.proj).ker := by
  let S := (p ≫ₐ U.proj).ker
  obtain ⟨a, b, hab, _⟩ := cover_preimage hp U
  exact ⟨SlopeGE.extension hab hp' h.high,
    h.low.iso ((hp.seq U.proj_epic).iso S.proj_epic S.ker_proj.symm)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Existence of inclusive truncations. -/
class Truncates (R : Arith) : Prop where
  isTrunc (t : ℝ) (X : R.C) : IsTrunc t (R.trunc t X)

variable (R : Arith) [Truncates R] {X Y Z : R.C}

theorem isTrunc (t : ℝ) (X : R.C) : IsTrunc t (R.trunc t X) := Truncates.isTrunc ..

theorem trunc_ge (t : ℝ) (X : R.C) : SlopeGE t (R.trunc t X).obj := (R.isTrunc t X).high

theorem trunc_lt (t : ℝ) (X : R.C) : SlopeLT t (R.trunc t X).quot := (R.isTrunc t X).low

theorem trunc_max {t : ℝ} {U : Sb X} (h : SlopeGE t U.obj) :
    U ≤ R.trunc t X := by
  have := h.orth (R.trunc_lt t X) (U.incl ≫ₐ (R.trunc t X).proj)
  simpa using Mor.range_le_ker_iff.mpr this

theorem trunc_min {t : ℝ} {U : Sb X} (h : SlopeLT t U.quot) :
    R.trunc t X ≤ U := (R.isTrunc t X).le h

theorem trunc_antitone (X : R.C) : Antitone (fun t => R.trunc t X) :=
  fun _ _ h => R.trunc_max ((R.trunc_ge _ X).anti h)

theorem range_le_trunc {t : ℝ} (f : Mor X Y) (h : SlopeGE t X) :
    f.range ≤ R.trunc t Y := R.trunc_max (h.epi f.factor_epic)

theorem sends_trunc (f : Mor X Y) (t : ℝ) :
    f.Sends (R.trunc t X) (R.trunc t Y) := by
  intro x hx
  rw [← (R.trunc t X).range_incl] at hx
  obtain ⟨y, rfl⟩ := hx
  exact R.range_le_trunc ((R.trunc t X).incl ≫ₐ f) (R.trunc_ge t X)
    ⟨y, by simp⟩

theorem net_le_call_of_monic (t : ℝ) {f : Mor X Y} (h : f.Monic) : R.net t X ≤ R.call t Y :=
  (R.isTrunc t Y).net_le h

theorem net_le_call (t : ℝ) (X : R.C) : R.net t X ≤ R.call t X :=
  R.net_le_call_of_monic _ (IsoA.refl X).hom_monic

theorem call_nonneg (t : ℝ) (X : R.C) : 0 ≤ R.call t X := (R.trunc_ge t X).net_nonneg

theorem call_le_of_monic (t : ℝ) {f : Mor X Y} (h : f.Monic) : R.call t X ≤ R.call t Y :=
  R.net_le_call_of_monic t ((R.trunc t X).incl_monic.seq h)

theorem call_iso (t : ℝ) (e : IsoA X Y) : R.call t X = R.call t Y :=
  le_antisymm (R.call_le_of_monic _ e.hom_monic) (R.call_le_of_monic _ e.inv_monic)

theorem call_eq_zero_iff (t : ℝ) (X : R.C) : R.call t X = 0 ↔ SlopeLE t X :=
  ⟨fun h _ _ hf => (R.net_le_call_of_monic _ hf).trans h.le,
   fun h => le_antisymm (h (R.trunc t X).incl_monic) (R.call_nonneg t X)⟩

theorem call_eq_net_iff (t : ℝ) (X : R.C) : R.call t X = R.net t X ↔ SlopeGE t X := by
  constructor
  · intro h Y p hp
    have hm := R.net_le_call_of_monic t p.ker.incl_monic
    rw [h, R.net_exact t ⟨p.ker.incl_monic, p.exact_ker, hp⟩] at hm
    exact nonneg_of_le_add_right hm
  · exact fun h => le_antisymm (h.net_le (R.trunc t X).incl_monic) (R.net_le_call t X)

theorem call_antitone (X : R.C) : Antitone (fun t => R.call t X) := fun _ u h =>
  (R.net_antitone _ h).trans (R.net_le_call_of_monic _ (R.trunc u X).incl_monic)

theorem call_support (t u : ℝ) (X : R.C) :
    R.call t X + (t-u) * R.rk (R.trunc t X).obj ≤ R.call u X := by
  refine le_trans ?_ (R.net_le_call_of_monic _ (R.trunc t X).incl_monic)
  rw [call, net, net, sub_mul]
  exact (sub_add_sub_cancel _ _ _).le

theorem call_sub_le (X : R.C) {t u : ℝ} (h : t ≤ u) :
    R.call t X - R.call u X ≤ (u-t) * R.rk X := by
  have hn : R.rk (R.trunc t X).obj ≤ R.rk X :=
    (le_add_of_nonneg_right (R.rk_nonneg (R.trunc t X).quot)).trans
      (R.rk_exact (R.trunc t X).short).symm.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h))
  rw [sub_le_comm, ← neg_sub t, neg_mul, sub_neg_eq_add]
  exact R.call_support t u X

theorem call_upper (t : ℝ) {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p) :
    R.call t Y ≤ R.call t X + R.call t Z := by
  let S := R.trunc t Y
  let f := S.incl ≫ₐ p
  have he : (f.ker.incl ≫ₐ S.incl) ≫ₐ p = 0 := by
    rw [Mor.seq_assoc]; exact f.exact_ker.seq_eq_zero
  have hm := f.ker.incl_monic.seq S.incl_monic
  rw [← h.exact.lift_seq h.monic _ he] at hm
  change R.net t S.obj ≤ _
  rw [R.net_exact t f.short_factor]
  exact add_le_add (R.net_le_call_of_monic _ hm.of_seq)
    (R.net_le_call_of_monic _ f.range.incl_monic)

theorem call_lower (t : ℝ) {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p) :
    R.net t X + R.call t Z ≤ R.call t Y := by
  obtain ⟨a, b, e, _⟩ := cover_preimage h.epic (R.trunc t Z)
  rw [R.net_iso t (h.monic.iso p.ker.incl_monic (by simp [h.exact.range])),
    call, ← R.net_exact t e]
  exact R.net_le_call_of_monic _ (p ≫ₐ (R.trunc t Z).proj).ker.incl_monic

theorem call_exact {t : ℝ} {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p)
    (hX : SlopeGE t X) : R.call t Y = R.call t X + R.call t Z :=
  le_antisymm (R.call_upper t h)
    (by rw [(R.call_eq_net_iff t X).mpr hX]; exact R.call_lower t h)

@[simp] theorem call_bip (t : ℝ) (X Y : R.C) :
    R.call t (bip X Y) = R.call t X + R.call t Y := by
  refine le_antisymm (R.call_upper t (bip.short_inl ..)) ?_
  let S := R.trunc t X
  let T := R.trunc t Y
  change R.net t S.obj + R.net t T.obj ≤ _
  rw [← R.net_exact t (bip.short_inl ..)]
  refine R.net_le_call_of_monic _ (f := bip.map S.incl T.incl) ?_
  intro z z' h
  have hf := congrArg (fun x => bip.fst.act x) h
  have hs := congrArg (fun x => bip.snd.act x) h
  simp at hf hs
  rw [← bip.pair_eta z, S.incl_monic hf, T.incl_monic hs, bip.pair_eta]

theorem call_torsion (t : ℝ) (X : R.C) [IsTorsion X] :
    R.call t X = R.deg X := by
  rw [(R.call_eq_net_iff t X).mpr (slopeGE_torsion t X)]
  simp [net]


theorem trunc_eq_top_iff (t : ℝ) (X : R.C) : R.trunc t X = ⊤ ↔ SlopeGE t X := by
  rw [← (R.trunc t X).range_incl, ← Mor.epic_iff_range]
  exact ⟨(R.trunc_ge t X).epi,
    fun h => (R.trunc t X).short.exact.epic_iff.mpr (h.orth (R.trunc_lt t X) _)⟩

theorem trunc_eq_bot_iff (t : ℝ) (X : R.C) : R.trunc t X = ⊥ ↔ SlopeLT t X := by
  rw [← (R.trunc t X).ker_proj, ← Mor.monic_iff_ker]
  exact ⟨(R.trunc_lt t X).sub,
    fun h => (R.trunc t X).short.exact.monic_iff.mpr ((R.trunc_ge t X).orth h _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
