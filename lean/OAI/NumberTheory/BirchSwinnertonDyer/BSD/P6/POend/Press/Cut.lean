module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press

/-!
# Score estimates from digit cuts

The twin tail at an internal bit-depth is the kernel of passage
to a lower subband. Its rank is the rank on the upper subband;
the remaining rank is that on the lower subband. This gives notions
of hotness and coldness up to losses;
we estimate rank increments on the tail chain.

Also: monotonicity, capacity estimates for raw rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
open Ad Macro Obj Rank _root_.Filter Filter

lemma temp : Span.core.lo < Span.core.hi := by norm_num

variable {p : Press} {α : Type}

section Banded

variable [Fintype α] [DecidableEq α]

lemma caps (x : p.Stock α) : (banded x).Caps Span.core.lo Span.core.hi :=
  x.caps_peek _

/-- Restriction to the working band. -/
abbrev focus (p : Press) [Finite α]
    (x : p.e.full.Obj (film ℕ α).L) : p.e.full.Obj (p.Letters α) :=
  x.digits p.strip.outer

lemma lens (p : Press) (α : Type) [Finite α] : Lens (p.focus (α := α)) :=
  digits_lens (p.e.fits_film _)

lemma banded_eq (x : p.Stock α) : banded x = p.focus x.full :=
  x.restrict_eq_digits _

/-- Preservation of interval length on the working band. -/
abbrev Held (x y : p.Stock α) := Sharp p.focus x.full y.full

lemma held_iff (x y : p.Stock α) :
    Held x y ↔
      x.full ≤ y.full ∧
      (banded y).len - (banded x).len = y.full.len - x.full.len := by
  rw [banded_eq, banded_eq]
  exact ⟨fun h => ⟨h.le,h.len⟩, fun h => ⟨h.1,h.2⟩⟩

lemma banded_mono {x y : p.Stock α} (h : x.full ≤ y.full) : banded x ≤ banded y := by
  rw [banded_eq,banded_eq]
  exact (p.lens α).mono h

lemma bite_mono (x : p.Stock α) {H K : p.Test α}
    (h : ∀ᶠ i in p.e.full.filter, H i ≤ K i) :
    bite x H ≤ bite x K :=
  (caps x).rank_mono_ev h

lemma bite_inc {x y : p.Stock α} (h : x.full ≤ y.full) (H : p.Test α) :
    bite x H ≤ bite y H :=
  rank_mono temp.le (banded_mono h) H


lemma bite_top_sub (x y : p.Stock α) :
    bite y ⊤ - bite x ⊤ = (2:ℝ) • ((banded y).len - (banded x).len) := by
  rw [bite,bite,Obj.rank_top,Obj.rank_top,size_sub]
  norm_num

lemma bite_top_bound {x y : p.Stock α} (h : x.full ≤ y.full) :
    bite y ⊤ - bite x ⊤ ≤ (2:ℝ) • (y.full.len - x.full.len) := by
  rw [bite_top_sub,banded_eq,banded_eq]
  exact smul_le_smul_of_nonneg_left ((p.lens α).len_le h) (by norm_num)

lemma bite_bound {x y : p.Stock α} (h : x.full ≤ y.full) (H : p.Test α) :
    bite y H - bite x H ≤ bite y ⊤ - bite x ⊤ := by
  dlinarith [Obj.rank_inc temp.le (banded_mono h) (H := H) (K := ⊤)
    (Eventually.of_forall fun _ => le_top)]

end Banded

/-- Full band span. -/
lemma span (p : Press) (α : Type) [Fintype α] :
    p.e.full.span (p.Letters α) = p.d (Fintype.card α * (p.breadth : ℝ)) := by
  have cl := p.e.full.span_band α (fun i => p.pages i.1)
  refine cl.trans ?_
  have bits : p.e.full.scale (fun i => ((p.pages i.1).hi - ((p.pages i.1).lo : ℝ)) * Real.log 2) =
      p.d p.breadth := by
    rw [← p.dense_bits (ratio_step ..)]
    refine p.e.full.scale_congr (Eventually.of_forall fun i => ?_)
    beta_reduce
    rw [← p.depth_eq]
    congr 1
    exact_mod_cast (p.pages i.1).width_cast.symm
  rw [bits]
  dlinarith


lemma bite_real [Fintype α] [DecidableEq α] (x : p.Stock α) (H : p.Test α) :
    p.d (bite x H).real = bite x H :=
  ((banded x).rank_small _ _ _ (by rw [p.span]; exact Dim.small_ofReal _)).ofReal_real

/-! ## Tail cuts -/

private lemma extract_tail (A B : Band) (h : B ≤ A) (e : B.lo = A.lo) (x : A.Label) :
    B.extract A x = 0 ↔ 2 ^ B.width ∣ x := by
  constructor
  · have k : B.extract A x = x.val := by
      simpa [Band.extract, Band.decode,e] using B.encode_mul x.val
    rw [k,ZMod.natCast_eq_zero_iff]
    intro hm
    simpa [Band.size] using (Nat.cast_dvd_cast hm (α := A.Label))
  · rintro ⟨y,rfl⟩
    let f : A.Label →+ B.Label := {
      toFun := B.extract A
      map_zero' := Band.extract_zero ..
      map_add' := Band.extract_add e.le h.2
    }
    change f _ = 0
    rw [← Nat.cast_ofNat (R := A.Label), ← Nat.cast_pow, ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Twin-label tail subgroup. -/
def fringe (p : Press) (a : ℕ → ℕ) : p.Test (Fin 2) :=
  fun i => tail (p.depth i.1) (a i.1)

/-- The depth fits within the band. -/
def FitsBits (p : Press) (a : ℕ → ℕ) :=
  ∀ᶠ n in p.e.filter, a n ≤ p.depth n


variable {a b : ℕ → ℕ}

lemma fits_step {v} (h : v ≤ p.breadth) : p.FitsBits (step p.s v) :=
  Eventually.of_forall fun n => by rw [p.depth_eq]; exact step_mono h n

lemma fringe_zero : p.fringe 0 = ⊤ :=
  funext fun _ => tail_zero _

lemma fringe_end : p.fringe (step p.s p.breadth) = ⊥ := by
  rw [show step p.s p.breadth = p.depth from (funext p.depth_eq).symm]
  exact funext fun _ => tail_last _

lemma fringe_anti (hab : ∀ᶠ n in p.e.filter, a n ≤ b n) :
    ∀ᶠ i in p.e.full.filter, p.fringe b i ≤ p.fringe a i :=
  (p.e.eventually_fst.mpr hab).mono fun _ h => tail_anti _ h

section
variable (p) (a)

/-- Digit position of a cut of given depth. -/
def seam (n : ℕ) : ℤ := (p.pages n).lo + a n

def lower : Strip ℕ (Fin 2) :=
  fun n _ => (p.pages n).lower (p.seam a n)

def upper : Strip ℕ (Fin 2) :=
  fun n _ => (p.pages n).upper (p.seam a n)

lemma split :
    p.e.full.Split p.strip.outer (p.lower a).outer (p.upper a).outer :=
  Eventually.of_forall fun _ _ => Band.split ..

end

lemma lower_lo (n i) : (p.lower a n i).lo = (p.pages n).lo := rfl
lemma upper_hi (n i) : (p.upper a n i).hi = (p.pages n).hi := rfl

lemma lower_hi {n} (h : a n ≤ p.depth n) (i) :
    (p.lower a n i).hi = p.seam a n := by
  have := (p.pages n).width_cast
  unfold depth at h
  rw [lower,Band.lower_hi,seam,min_eq_left, max_eq_right] <;> omega

lemma upper_lo {n} (h : a n ≤ p.depth n) (i) :
    (p.upper a n i).lo = p.seam a n :=
  lower_hi h i

lemma lower_width {n} (h : a n ≤ p.depth n) (i) :
    (p.lower a n i).width = a n := by
  have := (p.lower a n i).width_cast
  rw [lower_hi h,lower_lo,seam] at this
  omega

lemma fringe_ker (ha : p.FitsBits a) :
    ∀ᶠ i in p.e.full.filter, p.fringe a i = (p.strip.outer.toWire (p.lower a).outer).ker i := by
  filter_upwards [p.e.eventually_fst.mpr ha, (p.split a).low, (p.split a).low.toWire]
    with i hi low eq
  ext x
  change (∀ j, 2 ^ a i.1 ∣ x j) ↔ _ = 0
  rw [eq, funext_iff]
  refine forall_congr' fun j => ?_
  rw [Labels.extract_apply]
  change _ ↔ (p.lower a i.1 j).extract _ _ = 0
  rw [extract_tail _ _ (low.1 j) (low.2 j), lower_width hi]


lemma fringe_lower (X : p.e.full.Obj (p.Letters (Fin 2))) (ha : p.FitsBits a) :
    X.rank Span.core.lo Span.core.hi ⊤ - X.rank Span.core.lo Span.core.hi (p.fringe a) =
      (X.digits (p.lower a).outer).size Span.core.lo Span.core.hi := by
  rw [Obj.rank_top, X.rank_congr _ _ (fringe_ker ha),
    X.rank_ker _ _ (p.split a).low.surj, sub_sub_cancel, X.digits_low (p.split a).low]

lemma fringe_upper (X : p.e.full.Obj (p.Letters (Fin 2))) (ha : p.FitsBits a) :
    X.rank Span.core.lo Span.core.hi (p.fringe a) =
      (X.digits (p.upper a).outer).size Span.core.lo Span.core.hi := by
  have l := fringe_lower X ha
  rw [Obj.rank_top, ← X.size_split (p.split a)] at l
  exact (add_left_cancel (sub_eq_iff_eq_add.mp l)).symm


variable {u v : ℝ}

lemma lower_span (ha : p.FitsBits a) (ra : Ratio p.s a u) :
    p.e.full.span (p.lower a).outer.L = p.d (2*u) := by
  refine (p.e.full.span_band (Fin 2) (fun i => p.lower a i.1 0)).trans ?_
  have bits :
      p.e.full.scale (fun i => ((p.lower a i.1 0).hi - ((p.lower a i.1 0).lo:ℝ)) * Real.log 2)
        = p.d u := by
    rw [← p.dense_bits ra]
    refine p.e.full.scale_congr ?_
    filter_upwards [p.e.eventually_fst.mpr ha] with i hi
    rw [lower_hi hi,lower_lo,seam]
    push_cast
    ring
  rw [bits,Fintype.card_fin]
  dlinarith

lemma upper_span (ha : p.FitsBits a) (ra : Ratio p.s a u) :
    p.e.full.span (p.upper a).outer.L = p.d (2*(p.breadth - u)) := by
  have e := span_ses (p.split a).ses
  have h := p.span (Fin 2)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  dlinarith [h, e, lower_span ha ra]

lemma fringe_span (ha : p.FitsBits a) (ra : Ratio p.s a u) :
    p.e.full.span (p.fringe a).Sub = p.d (2*(p.breadth - u)) := by
  rw [← rank_anchor _ temp, fringe_upper _ ha,
    anchor_digits (p.split a).high.fits, size_anchor_hi temp, upper_span ha ra]


/-! ## Warm and cool with losses -/

/-- Rank capacity loss above cut m. -/
def Lit (x : p.Sheet) (m : ℕ) (δ : ℝ) : Prop :=
  p.e.full.span (p.fringe (step p.s m)).Sub - bite x (p.fringe (step p.s m)) ≤ p.d (2*δ)

/-- Residual rank below cut m. -/
def Dimmed (x : p.Sheet) (m : ℕ) (δ : ℝ) : Prop :=
  bite x ⊤ - bite x (p.fringe (step p.s m)) ≤ p.d (2*δ)

variable {x y : p.Sheet} {m : ℕ} {δ : ℝ}

lemma Lit.gain (h : Lit x m δ) (ra : Ratio p.s a u) (rb : Ratio p.s b v)
    (ha : p.FitsBits a) (hb : p.FitsBits b)
    (hbase : ∀ᶠ n in p.e.filter, step p.s m n ≤ a n) :
    p.d (2*(v-u-δ)) ≤ bite x (p.fringe a) - bite x (p.fringe b) := by
  unfold Lit at h
  dlinarith [h,(caps x).rank_inc_le (fringe_anti hbase),(caps x).rank_le (p.fringe b),
    fringe_span ha ra, fringe_span hb rb]

lemma Lit.pay (h : Lit y m 0) (le : x.full ≤ y.full)
    (cost : y.full.len - x.full.len ≤ p.d δ) :
    Lit x m δ := by
  unfold Lit at *
  dlinarith [h, bite_bound le (p.fringe (step p.s m)), bite_top_bound le,cost]

lemma Dimmed.pay (h : Dimmed x m 0) (le : x.full ≤ y.full)
    (cost : y.full.len - x.full.len ≤ p.d δ) :
    Dimmed y m δ := by
  unfold Dimmed at *
  dlinarith [h, bite_inc le (p.fringe (step p.s m)), bite_top_bound le,cost]


lemma lit_of_upper (hm : m ≤ p.breadth)
    (h : x.restrict (p.upper (step p.s m)) = p.e.full.anchor _ Span.core.hi) :
    Lit x m 0 := by
  have ed : (banded x).digits _ = _ :=
    (x.digits_peek (p.split _).high.fits).trans h
  rw [Lit, ← rank_anchor _ temp,bite, fringe_upper _ (fits_step hm),
    fringe_upper _ (fits_step hm),anchor_digits (p.split _).high.fits,ed]
  dlinarith

lemma dimmed_of_lower (hm : m ≤ p.breadth)
    (h : x.restrict (p.lower (step p.s m)) = p.e.full.anchor _ Span.core.lo) :
    Dimmed x m 0 := by
  have ed : (banded x).digits _ = _ :=
    (x.digits_peek (p.split _).low.fits).trans h
  rw [Dimmed,bite,bite,fringe_lower _ (fits_step hm),ed,size_anchor_lo]
  dlinarith

lemma bite_top_eq (hm : m ≤ p.breadth)
    (l : Lit x m 0) (d : Dimmed x m 0) :
    bite x ⊤ = p.d (2*((p.breadth : ℝ)-m)) := by
  unfold Lit at l; unfold Dimmed at d
  dlinarith [l,d,fringe_span (fits_step hm) (ratio_step ..),
    (caps x).rank_le (p.fringe (step p.s m)),
    (caps x).rank_mono (show p.fringe (step p.s m) ≤ ⊤ from le_top)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
