module
public import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Entropy
import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Density

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity.World
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete]
  (A : World C) {Y : ℝ → C.Cut} {b s t w : ℝ}

structure Profile (Y : ℝ → C.Cut) (b : ℝ) : Prop where
  tree : A.R.Tree Y
  hb : 0 ≤ b
  full : Y b = A.R.full b
  pass {s t : ℝ} : 0 ≤ s → s < t →
    (A.R.pre (t+b) (s+b)).map (A.K t (t+b)) ≤ Y (s+b)
  bound {t : ℝ} : A.c ≤ t →
    len (Y (t+b)) ≤ len (A.H A.c) + A.R.ρ * b

lemma plain : A.Profile A.H 0 where
  tree := A.hH
  hb := le_rfl
  full := (A.hH.zero A.hR).trans A.hR.zero.symm
  pass {s t} hs hst := by
    simp only [add_zero]
    rw [← A.good.read_zero]
    exact (A.le_K.mp le_rfl).2 ⟨0,s,false⟩
      ⟨le_rfl, hs, (zero_add _).trans_le hst.le⟩ hst
  bound ht := by simpa using (A.stops.len_eq A.hH A.good A.hc.le ht).le

lemma plus : A.Profile (A.H ⊔ A.J) A.m where
  tree := A.hplus
  hb := A.hm
  full := le_antisymm (A.hplus.bound A.hm)
    (A.hJ.full.symm.trans_le le_sup_right)
  pass {s t} hs hst := by
    rw [← A.good.read_zero]
    exact (A.le_K.mp le_rfl).2 ⟨0,s,true⟩
      ⟨le_rfl, hs, (zero_add _).trans_le (add_le_add hst.le le_rfl)⟩ hst
  bound {t} ht := by
    rw [Pi.sup_apply, ← A.stops.len_eq A.hH A.good A.hc.le
      (ht.trans (le_add_of_nonneg_right A.hm)),
      ← A.hJ.len_eq (le_add_of_nonneg_left (A.hc.le.trans ht))]
    exact Cut.len_sup_le ..

namespace Profile
variable {A} (h : A.Profile Y b)
include h

/-- K passes also tests at threshold t itself: pass in the limit using
that projection to the shorter prefix leaves ambient kernel shrinking
to zero in length. This lemma handles position 0, own width;
the next uses it via substring. -/
lemma pass_self (ht : 0 ≤ t) : A.K t (t+b) ≤ Y (t+b) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [zero_add, h.full]
    exact A.K_bound ..
  let S := A.K t (t+b) ⊔ Y (t+b)
  have hb : S ≤ A.R.full (t+b) :=
    sup_le (A.K_bound ..) (h.tree.bound (add_nonneg ht.le h.hb))
  suffices len S ≤ len (Y (t+b)) from
    le_sup_left.trans_eq (eq_of_len le_sup_right this).symm
  apply remove_error A.R.ρ
  intro δ hδ
  let s := t - min δ t
  have hs : 0 ≤ s := sub_nonneg.mpr (min_le_right ..)
  have hst : s < t := sub_lt_self _ (lt_min hδ ht)
  have hu := add_nonneg hs h.hb
  have hle : s+b ≤ t+b := add_le_add hst.le le_rfl
  rw [← A.good.len_split hu hle hb]
  apply add_le_add
  · refine le_trans (len_mono ?_) (h.tree.len_mono hu hle)
    unfold S
    rw [Arr.map_sup]
    exact sup_le (h.pass hs hst) (h.tree.pre_le hu hle)
  · refine (len_mono (A.good.last_le ..)).trans ?_
    rw [A.hR.len_full (sub_nonneg.mpr hle), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ A.hR.pos.le
    dsimp [s]
    linarith only [min_le_left δ t]

lemma K_le_lang (ht : 0 ≤ t) (w) :
    A.K t w ≤ A.R.lang Y (t+b) w :=
  A.good.le_lang (A.K_bound ..) fun _ ha haw =>
    (A.K_read t ha haw).trans (h.pass_self ht)

/-- Last freedom bounds integrals. -/
lemma increment (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ u in s..t, A.η u) ≤ len (Y (t+b)) - len (Y (s+b)) := by
  refine integral_le_increment A.η_anti (fun x => len (Y (x+b))) ?_ hs hst
  intro x y hx hxy
  have hd := sub_nonneg.mpr hxy
  have hdy : y-x ≤ y+b := (sub_le_self _ hx).trans (le_add_of_nonneg_right h.hb)
  calc
    (y-x)*A.η y ≤ len (A.R.last (y-x) (y+b) (A.K y (y+b))) :=
      freedom A.hR (A.K_book y) hd hdy
    _ ≤ len (A.R.last (y-x) (y+b) (Y (y+b))) :=
      len_mono (A.R.last_mono _ _ (h.pass_self (hx.trans hxy)))
    _ = len (Y (y+b)) - len (Y (x+b)) := by
      rw [h.tree.len_last A.good hd hdy, show y+b-(y-x) = x+b by ring]

lemma integral_bound (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, A.η u) + A.R.ρ * b ≤ len (Y (t+b)) := by
  have := h.increment le_rfl ht
  rwa [zero_add, h.full, A.hR.len_full h.hb, le_sub_iff_add_le] at this

end Profile

lemma rank_bound : A.R.ρ * A.mean ≤ len (A.H A.c) :=
  A.survival_η.trans (by simpa using A.plain.integral_bound A.hc.le)

/-! Now assume equality of rank and mean. -/

def Tight := len (A.H A.c) = A.R.ρ * A.mean

namespace Profile
variable {A} (h : A.Profile Y b) (tight : A.Tight)
include h tight

/-- Tree length is exactly initial length plus accumulated density.
Continue to a width beyond horizon and use stopping. -/
lemma formula (ht : 0 ≤ t) :
    len (Y (t+b)) = (∫ u in (0:ℝ)..t, A.η u) + A.R.ρ * b := by
  refine le_antisymm ?_ (h.integral_bound ht)
  let v := max A.c t
  have hv : A.c ≤ v := le_max_left ..
  have htv : t ≤ v := le_max_right ..
  have nn : 0 ≤ ∫ u in A.c..v, A.η u :=
    intervalIntegral.integral_nonneg hv fun _ _ => A.η_nonneg _
  unfold Tight at tight
  linarith only [tight, nn, h.bound hv, A.survival_η, h.increment ht htv,
    telescope A.η_anti 0 t v, telescope A.η_anti 0 A.c v]

lemma left_rate (hs : 0 ≤ s) (hst : s ≤ t) :
    len (Y (t+b)) - len (Y (s+b)) ≤ (t-s)*A.η s := by
  rw [h.formula tight (hs.trans hst), h.formula tight hs]
  linarith only [upper A.η_anti hst, telescope A.η_anti 0 s t]

/-- Add small blocks, each costing at most the same width of last
freedom in Y at t+b, hence at most the rate η s (increment ending
at t, starting no earlier than s). -/
lemma left_step (hst : s < t) (ht : 0 < t) (hw : t+b ≤ w) :
    len (A.R.lang Y (t+b) w) ≤ len (Y (t+b)) + (w-(t+b)) * A.η s := by
  have hb := add_nonneg ht.le h.hb
  let L := A.R.lang Y (t+b)
  have self : L (t+b) = Y (t+b) := h.tree.lang_self A.good hb
  have hL : A.R.Book L := A.good.lang_book ..
  rw [← self]
  refine march_trans (P := fun x y => len (L y) ≤ len (L x) + (y-x)*A.η s)
    (lt_min ht (sub_pos.mpr hst)) hw ?_ ?_
  · intro x y hx hxy hsmall
    obtain ⟨hdt,hds⟩ := le_min_iff.mp hsmall
    have hd := sub_nonneg.mpr hxy
    have hdb := hdt.trans (le_add_of_nonneg_right h.hb)
    have hy := hx.trans hxy
    refine (hL.len_step A.good hd (hdb.trans hy)).trans ?_
    rw [sub_sub_cancel]
    refine add_le_add le_rfl ((len_mono (hL.last_anti A.good hd hdb hy)).trans ?_)
    rw [self, h.tree.len_last A.good hd hdb, add_sub_right_comm]
    refine (h.left_rate tight (sub_nonneg.mpr hdt) (sub_le_self _ hd)).trans ?_
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left (A.η_anti (by linarith only [hds])) hd
  · intro x y _ _ h₁ h₂
    linarith only [h₁, h₂]

lemma lang_upper (ht : 0 ≤ t) (hw : t+b ≤ w) :
    len (A.R.lang Y (t+b) w) ≤ len (Y (t+b)) + (w-(t+b)) * A.η t := by
  rcases ht.eq_or_lt with rfl|ht'
  · refine (len_mono (A.R.lang_bound ..)).trans ?_
    rw [A.hR.len_full ((add_nonneg ht h.hb).trans hw), zero_add,
      h.full, A.hR.len_full h.hb, A.η_zero]
    exact le_of_eq (by ring)
  apply remove_error (w-(t+b))
  intro δ hδ
  obtain ⟨s,hst,hs⟩ := A.η_left (lt_add_of_pos_right (A.η t) hδ)
  linarith only [h.left_step tight hst ht' hw,
    mul_le_mul_of_nonneg_left hs.le (sub_nonneg.mpr hw)]

/-- Squeeze: S=K⊔Y is in the tested language. On prefix it projects
onto Y by the tree property. Last freedom of K is already large
enough to force S to attain the language upper bound. -/
lemma exact_lang (ht : 0 ≤ t) (hw : t+b ≤ w) :
    A.K t w ⊔ Y w = A.R.lang Y (t+b) w ∧
    len (A.R.lang Y (t+b) w) = len (Y (t+b)) + (w-(t+b)) * A.η t ∧
    A.R.last (w-(t+b)) w (Y w) ≤ A.R.last (w-(t+b)) w (A.K t w) := by
  have hb := add_nonneg ht h.hb
  let S := A.K t w ⊔ Y w
  have small : S ≤ A.R.lang Y (t+b) w :=
    sup_le (h.K_le_lang ht w) (h.tree.le_lang A.good hb (hb.trans hw))
  have split := A.good.len_split hb hw (small.trans (A.R.lang_bound ..))
  have pre : Y (t+b) ≤ (A.R.pre w (t+b)).map S :=
    (h.tree.pre_eq hb hw).symm.trans_le (Arr.map_mono _ le_sup_right)
  have last : A.R.last (w-(t+b)) w (A.K t w) ≤ A.R.last (w-(t+b)) w S :=
    A.R.last_mono _ _ le_sup_left
  have lower : (w-(t+b))*A.η t ≤ len (A.R.last (w-(t+b)) w (A.K t w)) :=
    freedom A.hR (A.K_book t) (sub_nonneg.mpr hw) (sub_le_self _ hb)
  have lo := (add_le_add (len_mono pre) (lower.trans (len_mono last))).trans_eq split
  have hi := h.lang_upper tight ht hw
  refine ⟨eq_of_len small (hi.trans lo), hi.antisymm (lo.trans (len_mono small)), ?_⟩
  rw [eq_of_len last (by linarith only [hi, len_mono small, split, len_mono pre, lower])]
  exact A.R.last_mono _ _ le_sup_right

end Profile

/-! Combining the two profiles. Since K contains H,
exact language gives plain language = K, plus language = K⊔J,
and thus the intersection K ⊓ J length by the length formulas. -/

variable (tight : A.Tight)
include tight

lemma plain_lang (ht : 0 ≤ t) (hw : t ≤ w) :
    A.K t w = A.R.lang A.H t w ∧
    len (A.R.lang A.H t w) = len (A.H t) + (w-t)*A.η t := by
  have e := A.plain.exact_lang tight ht (w := w) (by simpa)
  rw [add_zero, sup_eq_left.mpr (A.H_le_K _ (ht.trans hw))] at e
  exact ⟨e.1, e.2.1⟩

lemma rate (ht : 0 ≤ t) : A.R.rate A.H t = A.η t / A.R.ρ := by
  rw [Reel.rate, (A.plain_lang tight ht (le_add_of_nonneg_right zero_le_one)).2]
  ring

lemma length (ht : 0 ≤ t) :
    len (A.H t) = ∫ u in (0:ℝ)..t, A.η u := by
  simpa using A.plain.formula tight ht

lemma length_plus (ht : 0 ≤ t) :
    len ((A.H ⊔ A.J) (t+A.m)) = len (A.H t) + A.R.ρ * A.m := by
  rw [A.plus.formula tight ht, A.length tight ht]

lemma overlap (ht : 0 ≤ t) :
    len (A.J (t+A.m) ⊓ A.H (t+A.m)) = len (A.H (t+A.m)) - len (A.H t) := by
  have e := len_val (A.J (t+A.m)) (A.H (t+A.m))
  rw [A.hJ.len_eq (le_add_of_nonneg_left ht), sup_comm, ← Pi.sup_apply,
    A.length_plus tight ht] at e
  linarith only [e]

lemma bound (ht : 0 ≤ t) :
    (t+A.m) * len (A.J (t+A.m) ⊓ A.H (t+A.m)) ≤ A.m * len (A.H (t+A.m)) := by
  rw [A.overlap tight ht, A.length tight (add_nonneg ht A.hm),
    A.length tight ht, ← telescope A.η_anti 0 t (t+A.m)]
  linarith only [
    mul_le_mul_of_nonneg_left (lower A.η_anti ht) A.hm,
    mul_le_mul_of_nonneg_left (upper (a := t) A.η_anti (le_add_of_nonneg_right A.hm)) ht]

lemma lang_inf (ht : 0 ≤ t) (hw : t+A.m ≤ w) :
    len (A.J w ⊓ A.R.lang A.H t w) = A.R.ρ * A.m * A.R.rate A.H t := by
  have htw := (le_add_of_nonneg_right A.hm).trans hw
  obtain ⟨hk,hl⟩ := A.plain_lang tight ht htw
  obtain ⟨e,v,-⟩ := A.plus.exact_lang tight ht hw
  rw [Pi.sup_apply, ← sup_assoc, sup_eq_left.mpr (A.H_le_K t (ht.trans htw)),
    hk, sup_comm] at e
  have p := len_val (A.J w) (A.R.lang A.H t w)
  rw [e, v, A.length_plus tight ht, A.hJ.len_eq ((le_add_of_nonneg_left ht).trans hw),
    hl] at p
  rw [A.rate tight ht, mul_comm A.R.ρ, mul_assoc, mul_div_cancel₀ _ A.hR.pos.ne']
  linarith only [p]

lemma last {d} (hd : 0 ≤ d) (hdt : d ≤ t) (hw : t+A.m ≤ w-d) :
    A.R.last d w (A.H w ⊔ A.J w) ≤ A.R.last d t (A.H t) := by
  have ht := hd.trans hdt
  have hw' := hw.trans (sub_le_self _ hd)
  have htw := (le_add_of_nonneg_right A.hm).trans hw'
  have huv := sub_le_self w (add_nonneg ht A.hm)
  have hdu : d ≤ w-(t+A.m) := by linarith
  calc
    _ ≤ A.R.last d w (A.K t w) := by
      rw [← A.good.last_last hd hdu huv, ← A.good.last_last hd hdu huv (A.K t w)]
      exact A.R.last_mono _ _ (A.plus.exact_lang tight ht hw').2.2
    _ ≤ _ := by
      rw [(A.plain_lang tight ht htw).1]
      exact A.good.last_shorter hd hdt htw (A.good.lang_suf _ htw)

theorem sharp : A.R.Sharp A.H A.J A.m where
  anti := by
    intro x hx y hy hxy
    rw [A.rate tight hx, A.rate tight hy]
    exact div_le_div_of_nonneg_right (A.η_anti hxy) A.hR.pos.le
  zero := by rw [A.rate tight le_rfl, A.η_zero, div_self A.hR.pos.ne']
  nonneg ht := by rw [A.rate tight ht]; exact div_nonneg (A.η_nonneg _) A.hR.pos.le
  integral ht := by
    rw [A.length tight ht, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro u hu
    dsimp
    rw [A.rate tight hu.1, mul_div_cancel₀ _ A.hR.pos.ne']
  bound hw := by simpa using A.bound tight (sub_nonneg.mpr hw)
  lang_inf := A.lang_inf tight
  last := A.last tight

end OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity.World

namespace OAI.NumberTheory.BSD.RADCOM.C14.Reel

public theorem entropy : Entropy where
  main hR _ _ _ _ _ hH hc stops hJ survives := by
    let A : Rigidity.World _ := ⟨_,_,_,_,_,_, hR, hH, hc, stops, hJ, survives⟩
    exact ⟨A.rank_bound, A.sharp⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Reel
