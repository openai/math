module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Gauss
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Lock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Pay

/-!
# Finite lock by Gauss tests

Within each finite cell of the pin partition, test the pin threshold
given by Gauss's lemma. Finitely many cells can require improvements
to the root bound; we use exactly those tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} {x : PinPoint} {t : Tw μ}

lemma bill_congr {v v' : Poly μ → ℝ} (t : Tw μ) (hv : ∀ g ∈ t, v g.f = v' g.f) :
    bill v t = bill v' t :=
  congrArg Multiset.sum (Multiset.map_congr rfl fun g hg => by rw [hv g hg])

lemma bill_nonpos {v : Poly μ → ℝ} (hv : ∀ f, Good f → v f ≤ 0) (t : Tw μ) :
    bill v t ≤ 0 := by
  induction t using Multiset.induction_on with
  | empty => rw [bill_zero]
  | cons g t ih =>
    rw [bill_cons]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ratio_nonneg _) (hv _ g.good)) ih

def cloudBill (t : Tw μ) : Pin :=
  (t.map fun g => (g.r:ℝ) • cloud g.f).sum

lemma cloudBill_apply (t : Tw μ) (x : PinPoint) :
    cloudBill t x = bill (fun f => cloud f x) t := by
  induction t using Multiset.induction_on with
  | empty => simp [cloudBill,bill_zero]
  | cons g t ih =>
    rw [bill_cons,← ih]
    simp [cloudBill]

lemma cloudBill_nonpos (hx : x.rational ≠ noon) (t : Tw μ) : cloudBill t x ≤ 0 := by
  rw [cloudBill_apply]
  exact bill_nonpos (fun _ hf => cloud_integral hx hf.1) t

lemma cloud_rope (hx : x.rational ≠ noon) {n : ℕ} (hn : GoodIndex n t) :
    cloud (rope n t) x = n.factorial * cloudBill t x := by
  rw [cloudBill_apply]
  exact rope_value (fun f => cloud f x) (cloud_mul hx) hn

def finiteTest (m : Pin) (z : Cell) (hz : z.face.rational ≠ noon) : Toll μ where
  dial := .pin z.stud
  credit p := -z.peak (p.1 - m)
  price := 0
  charge f := z.peak (cloud f)
  mono := fun _ _ _ => le_rfl
  shift p s w := by
    have h : z.peak ((p + fee s w).1 - m) = z.peak (p.1 - m) + 0 :=
      z.peak_shift fun x hx => by simp [fee,H_finite ((z.rat hx).trans_ne hz)]
    simpa using h
  bound hf := z.peak_le fun x hx => cloud_integral ((z.rat hx).trans_ne hz) hf.1

variable {u : Ultrafilter ℕ} {m : Pin} {a : μ → ℝ} {p : Base μ}

def dropPin (m : Pin) (p : Base μ) (t : Tw μ) : Pin :=
  m - p.1 - cloudBill t

lemma drop_nonneg (hf : Fit m a p t) (hx : x.rational ≠ noon) :
    0 ≤ dropPin m p t x :=
  sub_nonneg.mpr ((cloudBill_nonpos hx t).trans (sub_nonneg.mpr (hf.le.1 x)))

lemma level_finite_le (z : Cell) (hz : z.face.rational ≠ noon) (hx : x ∈ z.region) :
    (finiteTest m z hz).level p t ≤ dropPin m p t x := by
  simp only [dropPin,Voice.sub_apply,cloudBill_apply,Toll.level,finiteTest]
  rw [← neg_sub (p.1 x)]
  exact sub_le_sub (neg_le_neg (z.le_peak (p.1-m) hx)) (bill_mono (fun _ => z.le_peak _ hx) t)

lemma level_finite_eq (z : Cell) (hz : z.face.rational ≠ noon) (hx : x ∈ z.region)
    (hp : (p.1-m).Through z.F) (ht : ∀ g ∈ t, (cloud g.f).Through z.F) :
    (finiteTest m z hz).level p t = dropPin m p t x := by
  simp only [dropPin,Voice.sub_apply,cloudBill_apply,Toll.level,finiteTest]
  rw [z.peak_eq hx hp,Voice.sub_apply,neg_sub]
  congr 1
  exact bill_congr _ fun _ hg => z.peak_eq hx (ht _ hg)

lemma finite_sound [Finite μ] (hu : (u : Filter ℕ) ≤ atTop)
    (z : Cell) (hz : z.face.rational ≠ noon) : (finiteTest m z hz).Sound u m a := by
  intro p t hf
  let s := (finiteTest m z hz).level p t
  filter_upwards [to_deck hu hf] with F hd
  change _ ≤ (Dial.pin z.stud).lit u F m a s
  rw [Dial.lit_pin z.stud_pos]
  rintro _ ⟨y,hy,rfl⟩
  change twist u t * y ∈ _
  obtain ⟨ho,hb,hr⟩ := mem_deck.mp (hd ⟨y,hy,rfl⟩)
  refine mem_deck.mpr ⟨ho,?_,hr⟩
  clear ho hr
  change twist u t * y ∈ _ at hb
  induction y using Germ.inductionOn with | _ f =>
  rw [twist,← Germ.coe_mul,mem_bound hu] at hb ⊢
  intro ε hε
  filter_upwards [hb ε hε,(mem_bound hu).mp (book_bound hy) ε hε,
    (eventually_goodIndex t).filter_mono hu] with n hb hc hn
  rw [Pi.mul_apply] at hb ⊢
  intro x e
  by_cases hx : x ∈ z.region
  · rcases eq_or_ne (f n) 0 with he|hne
    · rw [he,mul_zero,AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,map_zero]; exact (cap_pos ..).le
    have hx' : x.rational ≠ noon := (z.rat hx).trans_ne hz
    have hs : max s 0 ≤ m x - p.1 x - cloudBill t x :=
      max_le (level_finite_le z hz hx) (drop_nonneg hf hx')
    have hd : cloud (f n) x ≤ n.factorial * (p.1 x + ε * speck x) :=
      (cloud_le hne).mpr (hc x)
    refine (coeff_cloud ..).trans (Real.exp_le_exp.mpr ?_)
    rw [cloud_mul hx' (rope_ne _ _) hne,cloud_rope hx' hn,tuck,
      Voice.sub_apply,Voice.smul_apply,z.stud_mem hx,mul_one]
    linarith only [hd,mul_le_mul_of_nonneg_left hs (fac_pos n).le]
  · simpa [cap,tuck,z.stud_not hx] using hb x e

namespace Case

variable [Finite μ] (C : Case μ)

lemma secures_finite_cell (z : Cell)
    (hp : (C.p.1-C.m).Through z.F)
    (ht : ∀ g ∈ C.t, (cloud g.f).Through z.F) :
    C.Secures fun f => ∀ ε : ℝ, 0 < ε → ∀ᶠ n in C.u,
      ∀ x ∈ z.region, x.rational ≠ noon → ∀ e,
        x.abv ((f n).coeff e) ≤ cap n (C.p.1 + cloudBill C.t) ε x := by
  by_cases h : z.face.rational = noon
  · exact C.secures_deck.mono fun _ _ _ _ =>
      Eventually.of_forall fun _ _ hx hx' => (hx' ((z.rat hx).trans h)).elim
  apply C.secures_trial ⟨finiteTest C.m z h,finite_sound C.hu z h⟩
  intro F f hf ε hε
  change (↑f : Raw μ C.u) ∈ (Dial.pin z.stud).lit _ _ _ _
    ((finiteTest C.m z h).level C.p C.t) at hf
  rw [Dial.lit_pin z.stud_pos] at hf
  filter_upwards [(mem_bound C.hu).mp (deck_bound hf) ε hε] with n hn x hx hx' e
  apply (hn x e).trans
  apply cap_le
  rw [level_finite_eq z h hx hp ht, tuck, max_eq_left (drop_nonneg C.fit hx'),
    Voice.sub_apply,Voice.smul_apply,z.stud_mem hx,mul_one]
  simp only [dropPin,Voice.sub_apply,Voice.add_apply]
  linarith only

lemma secures_finite :
    C.Secures fun f => ∀ ε : ℝ, 0 < ε → ∀ᶠ n in C.u,
      ∀ (x : PinPoint), x.rational ≠ noon → ∀ e,
        x.abv ((f n).coeff e) ≤ cap n (C.p.1 + cloudBill C.t) ε x := by
  classical
  let d := dropPin C.m C.p C.t
  obtain ⟨F,hd,hp,ht⟩ := (d.eventually_through.and
    ((C.p.1-C.m).eventually_through.and ((eventually_all_finset C.t.toFinset).mpr
      (fun g _ => (cloud g.f).eventually_through)))).exists
  let s := (d.down F).support
  refine (C.secures_deck.and (secures_all fun v : s =>
    C.secures_finite_cell ⟨F,v.val⟩ hp (fun g hg => ht g (by simpa using hg)))).mono ?_
  rintro f ⟨⟨hb,_⟩,hf⟩ ε hε
  filter_upwards [(mem_bound C.hu).mp hb ε hε,eventually_all.mpr (fun v => hf v ε hε)]
    with n hn h x hx e
  by_cases hs : x.place F ∈ s
  · exact h ⟨_,hs⟩ x rfl hx e
  apply (hn x e).trans
  apply cap_le
  have e' : d x = 0 := (hd.down x).symm.trans (Finsupp.notMem_support_iff.mp hs)
  simp only [d,dropPin,Voice.sub_apply] at e'
  rw [Voice.add_apply]
  linarith only [e']

lemma finite_lock : C.FinLock := by
  refine C.secures_finite.mono ?_
  intro f hf ε hε
  filter_upwards [hf ε hε,(eventually_goodIndex C.twistSmall).filter_mono C.hu]
    with n hn h g he x hx e
  rcases eq_or_ne g 0 with rfl|hg
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,map_zero]; exact (cap_pos ..).le
  have hM : C.M n ≠ 0 := rope_ne _ _
  have hz : cloud (f n) x ≤
      n.factorial * ((C.p.1 + cloudBill C.t) x + ε * speck x) :=
    (cloud_le (he.trans_ne (mul_ne_zero hM hg))).mpr (hn x hx)
  have hle : cloudBill C.t x ≤ cloudBill C.twistSmall x := by
    have h0 := cloudBill_nonpos hx C.t
    rw [cloudBill_apply] at h0
    rw [cloudBill_apply, cloudBill_apply,twistSmall,bill_ease]
    linarith only [mul_nonpos_of_nonneg_of_nonpos C.l.rpos.le h0]
  rw [he,cloud_mul hx hM hg,M,cloud_rope hx h,Voice.add_apply] at hz
  refine (coeff_cloud ..).trans (Real.exp_le_exp.mpr ?_)
  rw [show C.q.1 x = C.p.1 x by simp [q,widen,H_finite hx]]
  linarith only [hz,mul_le_mul_of_nonneg_left hle (fac_pos n).le]

end Case

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
