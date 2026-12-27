module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Opus

/-!
# Tangent probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS CAT Note Set
open scoped Real

variable {e : Env} {A : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}
variable {x y : ι → Cloud e A}

variable {κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
variable {P Q : Slot} [Live P] [Span e P] [Live Q] [Span e Q]

lemma audit_probe_allow (hg : Mild g) {L M : Run e}
    (u v : κ → ι) {a : κ → Op L.slot P} {b : κ → Op Q M.slot}
    (s : κ → ℝ)
    (ha : ∀ i, e.Cost (a i) (s i)) (hb : ∀ i, e.Cost (b i) (s i))
    (x : ι → Cloud e A) :
    audit (probe u v a b (grid g L M))
      (fun i => shift (-s i) (x (u i))) (fun i => shift (s i) (x (v i))) ≤
      spend g L M x := by
  unfold spend audit probe
  refine (bill_after (hg.ok.mm (tame_panel
    (fun i => (cost_plant _).tame.mm (ha i).tame)))
    (Y:=pack _ x) ((send_stack_pack _).mpr (fun i => ?_))).trans
      (bill_before hg.ok ((send_panel_pack _).mpr (fun i => ?_)))
  · exact (packed.gives (v i)).mix (hb i)
  · refine Send.mm ?_ (packed.has (u i))
    simpa using Send.batchCost (ha i) (shift (-s i) (x (u i)))

lemma audit_one :
    audit (1 : Test ι P P) x y = ∑ i, width e P * gap (x i) (y i) := by
  rw [audit,air_one,bill_one,cash,cash,← mul_sub, ← gap,width_gap_pack]


lemma audit_edit {f g : Test ι P Q} (hf : e.Tame f)
    {u v : Cloud e A} {s : ℝ} (hc : e.Cost (g-f) s)
    (hx : ∀ i, x i ≤ u) (hy : ∀ i, v ≤ y i)
    (hv : shift s u ≤ v) :
    audit g x y = audit f x y := by
  apply audit_same hf
  refine ((Send.batchCost hc u).weaken (batch_mono hv)).mono ?_ ?_
  · rw [← pack_const]
    exact pack_mono hx
  · rw [← pack_const]
    exact pack_mono hy

def Around (o : Cloud e A) (r : ℝ) (x : Cloud e A) :=
  x ∈ Icc (shift (-r) o) (shift r o)

lemma Around.le {o x y : Cloud e A} {r : ℝ} (hx : Around o r x) (hy : Around o r y) :
    x ≤ shift (2*r) y := by
  have h := shift_mono (le_refl (2*r)) hy.1
  rw [shift_shift, show 2*r + -r = r by ring] at h
  exact hx.2.trans h

lemma Around.mix {o x : Cloud e A} {r t : ℝ}
    (hx : Around o r x) (ht : t ∈ Icc (0:ℝ) 1) :
    Around o (t*r) (CAT.mix t o x) := by
  constructor
  · simpa [mix_shift_right ht] using mix_mono t (le_refl o) hx.1
  · simpa [mix_shift_right ht] using mix_mono t (le_refl o) hx.2


lemma Around.gap_le {o x y : Cloud e A} {r : ℝ} (hr : 0 ≤ r)
    (hx : Around o r x) (hy : Around o r y) : gap x y ≤ 2*r := by
  rw [gap, sub_le_iff_le_add']
  have h := vol_mono (sup_le (hx.le hy) (le_shift_self (by positivity) y))
  simpa [vol_shift] using h

variable {o : Cloud e A} {r t : ℝ}

lemma audit_tangent {f : Test ι P P} {w : ℝ} (hw : 0 ≤ w)
    (he : e.Cost (f-1) (-w))
    (hx : ∀ i, Around o r (x i)) (hy : ∀ i, Around o r (y i))
    (ht : t ∈ Icc (0:ℝ) 1) (htw : 2*(t*r) ≤ w)
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (∑ i, width e P * gap (mix t o (x i)) (shift (2*t*s i) (mix t o (y i)))) ≤
      t * audit f (fun i => shift (-s i) (x i)) (fun i => shift (s i) (y i)) := by
  have hf : e.Cost f 0 := by
    simpa using (he.mono (neg_nonpos.mpr hw)).add (.one (A:=tag ι * P))
  let a i := shift (-s i) (x i)
  let b i := shift (s i) (y i)
  have cv := audit_convex hf.tame (fun _ => o) (fun _ => o) a b ht
  rw [audit_const hf, mul_zero, zero_add] at cv

  have ax i : mix t o (a i) ≤ shift (t*r) o :=
    (mix_mono t (le_refl o) (show a i ≤ x i from
      shift_le_iff.mpr (by rw [neg_neg]; exact le_shift_self (hs i) _))).trans
        ((hx i).mix ht).2
  have by' i : shift (-(t*r)) o ≤ mix t o (b i) :=
    ((hy i).mix ht).1.trans (mix_mono t le_rfl (le_shift_self (hs i) _))
  rw [audit_edit .one he ax by' (by rw [shift_shift]; exact shift_mono (by linarith) le_rfl),
    audit_one] at cv
  refine le_of_eq_of_le (Finset.sum_congr rfl (fun i _ => ?_)) cv
  unfold a b
  rw [mix_shift_right ht,mix_shift_right ht]
  nth_rw 1 [← gap_shift_shift (t*(-s i))]
  rw [shift_shift,show t * -s i + 2*t*s i = t*s i by ring]


namespace Bins

/-- n+1 frequency bins. We skip the first, to probe off the lowest modes. -/
def run (n : ℕ) (L : Run e) : Run e :=
  .bySize (fun k => (n+1) * L k) (fun _ => Nat.mul_pos (Nat.succ_pos _) (L.pos _))
    (mul_pos (show 0 < (n:ℝ)+1 by positivity) L.wp) (by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_left_comm _ ((n:ℝ)+1)]
      exact L.limit.const_mul _)

variable {L : Run e} {n k : ℕ}

/-- Bin coordinate, skipping the first. -/
def pick (j : Fin n) (l : Fin (L k)) : Fin (run n L k) :=
  finProdFinEquiv (j.succ,l)

lemma pick_val (j : Fin n) (l : Fin (L k)) :
    (pick j l).val = l.val + L k * (j.val + 1) := rfl

lemma pick_lower (j : Fin n) (l : Fin (L k)) : L k ≤ (pick j l).val := by
  rw [pick_val,Nat.mul_add,Nat.mul_one]
  omega

lemma pick_upper (j : Fin n) (l : Fin (L k)) : (pick j l).val ≤ (j.val + 2) * L k := by
  rw [pick_val, Nat.mul_comm (_+2), show j.val + 2 = (j.val+1)+1 from rfl,
    Nat.mul_add _ (_+1), Nat.mul_one]
  omega

lemma pick_eq (j j' : Fin n) (l l' : Fin (L k)) :
    pick j l = pick j' l' ↔ j = j' ∧ l = l' := by
  unfold pick
  exact finProdFinEquiv.injective.eq_iff.trans (by simp)


lemma probe_bins (hg : Mild g) {src tgt : κ → ι} {c : ℝ} (hc : 0 ≤ c)
    (hp : Pairs g src tgt c) (hx : ∀ i, Around o r (x i))
    (L : Run e) (ht : t ∈ Icc (0:ℝ) 1) (htw : 2*(t*r) ≤ L.w)
    (hn : 0 < n) :
    L.w * ∑ i, meter n (2*t*c*L.w) (mix t o (x (src i))) (mix t o (x (tgt i))) ≤
      t * spend g (run n L).double (run n L).double x := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let N := run n L
  obtain ⟨C,hp⟩ := hp
  choose a b ha hb he using fun k => hp (N k)
  let u (j : κ × Fin n) := src j.1
  let v (j : κ × Fin n) := tgt j.1
  let inp (j : κ × Fin n) : Op N.double.slot L.slot :=
    fun k => Matrix.of (fun l i => b k j.1 (pick j.2 i) l)
  let outp (j : κ × Fin n) : Op L.slot N.double.slot :=
    fun k => Matrix.of (fun i l => a k j.1 (pick j.2 i) l)
  let f := probe u v inp outp (grid g N.double N.double)
  let s (j : κ × Fin n) := (c * ((j.2.val : ℝ) + 2)) * L.w

  have wp := L.wp
  have hs (j) : 0 ≤ s j := by unfold s; positivity
  have scale k (j : Fin n) (l : Fin (L k)) :
      C * Real.exp (c * (pick j l).val) ≤
        |C| * Real.exp (c * ((j.val:ℝ)+2) * L k) := by
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (by positivity) (abs_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pick_upper j l) hc
  have cin (j) : e.Cost (inp j) (s j) :=
    cost_entries ((L.pays_growth _).pref (abs_nonneg C)) (.of_forall
      (fun k l i => (hb k j.1 (pick j.2 i) l).trans (scale ..)))
  have cout (j) : e.Cost (outp j) (s j) :=
    cost_entries ((L.pays_growth _).pref (abs_nonneg C)) (.of_forall
      (fun k i l => (ha k j.1 (pick j.2 i) l).trans (scale ..)))
  have err : e.Cost (f-1) (-L.w) := by
    have pay := (L.pays_growth (-1)).pref (abs_nonneg C)
    simp only [neg_one_mul] at pay
    refine cost_entries pay (.of_forall ?_)
    rintro k ⟨⟨i,r⟩,l⟩ ⟨⟨j,s⟩,m⟩
    unfold f
    rw [Mat.sub_apply, Matrix.sub_apply, grid_probe,
      Mat.one_apply, @Matrix.one_apply]
    have h := he k i (pick r l) j (pick s m)
    simp -index only [pick_eq, ← and_assoc] at h
    simp only [Prod.mk.injEq]
    refine h.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (by positivity) (abs_nonneg _))
    exact neg_le_neg (by exact_mod_cast pick_lower s m)

  refine le_of_eq_of_le ?_ ((audit_tangent wp.le err (fun i => hx (u i))
    (fun i => hx (v i)) ht htw hs).trans (mul_le_mul_of_nonneg_left
      (audit_probe_allow hg u v s cin cout x) ht.1))
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [meter, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show ((j.val : ℝ)+2) * (2*t*c*L.w) = 2*t*s (i,j) by unfold s; dsimp; ring]

end Bins


variable [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
variable {c : ℝ} {src tgt : κ → ι}

lemma area_tangent (score : Score)
    (hp : ∃ g, Portable H g ∧ Pairs g src tgt c)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hx : ∀ i, Around o r (x i))
    {w : ℝ} (hw : 0 < w) (ht : t ∈ Ioc (0:ℝ) 1) (htw : 2*(t*r) ≤ w) :
    (∑ i, area (mix t o (x (src i))) (mix t o (x (tgt i)))) ≤
      t^2 * (4*c*energy H x + Fintype.card κ * (16*c*r*w)) := by
  obtain ⟨g,hg,hp⟩ := hp
  let p i := mix t o (x (src i))
  let q i := mix t o (x (tgt i))
  have tp := ht.1
  have hi := Ioc_subset_Icc_self ht
  let d := 2*t*c*w
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*(t*r)/d))
  rw [max_lt_iff, div_lt_iff₀ hd] at hn
  have hpair := Bins.probe_bins (mild_portable hg) hc.le hp hx (atWidth e hw) hi
    (by simpa) (show 0 < n by exact_mod_cast hn.1)
  rw [atWidth_w] at hpair
  have h : w * ∑ i, meter n d (p i) (q i) ≤ t * energy H x :=
    hpair.trans (mul_le_mul_of_nonneg_left (energy_upper score H x g hg ..) tp.le)

  have hi (i) : area (p i) (q i) ≤ 8*d*t*r + (2*d) * meter n d (p i) (q i) := by
    have a : Around o (t*r) (p i) := (hx _).mix hi
    have b : Around o (t*r) (q i) := (hx _).mix hi
    refine (meter_upper_area hd n _ _ ((a.le b).trans (shift_mono hn.2.le le_rfl))).trans ?_
    linear_combination 4*d * Around.gap_le (by positivity) a b
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  unfold d at *
  linear_combination 4*t*c * h


lemma tangent_around (score : Score) (hc : 0 < c)
    (hp : ∃ g, Portable H g ∧ Pairs g src tgt c)
    (hq : ∃ g, Portable H g ∧ Pairs g tgt src c)
    (hr : 0 ≤ r) (hx : ∀ i, Around o r (x i)) :
    (∑ i, tx o (x (src i)) (x (tgt i)) ^ 2) ≤ 8*c*energy H x := by
  have lim : Tendsto
      (fun t => 2 * (4*c*energy H x + Fintype.card κ * (16*c*r*(2*t*(r+1)))))
      (𝓝[>] (0:ℝ)) (𝓝 (8*c*energy H x)) := by
    have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    convert ((((((ht.const_mul 2).mul_const (r+1)).const_mul (16*c*r)).const_mul
      (Fintype.card κ : ℝ)).const_add (4*c*energy H x)).const_mul 2) using 2
    ring
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  have tp := ht.1
  have hw : 0 < 2*t*(r+1) := by positivity
  have tw : 2*(t*r) ≤ 2*t*(r+1) := by linarith
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos tp), two_mul (_ + _), mul_add]
  refine le_trans ?_ (add_le_add (area_tangent score hp hc hr hx hw ht tw)
    (area_tangent score hq hc hr hx hw ht tw))

  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [(near _ _).area_sum,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (tx_nonneg ..) tp.le)
    (tx_mul_le (Ioc_subset_Icc_self ht) ..) _

lemma tangent (score : Score) (hc : 0 < c)
    (hp : ∃ g, Portable H g ∧ Pairs g src tgt c)
    (hq : ∃ g, Portable H g ∧ Pairs g tgt src c)
    (x : ι → Cloud e A) (o : Cloud e A) :
    (∑ i, tx o (x (src i)) (x (tgt i)) ^ 2) ≤ 8*c*energy H x := by
  let z r i := crop o r (x i)
  have h (i) : Tendsto (fun r => z r i) atTop (𝓝 (x i)) := (near _ _).tendsto_crop
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ (fun i _ => ((h (src i)).catTx (h (tgt i)) o).pow 2))
    ((((continuous_energy score H).tendsto x).comp
      (tendsto_pi_nhds.mpr h)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  exact tangent_around score hc hp hq hr (x:=z r) (fun i => crop_bounds _ _ hr)


lemma twins (score : Score) :
    ∃ R : ℝ, 4 ≤ R ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {S : Type} [Finite S] [Nonempty S]
      (H : Config X (S ⊕ S)) (r : ℝ), Twins R r H →
    ∀ {e : Env} {A : Slot} [Live A] (x : S ⊕ S → Cloud e A) (o : Cloud e A),
      (∑ᶠ i, (tx o (x (.inl i)) (x (.inr i)))^2) ≤
        C * (1 - Real.log r) * opus.j H x := by
  obtain ⟨R,hR,C,hC,h⟩ := score.pairs
  refine ⟨R,hR,8*C/(2*π), by positivity, ?_⟩
  intro X _ _ _ _ _ S _ _ H r ht e A _ x o
  let := Fintype.ofFinite S
  obtain ⟨a,b⟩ := h H r ht
  have rp : 0 < 1 - Real.log r := by
    linarith [Real.log_nonpos ht.1.le (ht.2.1.trans (by norm_num))]
  rw [finsum_eq_sum_of_fintype]
  refine (tangent score (mul_pos hC rp) a b x o).trans_eq ?_
  change _ = _ * (2 * π * energy H x)
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
