module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Matching

/-!
# Stabilized matching of samples

Pad the two samples with interval letters to equalize cardinalities,
then apply the entropic matching lemma to match the padded samples
with simultaneous control of three discrepancies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Sample

open _root_.NumberField Function _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F] {V : ALab finiteKit}

def amount (s : Sample F V) : ℝ := Nat.card s.A

lemma amount_pos (s : Sample F V) : 0 < s.amount := Nat.cast_pos.mpr Nat.card_pos

def point (s : Sample F V) (a : s.A) : 𝓞 F × V := (s.y a, s.hash a)

/-- Hypotheses for matching at cost O(1+|log K|). -/
structure Few (s t : Sample F V) (K : ℝ) : Prop where
  left : Injective s.point
  right : Injective t.point
  small : ((Set.range fun p : s.A × t.A => s.point p.1 - t.point p.2).ncard : ℝ) ≤
    K * min s.amount t.amount

def common (s t : Sample F V) : ℝ :=
  {p : s.A × t.A | s.point p.1 = t.point p.2}.ncard

lemma Match.mono {s t : Sample F V} {ε ε' : ℝ} (h : s.Match t ε) (he : ε ≤ ε') :
    s.Match t ε' := by
  obtain ⟨A,B,e,i,j,hy,hh,hp⟩ := h
  exact ⟨A,B,e,i,j,hy.trans he,hh.trans he,hp.trans he⟩

open FinLaw in
private lemma ent_le {A C D : Type} [Finite A] [Nonempty A] (f : A → C) (g : C → D) :
    ent (fun i => g (f i)) ≤ ent f := by
  simp only [ent, entropy, shannon, expect_map]
  refine (unif A).expect_mono (fun x hx => neg_le_neg (Real.log_le_log
    (((unif A).map f).pos (((unif A).mem_support_map _ _).mpr ⟨_,hx,rfl⟩)) ?_))
  rw [map_apply, map_apply, prob_unif, prob_unif]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact Nat.card_mono (Set.toFinite _) (fun _ h => congrArg g h)

private abbrev pad (s : Sample F V) : Lab finiteKit :=
  have : NeZero (Nat.card s.A) := ⟨Nat.card_pos.ne'⟩
  Lab.ofFinite (Fin (Nat.card s.A))

private def pn (s : Sample F V) : s.pad ↪ ℤ :=
  ⟨fun i => i.val, fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)⟩

private def triple (s t : Sample F V) (x : s.A × t.pad) :=
  (s.point x.1, t.pn x.2)

private lemma triple_injective {s : Sample F V} (hs : Injective s.point) (t) :
    Injective (triple s t) :=
  fun _ _ h => Prod.ext (hs (congrArg Prod.fst h)) ((t.pn).injective (congrArg Prod.snd h))

variable {s t : Sample F V} {K : ℝ}

private lemma pad_card (s : Sample F V) : Nat.card s.pad = Nat.card s.A := Nat.card_fin _

private lemma few_triple (hK : 0 < K) (h : s.Few t K) :
    ((Set.range fun p : (s.A × t.pad) × (t.A × s.pad) =>
      s.triple t p.1 - t.triple s p.2).ncard : ℝ) ≤
    2 * K * Nat.card (s.A × t.pad) := by
  let D := Set.range fun p : s.A × t.A => s.point p.1 - t.point p.2
  let I := Finset.Ico (-(Nat.card s.A : ℤ)) (Nat.card t.A)
  have hI : I.card = Nat.card t.A + Nat.card s.A := by simp [I]; omega
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard (t := D ×ˢ (I : Set ℤ)) ?_
    ((Set.finite_range _).prod I.finite_toSet))).trans ?_
  · rintro _ ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,rfl⟩
    refine ⟨⟨(a,b),rfl⟩, Finset.mem_Ico.mpr ?_⟩
    change -(Nat.card s.A : ℤ) ≤ i.val - j.val ∧ (i.val : ℤ) - j.val < Nat.card t.A
    have hi : i.val < Nat.card t.A := i.isLt
    have hj : j.val < Nat.card s.A := j.isLt
    omega
  · rw [Set.ncard_prod, Set.ncard_coe_finset, hI, Nat.card_prod, pad_card]
    push_cast
    change _ * (t.amount + s.amount) ≤ 2 * K * (s.amount * t.amount)
    rw [mul_add]
    have le (c) (hc : min s.amount t.amount ≤ c) (d) (hd : 0 < d) :
        (D.ncard : ℝ) * d ≤ K * c * d :=
      mul_le_mul_of_nonneg_right
        (h.small.trans (mul_le_mul_of_nonneg_left hc hK.le)) hd.le
    linarith [le _ (min_le_left ..) _ t.amount_pos, le _ (min_le_right ..) _ s.amount_pos]

private lemma common_triple (s t : Sample F V) :
    common s t / max s.amount t.amount ≤
    ({p : (s.A × t.pad) × (t.A × s.pad) | s.triple t p.1 = t.triple s p.2}.ncard : ℝ) /
      Nat.card (s.A × t.pad) := by
  have hs := s.amount_pos
  have ht := t.amount_pos
  rw [← mul_div_mul_right (common s t) _ (ne_of_gt (lt_min hs ht)), max_mul_min,
    Nat.card_prod, pad_card, Nat.cast_mul]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hs ht).le
  let d := min (Nat.card s.A) (Nat.card t.A)
  let P := {p : s.A × t.A | s.point p.1 = t.point p.2}
  have eq : common s t * min s.amount t.amount =
      ((P ×ˢ (Set.univ : Set (Fin d))).ncard : ℝ) := by
    simp [d, common, P, amount]
  rw [eq]
  refine Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn
    (fun x => ((x.1.1, Fin.castLE (min_le_right ..) x.2), (x.1.2, Fin.castLE (min_le_left ..) x.2)))
    (fun x hx => Prod.ext hx.1 rfl) ?_)
  rintro ⟨⟨a,b⟩,i⟩ - ⟨⟨c,d'⟩,j⟩ - e
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨⟨e.1.1,e.2.1⟩, Fin.ext (congrArg (@Fin.val (Nat.card t.A)) e.1.2)⟩

private lemma match_bound (hK : 0 < K) (h : s.Few t K) :
    ∃ p ∈ Set.Icc (0:ℝ) 1,
      p ≤ 1 - common s t / max s.amount t.amount ∧ s.Match t (Matching.bound (2*K) p) := by
  obtain ⟨hp,e,he⟩ := Matching.match_sets (triple_injective h.left t)
    (triple_injective h.right s) (by rw [Nat.card_prod, Nat.card_prod, pad_card, pad_card, mul_comm])
    (by positivity : 0 < 2 * K) (few_triple hK h)
  let f i := s.triple t i - t.triple s (e i)
  refine ⟨_,hp,sub_le_sub_left (common_triple s t) _,t.pad,s.pad,e,t.pn,s.pn,?_,?_,?_⟩
  · exact (ent_le f (fun x => x.1.1)).trans he
  · exact (ent_le f (fun x => x.1.2)).trans he
  · exact (ent_le f (fun x => x.2)).trans he

/-- A cost for stabilized matching. -/
def fee (K : ℝ) : ℝ := 4 + |Real.log (2*K)|

lemma match_fee (hK : 0 < K) (h : s.Few t K) : s.Match t (fee K) := by
  obtain ⟨p,hp,-,hm⟩ := match_bound hK h
  exact hm.mono (Matching.bound_le hp.1 hp.2)

/-- Matching with small discrepancy entropy when most letters can be
matched exactly. -/
lemma match_close (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : Sample F V, s.Few t K →
      (1 - δ) * max s.amount t.amount ≤ common s t → s.Match t ε := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (((Matching.continuous_bound (2*K)).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hε : Matching.bound (2*K) 0 < ε)))
  refine ⟨r/2,by positivity,fun s t hf hc => ?_⟩
  obtain ⟨p,hp,hb,hm⟩ := match_bound hK hf
  have := (le_div_iff₀ (s.amount_pos.trans_le (le_max_left _ _))).mpr hc
  exact hm.mono (le_of_lt (h (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]; linarith)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Sample
