module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.WireSys.Joints

/-! Loss and recovery. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open scoped Ac
open Filter WireSys ArithmeticIntersections Arith

variable {R : Arith} {I G : Type}
variable (v : I → R.Place)

section
variable [R.NeutralTensor] {X : R.N} {x : R.wires.pred X}

lemma Economy.mono {ε δ c d} (h : Economy x ε c) (he : ε ≤ δ) (hc : c ≤ d) :
    Economy x δ d := by
  obtain ⟨y,hy,h1,h2⟩ := h
  exact ⟨_,hy,h1.trans he,h2.trans hc⟩

lemma eventually_economy [R.IsDense] (x : R.wires.pred X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in atTop, Economy x ε d := by
  obtain ⟨y,hy,h⟩ := (R.ofN X).dense.exists_dist_lt x he
  filter_upwards [eventually_ge_atTop _] with d hd using ⟨_,hy,h.le,hd⟩

end

variable {v} (hv : Pairwise fun i j => (v i).Coprime (v j))
variable [R.Compatible] [R.IsDense] [R.Excess] [DeviationAPI] [SpCylAPI]
variable [R.wires.Independent] [∀ i, (v i).canSpec.Good]
variable {X : R.N} {S : WireSys R.N} {u : S.Emb R.wires}
variable {l : Filter G} {amp : G → ℝ} (ha : Tendsto amp l atTop)
variable {r : G → S.Emb S} {t : Request G I}
include hv ha


lemma Serves.loss {e w C : ℝ} {k}
    (h : Serves v u l amp r t e w k)
    (he : 0 < e) (heu : e ≤ 1) (hw : 0 < w) (hc : C ≤ e^2 * w)
    (hX : S.mass X = 1)
    {x : G → S.pred X}
    (hx : Repays v u l amp t (e^2) C x) :
    ∀ᶠ a in l,
      gap (S.bin k.slot (x ∘ k.b)) (S.pylon (r a k.focus) (x a))
        ≤ 13 * e * S.mass k.W := by
  let K := S.bin k.slot (x ∘ k.b)
  have hW := h.gain
  have hW' : 0 < S.mass k.W * e^2 := by positivity
  filter_upwards [
    ((ha.const_mul_atTop hw).const_mul_atTop hW').eventually (eventually_economy (u K) hW'),
    hx k.b h.low,
    h.paid,
    ha.eventually (eventually_gt_atTop 0)] with a hec hrep paid hpos
  obtain ⟨⟨hrat,hd⟩,d,ok,ge,local_⟩ := paid
  have ca : C * amp a ≤ e^2 * (w * amp a) := by rw [← mul_assoc]; gcongr
  let P := r a k.focus
  have pyl (p) (x : S.pred X) :
      u (S.pylon p x) = R.wires.pylon (u (X := k.A) p) (u x) := by simp [pylon]
  have mass : R.wires.mass k.A - Ranked.rk (u P) = S.mass k.W := by
    rw [← u.mass_eq, u.rk_app]
    exact (h.needle a).mass.symm

  rw [← u.gap_app, pyl]
  refine skip k.A X hv (fun i => (v i).canSpec) d.entries (fun _ => 0) d.width
    he heu (mul_pos hw hpos) hW (by rwa [← u.mass_eq]) ge hrat mass hd _ hec _
    (hrep.1.mono le_rfl ca) ?_
  have owing_le : owing v u d (x ∘ k.b) (x a) ≤ 2 * e^2 * total v d := by
    have py : w * amp a ≤ total v d :=
      (le_mul_of_one_le_left (mul_pos hw hpos).le (by linarith)).trans ge
    refine (hrep.2 d ok).trans ?_
    rw [two_mul, add_mul]
    exact add_le_add le_rfl (ca.trans (mul_le_mul_of_nonneg_left py (sq_nonneg _)))
  apply le_trans _ (mul_le_mul_of_nonneg_left owing_le hW.le)
  rw [owing, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mass]
  refine gap_le_slot _ _ _ _ _ _ _ _ _ _ ?_ (local_ i hi)
  rw [← pyl, Emb.app_le_app]
  exact Finset.inf_le (Finset.mem_univ _)

lemma dial_of_repayment {J : Type} [DecidableEq J]
    {x y : (J → G) → S.pred X}
    (hX : S.mass X = 1) (hry : ∀ s, Ranked.rk (x s) + Ranked.rk (y s) = 1)
    (h : ∀ (j : J) (δ : ℝ), 0 < δ → ∃ t C, Servable v u l amp r t ∧
        ∀ s, Repays v u l amp t δ C (fun a => x (Function.update s j a)) ∧
             Repays v u l amp t δ C (fun a => y (Function.update s j a))) :
    Dial l r x := by
  have := u.independent
  intro j ε hε
  let e := min (ε / 58) (1/10)
  have he : 0 < e := by unfold e; positivity
  have heu : e ≤ 1/10 := min_le_right ..
  have hee : e ≤ 1 := by linarith
  obtain ⟨t,C,hserve,hrep⟩ := h j (e^2) (by positivity)
  obtain ⟨w,⟨k,hk⟩,hw,hc⟩ := ((hserve e he heu).and_eventually
    ((eventually_gt_atTop 0).and
     ((tendsto_id.const_mul_atTop (by positivity : 0 < e^2)).eventually
       (eventually_ge_atTop C)))).exists
  refine ⟨_,_,k.q,k.n,k.b,k.slot,k.focus,hk.gain,fun s => ?_⟩
  let X' := fun a => x (Function.update s j a)
  let Y' := fun a => y (Function.update s j a)

  filter_upwards [
    hk.slices.rdist_pick hk.pos he heu hX _ (X' ∘ k.b) (Y' ∘ k.b) hk.used
      (fun _ => hry _) k.q hk.needle,
    hk.loss hv ha he hee hw hc hX (hrep s).1,
    hk.loss hv ha he hee hw hc hX (hrep s).2
  ] with a hbound hX hY
  refine (hbound (X' a) (Y' a) (hry _)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hX hY)
    (by norm_num)) le_rfl).trans ?_
  have : 58*e ≤ ε := by linarith [show e ≤ ε/58 from min_le_left ..]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right this hk.gain.le)
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
