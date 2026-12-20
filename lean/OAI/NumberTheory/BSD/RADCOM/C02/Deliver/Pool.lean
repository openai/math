module
public import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Mark
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Raw

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}
         {τ : Type} {D : Decor τ}

open Session
variable {G : Gala c}

lemma positive_bounded {I : Type*} {f : I → ℝ} (h : Mean.Bounded f) :
    Mean.Bounded (fun i => (f i)⁺) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun i => by
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact max_le (le_trans (le_abs_self _) (hb i)) (le_trans (abs_nonneg _) (hb i))⟩

section
variable [Fintype (Tape.Local F A)]

lemma pool_mul (b : ℝ) (z : ∀ v, c.Sample v → ℝ) :
    c.pool (fun v d => b * z v d) = b * c.pool z := by
  unfold Camp.pool
  simp only [Mean.const_mul]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

variable [TradeAPI]

lemma Compiles.pooled {R : Trial M} {a : ℝ} {xs : Run F A D} {b b' : ℝ}
    (h : Compiles G R xs.many b) (hA : A.Nonempty) (hu : 0 < R.u) (hb : b ≤ b')
    (z : Bool → ∀ v, c.Sample v → ℝ) (hz : ∀ l v, Mean.Bounded (z l v))
    (hs : ∀ l v d, Settles a (xs l v) (R.room l) R.n d (z l v d))
    (v : Tape.Local F A) :
    (c.table.mean (.fin v.val)).avg (fun d => (z true v d - (c.pool (z false) + b'))⁺) = 0 := by
  apply le_antisymm _ (Mean.ge_const _
    (positive_bounded ((hz ..).sub (.const _))) (fun _ => posPart_nonneg _))
  obtain ⟨x,hx,hview⟩ := h
  have ht := (close_trade R a hx).mono (fun _ _ e => e)
    (mul_le_mul_of_nonneg_left hb R.nominal_pos.le)
  have h := TradeAPI.sound hA R.scale_pos hu ht (fun l v d => R.nominal * z l v d)
    (fun l v => (hz l v).const_mul _) (fun l v d => by
      rw [(hview l v).some.cost_close G (hs l v d), R.meterUnit_eq, mul_assoc]
      rfl) v
  apply (mul_le_mul_iff_right₀ R.nominal_pos).mp
  rw [mul_zero, ← Mean.const_mul]
  simp only [posPart_def, mul_max_of_nonneg _ _ R.nominal_pos.le, mul_zero, mul_sub, mul_add]
  rwa [pool_mul] at h

end

section Inner
variable {v : Tape.Local F A} {a : ℝ} {xs : List (Ticket D (K v) Coord)} {i : ℕ}

def settle (a : ℝ) (xs : List (Ticket D (K v) Coord)) (i n : ℕ) (d : c.Sample v) : ℝ :=
  limUnder (both d).toFilter (response a xs i n)

lemma from_ui {P : Coord → Prop} (h : ∀ᶠ q in ui, P q) :
    ∀ᶠ n in Tape.limFilter, ∀ d : c.Sample v, ∀ᶠ p in (both d).toFilter, P (p.coord n) := by
  refine (eventually_ui.mp h).mono fun n hn d => (eventually_both ..).mpr ?_
  rw [← d.fst] at hn
  exact hn

abbrev Regular (M : Tape.WeightPlan) (i : ℕ) (a : ℝ) (xs : List (Ticket D (K v) Coord)) :=
  Ticket.Regular (world F M A i v).setup a xs

lemma inner_bound (c : Camp F M A) (h : Regular M i a xs) :
    ∃ b : ℝ, ∀ᶠ n in Tape.limFilter, ∀ d : c.Sample v, ∀ᶠ p in (both d).toFilter,
      |response a xs i n p| ≤ b := by
  obtain ⟨b,hb⟩ := h.bounded
  exact ⟨b,(from_ui hb).mono fun n hn d => (hn d).mono fun _ hp => hp _⟩

lemma inner_settles [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] (c : Camp F M A) (h : Regular M i a xs) :
    ∀ᶠ n in Tape.limFilter, ∀ d : c.Sample v, Settles a xs i n d (settle a xs i n d) := by
  obtain ⟨b,hb⟩ := inner_bound c h
  filter_upwards [hb,from_ui (c := c) (v := v) h.live] with n hbound hlive
  have : ∀ t, (tariff v.val.1 M i n t).Full := fun _ => ⟨fun h => False.elim h⟩
  exact fun d => ⟨(hlive d).mono (fun _ hp => (D.quote_ne_bot ..).mpr hp),
    TPM.lim_abs _ (hbound d)⟩

lemma controlled (c : Camp F M A) (h : Regular M i a xs) :
    TPM.Controlled Tape.U (fun j : (Σ _ : ℕ, c.Sample v) => settle a xs i j.1 j.2) := by
  obtain ⟨b,hb⟩ := inner_bound c h
  exact ⟨b,hb.mono fun _ hn d => le_of_tendsto (TPM.lim_abs _ (hn d)).abs (hn d)⟩

lemma spec_both (i : ℕ) (j : c.Watch v) :
    (c.spec i v j).u.toFilter =
      j.f.toFilter.bind (fun p => (both p.2).toFilter.map (pair · i p.1)) :=
  Filter.ext fun _ => Iff.rfl

lemma outer_settles [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] (h : Regular M i a xs) (j : c.Watch v) :
    Tendsto (fun p => settle a xs i p.1 p.2) j.f.toFilter
      (𝓝 (Ticket.phi a xs (c.spec i v j))) := by
  have hg := (controlled c h).tendsto j
  suffices Ticket.phi a xs (c.spec i v j) = _ from this.symm ▸ hg
  refine tendsto_nhds_unique (h.tendsto _) ?_
  rw [spec_both]
  refine limit_two hg ((j.tendsto_u.eventually (inner_settles c h)).mono fun p hp => ?_)
  exact tendsto_map'_iff.mpr (hp p.2).tendsto

lemma outer_mean [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] (c : Camp F M A) (h : Regular M i a xs) :
    Tendsto (fun n => (c.table.mean (.fin v.val)).avg (settle a xs i n)) Tape.limFilter
      (𝓝 ((c.rhythm.mean i v).avg (fun j => Ticket.phi a xs (c.spec i v j)))) := by
  have hg := c.disintegration i v _ (controlled c h)
  have he := funext fun j : c.rhythm.Sample i v => (outer_settles h j).limUnder_eq
  rw [he] at hg
  exact hg

end Inner

variable [Fintype (Tape.Local F A)] [OAI.NumberTheory.HeckeWeil.T.ScoreAPI]
  {xs : Run F A D} {a : ℝ} {i : ℕ}

/-- Short-side averaged comparison cost. -/
def target (c : Camp F M A) (xs : Run F A D) (a : ℝ) (i : ℕ) :=
  (∑ v, Tape.localWeight F A v *
    (c.rhythm.mean i v).avg (fun j => Ticket.phi a (xs false v) (c.spec i v j))) / c.rhythm.mass

lemma to_target (c : Camp F M A) (h : ∀ v, Regular M i a (xs false v)) :
    Tendsto (fun n => c.pool (fun v => settle a (xs false v) i n)) Tape.limFilter
      (𝓝 (target c xs a i)) :=
  (tendsto_finsetSum _ (fun v _ => (outer_mean c (h v)).const_mul _)).div_const _

theorem compare [TradeAPI] (hA : A.Nonempty) {g : ℕ → Grid} {fee : ℝ}
    (h : Fund G g i xs.many fee)
    (hr : ∀ l v, Regular M (hop i l) a (xs l v))
    (v : Tape.Local F A) (j : c.Watch v) :
    Ticket.phi a (xs true v) (c.spec (i+1) v j) ≤ target c xs a i + fee := by
  let z (n : ℕ) (l : Bool) (w : Tape.Local F A) :=
    settle (c := c) a (xs l w) (hop i l) n
  have hb : ∀ᶠ n in Tape.limFilter, ∀ l w, Mean.Bounded (z n l w) :=
    eventually_all.mpr fun l => eventually_all.mpr fun w =>
      (controlled c (hr l w)).bounded
  have hs : ∀ᶠ n in Tape.limFilter, ∀ l w d,
      Settles a (xs l w) (hop i l) n d (z n l w d) :=
    eventually_all.mpr fun l => eventually_all.mpr fun w =>
      inner_settles c (hr l w)

  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_assoc, ← sub_nonpos, ← posPart_eq_zero]
  refine tendsto_nhds_unique
    (((outer_settles (hr true v) j).sub
      (((to_target c (hr false)).comp j.tendsto_u).add_const (fee + ε))).max (tendsto_const_nhds (x := 0))) ?_
  let obs (p : Σ _ : ℕ, c.Sample v) := (z p.1 true v p.2 - (c.pool (z p.1 false) + (fee + ε)))⁺
  refine j.tendsto_zero (g := obs)
    (hb.mono fun n hn => positive_bounded ((hn true v).sub (.const (c.pool (z n false) + (fee + ε)))))
    (.of_forall fun _ _ => posPart_nonneg _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hb, hs, h.finish hε] with n hb hs hn
  obtain ⟨u,hu,ι,b,hle,compiles⟩ := hn
  exact (Compiles.pooled compiles hA hu hle (z n) hb hs v).symm

end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
