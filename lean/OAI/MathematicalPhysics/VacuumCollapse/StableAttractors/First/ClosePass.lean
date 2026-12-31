module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseInlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseXS
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Residual passing rules

In [V] D0 the statistical argument is phrased in packet estimates.
These are sufficient by the `direct`, `lift`, `of_dyPass` rules here;
`Pass` and `PassCap` instead use only the prices actually needed by
the deterministic argument (see `Close.Inlet`). The algebra of
power-gain prices is a direct specialization of that in `Close.Cone`.
In particular it is additive even over subpower-many terms, so we
can pass packets by decomposition: cut off above their band (tail
negligible), then sum over dyadics.

At frequency exponent i, all criteria pay the basic Sobolev cost plus
the high-frequency surcharge (m+1) * max (i-1) 0; in `lift` this is
also enough to pay for the dyadic slice norms of the lift. We state
them at nonnegative frequency exponents (for negative ones the
packet would itself be negligible).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

-- begin internal

open Close
open scoped FastGear
open DSS (level)

section
variable [Run]

private lemma freq_info : N.Mag 1 freq ∧ Ev (0 < freq) ∧ Ev (1 ≤ freq) :=
  ⟨N.val_mag, Ev.all freq_pos, Ev.all one_lt_freq.le⟩

/-! ## From packet prices to Picard costs -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {f : ℋ (X 4 → E)} {a b e : ℝ}

private lemma Cost.hh (hf : Cost a b .slab e f) {t : ℝ} (ht : a = b ∨ 0 ≤ t) :
    H t f (powN (e + t*b)) := by
  have h := (hf.band_mono (min_le_left a b) le_rfl).sob t
  rw [max_eq_right (by price)] at h
  exact ⟨hf.packet.zero.and (hf.packet.has t), h.dom⟩

private lemma Cost.ff (hf : Cost a b .slab e f)
    {j h : ℝ} (hj : 100 ≤ j) (hh : a = b ∨ 0 ≤ 0.505 + h) :
    F j h f (powN (e + (0.505+h)*b + j * max (b-1) 0)) := by
  have p : e+(j+h)*b ≤ e + (0.505+h)*b + j * max (b-1) 0 + (j-0.505) := by price only [hj]
  exact ⟨(hf.hh hh).mono (powN_dom (by price only [hj])),
    (hf.hh (by price)).mono (by dominance! only [freq_info, p])⟩

private lemma Packet.off_band (hf : Packet a b f) (he : b < a) (e : ℝ) {x y : ℝ} :
    Cost x y .sup e f :=
  have h := hf.negl_of_lt he
  Cost.sup_iff.mpr ⟨.of_negl hf.reg hf.echo hf.zero h, fun z => by dominance only [h z]⟩

private lemma Packet.early_of_dyPass {p : ℋ ((X 4 → E) → ℝ → Prop)}
    (hp : Ev (Cone p))
    (hoff : ∀ {a b} {f : ℋ (X 4 → E)}, Packet a b f → b < a → Close.Early p f)
    (hf : Packet a b f)
    (hd : ∀ (j : ℋ ℕ) (i : ℝ), 0 ≤ i → a ≤ i → i ≤ b →
      N.Mag i (level j) → Close.Early p (DSS.dyPass j f)) :
    Close.Early p f := by
  let d := max b 0 + 1
  let k : ℋ ℕ := DSS.index (powN d)
  obtain ⟨hk, hk'⟩ := N.dyadic_index (show 0 ≤ d by price!)
  have lo : Close.Early p (∑ j ∈ Finset.range (k+1), DSS.dy j f) := by
    refine Early.sum hp ?_ (fun j hj => ?_)
    · simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact hk'.add (N.const_bd _)
    obtain ⟨i, h₁, _, hi⟩ := Scale.dyadic_le hk
      (hj.mono fun hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    by_cases h : a ≤ i ∧ i ≤ b
    · exact (hd j i h₁ h.1 h.2 hi).congr (hf.dyPass_eq j)
    · exact hoff (hf.dy hi) (by price)
  have hs := lo.congr ((hf.has 10).mono fun h => DSS.sum_dy Reg.ready h k)
  have hr := hoff (hf.high (Ev.all (DSS.level_one k)) hk) (by price!)
  exact (Early.add hp hr hs).congr (.all (sub_add_cancel ..))

/-- Slice budget propagates through the dyadic projection without loss in-band;
off-band the projected packet is negligible so the budget is arbitrary. -/
private lemma Cost.project (hf : Cost a a .slice e f)
    {j : ℋ ℕ} (hj : N.Mag b (level j)) (c : ℝ) (hc : a = b → e ≤ c) :
    Cost (max a b) (min a b) .slice c (DSS.dy j f) := by
  by_cases h : a = b
  · exact Price.dy (hf.mono le_rfl le_rfl (hc h)) (.const _) (.const _) hj
  · exact ((hf.packet.dy hj).off_band (by price) c).toSlice

end

-- end internal

variable [Cut] [Run]

namespace Pass

variable {g f h : ℋ Met}

/-- Zero-lift criterion. -/
public theorem of_FBall (g : ℋ Met) {e : ℝ} (he : e < radExp)
    (hf : Ev (FBall baseReg 0 f (freq ^ e))) :
    Pass g f := /-impl-/ by
  refine ⟨e, he, hf.mono fun h => ⟨0, ?_, ?_⟩⟩
  · have hm : 10 ≤ m + 1 := by price [m_big]
    exact (cone_XBall hm).mono (cone_XBall hm).zero (powN_pos _).le
  · rwa [Reg.L_zero, sub_zero]

-- begin internal

private lemma of_F (g : ℋ Met) {e : ℝ} (he : e < radExp) (hf : F m 0 f (powN e)) :
    Pass g f :=
  let ⟨_, ha, h⟩ := Early.of_onBudget (.all cone_FBall) he hf.budget
  of_FBall g ha h

-- end internal

public theorem zero (g : ℋ Met) : Pass g 0 := /-impl-/
  Early.zero (.all cone_Clears)

public theorem congr (hf : Pass g f) (he : Ev (f = h)) : Pass g h := /-impl-/
  Early.congr hf he

public theorem add (hf : Pass g f) (hh : Pass g h) : Pass g (f+h) := /-impl-/
  Early.add (.all cone_Clears) hf hh

public theorem sub (hf : Pass g f) (hh : Pass g h) : Pass g (f-h) := /-impl-/
  Early.sub (.all cone_Clears) hf hh

public theorem neg (hf : Pass g f) : Pass g (-f) := /-impl-/
  Early.neg (.all cone_Clears) hf

public theorem smul (hf : Pass g f) {a : ℋ ℝ} (ha : N.Bd 0 a) : Pass g (a • f) := /-impl-/
  Early.smul (.all cone_Clears) hf ha

public theorem sum {I : ℋ Type} [∀ [Cur], Nonempty I] {s : ℋ (Finset I)} {a : ℋ (I → Met)}
    (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (ha : ∀ i : ℋ I, Ev (i ∈ s) → Pass g (a i)) :
    Pass g (∑ i ∈ s, a i) := /-impl-/
  Early.sum (.all cone_Clears) hs ha

public theorem direct (g : ℋ Met) {a b e : ℝ} (_hb : 0 ≤ b)
    (hf : Cost a b .slab e f)
    (he : e + 0.505*b + (baseReg + 1 : ℝ) * max (b-1) 0 < radExp) :
    Pass g f := /-impl-/ by
  change e + 0.505*b + (m+1) * max (b-1) 0 < radExp at he
  refine of_F g ?_ (hf.ff (by price [m_big]) (by price))
  price

public theorem lift {i a b : ℝ} (_hi : 0 ≤ i)
    (hf : Cost i i .slice a f)
    (hl : Cost i i .slab b (Tay.L g g f))
    (ha : a + 1.505*i + (baseReg + 1 : ℝ) * max (i-1) 0 < radExp)
    (hb : b - 0.465*i < radExp) :
    Pass g (Tay.L g g f) := /-impl-/ by
  let A := a + 1.505*i + (m+1) * max (i-1) 0
  let c := max A (b - 0.465*i)
  have hc : A ≤ c := le_max_left ..
  have hx : HX g (m+1) f (powN c) := by
    refine .make ?_ ?_ ?_
    · refine (hf.toSlab.ff (by price [m_big]) (Or.inl rfl)).mono
        (powN_dom (by price! only [hc]))
    · exact (hl.hh (.inl rfl)).mono (powN_dom (by price! only))
    intro j hj s t
    have hj' : N.Bd 2 (level j) := by
      dominance! only [freq_info, hj, Ev.all (DSS.level_one j)]
    obtain ⟨x, hj⟩ := hj'.modt.mag (by dominance only [Ev.all (DSS.level_one j)])
    let d := c - 1.505*x - (m-1)*max (x-1) 0
    refine ((Cost.slice_iff.mp (hf.project hj d ?_)).2 s t).dom.trans ?_
    · rintro rfl; price! only [hc]
    · unfold tariff d
      dominance only [freq_info, hj, Ev.all (DSS.level_one j), m_big]
  obtain ⟨e, he, h⟩ := Early.of_onBudget
    (.all (cone_XBall (by price [m_big]))) (max_lt ha hb) hx
  refine ⟨e, he, h.mono fun h => ⟨_, h, ?_⟩⟩
  rw [sub_self]
  exact cone_FBall.mono cone_FBall.zero (powN_pos _).le

public theorem of_dyPass {a b : ℝ} (hf : Packet a b f)
    (hd : ∀ (j : ℋ ℕ) (i : ℝ), 0 ≤ i → a ≤ i → i ≤ b →
      N.Mag i (DSS.level j) → Pass g (DSS.dyPass j f)) :
    Pass g f := /-impl-/ by
  refine Packet.early_of_dyPass (.all cone_Clears) (fun hp he => ?_) hf hd
  exact direct (a := 0) g le_rfl (hp.off_band he (-2)).toSlice.toSlab (by price [rad_eq])

end Pass

namespace PassCap

variable {f h : ℋ Vec}

public theorem zero : PassCap 0 := /-impl-/
  Early.zero (.all cone_FBall)

public theorem congr (hf : PassCap f) (he : Ev (f = h)) : PassCap h := /-impl-/
  Early.congr hf he

public theorem add (hf : PassCap f) (hh : PassCap h) : PassCap (f+h) := /-impl-/
  Early.add (.all cone_FBall) hf hh

public theorem sub (hf : PassCap f) (hh : PassCap h) : PassCap (f-h) := /-impl-/
  Early.sub (.all cone_FBall) hf hh

public theorem direct {i e : ℝ} (_hi : 0 ≤ i) (hf : Cost i i .slab e f)
    (he : e - 0.495*i + (baseReg + 1 : ℝ) * max (i-1) 0 < radExp) : PassCap f := /-impl-/ by
  change e - 0.495*i + (m+1) * max (i-1) 0 < radExp at he
  refine Early.of_onBudget (.all cone_FBall) ?_
    (hf.ff (j := m) (by price [m_big]) (Or.inl rfl)).budget
  price

public theorem of_dyPass {a b : ℝ} (hf : Packet a b f)
    (hd : ∀ (j : ℋ ℕ) (i : ℝ), 0 ≤ i → a ≤ i → i ≤ b →
      N.Mag i (DSS.level j) → PassCap (DSS.dyPass j f)) :
    PassCap f := /-impl-/ by
  refine Packet.early_of_dyPass (.all cone_FBall) (fun hp he => ?_) hf hd
  exact direct le_rfl (hp.off_band he (-2)).toSlice.toSlab (by price [rad_eq])

end PassCap

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
