module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Jet scores and sharp multi-point endpoint
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology

namespace Canvas

variable {C : Canvas} {ι : Type} {P : ι → Pencil} {a : ι → ℚ}
  {i : ι} {b : (P i).Point} {p : Pole}

theorem vanish_many {d : ι → ℕ} {z : Frame P d → Qbar}
    {s : Finset (P i).Point} {m : (P i).Point → ℕ}
    (hv : ∀ b ∈ s, Vanish P d i b (m b) z)
    (h : d i * (P i).deg < ∑ b ∈ s, m b) :
    z = 0 := by
  classical
  funext y
  change z y = 0
  let x := (P i).inflate (d i) (fun k => z (Function.update y i k))
  by_contra hy
  have hn : x ≠ 0 := by
    intro hn
    apply hy
    have : x (y i).1 = z y := by rw [Pencil.inflate_hMon, Function.update_eq_self]
    rw [← this, hn]; rfl
  obtain ⟨D,hD,hs⟩ := (P i).good.divisor _ _ ((P i).pure_inflate _ _) hn
  rw [← hs] at h
  refine (not_le.mpr h) (le_trans (b := ∑ b ∈ s, D b) (Finset.sum_le_sum ?_) ?_)
  · intro b hb
    have : (m b : ℕ∞) ≤ ((P i).expansion b x).order :=
      (Pencil.taylor_mulVec_eq_zero_iff ..).mp (hv b hb y)
    rwa [hD, Nat.cast_le] at this
  · calc
      ∑ b ∈ s, D b ≤ ∑ b ∈ s ∪ D.support, D b :=
        Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = _ := (Finset.sum_subset Finset.subset_union_right
        (fun b _ hb => Finsupp.notMem_support_iff.mp hb)).symm

theorem rows_many {s : Finset (P i).Point} {r : (P i).Point → ℝ}
    (hs : s.Nonempty) (h : (a i : ℝ) ≤ ∑ b ∈ s, r b) (n : ℕ) :
    degrees P a n i * (P i).deg < ∑ b ∈ s, (rows (r b) n + 1) := by
  by_cases ha : 0 ≤ a i
  · have hh : (degrees P a n i : ℝ) * (P i).deg ≤ (a i : ℝ) * n.factorial :=
      (P i).power_upper ha _
    have hh' := hh.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    rw [mul_comm _ (n.factorial : ℝ), Finset.mul_sum] at hh'
    have : (degrees P a n i : ℝ) * (P i).deg < ∑ b ∈ s, ((rows (r b) n : ℝ) + 1) :=
      hh'.trans_lt (Finset.sum_lt_sum_of_nonempty hs (fun _ _ => Nat.lt_floor_add_one _))
    exact_mod_cast this
  · rw [degrees, ← Pencil.power_posPart, posPart_of_nonpos (le_of_not_ge ha)]
    simpa [Pencil.power] using (Finset.sum_pos
      (fun b (_ : b ∈ s) => Nat.zero_lt_succ (rows (r b) n)) hs)

theorem Rows.add_one {m t} (h : C.Rows m t) : C.Rows (fun n => m n + 1) t := by
  unfold Rows at *
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
    h.add (C.u.tendsto_factorial_real.const_div_atTop 1)

variable [Fintype ι] [DecidableEq ι]

theorem eq_bot_of_nonpos {U : Subobject (C.obj P a p)} (ha : a i ≤ 0) : U = ⊥ := by
  have hv : volume a⁺ = 0 := by
    rw [volume_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by change (((a i)⁺ : ℚ) : ℝ) = 0; rw [posPart_of_nonpos ha, Rat.cast_zero])
  rw [← size_eq_zero]
  refine le_antisymm ((size_le_len U).trans ?_) (size_nonneg _)
  rw [len_obj, hv, zero_div, zero_mul]

variable [(P i).IsArith]

theorem iInf_jetCut_eq_bot {s : Finset (P i).Point} {r : (P i).Point → ℝ}
    (hp : p.Valid C.F) (hb : ∀ b ∈ s, (P i).GoodPoint b C.F)
    (h : (a i : ℝ) ≤ ∑ b ∈ s, r b) :
    (⨅ b ∈ s, C.jetCut P a p i b (rows (r b))) = ⊥ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [Finset.sum_empty] at h
    exact eq_bot_of_nonpos (i := i) (by exact_mod_cast h)
  apply bot_unique
  apply le_of_in
  intro I x hx
  obtain ⟨x,hx',rfl⟩ := roomRead_surj hp x

  rw [in_bot, roomRead_eq_zero hp hx', cost_zero_iff_delta]
  have hv : ∀ b ∈ s, ∀ᶠ z : Pair I in pairs (C.scale ι) I,
      Vanish P (degrees P a z.n) i b (rows (r b) z.n + 1) (delta x z) := by
    intro b hb'
    have hm := Rows.rows C (r b)
    refine (in_jetCut hp (hb b hb') hm.add_one hx').mp ?_
    rw [jetCut_eq hp (hb b hb') hm.add_one hm]
    exact hx.mono (iInf₂_le b hb')
  filter_upwards [(eventually_all_finset _).mpr hv] with z hz
  exact vanish_many hz (rows_many hs h _)

theorem jetCut_end (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) :
    C.jetCut P a p i b (rows (a i)) = ⊥ := by
  simpa using iInf_jetCut_eq_bot (s := {b}) (a := a) (r := fun _ => (a i : ℝ))
    hp (by simpa) (by simp)

theorem jetScore_level (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) (t : ℝ) :
    (C.jetScore P a p i b).level t = C.jetCut P a p i b (rows t) := by
  have hr : Regular (fun t => C.jetCut P a p i b (rows t)) :=
    .of_continuous
      (fun _ _ h => jetCut_le hp hb (.rows ..) (.rows ..) (posPart_mono h))
      (continuous_jetCut a hp hb) (jetCut_zero hp hb) (jetCut_end hp hb)
  rw [jetScore, hr.level]

theorem jetScore_level_eq (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F)
    {t : ℝ} {m} (hm : C.Rows m t⁺) :
    (C.jetScore P a p i b).level t = C.jetCut P a p i b m :=
  (jetScore_level hp hb t).trans (jetCut_eq hp hb (.rows ..) hm)

theorem in_jetScore (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F)
    {I : Index} {x : Lists I (Box P a)} (hx : BB (C.scale ι) C.F p x) (t : ℝ) :
    In (C.read P a p I x) ((C.jetScore P a p i b).level t) ↔
      ∀ᶠ r in pairs (C.scale ι) I,
        Vanish P (degrees P a r.n) i b (rows t r.n) (delta x r) := by
  rw [jetScore_level hp hb, in_jetCut hp hb (.rows ..) hx]

theorem jetScore_zero (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) :
    (C.jetScore P a p i b).level 0 = ⊤ := by
  rw [jetScore_level hp hb, jetCut_zero hp hb]

theorem jetScore_end (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) :
    (C.jetScore P a p i b).level (a i) = ⊥ := by
  rw [jetScore_level hp hb, jetCut_end hp hb]

theorem jetScore_continuous (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) :
    Continuous (C.jetScore P a p i b).level := by
  rw [funext (jetScore_level hp hb)]
  exact continuous_jetCut a hp hb

/-- Sharp joint endpoint, also for nonpositive widths. -/
theorem iInf_jetScore_eq_bot {s : Finset (P i).Point} {r : (P i).Point → ℝ}
    (hp : p.Valid C.F) (hb : ∀ b ∈ s, (P i).GoodPoint b C.F)
    (h : (a i : ℝ) ≤ ∑ b ∈ s, r b) :
    (⨅ b ∈ s, (C.jetScore P a p i b).level (r b)) = ⊥ := by
  rw [← iInf_jetCut_eq_bot hp hb h]
  exact iInf_congr (fun b => iInf_congr fun h => jetScore_level hp (hb b h) _)

theorem inf_jetScore_eq_bot {b' : (P i).Point} {s t : ℝ}
    (hp : p.Valid C.F) (hb : (P i).GoodPoint b C.F) (hb' : (P i).GoodPoint b' C.F)
    (hne : b ≠ b') (h : (a i : ℝ) ≤ s+t) :
    (C.jetScore P a p i b).level s ⊓ (C.jetScore P a p i b').level t = ⊥ := by
  classical
  apply bot_unique
  rw [←
    iInf_jetScore_eq_bot (s := {b,b'}) (r := fun x => if x = b then s else t)
      (a := a) hp (by simp [hb,hb']) (by simpa [hne,Ne.symm hne])]
  simp [Ne.symm hne, le_iInf_iff]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
