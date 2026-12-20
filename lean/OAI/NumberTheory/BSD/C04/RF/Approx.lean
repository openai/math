module

public import OAI.NumberTheory.BSD.C04.RF.UI
public import OAI.NumberTheory.BSD.C04.RF.Piece
public import OAI.NumberTheory.BSD.C04.RF.Price
public import OAI.NumberTheory.BSD.C03.Transport.Slow
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# Preparations for RFUI

* Full families with bounded multiplier are approximate.
* In an approximate family, quotients removing high HN pieces
  (at a nonnegative cutoff tending to infinity) provide truncations:
  negligible rank loss and monotone degree loss along width.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.BDiag
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
universe z
variable {ι : Type z} {κ : Type*} {u : Ultrafilter ι} {v : Ultrafilter κ}
variable {X : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ}

section

variable [SlotAPI] [SharpAPI]

theorem Pre.slot_slopesGE [A.TorsionComplete] (hx : x.Pre V) (p : pr) (B : Box)
    {w b : ℝ} (hw : w ≤ b) (hb : B.m ≤ b) :
    (x.slot B w).SlopesGE (-B.depthHi p (b-w)) := by
  rw [Bundle.slope_lower_iff]
  intro U hu
  have h := hx.slot_price_le_mass hb (hu.map (x.srad B p hw))
  have hd := ((hx.depth B p hw).gain_sub_gain_bounds hu (Bundle.good_top _) le_top).2
  rw [Bundle.Hom.gain, Bundle.Hom.gain, Obj.Hom.map_top,
    Obj.Hom.range_eq_top.mpr (hx.sharp B p hw).bijective.surjective,
    Bundle.price_top, Bundle.price_top, V.wt_one,
    show len (⊤ : (x.slot B w).Cut) = (x.slot B w).rank from rfl] at hd
  linear_combination h + hd

variable [A.Ambient] [RFUnique]

theorem Full.approx (h : ∀ i, (X i).Full V)
    (hx : x.Full V) (hr : 0 ≤ r)
    (ht : Tendsto (fun i => (X i).rho) u (𝓝 (r * x.rho))) :
    Approx u V X x r where
  nonneg := hr
  full := hx
  law i := (h i).toRLaw
  neutral i := (h i).toPre.tape_neutral
  tape_rank w := by
    simp_rw [hx.toPre.tape_rank, (h _).toPre.tape_rank, ← mul_assoc]
    exact ht.mul_const _
  slot_rank B w := by
    simp_rw [hx.slot_rank, (h _).slot_rank, ← mul_assoc]
    exact ht.mul_const _
  slot_mass B w := by
    rw [hx.mass_tariff, mul_left_comm]
    exact (ht.const_mul _).congr fun i => ((h i).mass_tariff (.slot B w)).symm
  put B w := by
    obtain ⟨p⟩ := V.exists_prime
    exact ⟨_, tendsto_const_nhds.congr fun i =>
      ((h i).toPre.slot_slopesGE p B (le_max_left _ _) (le_max_right _ _)).put_eq.symm⟩
  depth i := (h i).toPre.depth
  split hpq _ _ _ ha hb he := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Obj.Hom.range_eq_top.mpr
      ((h i).tape_ok.split_fiber_bijective hpq ha hb he).surjective]
    exact (sub_self _).symm
  period p _ _ hs _ hh t := by
    dsimp only
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Obj.Hom.range_eq_top.mpr ((h i).period p hs hh t).surjective, A.dlen_top, sub_self]
  crossing i p _ _ _ hc w := by
    unfold CanCross
    rw [← ((h i).toPre.hasCross p hc).eval w, Obj.Hom.ker_comp]
    exact Obj.Hom.ker_le_comap _ _

theorem exists_approx (h : ∀ i, (X i).Full V)
    (hb : ∃ r, ∀ᶠ i in (u : Filter ι), (X i).rho ≤ r) :
    ∃ x r, Approx u V X x r := by
  by_cases hp : V.Productive
  · obtain ⟨x, hx, hr⟩ := hp
    obtain ⟨R,hR⟩ := hb
    obtain ⟨r, hr',ht⟩ := (isCompact_Icc (a := 0) (b := R)).ultrafilter_le_nhds'
      (u.map fun i => (X i).rho) (hR.mono fun i hi => ⟨(X i).rho_nonneg,hi⟩)
    refine ⟨x, r / x.rho, Full.approx h hx (div_nonneg hr'.1 hr.le) ?_⟩
    rw [div_mul_cancel₀ _ hr.ne']; exact ht
  · obtain ⟨_,hb⟩ := hb
    obtain ⟨i,-⟩ := hb.exists
    exact ⟨X i, 0, Full.approx h (h i) le_rfl
      (tendsto_const_nhds.congr (fun j => by rw [zero_mul, PlaceEnv.rho_eq_zero (h j) hp]))⟩

end

namespace Approx

variable (h : Approx u V X x r)
include h

theorem comp {f : κ → ι} (hf : Tendsto f v u) :
    Approx v V (fun i => X (f i)) x r where
  nonneg := h.nonneg
  full := h.full
  law _ := h.law _
  neutral _ := h.neutral _
  tape_rank w := (h.tape_rank w).comp hf
  slot_rank B w := (h.slot_rank B w).comp hf
  slot_mass B w := (h.slot_mass B w).comp hf
  put B w := (h.put B w).imp fun _ ht => ht.comp hf
  depth _ := h.depth _
  split hpq _ _ _ ha hb he := (h.split hpq ha hb he).comp hf
  period p _ _ hs _ hh t := (h.period p hs hh t).comp hf
  crossing _ := h.crossing _

theorem rank (j) :
    Tendsto (fun i => ((X i).obj j).rank) u (𝓝 (r * (x.obj j).rank)) := by
  rcases j with ⟨_ | B,w⟩
  · exact h.tape_rank w
  · exact h.slot_rank B w

theorem mass (j) :
    Tendsto (fun i => ((X i).obj j).mass) u (𝓝 (r * (x.obj j).mass)) := by
  rcases j with ⟨_ | B,w⟩
  · rw [h.full.toPre.mass_tape, mul_zero]
    exact tendsto_const_nhds.congr fun i => by simpa using (h.neutral i w).1.symm
  · exact h.slot_mass B w

theorem put_small (j) : ∃ t, Tendsto (fun i => ((X i).obj j).put t) u (𝓝 0) := by
  rcases j with ⟨_ | B,w⟩
  · exact ⟨0, tendsto_const_nhds.congr fun i =>
      (Bundle.Semistable.slopesGE (h.neutral i w)).put_eq.symm⟩
  · exact h.put B w

theorem moment (j) : AC.UI.MomentBound u (fun i => (X i).obj j) := by
  let B i := (X i).obj j
  have aux {f g : ι → ℝ} {c : ℝ} (hf : Tendsto f u (𝓝 c)) (hle : ∀ i, g i ≤ f i) :
      ∃ C, ∀ᶠ i in (u : Filter ι), g i ≤ C :=
    ⟨_, (hf.eventually (ge_mem_nhds (lt_add_one c))).mono fun i hi => (hle i).trans hi⟩
  obtain ⟨t, ht⟩ := h.put_small j
  let s := min t 0
  have hle (i) : (B i).call 0 ≤ (B i).put t + (B i).mass - s * (B i).rank := by
    linarith only [(B i).antitone_cutCall (show s ≤ 0 from min_le_right ..),
      (B i).monotone_cutPut (show s ≤ t from min_le_left ..), (B i).put_eq s]
  have hm := (ht.add (h.mass j)).sub ((h.rank j).const_mul s)
  refine ⟨aux (h.rank j) (fun _ => le_rfl), aux hm hle, aux (hm.sub (h.mass j)) fun i => ?_⟩
  rw [Bundle.put_eq, zero_mul, add_zero]
  exact sub_le_sub_right (hle i) _

end Approx

/-- Quotient diagrams after removing vanishing rank. -/
structure TrimTail (u : Ultrafilter ι) {X Y : ι → RDiag A pr}
    (f : ∀ i, X i ⟶ᴰ Y i) : Prop where
  surj (i j) : Surjective ((f i).app j).obj
  rank (j) :
    Tendsto (fun i => ((X i).obj j).rank - ((Y i).obj j).rank) u (𝓝 0)
  loss (i j) : ((Y i).obj j).mass ≤ ((X i).obj j).mass
  mono (i B) :
    Monotone (fun w => ((X i).slot B w).mass - ((Y i).slot B w).mass)
  neutral (i w) : ((Y i).tape w).Neutral

theorem Approx.trimTail_id (h : Approx u V X x r) :
    TrimTail u (fun i => (X i).id) where
  surj _ _ := surjective_id
  rank j := by simp
  loss _ _ := le_rfl
  mono _ _ := by intro a b _; simp
  neutral := h.neutral

omit [A.Tensor] in
@[implicit_reducible] def highPiece (x : RDiag A pr) (s : ℝ) : x.Piece where
  cut j := (x.obj j).strict s
  good j := (x.obj j).good_strict s
  closed e := (x.map e).map_strict_le s

abbrev lowTail (x : RDiag A pr) (s : ℝ) := (x.highPiece s).quot

omit [A.Tensor] in
private theorem low_loss (x : RDiag A pr) (j : RV) (s : ℝ) :
    (x.obj j).mass - ((x.lowTail s).obj j).mass = ((x.obj j).high s).mass :=
  sub_eq_of_eq_add ((x.obj j).mass_high_add_low s).symm

theorem Approx.trimTail_high (h : Approx u V X x r)
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : Tendsto s u atTop) :
    TrimTail u (fun i => ((X i).highPiece (s i)).proj) where
  surj i j := (((X i).highPiece _).short j).surjective
  rank j := ((h.moment j).rank_high ht).congr fun i =>
    (sub_eq_of_eq_add (((X i).highPiece (s i)).rank_add j).symm).symm
  loss i j := sub_nonneg.mp (by
    rw [low_loss]
    exact ((X i).obj j).mass_high_nonneg (hs i))
  mono i B a b hab := by
    obtain ⟨p⟩ := V.exists_prime
    dsimp only
    rw [low_loss, low_loss]
    exact Bundle.mass_high_mono _ ((X i).srad B p hab)
      (h.depth i B p hab).bijective.injective (hs i)
  neutral i w := by
    let b := (X i).tape w
    have hn : b.Neutral := h.neutral i w
    have hc : b.Clear (b.strict (s i)) := by
      rw [((Bundle.Semistable.slopesLE hn).mono (hs i)).strict]
      exact hn.clear_bot
    exact hc.quot

/-- UI follows once we know that after small-rank truncation to a UI
family no degree is lost. Use an extra outer index to truncate slowly
simultaneously at all vertices. -/
theorem Approx.ui_of_no_loss (h : Approx u V X x r)
    (H : ∀ {σ : Type z} {v : Ultrafilter σ} [UFree v] {X' Y : σ → RDiag A pr}
      {f : ∀ i, X' i ⟶ᴰ Y i}, Approx v V X' x r → TrimTail v f → BDiag.UI v Y →
        ∀ j, Tendsto (fun i => ((X' i).obj j).mass - ((Y i).obj j).mass) v (𝓝 0)) :
    BDiag.UI u X := by
  let ν : Ultrafilter ℕ := Ultrafilter.of atTop
  let v := uSum ν (fun _ => u)
  let X' (i : Σ _ : ℕ, ι) := X i.2
  let s (i : Σ _ : ℕ, ι) : ℝ := i.1
  have le : (ν : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have fst : Tendsto (fun i : Σ _ : ℕ, ι => i.1) v atTop := tendsto_uSum_fst.mono_right le
  have : UFree v := ⟨_, fst⟩
  have ts : Tendsto s v atTop := tendsto_natCast_atTop_atTop.comp fst
  have h' : Approx v V X' x r := h.comp (AC.UI.tendsto_sum_snd ν u)
  have hs (j) : AC.UI.Slow v (fun i => (X' i).obj j) s :=
    (h.moment j).slow_sum (tendsto_natCast_atTop_atTop.mono_left le)
  have hY : BDiag.UI v (fun i => (X' i).lowTail (s i)) :=
    fun j => (hs j).ui_low (h'.put_small j)
  intro j
  have hu := (hs j).ui (h'.put_small j)
    ((H h' (h'.trimTail_high (fun _ => Nat.cast_nonneg _) ts) hY j).congr
      (fun i => low_loss (X' i) j (s i)))
  rw [AC.UI.iff_tails] at hu ⊢
  refine ⟨(h.moment j).rank, fun ε hε => ?_⟩
  obtain ⟨T,hT⟩ := hu.2 ε hε
  obtain ⟨_,hm⟩ := (eventually_uSum.mp hT).exists
  exact ⟨T,hm⟩

end OAI.NumberTheory.BSD.BDiag
