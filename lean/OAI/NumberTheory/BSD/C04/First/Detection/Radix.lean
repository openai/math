module
public import OAI.NumberTheory.BSD.C04.First.Detection.Raw
public import OAI.NumberTheory.BSD.C04.First.Detection.Stencil
public import OAI.NumberTheory.BSD.C04.Cells.TapeLim
import OAI.NumberTheory.BSD.C02.Tape.HubRad
import OAI.NumberTheory.BSD.C04.Ambient.Match

/-!
# Radix itineraries in tape limits

Decrease the scalar width successively along primes. We allow reaching
nonpositive widths (where of course the residual has zero rank). The
kernel is the join of prime cuts; the raw tests are carried along.

In particular this gives the exact corank of a combined finite join of prime cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.C04.First
open C02

variable {pr : Set Nat.Primes} {I : Type} {u : Ultrafilter I}
  {C : ℝ} {K : I → NF} {k : I → ℝ} {w : ℝ}

section
variable {s : I → Scale} {X : ∀ i, Coord (s i)}
  {H : ∀ i, Hub C (s i) (K i)}
  (M : TapeLim u H X w k)

theorem prim_mono (p : Nat.Primes) : Monotone (M.prim p) :=
  fun _ _ h => M.r₁.monotone fun i => (H i).prim_mono _ _ p h

theorem prim_zero (p : Nat.Primes) : M.prim p 0 = ⊥ := by
  unfold AmbientModel.prim
  simp_rw [Hub.prim_eq_bot _ _ _ p le_rfl]
  exact M.r₁.lim_bot

theorem prim_top (p : Nat.Primes) {t : ℝ} (h : w ≤ t) : M.prim p t = ⊤ := by
  unfold AmbientModel.prim
  simp_rw [Hub.prim_eq_top _ _ p h]
  exact M.r₁.lim_top

theorem prim_len {v : ℝ} (hv : ∀ i, k i * (X i).vol (K i) = v)
    (p : Nat.Primes) (t : ℝ) :
    len (M.prim p t) = v * max (min t w) 0 := by
  refine tendsto_nhds_unique (M.r₁.tendsto_len _) (tendsto_const_nhds.congr fun i => ?_)
  rw [Hub.len_prim, ← mul_assoc, hv]

/-- Combined prime cut. -/
def purePrime (f : pr →₀ ℝ) : M.a.L :=
  ⨆ p : pr, M.prim p (f p)

theorem purePrime_sup (f g : pr →₀ ℝ) :
    purePrime M (f ⊔ g) = purePrime M f ⊔ purePrime M g := by
  unfold purePrime
  rw [← iSup_sup_eq]
  exact iSup_congr fun p => (prim_mono M p).map_sup ..

theorem purePrime_zero : purePrime M (0 : pr →₀ ℝ) = ⊥ :=
  bot_unique (iSup_le fun p => (prim_zero M p).le)

theorem purePrime_mono : Monotone (purePrime (pr := pr) M) :=
  fun _ _ h => iSup_mono fun p => prim_mono M p (h p)

theorem purePrime_single (p : pr) (t : ℝ) :
    purePrime M (Finsupp.single p t) = M.prim p t := by
  classical
  refine le_antisymm (iSup_le fun q => ?_) (le_iSup_of_le p ?_)
  · obtain rfl|hne := eq_or_ne p q
    · simp
    · rw [Finsupp.single_eq_of_ne hne.symm, prim_zero]
      exact bot_le
  · simp

private theorem purePrime_spec (S : SpecSet M.a.L)
    (hp : ∀ (p : pr) (t : ℝ), S.cut (M.prim p t)) (f : pr →₀ ℝ) :
    S.cut (purePrime M f) := by
  have he : purePrime M f = f.support.sup fun p => M.prim p (f p) := by
    refine le_antisymm (iSup_le fun p => ?_) (Finset.sup_le fun p _ => le_iSup_of_le p le_rfl)
    by_cases h : p ∈ f.support
    · exact Finset.le_sup (f := fun p : pr => M.prim p (f p)) h
    rw [Finsupp.notMem_support_iff.mp h, prim_zero]
    exact bot_le
  rw [he]
  exact S.cut_finset_sup _ _ fun p _ => hp p (f p)

end

variable {b : GRW} {H : ∀ i, Hub C (b.scale (K i)) (K i)}

/-- Initial tape limit with variable width and scaling. -/
abbrev Pre (u : Ultrafilter I) (H : ∀ i, Hub C (b.scale (K i)) (K i))
    (w : ℝ) (k : I → ℝ) :=
  TapeLim u H (fun i => b.coord (K i)) w k

section
variable [Hub.ProbeAPI]
  {E : Geo} {n : I → ℕ}
  (M : Pre u H b.W k) (S : SpecSet M.a.L)
  (crit : FirstCriterion M.r₁ n (generator E H) S.flag)
include crit

private theorem digit_slices (p : Nat.Primes) (hp : 2 < p.val) :
    ∃ f, S.flag f ∧ Slices f (fun e => M.prim p (b.W * (1-e))) := by
  let D (i : I) (e : ℝ) := (H i).prim (b.coord (K i)) b.W p (b.W * (1-e))
  have r : Recipe (generator E H) (fun _ => True) D :=
    Recipe.of_gen (.digit p hp) (fun i _ e _ => ((H i).scut_digit E p e).symm)
  refine detection crit (fun _ => r) (.of_forall fun _ => trivial) zero_le_one ?_
  exact .of_forall fun i => (H i).prim_eq_bot _ _ _ (by simp)

/-- All the initial pure prime cuts are specified, since strict cuts in
the limiting digit flag give the individual prime cuts exactly by
continuity of length. -/
theorem purePrime_specified (hp : ∀ p ∈ pr, 2 < p.val)
    {v : ℝ} (hv : ∀ i, k i * (b.coord (K i)).vol (K i) = v)
    (f : pr →₀ ℝ) : S.cut (purePrime M f) := by
  refine purePrime_spec M S (fun p t => ?_) f
  rcases le_total (b.W : ℝ) t with h | h
  · rw [prim_top M p h]
    exact S.cut_top
  obtain ⟨g, hg, hs⟩ := digit_slices M S crit p (hp p p.property)
  have hw : 0 < (b.W : ℝ) := by exact_mod_cast b.W_pos
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 ≤ e ∧ t = b.W * (1-e) :=
    ⟨1 - t/b.W, sub_nonneg.mpr ((div_le_one hw).mpr h), by
      rw [sub_sub_cancel, mul_div_cancel₀ _ hw.ne']⟩
  suffices scut g e = M.prim p (b.W * (1-e)) from this ▸ S.cut_scut hg e
  refine eq_of_len (hs.scut_le he) ?_
  have hc : Continuous fun e : ℝ => len (M.prim p (b.W * (1-e))) := by
    simp_rw [prim_len M hv]
    fun_prop
  exact le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi e) (x := e))
    (eventually_mem_nhdsWithin.mono fun _ he' => len_mono (hs.le_scut he he'))

end

variable {w' : ℝ}

/-- Properties of a projection by radix steps for prime thickness vector f.
We only record the final surjection, not the order of the steps. For
application to scripts we require transport of the raw cuts under
eventual availability. -/
structure Itinerary (M : Pre u H w k) (N : Pre u H w' k)
    (P : M.a.Surj N.a) (f : pr →₀ ℝ) : Prop where
  le : w' ≤ w
  ker : P.ker = purePrime M f
  prim (p : pr) (t : ℝ) : P.push (M.prim p t) = N.prim p (t - f p)
  raw {E : Geo} {B : Box} {s : I → Script (Fin b.g) B} {z : Tint}
    (ho : ∀ᶠ i in u, (s i).Over E z (K i))
    (hf : ∀ᶠ i in u, (s i).spread.Fits w') (e : ℝ) :
      P.push (M.r₁.lim fun i => (s i).raw E (H i) w z e) =
        N.r₁.lim fun i => (s i).raw E (H i) w' z e

namespace Itinerary

variable {M : Pre u H w k} {N : Pre u H w' k} {P : M.a.Surj N.a}
  {f : pr →₀ ℝ}

theorem push_add (h : Itinerary M N P f) (g : pr →₀ ℝ) :
    P.push (purePrime M (f+g)) = purePrime N g := by
  unfold purePrime
  rw [P.push_iSup]
  exact iSup_congr fun p => by rw [h.prim, Finsupp.add_apply, add_sub_cancel_left]

theorem add (h : Itinerary M N P f) {w'' : ℝ} {R : Pre u H w'' k}
    {Q : N.a.Surj R.a} {g} (h' : Itinerary N R Q g) (hg : 0 ≤ g) :
    Itinerary M R (Q.comp P) (f + g) where
  le := h'.le.trans h.le
  ker := by
    rw [Q.comp_ker, h'.ker, ← h.push_add]
    exact P.pull_push_of_le (h.ker.le.trans (purePrime_mono M (le_add_of_nonneg_right hg)))
  prim p t := by
    rw [Q.comp_push, h.prim, h'.prim, sub_sub, Finsupp.add_apply]
  raw ho hf e := by
    rw [Q.comp_push, h.raw ho (hf.mono fun _ hi => hi.mono h'.le), h'.raw ho hf]

variable [TapeProjAPI] [Hub.RepAPI] [Hub.VDownAPI] (M N)

private theorem raw_rad (p : Nat.Primes) (hw : w' ≤ w)
    {E : Geo} {B : Box} {s : I → Script (Fin b.g) B} {z : Tint}
    (ho : ∀ᶠ i in u, (s i).Over E z (K i))
    (hf : ∀ᶠ i in u, (s i).spread.Fits w') (e : ℝ) :
    (M.rad N p hw).push (M.r₁.lim fun i => (s i).raw E (H i) w z e) =
      N.r₁.lim fun i => (s i).raw E (H i) w' z e := by
  rw [M.rad_push_lim]
  exact N.r₁.lim_congr <| (ho.and hf).mono fun i h => Script.raw_rad (H i) h.1 h.2 hw p e

theorem single (p : pr) {t : ℝ} (ht : 0 ≤ t) (hw : w - t = w') :
    ∃ P, Itinerary M N P (Finsupp.single p t) := by
  classical
  have e : w - w' = t := by rw [← hw, sub_sub_cancel]
  have le := sub_nonneg.mp (e.ge.trans' ht)
  refine ⟨M.rad N p le, le, ?_, ?_, raw_rad M N p le⟩
  · rw [M.rad_ker, e, purePrime_single]
  · intro q x
    obtain rfl|hne := eq_or_ne p q
    · rw [M.rad_push_prim_self, Finsupp.single_eq_same, e]
    · rw [M.rad_push_prim_of_ne _ (Subtype.coe_ne_coe.mpr hne),
        Finsupp.single_eq_of_ne hne.symm, sub_zero]

theorem zero (hw : w' = w) : ∃ P, Itinerary M N P (0 : pr →₀ ℝ) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨M.rad N q hw.le, hw.le, ?_, ?_, raw_rad M N q hw.le⟩
  · rw [M.rad_ker, sub_eq_zero.mpr hw.symm, prim_zero, purePrime_zero]
  · intro p t
    rw [Finsupp.zero_apply, sub_zero]
    obtain he|hne := eq_or_ne q (p : Nat.Primes)
    · rw [he, M.rad_push_prim_self, sub_eq_zero.mpr hw.symm, sub_zero]
    · rw [M.rad_push_prim_of_ne _ hne]

/-- Projection decreasing scalar width by the sum of prime thicknesses. -/
theorem exists_itinerary (mid : ∀ w, Pre u H w k)
    (hf : 0 ≤ f) (hw : w - f.degree = w') :
    ∃ P, Itinerary M N P f := by
  refine nonneg_induction
    (P := fun f : pr →₀ ℝ => ∀ y (R : Pre u H y k), w - f.degree = y → ∃ P, Itinerary M R P f)
    ?_ ?_ f hf w' N hw
  · intro y R h
    exact zero M R (by rw [← h, map_zero, sub_zero])
  · intro g _ ih p _ t ht y R hy
    rw [map_add, Finsupp.degree_single, ← sub_sub] at hy
    obtain ⟨P, hP⟩ := ih _ (mid _) rfl
    obtain ⟨Q, hQ⟩ := single (mid _) R p ht.le hy
    exact ⟨Q.comp P, hP.add hQ (Finsupp.single_nonneg.mpr ht.le)⟩

theorem pure_corank (mid : ∀ w, Pre u H w k)
    {v : ℝ} (hv : ∀ i, k i * (b.coord (K i)).vol (K i) = v) (hf : 0 ≤ f) :
    total M.a.L - len (purePrime M f) = v * max (w - f.degree) 0 := by
  obtain ⟨P, h⟩ := exists_itinerary M (mid _) mid hf rfl
  rw [← h.ker, P.len_ker, sub_sub_cancel]
  exact (mid _).total_tape (tendsto_const_nhds.congr fun i => (hv i).symm)

end Itinerary
end OAI.NumberTheory.BSD.C04.First
