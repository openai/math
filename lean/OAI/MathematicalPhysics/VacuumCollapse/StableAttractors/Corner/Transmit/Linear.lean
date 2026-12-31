module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit.Cable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Reader
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Linear asymptotics on the screen

part of [V] K8. For a ready coil, data
(such as `loud`, `chi`, `mean` in `Cable`),
evaluated on the screen as fields before angle substitution, have both
faces' expansions with controlled errors, wherever the face applies.

1. A mode-by-mode rendering and frequency-cuttable playback. We allow a
   frequency filter (even internal) throughout the expansion comparison,
   since we eventually need estimates not just on total fields but on
   individual harmonics.
2. `render_error`: high-tail estimate from Slim (also for a bulk field).
   At all high orders one uses either the estimates built into the series
   (standard orders) or the Slim bound, which implies negligibility even
   after recosting (nonstandard orders).
3. For fronts, exchange the face of the partial sum by matching
   the double-truncated expansions (`corner_flip`). Hence blending the
   rendered front series preserves asymptotics (`mix_error`). For use
   also in harmonic amplitude estimates we track the price for reading
   either face's expansion (`Budget`): this allows extending one
   expansion deeper into the other region.
4. Transfer to actual fields: `close_singular`, `close_chi`, `close_loud`,
   `close_background`. For the last (regular background), also change to
   its inner expansion via Taylor (inset).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open Corner.Dilation

open scoped Dominance Price
open scoped Accelerate
open Focus Focus.Rows Gauge
variable {K : Scale}
local notation "k" => (K.val)
local notation "a" => (step K.val)

/-- If the size estimate is rapid in r, derivative costs can also
be decreased by r. -/
theorem recost {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℋ E} {c c' : ℋ (ι → ℝ)} {s : ℋ ℝ}
    (r : ℋ ℝ) {u : ℋ (E → F)}
    (hu : ∀ n : ℕ, Rate K x c (s * r^n) u) (hc : ∀ i, K.g.Dom (r * c i) (c' i)) :
    Rate K x c' s u where
  uc := (hu 0).uc
  bound w hw _ := by
    apply ((hu w.length).bound w hw).trans
    simp only [mul_assoc]
    apply Dom.refl.mul
    simpa only [List.prod_map_mul, List.map_const', List.prod_replicate] using
      Dom.list_prod w (fun i _ => hc i)

/-! ## Cutoff -/

open Coil
variable {h : Hub}

def covers (c : Coil) (n : ℕ) := 1 ≤ n ∧ ∀ l, DegreeLE (c l) n

open Classical in
/-- Covering cutoff (least, so Ready bounds its growth). -/
def depth (c : Coil) : ℕ :=
  if h : ∃ n, covers c n then Nat.find h else 0

theorem Fine.depth {c : Coil} (hc : Fine h c) :
    covers c (depth c) ∧ (1 < depth c → ∃ l i, coef i (c l) ≠ 0 ∧ depth c ≤ i.n) := by
  classical
  have h : ∃ n, covers c n := by
    choose d hd using fun l => (hc.finite l).degreeLE
    refine ⟨Finset.univ.sup d + 1, by omega, fun l i hi => hd l i ?_⟩
    have := Finset.le_sup (f := d) (Finset.mem_univ l)
    omega
  rw [Transmit.depth, dite_eq_left h]
  refine ⟨Nat.find_spec h, fun e => ?_⟩
  by_contra! hn
  exact Nat.find_min h (m := Nat.find h - 1) (by omega)
    ⟨by omega, fun l i hi => by by_contra hne; have := hn l i hne; omega⟩

theorem depth_dom {c : ℋ Coil} (hc : Ready h K c) :
    K.g.Dom (fun [Cur] => (depth c : ℝ)) 1 := by
  by_cases h₁ : Ev (1 < depth c)
  · have ex := (fine hc).and h₁ |>.mono (fun hf => hf.1.depth.2 hf.2)
    obtain ⟨l, hl⟩ := Ev.exists_finite.mp ex
    obtain ⟨i, hne, hle⟩ := Ev.exists_and.mp hl
    have hr : Ev ((depth c : ℝ) ≤ i.n) := hle.mono (fun h => by exact_mod_cast h)
    apply Dom.trans («a» := fun [Cur] => (i.n : ℝ))
    · refine Dom.of_le ?_
      simpa using hr
    · dominance only [hc.depth l i hne]
  · apply Dom.of_le
    evt [Ev.not_iff.mpr h₁] with hle
    simpa using not_lt.mp hle

theorem through_card (n : ℕ) : (Tone.through n).card ≤ (n+1)^2 * 2 := by
  let t := ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))) ×ˢ (Finset.univ : Finset Bool)
  let f (i : (ℕ × ℕ) × Bool) : Tone := ⟨i.1.1, i.1.2, i.2⟩
  have : Tone.through n ⊆ t.image f := by
    intro i hi
    refine Finset.mem_image.mpr ⟨((i.p, i.m), i.δ), ?_, rfl⟩
    simp [Tone.n] at hi
    simp [t]; omega
  simpa [t, sq] using (Finset.card_le_card this).trans Finset.card_image_le

def side : Strand → Face
 | .bg _ => .outer
 | .front f _ => f

abbrev FilterKey := ℤ → Bool

def muted (P : FilterKey) (i : Tone) (u : W) : Q → ℂ :=
  if P i.k then mode i u else 0

/-- Frequency-filtered partial sum. -/
def cut (c : Coil) (k' : ℝ) (P : FilterKey) (l : Strand) (D : Finset Tone) :=
  ∑ i ∈ D, muted P i (charged k' i (c l) ∘ face (side l) k')

def render (c : Coil) (k' : ℝ) (P : FilterKey) (l : Strand) :=
  cut c k' P l (Tone.through (depth c))

/-- Blended front with frequency filtering. -/
def mixdown (c : Coil) (k' : ℝ) (P : FilterKey) (l : Front) (q : Q) :=
  veil k' q.1.2 • render c k' P (.front .inner l) q +
  (1 - veil k' q.1.2) • render c k' P (.front .outer l) q

def allFreq : FilterKey := fun _ => true

theorem cut_all (c : Coil) (k' : ℝ) (l : Strand) (N : ℕ) :
    cut c k' allFreq l (below N) = part (side l) k' (c l) N := by
  simp [cut, muted, allFreq, part]

namespace Fine
variable {c : Coil}

theorem render_all (P : FilterKey) (hc : Fine h c) (k' : ℝ) (l : Strand) (q : Q)
    (hq : face (side l) k' q.1.2 ∈ l.zone h)
    (θ : ℝ) (e : ∀ j, l.used j → P j ∧ (θ = q.2 ∨ j = 0)) :
    render c k' P l q =
      (Sheet.eval (step k', q.1.1) θ (c l) (face (side l) k' q.1.2) : ℂ) := by
  have he := eval_eq (hc.depth.1.2 l) k' ((q.1.1, face (side l) k' q.1.2), θ)
  let r := ((q.1.1, face (side l) k' q.1.2), θ)
  rw [he]
  apply Eq.trans (b := ∑ i ∈ Tone.through (Transmit.depth c), mode i (charged k' i (c l)) r)
  · rw [render, cut, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : l.used i.k
    · rw [muted, ite_eq_left (e _ hi).1]
      rcases (e _ hi).2 with rfl | hz
      · rfl
      · simp [r, mode, Tone.cis, hz]
    · simp [r, muted, ite_apply, mode, charged, (hc.slot l i).2 hi _ hq]
  refine Complex.ext rfl ?_
  apply Complex.conj_eq_iff_im.mp
  rw [map_sum]
  have hop : Function.Involutive Tone.opp := by intro i; simp
  refine Finset.sum_bijective Tone.opp hop.bijective (by simp) (fun i _ => ?_)
  simp [r, mode, charged, (hc.slot l i).1 _ hq]

theorem mix_all (P : FilterKey) (hc : Fine h c) [Cur] (K : Scale) (l : Front) (q : Q)
    (hq : q.1.2 ∈ h.dom) (θ : ℝ)
    (e : ∀ f j, (Strand.front f l).used j → P j ∧ (θ = q.2 ∨ j = 0)) :
    mixdown c K.val P l q = (c.blend K.val q.1.1 l θ q.1.2 : ℂ) := by
  unfold mixdown Coil.blend
  rw [hc.render_all P K.val (.front .inner l) q (Hub.dilate_cyl.mpr (h.dom_cyl hq)) θ (e _)]
  by_cases hr : 0 < rad q.1.2
  · rw [hc.render_all P K.val (.front .outer l) q ⟨hq, hr⟩ θ (e _), Complex.ofReal_add]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    rfl
  · rw [veil_one (by price [apos K])]
    simp
    rfl

end Fine

/-! ## High tails -/

variable {x : ℋ Pt} {c : ℋ Coil}
local notation "m" => (cn k x)

theorem muted_rate {i : ℋ Tone} {P : ℋ FilterKey} {u : ℋ W}
    {s : ℋ ℝ} (hu : Ev (P i.k) → Rate K x m s u)
    (hi : K.g.Dom (fun [Cur] => (i.k : ℝ)) 1) (θ : ℋ ℝ) :
    Rate K ((0, x), θ) (qm m 1) s (muted P i u) := by
  by_cases h : Ev (P i.k = true)
  · apply (mode_rate (hu h) hi Dom.refl θ).congr
    evt [h]; simp [muted, h]
  · apply Sym.zero.congr
    evt [Ev.not_iff.mpr h] with h'
    simp only [muted, ite_eq_right h']
    exact .refl ..

private theorem large_tail (t : Site h K x) (hc : Ready h K c)
    (l : Strand) (hl : Ev (face (side l) k x ∈ l.lit h k))
    (std : ∀ i : Tone, Rate K x m (gain k i.n) (charged k i (c l) ∘ face (side l) k))
    {i : ℋ Tone} {N : ℕ} (hi : Ev (N ≤ i.n)) :
    Rate K x m (gain k N) (charged k i (c l) ∘ face (side l) k) := by
  by_cases high : ∀ n, Ev (n ≤ i.n)
  swap
  · push Not at high
    obtain ⟨n, hn⟩ := high
    obtain ⟨j, _, he⟩ := Ev.exists_mem_const (below n).finite_toSet
      ((Ev.not_iff.mpr hn).mono (fun h => mem_below.mpr (lt_of_not_ge h)))
    have hj : N ≤ j.n := Ev.const_iff.mp ((he.and hi).mono (fun h => h.1 ▸ h.2))
    apply ((std j).mono (gain_dom hj)).congr
    evt [he]; rw [he]
  have hs : Rate K x (fun _ => k^2) ((a ^ (-3/4:ℝ)) ^ i.n)
      (coef i (c l) ∘ face (side l) k) := by
    have h0 := (hc.slim i).size l _ hl
    generalize side l = f at *
    cases f with
    | outer => exact h0.cost (fun _ => by dominance only [])
    | inner =>
      refine pull (f := dilate k) (fit_dilate ?_) h0
      intro j
      by_cases j = 0 <;> simp only [factor, *, ↓reduceIte] <;> dominance only []
  refine recost (k⁻¹ ^ 2) (c := fun _ => k^2) (fun n => ?_) (fun j => ?_)
  · refine ((Sym.const (Dom.refl («a» := a ^ i.n))).smul hs).mono ?_
    apply Dom.of_le
    evt [high (N+32*n)] with hn
    price +logs only [K.one_lt, hn]
  · dominance only [t.cn_lo j]

abbrev Err (K : Scale) (x : ℋ Pt) (s : ℋ ℝ) (u : ℋ (Q → ℂ)) :=
  ∀ θ : ℋ ℝ, Rate K ((0, x), θ) (qm (cn K.val x) 1) s u

private theorem render_error (t : Site h K x) (hc : Ready h K c)
    (l : Strand) (hl : Ev (face (side l) k x ∈ l.lit h k))
    (std : ∀ i : Tone, Rate K x m (gain k i.n) (charged k i (c l) ∘ face (side l) k))
    (P : ℋ FilterKey) (N : ℕ) :
    Err K x (gain k N) (render c k P l - cut c k P l (below N)) := by
  intro θ
  let tail : ℋ (Finset Tone) := Tone.through (depth c) \ below N
  have cd : K.g.Dom (fun [Cur] => (tail.card : ℝ)) 1 := by
    apply Dom.trans («a» := ((depth c : ℝ)+1)^2 * 2)
    · apply Dom.of_le
      evt []
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (through_card (depth c))
    · dominance only [depth_dom hc]
  have sum : Rate K ((0, x), θ) (qm m 1) ((tail.card : ℝ)*gain k N)
      (fun q => ∑ i ∈ tail, muted P i (charged k i (c l) ∘ face (side l) k) q) := by
    apply sym_finsetSum_card
    intro i hi
    simp only [tail, Finset.mem_sdiff, Tone.mem_through, mem_below, not_lt] at hi
    obtain ⟨hi, hN⟩ := Ev.and_iff.mp hi
    refine muted_rate (fun _ => large_tail t hc l hl std hN) (Dom.trans ?_ (depth_dom hc)) θ
    apply Dom.of_le
    evt [hi]
    price only [hi, i.admits.1, i.admits.2.1]
  apply (sum.mono (by simpa using (cd.mul (Dom.refl («a» := gain k N))))).congr
  evt [fine hc] with hf
  refine Eventually.of_forall (fun q => ?_)
  simp only [render, cut, Pi.sub_apply, Finset.sum_apply]
  rw [← Finset.sum_sdiff_sub_sum_sdiff, sub_eq_self]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_sdiff, Tone.mem_through, not_le] at hi
  simp [muted, ite_apply, mode, charged, hf.depth.1.2 l i hi.2]

/-! ## Corner crossing -/

theorem cross_at (hc : Ready h K c) (f : Face) (l : Front)
    (i : Tone) (j : ℕ) :
    Ev (∀ y, a^i.n • term h f i.n (coef i (c (.front f l))) j (face f k y) =
      a^j • term h (flip f) j (cell j i.k i.δ (c (.front (flip f) l))) i.n
        (face (flip f) k y)) := by
  have go (r s : ℕ) :
      Ev (∀ y, a^r • term h .outer r (cell r i.k i.δ (c (.front .outer l))) s y =
        a^s • term h .inner s (cell s i.k i.δ (c (.front .inner l))) r (dilate k y)) := by
    evt [hc.spec.matching r s i.δ trivial trivial l i.k] with hh
    intro y
    have := hh (dilate k y)
    rw [← dilate_mul, show stepSize k ^ 4 = _ from a_four K, inv_mul_cancel₀ K.pos.ne',
      dilate_one] at this
    exact this
  cases f with
  | outer => simpa only [cell_self] using! go i.n j
  | inner =>
    evt [go j i.n] with h0
    simp only [cell_self] at h0
    exact fun y => (h0 y).symm

theorem face_surj (f : Face) (K : Scale) [Cur] :
    Function.Surjective (face f K.val) := by
  cases f with
  | outer => exact Function.surjective_id
  | inner =>
    intro y
    exact ⟨dilate K.val⁻¹ y, by rw [face, ← dilate_mul, mul_inv_cancel₀ K.pos.ne', dilate_one]⟩

abbrev same (i r : Tone) := i.k = r.k ∧ i.δ = r.δ

abbrev VoidTerm (h : Hub) (c : ℋ Coil) (f : Face) (l : Front) (i : Tone) (j : ℕ) :=
  Ev (term h f i.n (coef i (c (.front f l))) j = 0)

/-- Transfer vanishing of an opposite term; vacuous for missing tones. -/
theorem void_flip (hc : Ready h K c) {f : Face} {l : Front} {i : Tone} {j : ℕ}
    (hz : ∀ r : Tone, r.n = j → same r i → VoidTerm h c (flip f) l r i.n) :
    VoidTerm h c f l i j := by
  have h0 : Ev (term h (flip f) j (cell j i.k i.δ (c (.front (flip f) l))) i.n = 0) := by
    by_cases hj : Tone.Admits j i.k
    · simpa [VoidTerm, cell, ite_eq_left hj, Tone.n_ofNK hj] using hz (Tone.ofNK j i.k i.δ)
        (Tone.n_ofNK hj _) ⟨Tone.k_ofNK hj _, rfl⟩
    · simp [cell, hj]
  evt [h0, cross_at hc f l i j] with h0 he
  funext y
  obtain ⟨z, rfl⟩ := face_surj f K y
  have := he z
  rw [h0, Pi.zero_apply, smul_zero] at this
  exact (smul_eq_zero.mp this).resolve_left (pow_ne_zero _ (apos K).ne')

/-!
Double truncation has two indices: tone i, opposite order j.
The corner sum is symmetric: swap orders if the frequency remains
admissible. Otherwise leave the pair fixed; that term vanishes.
-/

section Corner

open Focus.Tone

private def mate (p : Tone × ℕ) : Tone × ℕ :=
  let (i, j) := p
  if Admits j i.k then (ofNK j i.k i.δ, i.n) else (i, j)

private theorem mate_invol : Function.Involutive mate := by
  rintro ⟨i, j⟩
  by_cases h : Admits j i.k
  · simp [mate, ite_eq_left h, n_ofNK h, k_ofNK h, ite_eq_left i.admits]
  · simp [mate, h]

private theorem mate_square (N : ℕ) (p : Tone × ℕ) :
    p ∈ below N ×ˢ Finset.range N ↔ mate p ∈ below N ×ˢ Finset.range N := by
  obtain ⟨i, j⟩ := p
  by_cases h : Admits j i.k
  · simp [mate, ite_eq_left h, n_ofNK h, and_comm]
  · simp [mate, h]

private def cellMode (h : Hub) (c : Coil) (k' : ℝ) (P : FilterKey) (l : Front)
    (f : Face) (i : Tone) (j : ℕ) :=
  muted P i ((step k'^i.n • term h f i.n (coef i (c (.front f l))) j) ∘ face f k')

/-- Double-truncated corner sum. -/
private def corner (h : Hub) (c : Coil) (k' : ℝ) (P : FilterKey) (l : Front)
    (f : Face) (N : ℕ) :=
  ∑ i ∈ below N, ∑ j ∈ Finset.range N, cellMode h c k' P l f i j

variable {P : ℋ FilterKey} {l : Front} {f : Face} {N : ℕ}

private theorem corner_flip (hc : Ready h K c) :
    Ev (corner h c k P l f N = corner h c k P l (flip f) N) := by
  simp only [corner, ← Finset.sum_product']
  refine (ev_forall_finset ?_).mono (Finset.sum_bijective mate mate_invol.bijective
    (mate_square N))
  rintro ⟨i, j⟩ _
  by_cases hv : Admits j i.k
  · evt [cross_at hc f l i j] with he
    funext q
    simp only [cell, ite_eq_left hv] at he
    simp only [cellMode, muted, ite_apply, mode, Tone.cis, Function.comp_apply, Pi.smul_apply,
      mate, ite_eq_left hv, n_ofNK hv, k_ofNK hv, δ_ofNK, he]
  · have hz (g : Face) : VoidTerm h c g l i j := void_flip hc (by
      rintro r rfl ⟨hk, _⟩
      rw [← hk] at hv
      exact (hv r.admits).elim)
    evt [hz f, hz (flip f)] with hf hg
    simp only [cellMode, mate, ite_eq_right hv, hf, hg, smul_zero]
    rfl

theorem common (hc : Ready h K c) (f : Face) (i : Tone) : Common h K c f i := by
  cases f
  · exact (hc.spec.outer i trivial).toCommon
  · exact (hc.spec.inner i trivial).toCommon

def priceTag (f : Face) (k' : ℝ) (x : Pt) (n j : ℕ) :=
  cash f k' x ^ n * cash (flip f) k' x ^ j

/-- How large a truncation error we allow, reading the expansion from
face f. Pay for high tails in the active region(s); when the opposite
face is active we must change faces, so also pay for both errors of
truncating to the corner (only at frequencies passing the filter). -/
structure Budget (K : Scale) (x : ℋ Pt) (f : Face) (P : ℋ FilterKey)
    (N : ℕ) (s : ℋ ℝ) : Prop where
  high : K.g.Dom (gain K.val N) s
  change (_ : On K x (flip f)) :
    Ev (1 ≤ K.val * rad x) ∧
      ∀ g (i : Tone), Ev (P i.k) → K.g.Dom (priceTag g K.val x i.n N) s

variable {s : ℋ ℝ}

theorem On.budget (o : On K x f) (t : Site h K x) (hs : K.g.Dom (gain k N) s) :
    Budget K x f P N s where
  high := hs
  change o' := by
    have both (g : Face) : On K x g := by cases g <;> cases f <;> assumption
    refine ⟨(both .outer).tail_ok rfl, fun g i _ => Dom.trans ?_ hs⟩
    simpa [priceTag] using ((t.cash_small g).pow i.n).mul ((both (flip g)).cash_gain N)

private theorem corner_error (hc : Ready h K c) (t : Site h K x)
    (b : Budget K x f P N s) (o : On K x (flip f)) (g : Face) :
    Err K x s (cut c k P (.front g l) (below N) - corner h c k P l g N) := by
  simp only [cut, corner, ← Finset.sum_sub_distrib]
  intro θ
  refine rate_sum _ (fun i _ => ?_)
  obtain ⟨hr, w⟩ := b.change o
  apply via (muted_rate (P := P) (i := i)
    (fun hi => (t.tail hr ((common hc g i).ph l) N).mono (w g i hi))
    (by dominance only []) θ)
  intro _ q
  cases hp : P i.k
  · simp [cellMode, muted, hp]
  · simp [cellMode, muted, hp, mode, charged, side, remainder, Finset.mul_sum, mul_sub]

private theorem exchange (hc : Ready h K c) (t : Site h K x)
    {g : Face} (b : Budget K x f P N s) (og : On K x g) :
    Err K x s (render c k P (.front g l) - cut c k P (.front f l) (below N)) := by
  intro θ
  have ren := (render_error t hc (.front g l) (t.lit og l)
    (fun i => t.charge og ((common hc g i).ph l)) P N θ).mono b.high
  have : g = f ∨ g = flip f := by cases f <;> cases g <;> simp [flip]
  rcases this with rfl | rfl
  · exact ren
  have cg (j : Face) := corner_error (l := l) hc t b og j θ
  apply ((ren.add (cg (flip f))).sub (cg f)).congr
  evt [corner_flip (P := P) (f := f) (l := l) (N := N) hc] with e
  refine Eventually.of_forall (fun q => ?_)
  rw [e]
  simp only [Pi.sub_apply]
  abel

/-- Both asymptotics for the blended, filtered fronts (one can even
extend a face's expansion over the other region with the right budget). -/
theorem mix_error (hc : Ready h K c) (t : Site h K x)
    (l : Front) (b : Budget K x f P N s) :
    Err K x s (mixdown c k P l - cut c k P (.front f l) (below N)) := by
  intro θ
  have ex (g : Face) (og : On K x g) := exchange (l := l) hc t b og θ
  by_cases hi : On K x .inner
  swap
  · apply (ex .outer ((inner_or_outer K x).resolve_left hi)).congr
    evt [veil_zero_germ hi] with e
    filter_upwards [site_cts.eventually e] with q hq
    simp [mixdown, hq]
  by_cases ho : On K x .outer
  swap
  · apply (ex .inner hi).congr
    evt [veil_one_germ ho] with e
    filter_upwards [site_cts.eventually e] with q hq
    simp [mixdown, hq]
  have v := space (c := 1) (rate_veil t) θ
  have w := (Sym.fixed 1).sub v
  have hh := (v.smul (ex .inner hi)).add (w.smul (ex .outer ho))
  simp only [one_mul] at hh
  apply via hh
  intro _ q
  simp only [Pi.sub_apply, mixdown, smul_sub, sub_smul, one_smul]
  abel

end Corner

/-! ## Unfiltered real fields -/

open ER Veil

/-- Linear asymptotic approximation: stronger than RealRep. -/
abbrev Close (K : Scale) (f : Face) (x : ℋ Pt) := Model K f x (fun _ => 1)

variable {f : Face}

theorem Close.rep {U : ℋ Sheet} {u : ℋ (Q → ℝ)}
    (hu : Close K f x U u) : RealRep K f x U u :=
  ⟨hu.coef, fun N θ => raise (hu.error N θ) (one_rootInv N)⟩

private theorem front_close (hc : Ready h K c) (t : Site h K x) (o : On K x f)
    (l : Front) (φ : Q → ℝ)
    (hp : ∀ q g j, (Strand.front g l).used j → φ q = q.2 ∨ j = 0) :
    Close K f x (c (.front f l)) (fun q => c.blend k q.1.1 l (φ q) q.1.2) where
  coef i := t.charge o ((common hc f i).ph l)
  error N θ := by
    apply (mix_error hc t l (o.budget t (P := allFreq) (N := N) Dom.refl) θ).congr
    evt [fine hc, t.dom] with hf hx
    filter_upwards [site_cts.eventually (h.open_dom.mem_nhds hx)] with q hq
    rw [cut_all, Pi.sub_apply, Pi.sub_apply,
      hf.mix_all allFreq K _ q hq _ (fun g j h => ⟨rfl, hp q g j h⟩)]
    rfl

theorem close_singular (hc : Ready h K c) (t : Site h K x) (o : On K x f) (l : IdS) :
    Close K f x (c.sing f l) (fun q => singular c k l q.1) :=
  front_close hc t o (.sing l) (fun _ => 0) (fun _ _ _ hj => .inr hj)

theorem close_chi (hc : Ready h K c) (t : Site h K x) (o : On K x f) (B : Branch) :
    Close K f x (c.chi f B) (fun q => chi c k B q.1) :=
  front_close hc t o (.chi B) (fun _ => 0) (fun _ _ _ hj => .inr hj)

theorem close_loud (hc : Ready h K c) (t : Site h K x) (o : On K x f) (l : IdS) :
    Close K f x (c.amp f l) (loud c k l) :=
  front_close hc t o (.amp l) (fun q => q.2) (fun _ _ _ _ => .inl rfl)

theorem regular_price (t : Site h K x) {U : ℋ Sheet} {i : Tone}
    (hu : Regular K.g h.dom (coef i U)) :
    Rate K x m (a ^ i.n) (charged k i U) :=
  ((Sym.const (Dom.refl («a» := a ^ i.n))).smul
    ((hu.estimates x t.dom).cost t.cn_lo)).mono (by simp [Dom.refl])

/-- Outer-side approximation for backgrounds everywhere, including the
axis. -/
theorem close_background (hc : Ready h K c) (t : Site h K x) (l : BG) :
    Close K .outer x (c (.bg l)) (fun q => backdrop c k l q.1) := by
  have std (i : Tone) : Rate K x m (gain k i.n) (charged k i (c (.bg l))) :=
    (regular_price t ((hc.spec.bg i trivial).regular l)).mono (by dominance only [])
  refine ⟨std, fun N θ => ?_⟩
  apply (render_error t hc (.bg l) t.dom std allFreq N θ).congr
  evt [fine hc, t.dom] with hf hx
  filter_upwards [site_cts.eventually (h.open_dom.mem_nhds hx)] with q hq
  rw [cut_all, Pi.sub_apply, Pi.sub_apply,
    hf.render_all allFreq k (.bg l) q hq 0 (fun _ hj => ⟨rfl, .inr hj⟩)]
  rfl

/-! ## Taylor inset

Compare outer and inner partial sums on the entire inner region by
regrouping. The j-th Taylor term from an outer tone of degree n appears
in the inner expansion with degree n+4j; this determines the inner tone
(`lift`). Reindex to give the inner expansion grouped along these Taylor
polynomials; then Taylor's theorem gives the comparison right through the axis.
-/

private def lift (i : Tone) (j : ℕ) : Tone := ⟨i.p+2*j, i.m+2*j, i.δ⟩
@[simp] private theorem lift_n (i : Tone) (j : ℕ) : (lift i j).n = i.n+4*j := by
  simp only [lift, Tone.n]; omega
@[simp] private theorem lift_freq (i : Tone) (j : ℕ) : (lift i j).k = i.k := by
  simp [lift, Tone.k]
@[simp] private theorem lift_bit (i : Tone) (j : ℕ) : (lift i j).δ = i.δ := rfl

private def length (N : ℕ) (i : Tone) := (N+3-i.n)/4

open Finset in
private theorem sum_lift {G : Type} [AddCommMonoid G]
    (N : ℕ) (v : Tone → ℕ → G)
    (hv : ∀ i j, ¬Tone.Admits (i.n-4*j) i.k → v i j = 0) :
    (∑ i ∈ below N, ∑ j ∈ Finset.range (i.n/4+1), v i j) =
    ∑ i ∈ below N, ∑ j ∈ Finset.range (length N i), v (lift i j) j := by
  rw [sum_sigma', sum_sigma', ← sum_filter_of_ne (p := fun r =>
    Tone.Admits (r.1.n-4*r.2) r.1.k)]
  swap
  · intro r _ hne
    exact of_not_not (fun hn => hne (hv _ _ hn))
  symm
  refine sum_bij' (fun r _ => ⟨lift r.1 r.2, r.2⟩)
    (fun r _ => ⟨Tone.ofNK (r.1.n-4*r.2) r.1.k r.1.δ, r.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [mem_sigma, mem_filter, Finset.mem_range, mem_below, length]
  · rintro r ⟨hi, hj⟩
    rw [lift_n, lift_freq, Nat.add_sub_cancel]
    exact ⟨⟨by omega, by omega⟩, r.1.admits⟩
  · rintro r ⟨⟨hi, hj⟩, ha⟩
    rw [Tone.n_ofNK ha]
    omega
  · rintro ⟨i, j⟩ _
    simp
  · rintro ⟨i, j⟩ ⟨⟨_, hj⟩, ha⟩
    dsimp at *
    congr 1
    exact Tone.ext' (by rw [lift_n, Tone.n_ofNK ha]; omega)
      (by rw [lift_freq, Tone.k_ofNK ha]) rfl

private def chunks (k' : ℝ) (U : Sheet) (N : ℕ) (i : Tone) : W :=
  ∑ j ∈ Finset.range (length N i), k'⁻¹ ^ j • (spatial j (coef i U) ∘ dilate k')

private theorem inset_part [Cur] (U : Sheet) (N : ℕ) :
    part .inner k (inset U) N =
      ∑ i ∈ below N, mode i (a^i.n • chunks k U N i) := by
  funext q
  have e (i : Tone) : coef i (inset U) =
      ∑ j ∈ Finset.range (i.n/4+1), spatial j (cell (i.n - 4*j) i.k i.δ U) := rfl
  simp only [part, mode, charged, Function.comp_apply, e, Finset.sum_apply,
    Pi.smul_apply, Finset.smul_sum, Finset.mul_sum, face]
  rw [sum_lift]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [chunks, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, Finset.mul_sum,
      Function.comp_apply, Tone.cis, lift_n, lift_freq, lift_bit, Nat.add_sub_cancel, cell_self]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_mul, a_four, mul_smul]
  · intro i j hn
    simp [cell, hn]

private theorem inset_error {U : ℋ Sheet} (hu : ∀ i, Regular K.g h.dom (coef i U))
    (t : Site h K x) (o : On K x .inner) (N : ℕ) :
    Err K x (gain k N) (part .outer k U N - part .inner k (inset U) N) := by
  intro θ
  simp only [inset_part]
  unfold part
  simp only [← Finset.sum_sub_distrib]
  refine rate_sum _ (fun i _ => ?_)
  have hr : Rate K x m (gain k N)
      (a^i.n • (coef i U - chunks k U N i)) := by
    apply ((Sym.const (Dom.refl («a» := a ^ i.n))).smul
      (t.taylor (hu i) (length N i))).mono
    have hj : N ≤ i.n + 4 * length N i := by unfold length; omega
    dominance only [hj, o.s_inner]
  apply via (mode_rate (i := i) hr (by dominance only []) Dom.refl θ)
  intro _ q
  simp [mode, face, charged, mul_sub]

theorem RealRep.localize {U : ℋ Sheet} {u : ℋ (Q → ℝ)}
    (hr : RealRep K .outer x U u) (hu : ∀ i, Regular K.g h.dom (Rows.coef i U))
    (t : Site h K x) (o : On K x f) :
    RealRep K f x (f.ofSmooth U) u := by
  cases f with
  | outer => exact hr
  | inner =>
    have silk (z : Tick) : Silk K.g h.dom z U := fun i _ => hu i
    refine ⟨fun i => t.charge o ((silk _).lift t.good .inner i le_rfl), fun N θ => ?_⟩
    apply via ((hr.error N θ).add (raise (inset_error hu t o N θ) (one_rootInv N)))
    intro _ q
    simp [Face.ofSmooth]

/-! ## Representations for further algebra -/

namespace RealRep

theorem weight (t : Site h K x) (o : On K x f) :
    RealRep K f x (Face.const (f.cut h)) (fun q => Coil.weight h k q.1.2) := by
  apply spatial_const t.weight
  cases f
  · evt [o.rim] with hr
    have hc : ContinuousAt (dilate k) x := cat_dilate.continuousAt
    have r : 1 ≤ rad (dilate k x) := by rw [rad_dilate K.pos.le]; exact hr.le
    filter_upwards [hc.eventually (cut_germ (h := h) r)] with y hy
    rw [Coil.weight, hy, selector_dilate K.pos]
    rfl
  · exact Ev.all (.refl ..)

end RealRep

open RealRep

theorem backdrop_rep (hc : Ready h K c) (t : Site h K x)
    (o : On K x f) (l : BG) :
    RealRep K f x (f.ofSmooth (c (.bg l))) (fun q => backdrop c k l q.1) :=
  (close_background hc t l).rep.localize
    (fun i => (hc.spec.bg i trivial).regular l) t o

theorem mixed_rep (hc : Ready h K c) (t : Site h K x) (o : On K x f) :
    RealRep K f x (c.mix h f) (fun q => joint h c k q.1) :=
  let w := weight t o
  (w.mul (close_chi hc t o _).rep).add ((one.sub w).mul (close_chi hc t o _).rep)

theorem mean_rep (hc : Ready h K c) (t : Site h K x) (o : On K x f) (l : IdS) :
    RealRep K f x (c.slow f l) (fun q => mean c k q.1 l) :=
  (backdrop_rep hc t o (.bulk l)).add (close_singular hc t o l).rep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit
