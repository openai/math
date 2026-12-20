module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Pays

public section
set_option maxHeartbeats 60000
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory Atlas

variable {W : Coh} {G : QGroup} {R : Rotor W G} {A : W.C.Ob}
variable {u : Ultrafilter ℝ} {X : W.G.Cut} {q L M : ℝ}

/-- Credit for a constraint: retain relaxed-objective bounds up to loss L. -/
structure Credit (W : Coh) (A : W.C.Ob) (X : W.G.Cut) (q : ℝ)
    (s : ℝ → W.G.Cut) (L : ℝ) : Prop where
  visible : W.VisibleSeq A s
  move {u : Ultrafilter ℝ} {y r} : u.toFilter ≤ atTop →
    W.VisibleSeq A y → (∀ n, y n ≤ X) → Pays W u A q y r →
    Pays W u A q (y ⊓ s) (r - L)

namespace Credit
variable {s t : ℝ → W.G.Cut}

lemma full (a : W.Bundle A) (X) (q : ℝ) :
    Credit W A X q (fun _ => (W.η.ob A).full) 0 :=
  ⟨a.visible_full.seq, fun _ h _ p => by rwa [inf_of_le_left h.le, sub_zero]⟩

lemma inf (h : Credit W A X q s L) (k : Credit W A X q t M) :
    Credit W A X q (s ⊓ t) (L + M) where
  visible := h.visible.inf k.visible
  move hu hy he p := by
    rw [← inf_assoc, ← sub_sub]
    exact k.move hu (hy.inf h.visible) (fun n => inf_le_of_left_le (he n))
      (h.move hu hy he p)

lemma of_tendsto [W.Metric] {ι : Type*} {m : Filter ι} [m.NeBot] {f : ι → ℝ}
    (h : ∀ i, Credit W A X (f i) s L)
    (ht : Tendsto f m (𝓝 q)) : Credit W A X q s L where
  visible := (h (Filter.nonempty_of_neBot m).some).visible
  move {u y r} hu hy he p := by
    apply Pays.of_tendsto (m := m)
      (fun i => ((h i).move hu hy he (p.switch hy (f i))).switch (hy.inf (h i).visible) q)
    simpa using ((((ht.sub_const q).mul_const (ulen u y)).const_add r).sub_const L).add
      ((ht.const_sub q).mul_const (ulen u (y ⊓ s)))

lemma of_approx (v : W.VisibleSeq A s)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t, Credit W A X q t L ∧ ∀ n, dist (s n) (t n) ≤ ε) :
    Credit W A X q s L where
  visible := v
  move {u y r} hu hy he p := by
    refine Pays.of_approx (fun ε hε => ?_)
    obtain ⟨t,k,d⟩ := h ε hε
    refine ⟨_, _, k.move hu hy he p, fun n => ?_, le_add_of_nonneg_right hε.le⟩
    exact (dist_inf_le ..).trans (by simpa using d n)

end Credit

private lemma tendsto_min_of_lower {f : ℝ → ℝ} {r : ℝ}
    (h : ∀ s < r, ∀ᶠ n in u.toFilter, s < f n) :
    Tendsto (fun n => min r (f n)) u.toFilter (𝓝 r) :=
  tendsto_order.mpr ⟨fun _ hs => (h _ hs).mono fun _ => lt_min hs,
    fun _ hs => .of_forall fun _ => min_lt_of_left_lt hs⟩

/-- Improved bound after meeting successive cheap tests. -/
lemma Pays.chain [W.Metric] [R.Atlas] [R.Audit]
    (a : W.Neutral A) (hu : u.toFilter ≤ atTop)
    (N : ℕ) (z s : ℕ → ℝ → W.G.Cut)
    (vz : W.VisibleSeq A (z 0)) (vs : ∀ i, W.VisibleSeq A (s i))
    (hs : ∀ i, W.Cheap A u (s i))
    (step : ∀ i, z (i+1) = z i ⊓ s i)
    {b : ℝ} (hb : 0 < b) {f : Z G → ℝ} (hf : Integrable f (kappa G))
    (hl : q * (ulen u (z 0) - ulen u (z N)) - L ≤ ∫ θ, f θ ∂kappa G)
    (hd : ∀ g : R.rotation.Germ, g.U = u →
      f g.z ≤ ∑ i ∈ Finset.range N, R.disc g b A (z i) (s i))
    {r : ℝ} (h : Pays W u A q (z 0) r) :
    Pays W u A q (z N) (r - L) := by
  -- Regular approximants for start and steps.
  obtain ⟨x,hx,d,ht,he⟩ := h.witness vz
  choose S hS hcheap using fun i => Approximant.of_cheap a (vs i) (hs i)
  let Z' := Nat.rec (motive := fun _ => ℝ → W.G.Cut) x (fun i y => y ⊓ S i)
  have ha i : Approximant W u A (z i) (Z' i) := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [step]; exact ih.inf (hS i)
  -- Apply discrepancy audit on these regular paths.
  have hbnd := Audit.lower (R := R) N Z' S hb hu
    (fun i _ => (ha i).reg) (fun i _ => (hS i).reg) f hf
    (fun g e => (hd g e).trans_eq (Finset.sum_congr rfl fun i _ => (ha i).disc (hS i) e hb))
  have hsur := tendsto_min_of_lower (fun r hr => hbnd r (lt_of_lt_of_le hr hl))
  have hc := tendsto_finsetSum (Finset.range N) (fun i _ => hcheap i)
  have ht' := ht.add (hsur.add hc)
  rw [Finset.sum_const_zero, add_zero, mul_sub,
    show ∀ x y, r - x + (x - y - L) = r - L - y from fun _ _ => by ring] at ht'
  apply Pays.of_witness (ha N) ht'
  -- Telescope surpluses.
  intro n
  refine (add_le_add (he n) (add_le_add (min_le_right ..) le_rfl)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply le_of_sub_nonneg
  rw [← sub_sub]
  change 0 ≤ W.deg A (Z' N n) - W.deg A (Z' 0 n) - _
  rw [← Finset.sum_range_sub (fun i => W.deg A (Z' i n))]
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ W.deg A (Z' i n ⊓ S i n) - _
  rw [surplus, sub_add_cancel]
  exact sub_le_sub (add_le_of_nonpos_right (a.le (((ha i).reg n).sup ((hS i).reg n)))) le_rfl

private lemma gap_telescope {α : Type*} [ValLat α] {x y : α} (h : y ≤ x) (U : α) :
    gap x (y ⊔ (U ⊓ x)) ≤ gap x U - gap y U := by
  rw [gap_of_ge (sup_le h inf_le_right), gap_eq x U, inf_comm x U]
  have hle := gap_anti_right y (show U ⊓ x ≤ U from inf_le_left)
  rw [gap_eq_sup y (U ⊓ x)] at hle
  linarith only [hle]

variable [R.Atlas]

private lemma leak_telescope (g : R.rotation.Germ)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) (U : Lat g B A)
    {z s} (vz : W.VisibleSeq A z) (vs : W.VisibleSeq A s)
    (hle : shorter b (U ⊓ pin g B A z) ≤ pin g b A s) :
    R.leak g b A z s ≤ gap (pin g B A z) U - gap (pin g B A (z ⊓ s)) U := by
  apply le_trans _ (gap_telescope
    (pin_mono g (hb.trans_le hB) (vz.inf vs) vz inf_le_left) U)
  rw [← gap_pin g hb vz vs, ← shorter_pin g hb hB vz]
  apply le_trans _ (gap_shorter hb hB vz.bundle ..)
  apply gap_anti_right
  rw [shorter_sup hb hB vz.bundle, shorter_pin g hb hB (vz.inf vs)]
  exact sup_le (pin_mono g hb (vz.inf vs) vs inf_le_right) hle

/-- Descending chain with local certificates. -/
structure Channel (R : Rotor W G) [R.Atlas] (A : W.C.Ob) (X : W.G.Cut)
    (N : ℕ) (s : ℕ → ℝ → W.G.Cut) (rate err : Profile G) : Prop where
  base : W.Visible A X
  visible (i) : W.VisibleSeq A (s i)
  cheap (i) : W.Cheap A atTop (s i)
  start : s 0 = fun _ => (W.η.ob A).full
  down (i) : s (i+1) ≤ s i
  flow (g : R.rotation.Germ) : 0 < rate g.z →
    ∃ (B : ℝ) (_ : rate g.z ≤ B) (U : Lat g B A),
      gap (pin g B A (fun _ => X)) U ≤ err g.z ∧
      ∀ i < N, shorter (rate g.z) (U ⊓ pin g B A (s i)) ≤
        pin g (rate g.z) A (s (i+1))

namespace Channel
variable {N : ℕ} {s : ℕ → ℝ → W.G.Cut} {rate err : Profile G}
variable (h : R.Channel A X N s rate err)
include h

lemma total (g : R.rotation.Germ)
    (z : ℕ → ℝ → W.G.Cut) (vz : ∀ i, W.VisibleSeq A (z i))
    (hle : ∀ n, z 0 n ≤ X) (hs : ∀ i, z i ≤ s i)
    (step : ∀ i, z (i+1) = z i ⊓ s (i+1))
    {L} (hL : rate.height < L) :
    rate g.z * (ulen g.U (z 0) - ulen g.U (z N)) - err g.z ≤
      ∑ i ∈ Finset.range N, R.disc g L A (z i) (s (i+1)) := by
  rcases (rate.nonneg g.z).eq_or_lt with e|hb
  · rw [← e, zero_mul]
    exact (sub_nonpos.mpr (err.nonneg _)).trans <| Finset.sum_nonneg fun i _ =>
      disc_nonneg g (rate.height_nonneg.trans_lt hL) (vz i) (h.visible _)
  obtain ⟨B,hB,U,herr,hw⟩ := h.flow g hb
  have pB := hb.trans_le hB
  let cost i := gap (pin g B A (z i)) U
  have hc : cost 0 - cost N ≤ err g.z :=
    (sub_le_self _ (gap_nonneg ..)).trans
      ((gap_mono_left (pin_mono g pB (vz _) h.base.seq hle) U).trans herr)
  apply (sub_le_sub le_rfl hc).trans
  rw [← Finset.sum_range_sub' cost,
    ← Finset.sum_range_sub' (fun i => ulen g.U (z i)), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  apply le_trans _ (disc_mono g hb (vz i) (h.visible _) ((rate.le_height _).trans hL.le))
  dsimp only [cost]
  rw [disc, step]
  apply sub_le_sub le_rfl
  exact leak_telescope g hb hB U (vz i) (h.visible _)
    ((shorter_mono g hb hB h.base.bundle
      (inf_le_inf le_rfl (pin_mono g pB (vz i) (h.visible i) (hs i)))).trans
        (hw i (Finset.mem_range.mp hi)))

lemma credit [R.Audit] [W.Metric] (a : W.Neutral A) :
    Credit W A X rate.mass (s N) err.mass where
  visible := h.visible _
  move {u y r} hu hy he p := by
    obtain ⟨L,hL⟩ := exists_gt rate.height
    let z i := y ⊓ s i
    have vz i : W.VisibleSeq A (z i) := hy.inf (h.visible _)
    have start : z 0 = y := by dsimp only [z]; rw [h.start, inf_of_le_left hy.le]
    have step i : z (i+1) = z i ⊓ s (i+1) := by
      dsimp only [z]
      rw [inf_assoc, inf_of_le_right (h.down i)]
    rw [← start] at he p
    have hf := rate.integrable.mul_const (ulen u (z 0) - ulen u (z N))
    refine Pays.chain (R := R) a hu N z (fun i => s (i+1)) (vz 0) (fun _ => h.visible _)
      (fun _ => Tendsto.mono_left (h.cheap _) hu) step (rate.height_nonneg.trans_lt hL)
      (hf.sub err.integrable) ?_ ?_ p
    · rw [integral_sub' hf err.integrable, integral_mul_const]
      exact le_rfl
    · rintro g rfl
      exact h.total g z vz he (fun _ => inf_le_right) step hL

end Channel
end OAI.NumberTheory.BSD.RADCOM.Rotor
