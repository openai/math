module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally

/-!
# Prices of wave emissions

In ADS (`bchirp` etc) inputs to the palette include wave amplitudes
and program insertions. Here is the elementary price accounting for
a pen -- it doesn't use any PDEs, or even the geometry of a stave.
There is a small price loss (on the scale of a pen shelf), accounting
for possible negative prices in the templates. We have:

* Weighted estimates, charging a wage per stamp.
* Consequently, in the meter economy, sufficient price per degree and
  a truncation estimate.
* Also more elementary bounds on total playback or its change with the
  program.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pen ZoomCalc

/-! ## Pricing ingredients -/

variable [Zoom] {s : Staff} {p p' : Ink K KC} {r : ℝ}

/-- Template price condition at a point. -/
def Fair (fee : ℝ) (a : Page s) : Prop :=
  ∀ n : Nib s, n.Active → Price (-fee) (a n).base ∧ Price 0 (a n).flare

/-- Uniform lower bound for ink prices on actual lanes. -/
def Rent (s : Staff) (r : ℝ) (p : Ink K KC) : Prop :=
  ∀ (i : s.Lane) e t z, Price r (p i e t z)

theorem Rent.zero (s : Staff) (r : ℝ) : Rent s r 0 := fun _ _ _ _ => Price.zero

theorem Rent.mono (h : Rent s r p) {q : ℝ} (hqr : q ≤ r) : Rent s q p :=
  fun i e t z => (h i e t z).mono hqr

/-- Trial ink strictly small. Thus the twist by a trial factor works
at zero price, even at negative powers. -/
def Mild (f : Fog s) : Prop :=
  ∀ (i : s.Lane) e t z, High 0 (f.trial i e t z)

theorem Mild.zero {s : Staff} : Mild (0 : Fog s) := fun _ _ _ _ => High.zero

section
variable {f : Fog s} {g : Glyph} {i : s.Lane} {e t : Bool} {n : Nib s}

theorem mark_price (hg : Price 0 g.flare) (hp : Price r (p i e t g.take)) :
    Price r (g.mark f i e p t) :=
  ((((Price.intCast _).mul (.phase _)).mul (.wave _)).mul hg.ofK |>.mul hp).mono (by simp)

theorem spot_price (hg : Price 0 g.flare) (hp : Price r (p n.lane n.wing t g.take)) :
    Price r (g.spot f n p t) := by
  unfold Glyph.spot
  split
  · exact (hg.ofK.mul hp).mono (by simp)
  · exact ((Price.intCast _).mul (mark_price hg hp)).mono (by simp)

theorem Mild.trial (hf : Mild f) (hg : Price 0 g.flare) :
    ExactPrice 0 (g.trial f i e) :=
  ExactPrice.one.add (High.sum fun t _ => by
    obtain ⟨_, ht, hp⟩ := hf i e t g.take
    exact (mark_price hg hp).high ht)

private theorem zpower {x : KC} (hx : ExactPrice 0 x) (k : ℤ) : Price 0 (x ^ k) := by
  cases k with
  | ofNat n => simpa using (hx.pow n).price
  | negSucc n => simpa using (hx.pow (n+1)).inv.price

theorem Mild.twist (hf : Mild f) (hg : Price 0 g.flare) {h : Label} :
    Price 0 (g.twist f i e h) := by
  unfold Glyph.twist
  refine ((Price.wave _).mul (q := 0) ?_).mono (by simp)
  split
  · exact .one
  · exact zpower (hf.trial hg) _

private theorem factorial (k : ℕ) : Low 0 (k.factorial : KC) := by
  have h : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simpa using (ExactPrice.real h).ofK.low

variable {j : Bool → ℕ}

theorem extra_price {w : Bool → ℝ} (hg : Price 0 g.flare)
    (hw : ∀ t, Price (w t) (p n.lane n.wing t g.take)) :
    Price (∑ t, j t • w t) (g.extra f n p j) :=
  Price.prod fun t _ => (((spot_price hg (hw t)).pow _).div (factorial _)).mono (by simp)

theorem Rent.extra (hp : Rent s 0 p) (hg : Price 0 g.flare) :
    Price 0 (g.extra f n p j) :=
  (Counter.extra_price (w := fun _ => 0) hg (fun _ => hp ..)).mono (by simp)

/-! ## Changes in ink -/

theorem spot_sub (hg : Price 0 g.flare)
    (hd : g.flare ≠ 0 →
      Price r (p n.lane n.wing t g.take - p' n.lane n.wing t g.take)) :
    Price r (g.spot f n p t - g.spot f n p' t) := by
  by_cases he : g.flare = 0
  · simp [Glyph.spot, Glyph.mark, he]
  rw [show g.spot f n p t - g.spot f n p' t = g.spot f n (p-p') t by
    unfold Glyph.spot Glyph.mark; split <;> simp [mul_sub]]
  exact spot_price hg (hd he)

private def Paired (r a : ℝ) (x y : KC) : Prop :=
  Price a x ∧ Price a y ∧ Price (a+r) (x-y)

namespace Paired
variable {x y z u : KC} {a b : ℝ}

private theorem same (hx : Price a x) : Paired r a x x := ⟨hx, hx, by simp⟩

private theorem mul (h : Paired r a x y) (k : Paired r b z u) :
    Paired r (a+b) (x*z) (y*u) :=
  ⟨h.1.mul k.1, h.2.1.mul k.2.1,
    Price.sub_trans (b := y*z)
      (by rw [← sub_mul, add_right_comm]; exact h.2.2.mul k.1)
      (by rw [← mul_sub, add_assoc]; exact h.2.1.mul k.2.2)⟩

private theorem pow (h : Paired r a x y) (k : ℕ) : Paired r (k • a) (x^k) (y^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, zero_smul]; exact same .one
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul h

private theorem div (h : Paired r a x y) (hz : Low 0 z) : Paired r a (x/z) (y/z) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_zero a]
  exact h.mul (same (hz.inv.mono (by simp)))

private theorem pair {c : Bool → ℝ} {a b : Bool → KC}
    (h : ∀ t, Paired r (c t) (a t) (b t)) :
    Paired r (∑ t, c t) (∏ t, a t) (∏ t, b t) := by
  rw [Fintype.prod_bool, Fintype.prod_bool, Fintype.sum_bool]
  exact (h _).mul (h _)

end Paired

theorem extra_delta {w : Bool → ℝ} (hg : Price 0 g.flare)
    (hp : ∀ t, Price (w t) (p n.lane n.wing t g.take))
    (hp' : ∀ t, Price (w t) (p' n.lane n.wing t g.take))
    (hd : g.flare ≠ 0 → ∀ t,
      Price (w t + r) (p n.lane n.wing t g.take - p' n.lane n.wing t g.take)) :
    Price ((∑ t, j t • w t) + r) (g.extra f n p j - g.extra f n p' j) := by
  refine (Paired.pair (fun t => (Paired.pow ?_ _).div (factorial _))).2.2
  exact ⟨spot_price hg (hp _), spot_price hg (hp' _), spot_sub hg (fun h => hd h _)⟩

theorem extra_sub (hg : Price 0 g.flare) (hp : Rent s 0 p) (hp' : Rent s 0 p')
    (hd : g.flare ≠ 0 → ∀ t,
      Price r (p n.lane n.wing t g.take - p' n.lane n.wing t g.take)) :
    Price r (g.extra f n p j - g.extra f n p' j) := by
  exact (extra_delta (w := fun _ => 0) (r := r) hg (fun _ => hp ..) (fun _ => hp' ..)
    (fun h t => by simpa using hd h t)).mono (by simp)

/-- A muted lane does not play with zero ink. -/
theorem muted_write (hm : s.muted n.lane) (hj : n.Takes j) {d : Drum KC} :
    g.write f n d 0 j = 0 := by
  have hs : n.solo := (Bool.and_eq_true _ _ |>.mp hm).1
  have hz : j n.neg = 1 := by
    rcases hj.2.2 hs with rfl | h
    · exact MI.basis_self _
    · rw [h.2] at hm
      contradiction
  have he : g.extra f n 0 j = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ n.neg) (by simp [Glyph.spot, hs, hz])
  rw [Glyph.write, he, mul_zero, zero_smul]

end

/-! ## Annual emissions -/

variable [Request] [Design] [Forecast] {y : Year}

/-- Assigning wages to stamps. Wave wages are funded by the baseline
amplitudes; marker wages are funded by the programs. -/
structure Wage (y : Year) (a : Year.Cell) (p : Ink K KC)
    (w : Coin (Print.staff y.menu).size → ℝ) : Prop where
  wave (c) : c.Wave → w c ≤ y.batchFare a c.batch
  mark (i : (Print.staff y.menu).Lane) (e t z) :
    Price (w (.marker ((Print.staff y.menu).batch i) t)) (p i e t z)

variable {a : Year.Cell} {n : Nib (Print.staff y.menu)} {l : Leaflet K}
variable {f : Fog (Print.staff y.menu)} {w : Coin (Print.staff y.menu).size → ℝ}

theorem Wage.leaf (hw : Wage y a p w) (n : Nib (Print.staff y.menu)) :
    w n.leaf ≤ y.batchFare a n.batch := by
  unfold Nib.leaf
  rcases n.batch with ⟨_ | _, _⟩ <;> exact hw.wave _ rfl

theorem Wage.marker (hw : Wage y a p w) (n : Nib (Print.staff y.menu)) (t z) :
    Price (w (n.marker t)) (p n.lane n.wing t z) :=
  hw.mark ..

namespace Fair

variable {fee : ℝ} {b : Page (Print.staff y.menu)} (hb : Fair fee b)
variable (hl : l.Good y) (hf : Mild f)
include hb hl hf

theorem dial (hn : n.Active) :
    Price (y.batchFare a n.batch) ((b n).dial f n (l.drum y.menu a)) := by
  unfold Glyph.dial
  refine (((hl.drum ..).price.mul (hf.twist (hb n hn).2)).mul (q := 0) ?_).mono
    (by simp [Nib.batch])
  split
  · exact .wave _
  · exact .one

variable {σ : Type} [Finite σ] {stamp : Coin (Print.staff y.menu).size → σ} {v : σ → ℝ}

theorem write (hn : n.Active) (hw : Wage y a p (v ∘ stamp)) (j) :
    Price (MI.weight v (n.degree stamp j) - fee) ((b n).write f n (l.drum y.menu a) p j) := by
  rw [n.degree_weight]
  have hd := (hb.dial hl hf hn).mono (hw.leaf n)
  have hg := hb n hn
  exact (hd.mul (extra_price (w := fun t => v (stamp (n.marker t))) hg.2 (fun t => hw.marker n t _))).smul
    hg.1

/-- Given wages, price per stamp adds (even without injectivity).
Fee paid once per emission, not per program insertion. -/
theorem emit (hw : Wage y a p (v ∘ stamp)) (d : MI σ) :
    Price (MI.weight v d - fee) (b.emit f (l.drum y.menu a) p stamp d) :=
  Price.sum fun n _ => by
    split
    · rename_i hn
      have h := hb.write hl hf hn.2.1 hw (n.counts stamp d)
      rwa [hn.1] at h
    · exact .zero

theorem write_delta (hn : n.Active)
    (hw : Wage y a p (v ∘ stamp)) (hw' : Wage y a p' (v ∘ stamp))
    (hd : (b n).base ≠ 0 → (b n).flare ≠ 0 → ∀ t,
      Price (v (stamp (n.marker t)) + r)
        (p n.lane n.wing t (b n).take - p' n.lane n.wing t (b n).take))
    (j) :
    Price (MI.weight v (n.degree stamp j) - fee + r)
      ((b n).write f n (l.drum y.menu a) p j - (b n).write f n (l.drum y.menu a) p' j) := by
  unfold Glyph.write
  rw [← sub_smul, ← mul_sub]
  by_cases hz : (b n).base = 0
  · rw [hz, smul_zero]
    exact .zero
  rw [n.degree_weight, sub_eq_add_neg, add_right_comm, add_assoc _ _ r]
  have hg := hb n hn
  exact (((hb.dial hl hf hn).mono (hw.leaf n)).mul
    (extra_delta hg.2 (fun t => hw.marker n t _) (fun t => hw'.marker n t _) (hd hz))).smul hg.1

theorem emit_sub
    (hw : Wage y a p (v ∘ stamp)) (hw' : Wage y a p' (v ∘ stamp))
    (hd : ∀ n : Nib (Print.staff y.menu), n.Active →
      (b n).base ≠ 0 → (b n).flare ≠ 0 → ∀ t,
        Price (v (stamp (n.marker t)) + r)
          (p n.lane n.wing t (b n).take - p' n.lane n.wing t (b n).take))
    (d : MI σ) :
    Price (MI.weight v d - fee + r)
      (b.emit f (l.drum y.menu a) p stamp d - b.emit f (l.drum y.menu a) p' stamp d) := by
  simp only [Page.emit, ← Finset.sum_sub_distrib]
  refine Price.sum fun n _ => ?_
  split
  · rename_i hn
    have h := hb.write_delta hl hf hn.2.1 hw hw' (hd n hn.2.1) (n.counts stamp d)
    rwa [hn.1] at h
  · rw [sub_self]; exact .zero

/-! ## Total playback -/

variable (hp : Rent (Print.staff y.menu) 0 p)
include hp

theorem write_simple (hn : n.Active) (j) :
    Price (y.batchFare a n.batch - fee) ((b n).write f n (l.drum y.menu a) p j) :=
  (((hb.dial hl hf hn).mul (hp.extra (hb n hn).2)).smul (hb n hn).1).mono
    (by rw [add_zero, sub_eq_add_neg])

theorem write_sub (hn : n.Active) (hp' : Rent (Print.staff y.menu) 0 p')
    (hd : (b n).base ≠ 0 → (b n).flare ≠ 0 → ∀ t,
      Price (r - y.batchFare a n.batch + fee)
        (p n.lane n.wing t (b n).take - p' n.lane n.wing t (b n).take))
    (j) :
    Price r
      ((b n).write f n (l.drum y.menu a) p j - (b n).write f n (l.drum y.menu a) p' j) := by
  unfold Glyph.write
  rw [← sub_smul, ← mul_sub]
  by_cases hz : (b n).base = 0
  · rw [hz, smul_zero]
    exact .zero
  exact (((hb.dial hl hf hn).mul (extra_sub (hb n hn).2 hp hp' (hd hz))).smul (hb n hn).1).mono
    (by linarith only)

/-- Price a change in playback from ink differences at the actual
program pickup points where the wave and flare are on. -/
theorem play_sub (hp' : Rent (Print.staff y.menu) 0 p')
    (hd : ∀ n : Nib (Print.staff y.menu), n.Active →
      (b n).base ≠ 0 → (b n).flare ≠ 0 → ∀ t,
        Price (r - y.batchFare a n.batch + fee)
          (p n.lane n.wing t (b n).take - p' n.lane n.wing t (b n).take))
    (k) :
    Price r (b.play f (l.drum y.menu a) p k - b.play f (l.drum y.menu a) p' k) := by
  simp only [Page.play, ← Finset.sum_sub_distrib]
  exact Price.sum fun n _ => Price.sum fun _ hj =>
    let hn := (Nib.mem_jobs.mp hj).2.1
    hb.write_sub hl hf hp hn hp' (hd n hn) _

/-- Price the playback itself at a target rate `r`. Per wave:
the fare must cover `r` and the template fee, except that for a
muted wave we can count on funding from one program insertion. -/
theorem play
    (ha : ∀ n : Nib (Print.staff y.menu), n.Active → (b n).base ≠ 0 →
      r ≤ y.batchFare a n.batch - fee ∨
      ((Print.staff y.menu).muted n.lane ∧ ((b n).flare ≠ 0 → ∀ t,
        Price (r - y.batchFare a n.batch + fee) (p n.lane n.wing t (b n).take))))
    (k) :
    Price r (b.play f (l.drum y.menu a) p k) := by
  refine Price.sum fun n _ => Price.sum fun j hj => ?_
  have ht := (Nib.mem_jobs.mp hj).2
  by_cases hz : (b n).base = 0
  · rw [Glyph.write, hz, smul_zero]
    exact .zero
  rcases ha n ht.1 hz with h | ⟨hm, h⟩
  · exact (hb.write_simple hl hf hp ht.1 j).mono h
  have hsub := hb.write_sub hl hf hp ht.1 (Rent.zero _ _) (r := r) (a := a)
    (fun _ hf t => by simpa using h hf t) j
  rwa [muted_write hm ht, sub_zero] at hsub

end Fair

/-! ## Through depth and beyond -/

variable {b : Page (Print.staff y.menu)} {q : Meter} {i : ℕ}
variable (hb : Fair (y.pen a i) b) (hl : l.Good y) (hf : Mild f)
include hb hl hf

theorem Fair.play_cheap (hp : Rent (Print.staff y.menu) 0 p) (k) :
    Price (0.99 * y.cheap a.rank) (b.play f (l.drum y.menu a) p k) :=
  hb.play hl hf hp (fun _ _ _ => .inl (fare_margin ..)) k

variable (hq : q.OK) (hy : q.m.Here y) (hp : Rent (Print.staff y.menu) q.m.z.netDues p)
include hq hy hp

/-- Coverage by degree in the meter regime. Used for evaluation
through depth, or for its tail (next lemma). -/
theorem Fair.emit_depth {σ : Type} [Finite σ]
    (stamp : Coin (Print.staff y.menu).size → σ) (d : MI σ) :
    Price (q.m.z.spin * d.size + 2 * q.m.z.reserve) (b.emit f (l.drum y.menu a) p stamp d) := by
  by_cases hz : d = 0
  · rw [hz, Page.emit_zero]
    exact .zero
  have hw : Wage y a p ((fun _ => q.m.z.netDues) ∘ stamp) :=
    ⟨fun _ _ => q.net_le.trans (hq.mileage.fare hy _ _ _), hp⟩
  apply (hb.emit hl hf hw d).mono
  rw [MI.weight_const, nsmul_eq_mul]
  exact (q.dues_n (MI.size_pos.mpr hz)).trans (sub_le_sub_left (hq.shelf_w hy _ _) _)

/-- Beyond evaluation depth, playback changes are within the error
budget. In particular one can use a fixed, intrinsic cutoff per pen. -/
theorem Fair.play_tail {k j : ℕ} (hk : q.m.y.depth ≤ k) (hj : q.m.y.depth ≤ j) :
    Price q.m.z.cap (b.play f (l.drum y.menu a) p k - b.play f (l.drum y.menu a) p j) := by
  classical
  have h (m) (hm : q.m.y.depth ≤ m) : Price q.m.z.cap
      (b.play f (l.drum y.menu a) p m - b.play f (l.drum y.menu a) p q.m.y.depth) := by
    simp only [← b.sum_emit f _ p Function.injective_id]
    rw [← Finset.sum_sdiff_eq_sub (by
      exact fun _ ht => MI.mem_cap.mpr ((MI.mem_cap.mp ht).trans hm))]
    refine Price.sum fun d hd => (hb.emit_depth hl hf hq hy hp _ _).mono ?_
    have hd' : q.m.y.depth ≤ MI.size d :=
      (lt_of_not_ge (mt MI.mem_cap.mpr (Finset.mem_sdiff.mp hd).2)).le
    exact (hq.through_cost hd').trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) q.reserve_pos.le))
  exact (h k hk).sub_trans (h j hj).sub_symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter
