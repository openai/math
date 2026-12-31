module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPINorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum

/-!
# Pair cost bookkeeping for plateau leakage estimates

Weak, working (graph-space), and Sobolev tickets on pairs.
We keep affirmative regularity information along with each bound,
so the tickets can be manipulated like norms. Two main uses:

* Bridge estimates for various types of fields or approximants into
  a form useful in the plateau comparison. In particular we have a
  simple interpolation inequality.
* Transfer costs through the operators used analytically for slicing
  the pair and for computing multiplier work. Also saturation from
  galaxy costs back to the field on a wide window.

We prove here what we need of the work seam slice. See also
the pitch and bandwidth tools.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll
open Ultra Micro RM Years Action Front

inductive Fare
  | weak
  | strong
  | sob (k : ℕ)

section
open scoped Ultra.Auction
variable [Request] [Design] [Scene] [Kit]

structure Valid (x : Hy RunField) : Prop where
  wave : Full (wavePart x)
  ell : Conorm (ellPart x)

structure Ticket (f : Fare) (b : Budget) (x : Hy RunField) (A : Hy ℝ) : Prop where
  ok : Valid x
  wave : match f with
    | .weak => OBall b 1 (wavePart x) A
    | .strong => X opPath (wavePart x) ≲[b] A
    | .sob k => OBall b (full k) (wavePart x) A
  ell : match f with
    | .weak => OBall b (temp (-0.5)) (ellPart x) A
    | .strong => OBall b 1 (ellPart x) A
    | .sob k => MotifOver k b A (ellPart x)

abbrev Beacon (k : ℕ) (x : Hy RunField) := Ticket (.sob k) coarse x 1

variable {x y : Hy RunField} {b b' : Budget} {f : Fare} {k j : ℕ} {A B C : Hy ℝ}

namespace Valid
omit [Kit]
variable [RoughAPI]

theorem zero : Valid 0 := ⟨by simp only [map_zero]; exact .zero,
  by simp only [map_zero]; exact .zero⟩

theorem add (h : Valid x) (g : Valid y) : Valid (x+y) := by
  constructor
  · simp only [map_add]; exact h.wave.add g.wave
  · simp only [map_add]; exact h.ell.add g.ell

theorem neg (h : Valid x) : Valid (-x) := by
  constructor
  · simp only [map_neg]; exact h.wave.neg
  · simp only [map_neg]; exact h.ell.neg

theorem sub (h : Valid x) (g : Valid y) : Valid (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem smul (h : Valid x) (c : Hy ℂ) : Valid (c • x) := by
  constructor
  · simp only [map_smul]; exact h.wave.smul _
  · simp only [map_smul]; exact h.ell.smul _

theorem congr (h : Valid x) (he : Ev (x = y)) : Valid y :=
  ⟨h.wave.congr (filter_all _ => congrArg _ ¡he), h.ell.congr (filter_all _ => congrArg _ ¡he)⟩

theorem draw (h : Valid x) : Ev (Drawable x) :=
  filter_all _ => ⟨¡(h.wave 1), ¡(h.ell.l2)⟩

end Valid

namespace Ticket

theorem mono (h : Ticket f b x A) (ha : A ≲[b] B) : Ticket f b x B := by
  refine ⟨h.ok, ?_, ?_⟩
  · cases f <;> exact h.wave.trans ha
  · cases f
    · exact h.ell.trans ha
    · exact h.ell.trans ha
    · exact h.ell.mono ha

theorem mono_b (h : Ticket f b x A) (ha : b ≤ b') : Ticket f b' x A := by
  refine ⟨h.ok, ?_, ?_⟩
  · cases f <;> exact h.wave.mono ha
  · cases f
    · exact h.ell.mono ha
    · exact h.ell.mono ha
    · exact h.ell.mono_budget ha

theorem dn (h : Ticket .strong b x A) : DNorm x ≲[b] A := h.wave.add h.ell.norm

theorem size (h : Ticket .weak b x A) : weakSize x ≲[b] A := h.wave.norm.add h.ell.norm

theorem lower (h : Ticket (.sob k) b x A) (hle : j ≤ k) : Ticket (.sob j) b x A :=
  ⟨h.ok, h.wave.wmono_ev (.of_forall (full.mono (by exact_mod_cast hle))), h.ell.lower hle⟩

variable [RoughAPI]

theorem zero : Ticket f b 0 A := by
  refine ⟨.zero, ?_, ?_⟩
  · cases f <;> simp only [map_zero]
    · exact RBall.zero
    · simp only [X, Xr_zero]; exact .zero
    · exact RBall.zero
  · cases f <;> simp only [map_zero]
    · exact RBall.zero
    · exact RBall.zero
    · exact MotifOver.zero

theorem congr (h : Ticket f b x A) (he : Ev (x = y)) : Ticket f b y A := by
  refine ⟨h.ok.congr he, ?_, ?_⟩
  · have he' : Ev (wavePart x = wavePart y) := filter_all _ => congrArg _ ¡he
    cases f
    · exact h.wave.congr he'
    · exact Budget.Bound.trans (.of_ev_eq (filter_all _ => congrArg _ (¡he').symm)) h.wave
    · exact h.wave.congr he'
  · cases f <;> exact h.ell.congr (filter_all _ => congrArg _ ¡he)

theorem add (h : Ticket f b x A) (g : Ticket f b y A) : Ticket f b (x+y) A := by
  refine ⟨h.ok.add g.ok, ?_, ?_⟩
  · cases f <;> simp only [map_add]
    · exact h.wave.add g.wave
    · exact Budget.Bound.trans (.of_le (.of_forall (Xr_nonneg ..))
        (filter_all _ => Xr_add_le _ _ ¡(h.ok.wave 1) ¡(g.ok.wave 1))) (h.wave.add g.wave)
    · exact h.wave.add g.wave
  · cases f <;> simp only [map_add] <;> exact h.ell.add g.ell

theorem smul (h : Ticket f b x A) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    Ticket f b (c • x) (B * A) := by
  refine ⟨h.ok.smul _, ?_, ?_⟩
  · cases f <;> simp only [map_smul]
    · exact h.wave.smul hc
    · simp only [X, Xr_smul]; exact hc.mul h.wave
    · exact h.wave.smul hc
  · cases f <;> simp only [map_smul] <;> exact h.ell.smul hc

theorem neg (h : Ticket f b x A) : Ticket f b (-x) A := by
  simpa using h.smul (c := -1) (B := 1) (.const _)

theorem sub (h : Ticket f b x A) (g : Ticket f b y A) : Ticket f b (x-y) A := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem rsmul (h : Ticket f b x A) {c : Hy ℝ} (hc : c ≲[b] B) :
    Ticket f b (c • x) (B * A) := by
  simpa only [Complex.coe_smul] using h.smul (c := Complex.ofReal c) (B := B)
    (by simp only [Complex.norm_real, Real.norm_eq_abs]; aprice [hc])

theorem of_size (h : Valid x) (ha : weakSize x ≲[b] A) : Ticket .weak b x A :=
  ⟨h, RBall.iff.mpr ⟨h.wave.l2, Budget.Bound.trans
    (.of_le (.of_forall (wnorm_nonneg ..)) (.of_forall (le_add_of_nonneg_right (wnorm_nonneg ..)))) ha⟩,
    RBall.iff.mpr ⟨h.ell.fits _, Budget.Bound.trans
    (.of_le (.of_forall (wnorm_nonneg ..)) (.of_forall (le_add_of_nonneg_left (wnorm_nonneg ..)))) ha⟩⟩

theorem of_dn (h : Valid x) (ha : DNorm x ≲[b] A) : Ticket .strong b x A :=
  ⟨h, Budget.Bound.trans (.of_le (.of_forall (Xr_nonneg ..)) (.of_forall (X_le_DNorm _))) ha,
    RBall.iff.mpr ⟨h.ell.l2, Budget.Bound.trans
    (.of_le (.of_forall (wnorm_nonneg ..)) (.of_forall (ell_le_DNorm _))) ha⟩⟩

theorem l2 (h : Ticket .strong b x A) : OBall b 1 x A :=
  ⟨_, filter_all _ => (¡(h.ok.draw)).l2, h.dn⟩

omit [RoughAPI] in
theorem of_l2 (h : Valid x) (ha : OBall b 1 x A) : Ticket .weak b x A :=
  ⟨h, rball_wave 1 ha, (rball_ell 1 ha).wmono_ev (.of_forall (temp.le_one (by norm_num)))⟩

theorem weak (h : Ticket .strong b x A) : Ticket .weak b x A := of_l2 h.ok h.l2

omit [RoughAPI] in
theorem strong [GraphAPI] (h : Ticket (.sob k) b x A) (hle : 1 ≤ k := by decide) :
    Ticket .strong b x A :=
  ⟨h.ok, X_le_full (by simpa only [Nat.cast_one] using (h.lower hle).wave), h.ell.ball⟩

section
variable [SplitAPI] [ConAPI]

omit [SplitAPI] in
theorem wave_motif (h : Ticket (.sob k) b x A) : MotifOver k b A (wavePart x) :=
  .of_full h.ok.wave.conorm h.wave

theorem motif (h : Ticket (.sob k) b x A) : MotifOver k b A x :=
  ((h.wave_motif.rough₁ (((smooth_sumLeft.tt le_rfl).mono_budget b.base_le).dag)).add
    (h.ell.rough₁ (((smooth_sumRight.tt le_rfl).mono_budget b.base_le).dag))).congr
    (.of_forall (sumPair_parts _))

theorem make (hx : MotifOver k b A x) (hw : Full (wavePart x))
    (hs : OBall b (full k) (wavePart x) A) : Ticket (.sob k) b x A := by
  have he := hx.rough₁ ((smooth_sumRight.tt le_rfl).mono_budget b.base_le)
  exact ⟨⟨hw, he.conorm⟩, hs, he⟩

theorem of_cone [JointAPI] {w : ℝ} (hw : w < 1) (hc : Ev (InCone w (wavePart x)))
    (hx : MotifOver k b A x) : Ticket (.sob k) b x A := by
  have ht := hx.rough₁ ((smooth_sumLeft.tt le_rfl).mono_budget b.base_le)
  refine make hx (fun s => ?_) (oball_full_of_cone hw hc ht.temp)
  exact filter_all _ => ((¡hc).to_full hw (¡(ht.conorm.fits s)).self).fits

theorem ball (h : Ticket (.sob k) b x A) : OBall b 1 x A := h.motif.ball
end

/-! ### Interpolating the weak and the high norm -/

omit [RoughAPI] in
theorem interp [ConAPI] (h : Ticket (.sob (2*k+1)) b x A) (g : Ticket .weak b x B)
    (hc : A * B ≲[b] C^2) : Ticket (.sob k) b x C := by
  refine ⟨h.ok, ?_, ?_⟩
  · obtain ⟨s, hs, hs'⟩ := (h.lower (Nat.le_succ _)).wave
    obtain ⟨t, ht, ht'⟩ := g.wave
    refine ⟨s^(1-(0.5:ℝ))*t^(0.5:ℝ), ?_, ?_⟩
    · filter_upwards [hs, ht] with i h g
      have hh := Ball.interp (θ := 0.5) h g ⟨by norm_num, by norm_num⟩
      have he : (full (I := WaveIx) (2*k : ℕ)).mix 1 0.5 = full k := by
        ext p
        rw [Wt.mix_apply, Wt.one_apply, Real.one_rpow, mul_one, full_apply, full_apply,
          ← Real.rpow_mul (lam_pos _).le]
        push_cast
        ring_nf
      rw [he] at hh
      exact hh
    · have sp : Ev (0 ≤ s) := filter_all _ => Ball.nonneg ¡hs
      have tp : Ev (0 ≤ t) := filter_all _ => Ball.nonneg ¡ht
      aprice [sp, tp, hs', ht', hc]
  · have he : ((k:ℝ)+1)/((2*k+1:ℕ)+1:ℝ) = 0.5 := by
      rw [div_eq_iff (by positivity)]
      push_cast; ring
    have hh := h.ell.interp_temp (s := 1) zero_le_one
      (g.ell.wmono_ev (.of_forall (temp.mono (by norm_num)))) (show k ≤ _ by omega)
    rw [he] at hh
    exact hh.mono (by aprice [hc])

end Ticket

def Fare.level : Fare → ℕ
  | .weak => 1
  | .strong => 1
  | .sob k => k

namespace Ticket

variable [ConAPI]

theorem tighten (h : Ticket (.sob k) b x A) :
    ∃ D : Hy ℝ, D ≲[b] A ∧ Ticket (.sob k) b' x D := by
  obtain ⟨r, hr, hr'⟩ := h.wave
  obtain ⟨s, hs', hs⟩ := h.ell.tighten
  refine ⟨max |r| |s|, by aprice [hr', hs'], h.ok, ⟨r, hr, by aprice []⟩, ?_⟩
  exact (hs.mono_budget b'.base_le).mono (by aprice [])

variable [RoughAPI] [GraphAPI]

theorem of_moot (h : Beacon k x) (g : Moot x) (ha : 1 ≲[coarse] A)
    (hle : 2*f.level+1 ≤ k := by decide) : Ticket f faint x A := by
  obtain ⟨s, hs', hs⟩ := (h.lower hle).tighten (b' := faint)
  obtain ⟨t, ht, ht'⟩ := g
  have hi := hs.interp (of_l2 h.ok ⟨t, ht, .rfl⟩) (C := A) (by aprice [ha, hs', ht', faint_le])
  cases f
  · exact hi.strong.weak
  · exact hi.strong
  · exact hi

theorem transfer (h : Ticket f faint x A) (hx : Beacon k x) (hy : Beacon k y)
    (g : Moot (x-y)) (ha : 1 ≲[coarse] A)
    (hle : 2*f.level+1 ≤ k := by decide) : Ticket f faint y A := by
  simpa only [sub_sub_cancel] using h.sub ((hx.sub hy).of_moot g ha hle)

end Ticket

theorem Ticket.panes {s : Family (Finset Pane)} {u : Family (Pane → RunField)}
    (hp : Nat.cast paneCount ≲[b] 1)
    (h : ∀ i : HPane, Ev (i ∈ s) → Ticket f b (u i) A) :
    Ticket f b (∑ i ∈ s, u i) A := by
  have hw (r : ℝ) : Ev (∀ i ∈ s, Fits (full r) (wavePart (u i))) :=
    ev_forall'.mpr fun i => ev_imp.mpr fun hi => (h i hi).ok.wave r
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [map_sum]
    exact fun r => (hw r).mono fun g => Fits.sum g
  · simp only [map_sum]
    exact conorm_panes (fun i hi => (h i hi).ok.ell)
  · cases f <;> simp only [map_sum]
    · exact rball_panes hp (fun i hi => (h i hi).wave)
    · have ha : (∑ i ∈ s, X opPath (wavePart (u i))) ≲[b] s.card * A :=
        GRel.hsum_const (fun i hi => (h i hi).wave)
      exact Budget.Bound.trans (.of_le (.of_forall (Xr_nonneg ..)) ((hw 1).mono fun g => Xr_sum_le _ _ g))
        (ha.trans (by simpa only [one_mul] using (pane_card s hp).mul (.refl A)))
    · exact rball_panes hp (fun i hi => (h i hi).wave)
  · cases f <;> simp only [map_sum]
    · exact rball_panes hp (fun i hi => (h i hi).ell)
    · exact rball_panes hp (fun i hi => (h i hi).ell)
    · exact motif_panes hp (fun i hi => (h i hi).ell)

/-! ## Ticket preservation by split operators -/

structure Balanced (b : Budget) (S : Hy (COp WaveIx WaveIx)) : Prop where
  full_bd (k : ℕ) : OMB b (full k) (full k) S 1
  graph {x : Hy WaveField} (hx : Full x) : X opPath (S x) ≲[b] X opPath x

structure Stable (b : Budget) (S : Hy (COp EllIx EllIx)) : Prop where
  l2 : OMB b 1 1 S 1
  weak : OMB b (temp (-0.5)) (temp (-0.5)) S 1
  motif {k : ℕ} {A : Hy ℝ} {x : Hy EllField} : MotifOver k b A x → MotifOver k b A (S x)

section

variable {S : Hy (COp WaveIx WaveIx)} {T : Hy (COp EllIx EllIx)}

theorem Balanced.l2 (h : Balanced b S) : OMB b 1 1 S 1 := by
  simpa only [Nat.cast_zero, SobWt.zero] using h.full_bd 0

theorem Balanced.full_ap (h : Balanced b S) {x : Hy WaveField} (hx : Full x) : Full (S x) := by
  intro r
  obtain ⟨k,hk⟩ := exists_nat_ge r
  exact filter_all _ =>
    ((¡((h.full_bd k).maps)).ap ¡(hx k)).wmono (full.mono hk)

theorem Balanced.mono (h : Balanced b S) (hb : b ≤ b') : Balanced b' S :=
  ⟨fun k => (h.full_bd k).mono hb, fun hx => (h.graph hx).mono hb⟩

theorem Balanced.of_steady [GraphAPI] (h : Steady b 1 S) : Balanced b S :=
  ⟨fun k => by simpa only [add_zero, Lane.wt_F] using h.shift.bound k,
    fun hx => by simpa only [one_mul] using h.bound _ (hx 1)⟩

theorem Balanced.compose {S' : Hy (COp WaveIx WaveIx)} (h : Balanced b S) (g : Balanced b S') :
    Balanced b (S ⊚ S') := by
  refine ⟨fun k => by simpa only [mul_one] using (h.full_bd k).mul (g.full_bd k), ?_⟩
  intro x hx
  refine Budget.Bound.trans (.of_ev_eq ?_) ((h.graph (g.full_ap hx)).trans (g.graph hx))
  exact filter_all _ => congrArg _ ((¡((h.full_bd 0).maps)).mul_ap ¡((g.full_bd 0).maps) ¡(hx _))

omit [Kit] in
theorem Stable.of_rough [RoughAPI] [ConAPI] (h : Rough b 1 0 .T .T T) : Stable b T :=
  ⟨by simpa only [add_zero, Lane.wt_T, SobWt.zero] using h.shift.bound 0,
    by simpa only [add_zero, Lane.wt_T] using h.shift.bound (-0.5),
    fun hx => hx.rough₁ h⟩

omit [Kit] in
theorem Stable.conorm [ConAPI] (h : Stable b T) {x : Hy EllField} (hx : Conorm x) : Conorm (T x) := by
  obtain ⟨_, hx⟩ := hx.exists_motif 0 b
  exact (h.motif hx).conorm

omit [Request] [Design] [Scene] [Kit] in
theorem pay_ap {I J : Type} {u : Hy (Wt I)} {v : Hy (Wt J)} {T : Hy (MatOp I J)} {x : Hy (Arr I)}
    (h : OMB b u v T 1) (hx : OBall b u x A) : OBall b v (T x) A := by
  simpa only [one_mul] using h.ap hx

theorem Ticket.map [RoughAPI] [ConAPI] (h : Ticket f b x A)
    (hs : Balanced b S) (ht : Stable b T)
    (hw : Ev (S (wavePart x) = wavePart y)) (he : Ev (T (ellPart x) = ellPart y)) :
    Ticket f b y A := by
  refine ⟨⟨(hs.full_ap h.ok.wave).congr hw, (ht.conorm h.ok.ell).congr he⟩, ?_, ?_⟩
  · cases f
    · exact (pay_ap hs.l2 h.wave).congr hw
    · exact Budget.Bound.trans (.of_ev_eq (filter_all _ => congrArg _ (¡hw).symm))
        ((hs.graph h.ok.wave).trans h.wave)
    · exact (pay_ap (hs.full_bd _) h.wave).congr hw
  · cases f
    · exact (pay_ap ht.weak h.ell).congr he
    · exact (pay_ap ht.l2 h.ell).congr he
    · exact (ht.motif h.ell).congr he

omit [Request] [Design] [Scene] [Kit] in
theorem diag_wave (T : Hy (COp EllIx EllIx)) (hs : Ev (MMaps 1 1 S)) (hx : Ev (Fits 1 x)) :
    Ev (wavePart (sumDiag S T x) = S (wavePart x)) := by
  filter_upwards [hs, hx] with i hs hx
  rw [wavePart, ← rowFin_sumLeft.mul_ap, sumLeft_mul_sumDiag]
  exact hs.mul_ap (mbd_sumLeft 1).maps hx

omit [Request] [Design] [Scene] [Kit] in
theorem diag_ell (S : Hy (COp WaveIx WaveIx)) (ht : Ev (MMaps 1 1 T)) (hx : Ev (Fits 1 x)) :
    Ev (ellPart (sumDiag S T x) = T (ellPart x)) := by
  filter_upwards [ht, hx] with i ht hx
  rw [ellPart, ← rowFin_sumRight.mul_ap, sumRight_mul_sumDiag]
  exact ht.mul_ap (mbd_sumRight 1).maps hx

theorem Valid.l2 [RoughAPI] (h : Valid x) : Ev (Fits 1 x) :=
  filter_all _ => (¡(h.draw)).l2.fits

theorem Ticket.diag [RoughAPI] [ConAPI] (h : Ticket f b x A)
    (hs : Balanced b S) (ht : Stable b T) : Ticket f b (sumDiag S T x) A :=
  h.map hs ht (filter_all _ => (¡(diag_wave T hs.l2.maps h.ok.l2)).symm)
    (filter_all _ => (¡(diag_ell S ht.l2.maps h.ok.l2)).symm)

end

section
variable [RoughAPI] [ConAPI] [GraphAPI] [SplitAPI] [GalaxyAPI]

theorem Ticket.win_pane (h : Ticket f b x A) (i : HPane) : Ticket f b (pane i x) A :=
  h.map ((Balanced.of_steady (steady_pane i)).mono b.base_le)
    (.of_rough ((smooth_pane b i).tt le_rfl))
    (.of_forall (sumLeft_pane ..).symm) (.of_forall (sumRight_pane ..).symm)

theorem Ticket.win_Wide (h : Ticket f b x A) (i : HPane) : Ticket f b (Wide i x) A :=
  h.map ((Balanced.of_steady (steady_Wide i)).mono b.base_le)
    (.of_rough ((smooth_Wide b i).tt le_rfl))
    (.of_forall (sumLeft_Wide ..).symm) (.of_forall (sumRight_Wide ..).symm)
end

/-! ## Saturation: passing to wide windows -/

variable [GalaxyAPI] {i : HPane}

theorem Ticket.saturate [RoughAPI] [ConAPI] [GraphAPI] [SplitAPI] [Sparse]
    (hx : Beacon k x) (ha : 1 ≲[coarse] A)
    (h : ∀ j : HPane, Halo i j →
      ∃ y : Hy RunField, Beacon k y ∧ Agree y x j ∧ Ticket f faint y A)
    (hle : 2*f.level+1 ≤ k := by decide) : Ticket f faint (Wide i x) A := by
  simp only [Wide_sum, MatOp.sum_ap]
  refine panes paneCount_faint fun j hj => ?_
  obtain ⟨y, hy, hm, ht⟩ := h j (halo_of_wide hj)
  exact (ht.win_pane j).transfer (hy.win_pane j) (hx.win_pane j)
    (by simpa only [map_sub] using hm.moot_pane) ha hle

section

omit [Kit]
variable {I : Type} [Fintype I] {x : Hy (CField I)} {p : Hy ℝ}

theorem bop_pane (j : HPane) : BOp (pane (I := I) j) :=
  RMB.of_mbd (.of_forall (pane_narrow j).mbd)

theorem flank_pane (j : HPane) : Flank 1 1 1 (pane (I := I) j) :=
  Stripe.flank ⟨1e-7, by aprice [], .of_forall
    (fun _ _ h => ((pane_narrow j).band h).1)⟩ (bop_pane j)

omit [GalaxyAPI] [Fintype I] in
theorem dim_transfer {y : Hy (CField I)} (hx : Dim p x) (hm : Moot (x-y)) : Dim p y := by
  simpa only [sub_sub_cancel] using hx.sub (.of_moot hm)

theorem dim_saturate (hp : 1 ≲[faint] p)
    (h : ∀ j : HPane, Halo i j →
      ∃ y : Hy (CField I), BL y ∧ Agree y x j ∧ Dim p y) :
    Dim p (Wide i x) := by
  simp only [Wide_sum, MatOp.sum_ap]
  refine dim_panes fun j hj => ?_
  obtain ⟨y, hy, hm, hd⟩ := h j (halo_of_wide hj)
  exact dim_transfer ((flank_pane j).dim₀ hp hy hd)
    (by simpa only [map_sub] using hm.moot_pane)

omit [GalaxyAPI] [Fintype I] in
theorem loud_transfer {y : Hy (CField I)} (hx : Loud p x) (hm : Moot (x-y)) : Loud p y := by
  simpa only [sub_sub_cancel] using hx.sub (.of_moot hm)

theorem loud_saturate (hp : 1 ≺[faint] p)
    (h : ∀ j : HPane, Halo i j →
      ∃ y : Hy (CField I), BL y ∧ Agree y x j ∧ Loud p y) :
    Loud p (Wide i x) := by
  simp only [Wide_sum, MatOp.sum_ap]
  refine loud_panes fun j hj => ?_
  obtain ⟨y, hy, hm, hd⟩ := h j (halo_of_wide hj)
  exact loud_transfer ((flank_pane j).loud₀ hp hy hd)
    (by simpa only [map_sub] using hm.moot_pane)

end

end

/-! ## Locality and the two parts -/

variable [Request] [Design] [Scene] {I J K L : Type}

/-- Locality kit for a bounded operator. -/
structure Tether (T : Hy (COp I J)) : Prop where
  deep : Deep T
  bop : BOp T

variable {i : HPane}

theorem bop_left : BOp (sumLeft (I := I) (J := J)) := RMB.of_mbd (.of_forall (mbd_sumLeft 1))
theorem bop_right : BOp (sumRight (I := I) (J := J)) := RMB.of_mbd (.of_forall (mbd_sumRight 1))

theorem BOp.adj {T : Hy (COp I J)} (h : BOp T) : BOp T† := by
  simpa only [inv_one] using h.dag

namespace Tether

variable {T S : Hy (COp I J)} {x y : Hy (CField I)}

theorem bl (h : Tether T) (hx : BL x) : BL (T x) := h.bop.bl hx

variable [GalaxyAPI]

theorem add (h : Tether T) (g : Tether S) : Tether (T + S) :=
  ⟨h.deep.add g.deep, h.bop.add g.bop⟩

variable [Fintype I] [Fintype J]

theorem adj (h : Tether T) : Tether T† := ⟨h.deep.dag₀ h.bop.maps, h.bop.adj⟩

theorem compose [Fintype K] {S : Hy (COp J K)} (g : Tether S) (h : Tether T) :
    Tether (S ⊚ T) :=
  ⟨g.deep.mul₀ h.deep g.bop h.bop, g.bop.compose h.bop⟩

section
variable [BrightSky]

theorem agree (h : Tether T) (hx : BL x) (hy : BL y) (g : Agree x y i) :
    Agree (T x) (T y) i := g.op h.deep h.bop (hx.sub hy)

theorem around (h : Tether T) (hx : BL x) (g : Around x i) :
    Around (T x) i := g.op h.deep h.bop hx

theorem near (h : Tether T) (hx : BL x) (g : Near x i) :
    Near (T x) i := g.op h.deep h.bop hx

end

variable [SplitDeepAPI]

omit [GalaxyAPI] in
theorem left : Tether (sumLeft (I := I) (J := J)) := ⟨deep_sumLeft, bop_left⟩
omit [GalaxyAPI] in
theorem right : Tether (sumRight (I := I) (J := J)) := ⟨deep_sumRight, bop_right⟩

theorem diag [Fintype K] [Fintype L] {S : Hy (COp K L)}
    (h : Tether T) (g : Tether S) : Tether (sumDiag T S) :=
  (left.adj.compose (h.compose left)).add (right.adj.compose (g.compose right))

end Tether

section
variable {x : Hy RunField} {p : Hy ℝ}

theorem moot_parts : Moot x ↔ Moot (wavePart x) ∧ Moot (ellPart x) :=
  ⟨fun h => ⟨bop_left.moot h, bop_right.moot h⟩, fun ⟨h,g⟩ =>
    ((bop_left.adj.moot h).add (bop_right.adj.moot g)).congr (.of_forall (sumPair_parts _))⟩

theorem moot_proj_parts (P : Hy (CIdx → Prop)) :
    Moot (projOp {i | P i.1} x) ↔
      Moot (projOp {i | P i.1} (wavePart x)) ∧ Moot (projOp {i | P i.1} (ellPart x)) := by
  classical
  rw [moot_parts]
  apply iff_of_eq
  congr 2
  · funext _ i
    rw [wavePart, sumLeft, MatOp.reindex_ap, projOp_apply, projOp_apply, MatOp.reindex_ap]
    simp
  · funext _ i
    rw [ellPart, sumRight, MatOp.reindex_ap, projOp_apply, projOp_apply, MatOp.reindex_ap]
    simp

theorem dim_parts : Dim p x ↔ Dim p (wavePart x) ∧ Dim p (ellPart x) := by
  simp only [Dim, ← forall_and]
  exact forall_congr' fun s => forall_congr' fun _ => moot_proj_parts (fun i => |s| ≤ |tau i.1|)

theorem loud_parts : Loud p x ↔ Loud p (wavePart x) ∧ Loud p (ellPart x) := by
  simp only [Loud, ← forall_and]
  exact forall_congr' fun s => forall_congr' fun _ => moot_proj_parts (fun i => |tau i.1| ≤ |s|)

variable [BandAPI] [RoughAPI] [SplitAPI] {l : Hy ℝ}

theorem bw_wave (hx : Bw l p x) : Bw l p (wavePart x) :=
  hx.rough₁ ((smooth_sumLeft.tt le_rfl).mono_budget faint.base_le)

theorem bw_ell (hx : Bw l p x) : Bw l p (ellPart x) :=
  hx.rough₁ ((smooth_sumRight.tt le_rfl).mono_budget faint.base_le)

end

/-! ## Exact symmetries and slicing -/

section
omit [Request] [Design] [Scene]

/-- A temporal multiplier. -/
def pulse (d : ℤ → ℂ) : COp I I := MatOp.diag fun p => d p.1.1

theorem pulse_left (d) (x : CField (I ⊕ J)) :
    sumLeft (pulse d x) = pulse d (sumLeft x) := by
  funext p
  simp only [sumLeft_ap, pulse, MatOp.diag_ap]

theorem pulse_right (d) (x : CField (I ⊕ J)) :
    sumRight (pulse d x) = pulse d (sumRight x) := by
  funext p
  simp only [sumRight_ap, pulse, MatOp.diag_ap]

variable [Period] [GalaxyAPI]

def pulseMix (d : Pane → ℤ → ℂ) : COp I I := blend fun j => pulse (d j)

theorem mix_reflect [MirrorOK] (d) (r) :
    reflectState r ⊚ pulseMix d = pulseMix d ⊚ reflectState r := by
  refine commute_blend (MirrorOK.state.rowFin r) (fun _ => .diag _) ?_ ?_
  · exact fun j => MirrorOK.state.scalar r (film_narrow j).memLp
  · intro j
    ext q p
    rw [pulse, MatOp.diag_mul_get, MatOp.mul_diag_get]
    by_cases e : (reflectState r).get q p = 0
    · simp [e]
    · rw [(MirrorOK.state.support r e).1, mul_comm]

variable [SplitAPI]

theorem mix_parts [Fintype I] [Fintype J] (d) (x : CField (I ⊕ J)) :
    pulseMix d x = sumPair (pulseMix d (sumLeft x)) (pulseMix d (sumRight x)) := by
  rw [pulseMix, blend_ap (D := fun j => pulse (d j)) (fun _ => .diag _)]
  apply sum_ext
  · rw [sumLeft_sumPair, pulseMix, blend_ap (D := fun j => pulse (d j)) (fun _ => .diag _)]
    simp only [map_sum, sumLeft_film, pulse_left]
  · rw [sumRight_sumPair, pulseMix, blend_ap (D := fun j => pulse (d j)) (fun _ => .diag _)]
    simp only [map_sum, sumRight_film, pulse_right]

theorem mix_flip (d) (x : EllField) :
    ellFlip (pulseMix d x) = pulseMix d (ellFlip x) := by
  rw [mix_parts, ellFlip_ap, mix_parts _ (ellFlip _), ellFlip_ap]
  simp only [sumRight_sumPair, sumLeft_sumPair]

theorem mix_ell [MirrorOK] [AlignedAPI] (d) (r) (x : EllField) :
    reflectEll r (pulseMix d x) = pulseMix d (reflectEll r x) := by
  have hrow : (pulseMix (I := Ix.State) d).RowFin := row_blend (fun _ => .diag _)
  have hh (v) : reflectState r (pulseMix d v) = pulseMix d (reflectState r v) := by
    rw [← (MirrorOK.state.rowFin _).mul_ap, mix_reflect, hrow.mul_ap]
  rw [mix_parts, reflectEll_ap, mix_parts _ (reflectEll r x), reflectEll_ap]
  simp only [sumRight_sumPair, sumLeft_sumPair, hh]

end

section
omit [Scene]
variable [Moment] [Tempo] [Horizon] [GalaxyAPI]

theorem twist_flip [SplitAPI] (x : EllField) : ellFlip (twist x) = twist (ellFlip x) :=
  mix_flip (fun j k => tint ((bootP (mark j))⁻¹ * tau k) ((bootP (mark j))⁻¹ * -tau k)) x

variable [MirrorOK]

theorem slice_wave (u) (x) : wavePart (slice u x) = comb u (wavePart x) := by
  rw [slice, sumDiag_ap (row_comb _) (row_eclipse _), wavePart, sumLeft_sumPair]

theorem slice_ell (u) (x) : ellPart (slice u x) = eclipse u (ellPart x) := by
  rw [slice, sumDiag_ap (row_comb _) (row_eclipse _), ellPart, sumRight_sumPair]

theorem eclipse_reflect [SplitAPI] [AlignedAPI] (u) (r) (x) :
    reflectEll r (eclipse u x) = eclipse u (reflectEll r x) :=
  mix_ell (fun j k => soft ((seam u (mark j))⁻¹ * tau k)) r x

theorem slice_wall [SplitAPI] [AlignedAPI] (u) (x) :
    reflectRun .wall (slice u x) = slice u (reflectRun .wall x) := by
  rw [reflectRun_ap, slice_wave, slice_ell, eclipse_reflect,
    ← (MirrorOK.wave.rowFin _).mul_ap, wall_comb, (row_comb _).mul_ap]
  rw [slice, sumDiag_ap (row_comb _) (row_eclipse _), reflectRun_ap,
    sumLeft_sumPair, sumRight_sumPair]

theorem slice_bar [BaseAPI] (u) (x) : cbar (slice u x) = slice u (cbar x) := by
  simp only [slice, sumDiag_ap (row_comb _) (row_eclipse _), sumLeft_cbar, sumRight_cbar,
    cbar_sumPair]
  rw [← cbarMat_ap_cbar (.of_rowFin (row_comb _)), bar_comb,
    ← cbarMat_ap_cbar (.of_rowFin (row_eclipse _)), bar_eclipse]

theorem slice_aligned [JointAPI] [BaseAPI] [SplitAPI] [AlignedAPI] {w x}
    (h : Aligned w x) (u) : Aligned (w + 0.0001) (slice u x) where
  cone := by rw [slice_wave]; exact cone_comb u h.cone
  tt := by rw [slice_wave]; exact h.tt.map (row_comb _) (tt_comb u)
  mirror := by rw [slice_wall, h.mirror]
  real := by rw [slice_bar, h.real]

end

/-! ## Slice costs -/

section
variable [GalaxyAPI] [Pace] [Span] {b : Budget}

section
variable [Sparse] [RoughAPI] [ConAPI]

theorem stable_eclipse (u) (hb : faint ≤ b) : Stable b (eclipse u) :=
  ⟨by simpa only [SobWt.zero] using (temp_eclipse u 0).mono hb,
    (temp_eclipse u _).mono hb, fun h => motif_eclipse u (paneCount_faint.mono hb) h⟩

theorem stable_twist (hb : faint ≤ b) : Stable b twist :=
  ⟨by simpa only [SobWt.zero] using (temp_twist 0).mono hb,
    (temp_twist _).mono hb, fun h => motif_twist (paneCount_faint.mono hb) h⟩

variable [Kit] [GraphAPI] [CombAPI] [GoodSpan]
variable {x : Hy RunField} {f : Fare} {k : ℕ} {A : Hy ℝ}

theorem Ticket.shear (h : Ticket f b x A) (u) (hb : faint ≤ b) :
    Ticket f b (slice u x) A :=
  h.diag ((Balanced.of_steady (CombAPI.steady u)).mono hb) (stable_eclipse u hb)

theorem Ticket.beacon_slice (h : Beacon k x) (u) : Beacon k (slice u x) :=
  h.shear u faint_le

theorem Ticket.sliced (h : Ticket f faint x A) (u) : Ticket f faint (slice u x) A :=
  h.shear u le_rfl

theorem tether_slice [PitchAPI] [SplitDeepAPI] (u) : Tether (slice u) :=
  Tether.diag ⟨CombAPI.deep u, (Balanced.of_steady (CombAPI.steady u)).l2.mono faint_le⟩
    ⟨PitchAPI.deep u, (stable_eclipse u faint_le).l2⟩

end

variable [GoodSpan] [BrightSky] [SplitDeepAPI] [MirrorOK] [PitchAPI]
variable {x : Hy RunField}

theorem loud_slice [JointAPI] [BaseAPI] [RatioAPI] [DimAPI]
    (u : Slide) (hx : BL x) (ha : Around x i) (hc : Ev (InCone 0.5 (wavePart x))) :
    Loud (seam u (mark i)) (x - slice u x) := by
  rw [loud_parts]
  simp only [map_sub, slice_wave, slice_ell]
  exact ⟨loud_comb u (bop_left.bl hx) (Tether.left.around hx ha) hc,
    PitchAPI.loud u (bop_right.bl hx) (Tether.right.around hx ha)⟩

variable [Kit] [CombAPI] [BandAPI]

theorem dim_slice [DimAPI] (u : Slide) (hx : BL x) (ha : Around x i) :
    Dim (seam u (mark i)) (slice u x) := by
  rw [dim_parts]
  simp only [slice_wave, slice_ell]
  exact ⟨.of_bw (CombAPI.smooths u (bop_left.bl hx) (Tether.left.around hx ha)).bw,
    PitchAPI.dim u (bop_right.bl hx) (Tether.right.around hx ha)⟩

theorem low_slice [JointAPI] [RoughAPI] [SplitAPI] {w : ℝ} {l p : Hy ℝ}
    (hw : w < 1) {u : Slide} (hx : Bw l p x) (ha : Around x i)
    (hp : p ≺[faint] seam u (mark i)) (hc : Ev (InCone w (wavePart x))) :
    Moot (x - slice u x) := by
  rw [moot_parts]
  simp only [map_sub, slice_wave, slice_ell]
  exact ⟨by simpa using (CombAPI.kills ((bw_wave hx).pp_cone hw hc) hp
    (Tether.left.around hx.oball ha)).neg, PitchAPI.low (bw_ell hx) hp (Tether.right.around hx.oball ha)⟩

variable [Sparse] [GraphAPI] [RoughAPI] [ConAPI] [RatioAPI] [DimAPI]

theorem split_Wide [JointAPI] [BaseAPI] [AlignedAPI] (hx : BL x)
    (hc : Ev (Aligned 0.01 x)) (i : HPane) (u : Slide) :
    Dim (seam u (mark i)) (Wide i (slice u x)) ∧
    Loud (seam u (mark i)) (Wide i (x - slice u x)) := by
  have ht := tether_slice u
  have hw (j : HPane) : BL (Wide j x) :=
    pay_ap (RMB.of_mbd (.of_forall (Wide_narrow j).mbd)) hx
  have hb := seam_big u (mark i)
  constructor
  · refine dim_saturate hb.bound (fun j h =>
      ⟨_, ht.bl (hw j), ht.agree (hw j) hx (agree_Wide j hx),
        (dim_slice u (hw j) (around_Wide j hx)).mono (seam_halo u h).2⟩)
  · refine loud_saturate hb (fun j h => ⟨_, (hw j).sub (ht.bl (hw j)),
      (agree_Wide j hx).sub (ht.agree (hw j) hx (agree_Wide j hx)),
      (loud_slice u (hw j) (around_Wide j hx) ?_).mono (seam_halo u h).1⟩)
    exact hc.mono fun h => ((h.aligned_Wide _).mono (by norm_num)).cone

end

/-! ## Temporal multipliers -/

section
omit [Request] [Design] [Scene]

theorem pulse_comm (d : ℤ → ℂ) {T : COp I J}
    (hs : ∀ q p, T.get q p ≠ 0 → q.1.1 = p.1.1) :
    T ⊚ pulse d = pulse d ⊚ T := by
  ext q p
  rw [pulse, pulse, MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases h : T.get q p = 0
  · rw [h, mul_zero, zero_mul]
  · rw [hs q p h, mul_comm]

theorem pulse_comm_ap (d : ℤ → ℂ) {T : COp I J}
    (hs : ∀ q p, T.get q p ≠ 0 → q.1.1 = p.1.1) (x) :
    T (pulse d x) = pulse d (T x) := by
  rw [← (show (pulse (I := J) d).RowFin from .diag _).mul_ap, ← pulse_comm d hs,
    pulse, MatOp.mul_diag_ap]

variable [Period]

theorem pulse_cone [JointAPI] (d : ℤ → ℂ) {x : Wave} {w} (hx : InCone w x) :
    InCone w (pulse d x) := by
  refine hx.map (.diag _) ?_
  rw [coneCut, spectralCut, csp_eq]
  exact pulse_comm d (fun _ _ h => (cjoint_support _ h).1)

theorem chirp_wave (x) : wavePart (chirp x) = chirp (wavePart x) :=
  pulse_left (fun k => Real.sign (tau k)) x

theorem chirp_ell (x) : ellPart (chirp x) = chirp (ellPart x) :=
  pulse_right (fun k => Real.sign (tau k)) x

theorem lp_wave (r x) : wavePart (lp r x) = lp r (wavePart x) :=
  pulse_left (fun k => soft (r⁻¹ * tau k)) x

theorem lp_ell (r x) : ellPart (lp r x) = lp r (ellPart x) :=
  pulse_right (fun k => soft (r⁻¹ * tau k)) x

theorem lp_cone [JointAPI] (r) {x w} (hx : InCone w (wavePart x)) :
    InCone w (wavePart (lp r x)) := by
  rw [lp_wave]
  exact pulse_cone (fun k => soft (r⁻¹ * tau k)) hx

end

theorem tether_lp [FlashGate] [Fintype I] {r : Hy ℝ} (hr : 1 ≺[faint] r) :
    Tether (lp (I := I) r) :=
  ⟨deep_lp hr, omb_lp r⟩

variable [RoughAPI] {x : Hy RunField}

theorem Valid.low (h : Valid x) (r : Hy ℝ) : Valid (lp r x) := by
  refine ⟨?_, ?_⟩
  · simp only [lp_wave]
    intro s
    exact filter_all _ =>
      (¡((omb_lp (b := coarse) r).maps)).ap ¡(h.wave s)
  · simp only [lp_ell]
    exact conorm_lp r h.ell

variable [Kit] {b : Budget} {k : ℕ} {A : Hy ℝ}

theorem Ticket.low_weak (h : Ticket .weak b x A) (r : Hy ℝ) : Ticket .weak b (lp r x) A := by
  refine ⟨h.ok.low r, ?_, ?_⟩
  · simp only [lp_wave]
    exact pay_ap (omb_lp r) h.wave
  · simp only [lp_ell]
    exact pay_ap (omb_lp r) h.ell

theorem Ticket.low_sob (h : Ticket (.sob k) b x A) (r : Hy ℝ) :
    Ticket (.sob k) b (lp r x) A := by
  refine ⟨h.ok.low r, ?_, ?_⟩
  · simp only [lp_wave]
    exact pay_ap (omb_lp r) h.wave
  · simp only [lp_ell]
    exact motif_lp r h.ell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau
