module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Patch
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deck
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement

/-!
# Room for cargo

Address choices; the count; packing volumes; house margins.
In particular, even the relatively expensive books can stack at
a coarse pitch — and all the stacked cargo for backup can fit in the
backup house. For assembling all this see [Mount](Mount.lean).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField
open ResponseSwitch (Phase)
open LocalizedVorticity Book PacketExpression

/-!
## Address deck and counts

For the base choices in a Deck we allow arbitrary bit addresses except for
the cubes and markers. Cube addresses are geometric; the marker
addresses are supplied by planks (for counting we may just choose
our own). Product alphabets then use product addresses.
-/

namespace Cubic

variable {w : ℕ}

@[implicit_reducible] def addr (w : ℕ) : Addr (Cube w) :=
  Block.addr (w := fun _ : Axis => w) (.refl _)

theorem rect :
    @Rect (Cube w) (addr w) (fun p => ⟨0, fun i => (p i).val⟩) := by
  have h : Block.Separated (fun _ : Axis => w) id (fun _ => 0) :=
    fun _ _ ne e => False.elim (ne e)
  simpa using Block.rect (Equiv.refl (Cube w)) 0 h

theorem card (w : ℕ) :
    (Fintype.card (Cube w) : ℝ) = (2 ^ w) ^ 3 := by
  simp [Cube]

end Cubic

namespace Dim

/-- The less constrained bit assignments. -/
abbrev Addresses (d : Dim) := ResponseSwitch.Layout d.toDim

def Addresses.deck {d : Dim} (a : d.Addresses) : Deck d where
  con := a
  raw _ := Cubic.addr _
  session := Cubic.addr _

@[implicit_reducible] def anyAddr {n : ℕ} (h : ∃ w : ℕ, n = 2 ^ w) : Addr (Fin n) where
  D := Fin h.choose
  finite := inferInstance
  map := Fintype.equivOfCardEq (by simp; exact h.choose_spec)

def addresses [Scale] [Params] [Width] [Width.Sized] (i : ℕ) :
    Addresses (Width.table i) where
  y := anyAddr (by
    obtain ⟨w, hw⟩ := Width.Sized.j_dyadic i
    exact ⟨2 + w, by rw [Width.Sized.y, hw, pow_add]; rfl⟩)
  j := anyAddr (Width.Sized.j_dyadic i)
  u := anyAddr (Width.Sized.u_dyadic i)
  z := anyAddr (Width.Sized.z_dyadic i)
  replica := anyAddr (Width.Sized.r_dyadic i)

end Dim

namespace Root

variable {x : Root} {d : Dim}

/-- Crediting all the books in the shared deck. -/
abbrev Quota (x : Root) (d : Dim) :=
  Allowance d x.lanes x.allowance (x.D .ord) (x.D .spec)

theorem lanes_le (x : Root) : x.lanes ≤ x.e 285 := Nat.floor_le (by weave)

theorem lanes_ge (x : Root) [x.Tuned] : x.e 285 / 2 ≤ x.lanes := by
  weave [show x.e 285 < x.lanes + 1 from Nat.lt_floor_add_one _]

variable [x.Tuned]

theorem Pins.raw_le (h : x.Pins d) (b : Station) :
    Fintype.card (d.Raw b) ≤ x.D b := by
  rw [Cubic.card]
  cases b
  · weave [h.raw .ord]
  · weave [h.raw .spec]

theorem Pins.gradient_le (h : x.Pins d) :
    Fintype.card (d.Raw .ord × d.Z) ≤ x.D .ord := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Cubic.card, h.z]
  weave [h.raw .ord]

theorem Pins.quota (h : x.Pins d) (hq : x.ConsoleOK d) : x.Quota d where
  large := by weave []
  small := by weave [x.lanes_ge]
  K := by rw [h.K]; weave []
  masks := by rw [h.masks]; weave []
  lag :=
    have hd : d.d ≤ d.K := by have := hq.main.digits; omega
    (Nat.cast_le.mpr hd).trans (by weave [h.K])
  le := by weave []
  pages := hq.pages
  books := hq.books
  session := by rw [Cubic.card]; weave [h.gr]
  ord := h.raw_le _
  gradient := h.gradient_le
  spec := h.raw_le _

end Root

private theorem bundle_card_le {ι : Type} [Fintype ι] (F : Bundle ι) {m n : ℝ} (h : F.Small m n)
    (hn : 0 ≤ n) : Fintype.card ι ≤ m * n := by
  rw [← Fintype.card_congr F.slot, Fintype.card_sigma, Nat.cast_sum]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => h.fits j)).trans (by
    rw [Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.count hn)

namespace Root

variable {x : Root} {d : Dim} [x.Tuned]

theorem Quota.cell (q : x.Quota d) (D : Deck d) (c : Crew) :
    Fintype.card (d.cell c) ≤ x.V ^ 3 :=
  (bundle_card_le _ (q.roll D c) (by weave)).trans (by weave)

theorem Quota.portCount (q : x.Quota d) (D : Deck d) (p : Phase) :
    Fintype.card (d.Port p) ≤ x.V ^ 3 :=
  (bundle_card_le _ (q.port D p) (by weave)).trans (by weave)

end Root

theorem eventually_quota [Scale] [Params] [Width] [Width.Sized] [ResponseSwitch.Stocked]
    [Root.TunedTable] :
    Ev i, (Root.system i).Quota (Width.table i) := by
  filter_upwards [Width.Sized.pins, Root.TunedTable.tuned, ResponseSwitch.Stocked.ok] with i hp ht hq
  exact hp.quota hq

theorem count : WStep (Root.TunedTable Width.Sized ResponseSwitch.Stocked) (: Count) := by
  filter_upwards
  intros
  constructor <;> filter_upwards [eventually_quota, Root.TunedTable.tuned] with i q hi
  · exact q.cell (Dim.addresses i).deck
  · exact q.portCount (Dim.addresses i).deck

/-!
## Stacking

Initial packing on a relatively coarse pitch.
Use simple disjoint boxes for different books, leaving the finer
lanes free (e.g. to multiplex markers).
-/

theorem coord_bound {v : R3} {r : ℝ} (h : ∀ i, |v i| ≤ r / 3) : ‖v‖ ≤ r :=
  (norm_le_three_mul _ h).trans (by rw [mul_div_cancel₀ _ (by norm_num)])

/-- Refinement from dyadic pitch ratio, comparison, and positivity. -/
scoped macro "dyad_finer" : term => `(Finer.dyad (by grain) (by weave []) (by weave []))

namespace Stack

variable {X : Type} {g : ℝ} {w : ℕ}

private theorem shape {A : Alf} (ha : A.size ≤ 2 ^ (3 * w)) : Nonempty (Shape A w) := by
  rw [Alf.size, width_card] at ha
  push_cast at ha
  exact shape_exists ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ha)

private def off (w n : ℕ) : Site := fun _ => (n : ℤ) * 2 ^ w

private theorem off_le {m n : ℕ} (hm : m < n) (a : Site) (ha : Book.Cube w a) (i) :
    0 ≤ (off w m + a) i ∧ (off w m + a) i < n * (2 : ℤ) ^ w := by
  obtain ⟨h₁, h₂⟩ := ha i
  simp only [off, Pi.add_apply]
  refine ⟨by positivity, (add_lt_add_right h₂ _).trans_le ?_⟩
  rw [← add_one_mul]
  exact_mod_cast Nat.mul_le_mul_right _ hm

private theorem disjoint {m n : ℕ} (a b : Site) (ha : Book.Cube w a) (hb : Book.Cube w b)
    (he : off w m + a = off w n + b) : m = n := by
  rcases lt_trichotomy m n with hl | he | hg
  · have h := (off_le hl a ha 0).2
    rw [he] at h
    exact (h.not_ge (le_add_of_nonneg_right (hb 0).1)).elim
  · exact he
  · have h := (off_le hg b hb 0).2
    rw [← he] at h
    exact (h.not_ge (le_add_of_nonneg_right (ha 0).1)).elim

private theorem pile (hg : 0 < g) (F : Bundle X) (h : F.Fits (2 ^ (3 * w))) (z : R3) :
    ∃ x, Woven g z F x ∧ ∀ i, dist (x i) z ≤ 3 * (g * (F.count * 2 ^ w)) := by
  let s i := Classical.choice (shape (h i))
  let e := Fintype.equivFin F.I
  let site (i : X) :=
    off w (e (F.slot.symm i).1) + (s _).write (F.slot.symm i).2
  have page (b) (i : F.P b) :
      site (F.slot ⟨b, i⟩) = off w (e b) + (s b).write i := by
    unfold site; rw [Equiv.symm_apply_apply]
  have hinj : Function.Injective site := by
    intro i j he
    obtain ⟨⟨b, u⟩, rfl⟩ := F.slot.surjective i
    obtain ⟨⟨c, v⟩, rfl⟩ := F.slot.surjective j
    rw [page, page] at he
    have : b = c := e.injective (Fin.ext (disjoint _ _ ((s _).cube _) ((s _).cube _) he))
    subst c
    have : u = v := (s _).write_inj (add_left_cancel he)
    subst v
    rfl

  refine ⟨fun i => z + readAt g (site i),
    Woven.of_slots (fun _ _ he => hinj (readAt_inj hg (add_left_cancel he))) site ?_
      (fun _ => rfl),
    fun i => ?_⟩
  · intro b
    simp only [Bundle.atPage, page]
    exact (s b).rect _ _
  · rw [dist_eq_norm, add_sub_cancel_left]
    refine norm_le_three_mul _ fun k => ?_
    obtain ⟨⟨b, u⟩, rfl⟩ := F.slot.surjective i
    obtain ⟨h₁, h₂⟩ := off_le (e b).isLt _ ((s b).cube u) k
    have hh : (0 : ℝ) ≤ (off w (e b) + (s b).write u) k := by exact_mod_cast h₁
    rw [readAt_apply, page, Real.norm_eq_abs, abs_mul, abs_of_pos hg, abs_of_nonneg hh]
    apply mul_le_mul_of_nonneg_left _ hg.le
    unfold Fam.count
    exact_mod_cast h₂.le

variable {x : Root} [x.Tuned] [x.Grain]

/-- Capacity for coarse storage at either writing station. -/
theorem station (b : Station) (F : Bundle X) {m}
    (h : F.Small m (x.D b)) (hm : m ≤ x.allowance ^ 10) (z : R3) :
    ∃ p, Woven (x.coarse (x.E b)) z F p ∧ ∀ i, dist (p i) z ≤ x.Eo⁻¹ := by
  obtain ⟨w, hw⟩ : Finer (x.coarse (x.E b)) ((x.E b)⁻¹ ^ 2) := by
    cases b <;> exact dyad_finer
  have pages : x.D b ≤ 2 ^ (3 * w) := by
    rw [mul_comm, pow_mul]
    cases b <;> weave [hw]
  have radius : 3 * (x.coarse (x.E b) * (F.count * 2 ^ w)) ≤ x.Eo⁻¹ := by
    have := h.count.trans hm
    cases b <;> weave [hw, this]
  have pos : 0 < x.coarse (x.E b) := by cases b <;> weave []
  obtain ⟨p, hp, r⟩ := pile pos F (h.fits.mono pages) z
  exact ⟨p, hp, fun i => (r i).trans radius⟩

end Stack

/-!
## House margins

Layout checks at the scale of the houses/cabins and wards, not yet
the individual books. Use one-unit buffers around house centers,
valid even after the side-trip enlargement of the contents. This
makes it easy to check coarse separation.
-/

theorem norm_triangle (x y : R3) : ‖x‖ ≤ dist x y + ‖y‖ := by
  simpa using dist_triangle x y 0

theorem norm_axis (u : ℝ) (hu : 0 ≤ u) (i) : ‖(u • unitVec i : R3)‖ = u := by
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hu]

theorem norm_diag (u : ℝ) (hu : 0 ≤ u) : ‖diag3 u‖ ≤ 3 * u :=
  norm_le_three_mul _ (by simp [abs_of_nonneg hu])

namespace Root

variable (x : Root)

/-- Displacement of house center from recipient, or from donor, unchanged
across enlargement. -/
abbrev δ (i : Fin 3) := x.ρ • x.hub i

theorem axis_zero (i) : x.axis i 0 = 0 := by
  fin_cases i <;> simp [axis]

theorem δ_zero (i) : x.δ i 0 = x.spanW 0.96 * i.val := by
  simp [δ, hub, axis_zero, spanW]
  ring

theorem recipient_norm : ‖x.recipient‖ = x.spanW 0.80 :=
  norm_axis _ (by weave) _

theorem reserve_width : x.gift / 8 = x.spanW 0.82 := by
  unfold gift
  ring

theorem reserve_dist : dist x.subreserve x.recipient = x.gift / 8 := by
  rw [subreserve, dist_self_add_left, reserve_width, norm_axis _ (by weave)]

theorem δ_sep {i j} (hne : i ≠ j) :
    x.spanW 0.96 ≤ dist (x.δ i) (x.δ j) := by
  apply le_trans _ (PiLp.dist_apply_le _ _ 0)
  rw [δ_zero, δ_zero, Real.dist_eq, ← mul_sub, abs_mul]
  have hn : 1 ≤ |(i.val : ℤ) - j.val| := by rw [abs_eq_max_neg]; omega
  have h : 1 ≤ |(i.val : ℝ) - j.val| := by exact_mod_cast hn
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h)

variable [x.Tuned]

theorem donor_norm : ‖x.donor‖ ≤ 4 * x.spanW 0.80 := by
  apply le_trans (norm_sub_le _ _)
  rw [recipient_norm, norm_axis _ (by weave [])]
  weave

theorem axis_norm (i) : ‖x.axis i‖ ≤ x.w ^ (0.97 : ℝ) := by
  fin_cases i <;> simp [axis, norm_smul]
  all_goals weave []

theorem δ_norm (i) : ‖x.δ i‖ ≤ 8 * x.spanW 0.96 := by
  unfold δ hub
  rw [norm_smul]
  have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  weave [x.axis_norm i, hi, norm_unitVec (𝕜 := ℝ) (0 : Fin 3)]

theorem δ_dist (z) (i) : dist (z + x.δ i) z ≤ 8 * x.spanW 0.96 := by
  simpa [dist_eq_norm] using x.δ_norm i

theorem δ_far (z a : R3) {i j} (hne : i ≠ j) (ha : dist a (z + x.δ i) ≤ 1) :
    x.spanW 0.96 / 4 ≤ dist a (z + x.δ j) := by
  have h : x.spanW 0.96 ≤ dist (z + x.δ i) (z + x.δ j) := by
    rw [dist_add_left]
    exact x.δ_sep hne
  weave [h, ha, dist_triangle_left (z + x.δ i) (z + x.δ j) a]

theorem δ_detect (z a : R3) {i j} (hi : dist a (z + x.δ i) ≤ 1)
    (hj : dist a (z + x.δ j) ≤ 1) : i = j := by
  by_contra h
  exact (show (1 : ℝ) < x.spanW 0.96 / 4 by weave []).not_ge ((x.δ_far z a h hi).trans hj)

variable {x}

/-- Even at arrival, side cargo is close to center. -/
theorem Side.content_bound {i s} (h : x.Side i s) :
    ‖x.content i s‖ ≤ x.n⁻¹ := by
  apply coord_bound
  intro j
  change |x.diag j * _| ≤ _
  fin_cases j
  · simp [diag, x.axis_zero]
    weave [h.x_le]
  · dsimp [diag]
    weave [h.z_le]
  · dsimp [diag]
    have ha : |x.axis i 2| ≤ x.w ^ (0.97 : ℝ) :=
      (PiLp.norm_apply_le _ 2).trans (x.axis_norm i)
    weave [h.depth_le, ha, abs_sub (s 2) (x.axis i 2)]

theorem Side.from {i s} (h : x.Side i s) :
    dist (x.start (some i) s) (x.recipient + x.δ i) ≤ 1 := by
  rw [dist_eq_norm, start, add_sub_cancel_left]
  exact h.content_bound.trans (by weave [])

theorem Side.to {i s} (h : x.Side i s) :
    dist (x.finish (some i) s) (x.donor + x.δ i) ≤ 1 := by
  rw [dist_eq_norm, finish, add_sub_cancel_left, norm_smul]
  weave [h.content_bound]

variable (x)

theorem offsetM_four : ‖x.offsetM 4‖ ≤ 1 :=
  (norm_diag _ (by push_cast; weave [])).trans (by push_cast; weave [])

variable {x}

omit [x.Tuned] in
private theorem direct_gap (x : Root) :
    dist x.recipient (x.recipient - x.W • unitVec 2) = x.W := by
  rw [dist_eq_norm, sub_sub_cancel, norm_axis _ (by weave)]

theorem Site.direct {s} (h : x.Site none s) :
    dist (x.start none s) (x.recipient - x.W • unitVec 2) ≤ 2 := by
  rw [dist_eq_norm, start, cabinShift, add_assoc, add_sub_cancel_left]
  weave [show ‖s‖ ≤ 1 from h, x.offsetM_four]

theorem Site.far {s} (h : x.Site none s) (i) :
    x.spanW 0.96 / 4 ≤ dist (x.start none s) (x.recipient + x.δ i) := by
  let u := x.recipient
  let v := u - x.W • unitVec 2
  let a := x.start none s
  let b := u + x.δ i
  have hv : dist u v = x.W := x.direct_gap
  weave [hv, h.direct, x.δ_dist u i, dist_triangle_left u v a, dist_triangle a b u]

theorem Site.range {i s} (h : x.Site i s) :
    dist (x.start i s) x.recipient ≤ 2 * x.W := by
  cases i with
  | none =>
    have ha := (dist_triangle _ _ _).trans (add_le_add h.direct
      ((dist_comm ..).trans x.direct_gap).le)
    weave [ha]
  | some i =>
    exact ((dist_triangle ..).trans (add_le_add (Side.from h) (x.δ_dist _ _))).trans (by weave [])

variable (x)

/-! ### Flexibility of backup house 2 -/

omit [x.Tuned] in
theorem diag_pos (j) : 0 < x.diag j := by
  fin_cases j <;> dsimp [diag] <;> weave

/-- Any position in the small backup volume can be reached. -/
theorem stow (a : R3) (ha : ‖a‖ ≤ x.Eo⁻¹) :
    ∃ s, x.Side 2 s ∧ x.content 2 s = a := by
  let s : R3 := WithLp.toLp 2 fun i => a i / x.diag i + x.axis 2 i
  have hb (i) : |s i - x.axis 2 i| ≤ x.H ^ (-200 : ℝ) := by
    change |(_ + _) - _| ≤ _
    rw [add_sub_cancel_right]
    have hi : |a i| ≤ _ := (PiLp.norm_apply_le a i).trans ha
    fin_cases i <;> dsimp [diag] at * <;> weave [hi]
  have hc : |s 2| ≤ x.H ^ (-200 : ℝ) := by simpa [axis] using hb 2
  refine ⟨s, ?_, ?_⟩

  · have h : x.H ^ (-200 : ℝ) ≤ 2 * x.w := by weave []
    exact ⟨by simpa [axis_zero] using (hb 0).trans h, (hb 1).trans h,
      hc.trans (by weave []), by simp, by simp, fun _ => hc⟩
  · ext i
    simp [s, content, mul_div_cancel₀ _ (x.diag_pos i).ne']

/-! ### Grid alignment -/

variable [x.Grain]

theorem δ_grid (i) : Aligned (x.coarse x.Em) (x.δ i) := by
  rw [δ, hub, smul_add, ← mul_smul, ← mul_assoc, mul_comm x.ρ, mul_assoc,
    mul_smul (i.val : ℝ)]
  refine .add ?_ (.nsmul (.axis dyad_finer _) _)
  fin_cases i <;> dsimp [axis] <;> rw [← mul_smul]
  case «1» =>
    rw [mul_neg, neg_smul]
    exact .neg (.axis dyad_finer _)
  all_goals exact .axis dyad_finer _

theorem finer_m : Finer (x.g x.Em) (x.coarse x.Em) := dyad_finer

theorem finer_i : Finer (x.g x.Ei) (x.coarse x.Em) := dyad_finer

theorem finer_mi : Finer (x.g x.Em) (x.g x.Ei) := dyad_finer

theorem finer_arrival : Finer (x.g x.Ei) (x.n * x.coarse x.Em) := dyad_finer

theorem finer (b) : Finer (x.g (x.E b)) (x.coarse (x.E b)) := by
  cases b <;> exact dyad_finer

end Root

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
