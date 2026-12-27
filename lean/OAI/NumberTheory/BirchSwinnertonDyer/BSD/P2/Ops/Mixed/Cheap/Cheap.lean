module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Cheap.MassMesh


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Cheap

open Real Classical

/-! ## Play through the grouped expansions -/

variable {K : Type} {P : K → Pencil}

/-- Discounted cost on the cell. -/
def sale (D : Disk P) (L z : ℝ) : Pole :=
  L • Pole.H - (D.alpha*L-z) • D.cell

lemma sale_iff (D : Disk P) (L z) (w : AbsPlace) :
    sale D L z (.inl w) = if D.here w then z else L * Pole.H (.inl w) := by
  simp [sale, D.cell_apply]
  split
  · rename_i h; rw [D.alpha_eq h]; ring
  · simp

lemma sale_mono (D : Disk P) {L M} (h : L ≤ M) z w :
    sale D L z (.inl w) ≤ sale D M z (.inl w) := by
  rw [sale_iff, sale_iff]; split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right h (Pole.H_nonneg _)

variable [Fintype K] [DecidableEq K] {F : Level} {ε : ℝ} {T : Test P} {t : Twist P}

def Bonus (F : Level) (t : Twist P) (z : ℝ) (f : ℕ → Sec P) : Test P → Prop
  | .divisor _ => 0 ≤ z
  | .disk D => Receipt F f (sale D t.fee z, t.width)

/-- Claim normalized individual jet depths u across the piece; for the
disk test also claim normalized cost z on the cell. Trading depths
against cost suffices for the threshold, up to a small slack. -/
def Credit (F : Level) (T : Test P) (t : Twist P) (ε : ℝ) (f : ℕ → Sec P) :=
  Receipt F f (t.enlarge t.fee) ∧
  ∃ u z, t.meter T.mark + z ≤ val T u + ε ∧
    (∀ᶠ n : ℕ in atTop, Claims T (f n) ((n.factorial:ℝ) • u)) ∧
    Bonus F t z f T

lemma Credit.mul {s : Twist P} {f g : ℕ → Sec P} {ε' : ℝ}
    (h : Credit F T t ε f) (k : Credit F T s ε' g) (p : ∀ i, (P i).AtLevel F) :
    Credit F T (t+s) (ε+ε') (f*g) := by
  obtain ⟨rf, u, z, l, h, b⟩ := h
  obtain ⟨rg, u', z', l', k, b'⟩ := k
  refine ⟨?_, u+u', z+z', ?_, ?_, ?_⟩
  · rw [Twist.fee_add, Twist.enlarge_add]; exact rf.mul p rg
  · rw [Twist.meter, Twist.total_add, map_add, add_add_add_comm, add_add_add_comm (val T u)]
    exact add_le_add l l'
  · filter_upwards [h, k] with n h k; rw [smul_add]; exact h.mul k
  · cases T with
    | divisor => exact add_nonneg b b'
    | disk =>
      rw [Bonus] at *
      rw [sale, Twist.fee_add, mul_add, add_sub_add_comm, add_smul, add_smul, add_sub_add_comm, Twist.width_add]
      exact b.mul p b'

def Win (F : Level) (T : Test P) (t : Twist P) :=
  ∀ ε, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (f : ι → ℕ → Sec P),
    (∑ i, f i) =ᶠ[atTop] t.play ∧ ∀ i, Credit F T t ε (f i)

lemma win_intact (h : ∀ ε, 0 < ε → Credit F T t ε t.play) : Win F T t :=
  fun ε he => ⟨Unit, inferInstance, fun _ => _, by simp, fun _ => h ε he⟩

lemma win_zero : Win F T 0 := by
  apply win_intact; intro ε he
  rw [Twist.play_zero]
  refine ⟨?_, 0, 0, by simpa [Twist.meter] using he.le, Eventually.of_forall (fun _ => ?_), ?_⟩
  · simp [Twist.enlarge]; exact Receipt.one
  · rw [smul_zero]; exact Claims.triv
  · cases T with
    | divisor => exact le_rfl
    | disk => simp [Bonus, sale]; exact Receipt.one

lemma Win.add {s} (h : Win F T t) (k : Win F T s) (p : ∀ i, (P i).AtLevel F) :
    Win F T (t+s) := by
  intro ε he
  obtain ⟨ι, _, f, e, hf⟩ := h _ (half_pos he)
  obtain ⟨κ, _, g, d, hg⟩ := k _ (half_pos he)
  refine ⟨ι × κ, inferInstance, fun i => f i.1 * g i.2, ?_, ?_⟩
  · rw [Twist.play_add, Fintype.sum_prod_type]
    simpa [Finset.sum_mul_sum] using e.mul d
  · rintro ⟨i, j⟩
    simpa using (hf i).mul (hg j) p

variable {σ : TSec P}

lemma win_intact_disk {D : Disk P} (h : D.g σ = D.alpha * σ.height) (r : ℚ≥0) :
    ∀ᶠ F in atTop, Win F (.disk D) (twist σ r) := by
  let t := twist σ r
  filter_upwards [play_receipt t] with F hf
  apply win_intact; intro ε he
  refine ⟨hf.raise (fun _ => (t.sharp_le t.height_le_fee).1 _) rfl,
    0, D.alpha*t.height, ?_, Eventually.of_forall (fun _ => ?_), ?_⟩
  · simp [t, Twist.meter, Test.mark, h]; linarith
  · rw [smul_zero]; exact Claims.triv
  · refine hf.raise (fun w => ?_) rfl
    simpa [sale, t, Twist.sharp_def, Twist.enlarge] using sale_mono D t.height_le_fee (D.alpha*t.height) w

omit [DecidableEq K] in
lemma exactReceipt {f : ℕ → Sec P} (r : ℚ≥0) (σ : TSec P) (q : Pole)
    (hp : ∀ n : ℕ, (f n).Pure (takes r n • σ.weight))
    (hl : ∀ n, (f n).AtLevel F)
    (hn : ∀ᶠ n : ℕ in atTop, ∀ w,
      norm w (f n) ≤ exp (n.factorial * q (.inl w))) :
    Receipt F f (q, (twist σ r).width) where
  girth := by
    simp
    exact ⟨(takes_girth σ r).nn, (takes_degrees σ r).mono (fun n h => by rw [h]; exact hp n)⟩
  lvl := Eventually.of_forall hl
  fin := hn.mono fun _ h w _ => h w
  arch ε he := hn.mono fun _ h w _ => (h w).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (fac_pos _).le))

lemma win_split {ι : Type} [Fintype ι] {f : ι → Sec P} {u : ι → K → ℝ}
    (h : Split T σ f u) (r : ℚ≥0) :
    ∀ᶠ F in atTop, Win F T (twist σ r) := by
  have hf : ∀ᶠ F in atTop, ∀ i, (f i).AtLevel F :=
    eventually_all.mpr fun _ => Sec.eventually_atLevel _
  filter_upwards [pen_lvl P, hf] with F p hf
  intro ε he
  obtain ⟨δ, hd, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (∑ i, val T (u i)) ≤ ε := by
    generalize (∑ i, val T (u i)) = c
    by_cases hc : 0 < c
    · exact ⟨ε/c, by positivity, (div_mul_cancel₀ _ hc.ne').le⟩
    · exact ⟨1, zero_lt_one, by linarith⟩
  let a := (bins_finite ι (r:ℝ) hd).toFinset
  refine ⟨a, inferInstance, fun j n => pile f δ j.val n (takes r n), ?_, ?_⟩
  · rw [Twist.play_twist]
    filter_upwards [takes_real r] with n hr
    simp only [Finset.sum_apply]
    change ∑ j ∈ a.attach, _ = _
    rw [Finset.sum_attach a (fun j => pile f δ j n (takes r n)), sum_pile f hd hr, h.sum]
  · rintro ⟨j, hj⟩
    have bj : j ∈ bins ι r δ := by simpa [a] using hj
    refine ⟨?_, lip u δ j, restore T σ u r δ j, ?_, ?_, ?_⟩
    · refine exactReceipt _ _ _ (fun _ => pile_pure h.pure) (fun _ => pile_lvl p hf) ?_
      filter_upwards [takes_real r] with n hr w
      rw [Twist.fee_twist]
      exact pile_world h hr w
    · simpa [Twist.meter, restore] using hδ
    · exact (takes_real r).mono fun _ hr => pile_claims h hd hr
    · cases T with
      | divisor => exact restore_slice h hd bj
      | disk D =>
        rw [Bonus]
        refine exactReceipt _ _ _ (fun _ => pile_pure h.pure) (fun _ => pile_lvl p hf) ?_
        filter_upwards [takes_real r] with n hr w
        rw [sale_iff]; split
        · exact restore_disk h hd hr (by assumption)
        · rw [Twist.fee_twist]
          exact pile_world h hr w

lemma win_token (T : Test P) (σ : TSec P) (r : ℚ≥0) :
    ∀ᶠ F in atTop, Win F T (twist σ r) := by
  cases T with
  | divisor S => obtain ⟨_, _, h⟩ := slice S σ; exact win_split h r
  | disk D =>
    rcases min_choice (D.alpha * σ.height) (D.floorG σ) with h|h
    · exact win_intact_disk h r
    · obtain ⟨_, _, k⟩ := disk D σ h; exact win_split k r

lemma win (T : Test P) (t : Twist P) :
    ∀ᶠ F in atTop, Win F T t := by
  induction t using Twist.induction with
  | zero => exact Eventually.of_forall fun _ => win_zero
  | step s σ r ih =>
    filter_upwards [pen_lvl P, ih, win_token T σ r] with F p h k
    exact h.add k p

/-! ## Inclusion for each credited piece -/

open Canvas

variable {c : Factorial} {X Y : Rectangle K} {f : ℕ → Sec P} {u : K → ℝ}

lemma image_jet [∀ i, (P i).IsArith] (h : Ready c F X Y f)
    (hx : 0 ≤ X.2) (d : Girth f (Y.2-X.2))
    (hc : ∀ᶠ n : ℕ in atTop, Claims T (f n) ((n.factorial:ℝ) • u))
    (i) (hb : (P i).GoodPoint (point T i) F) :
    imageSubobject (stamp c F X Y f) ≤
      (leaf P c F Y (.jet i (point T i))).level (u i) := by
  rw [h.stamp_eq]; apply le_of_in; intro I y hy
  obtain ⟨x, rfl⟩ := in_image.mp hy
  obtain ⟨z, hz, rfl⟩ := roomRead_surj h.src x
  rw [roomMap_read h.src h.dst h.inkBound hz]
  apply (in_jetScore (C:=cv c F) h.dst hb (h.inkBound.run hz) _).mpr
  have t : Tendsto Pair.n (pairs ((cv c F).scale K) I) atTop :=
    (pairs_tendsto _ _).mono_right c.toFilter_le
  filter_upwards [t.eventually hc, t.eventually (d.inflate hx)] with r hc hi
  rw [delta_run, vanish_iff_order, hi, Sec.order_mul]
  apply le_add_left
  exact le_trans (Nat.cast_le.mpr (Nat.floor_le_ceil _)) (hc i)

lemma image_pin (h : Ready c F X Y f) {e : Pole} (he : e.Valid F) (ep : 0 < e) {r : ℝ}
    (hb : MatBound ((cv c F).scale K) F (std Y.1-r • e-std X.1) (ink X.2 Y.2 f)) :
    imageSubobject (stamp c F X Y f) ≤
      (leaf P c F Y (.pin e)).level r := by
  change _ ≤ (pinScore ..).level _
  rw [h.stamp_eq, pinScore_level h.dst he ep]
  rcases le_total r 0 with hr|hr
  · rw [posPart_of_nonpos hr, zero_smul, sub_zero, roomCut_self h.dst]; exact le_top
  apply le_of_in; intro I y hy
  obtain ⟨x, rfl⟩ := in_image.mp hy
  obtain ⟨z, hz, rfl⟩ := roomRead_surj h.src x
  rw [roomMap_read h.src h.dst h.inkBound hz, in_roomCut h.dst (h.dst.sub (he.smul _))
      (depress_le _ ep.le _) (h.inkBound.run hz), posPart_of_nonneg hr]
  exact ⟨_, by simp, hb.run hz⟩

section

variable {R : Type*} [CompleteLattice R] [Score.HasGap R]
    {m : Marker P → Score R} {Z : R}

omit [Fintype K] in
lemma stick_le {x : Pt P} {w : K → ℝ}
    (h : ∀ i, Z ≤ (m (.jet i (x i))).level (u i))
    (hw : ∀ i, 0 < w i) {i : K} {l : List K} (hl : (i::l).Nodup) :
    Z ≤ ((stick x w i l).eval m).level (∑ j ∈ (i::l).toFinset, w j * u j) := by
  have a i : Z ≤ ((m (.jet i (x i))).scale (w i)).level (w i * u i) := by
    rw [Score.level_scale _ (hw _), mul_div_cancel_left₀ _ (hw _).ne']; apply h
  induction l generalizing i with
  | nil => simp; exact a i
  | cons j l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hn)]
    exact (le_inf (a i) (ih hl)).trans (Score.inf_le_level_add le_rfl)

lemma slice_le (S : Slice P) (h : ∀ i, Z ≤ (m (.jet i (S.x i))).level (u i)) :
    Z ≤ ((Test.divisor S).expr.eval m).level (val (.divisor S) u) := by
  have n : (S.i::S.others.toList).Nodup := by simp [Slice.others, Finset.nodup_toList]
  simpa [Slice.others, Test.expr, val] using stick_le h S.wt_pos n

lemma disk_le (D : Disk P) {r : ℝ}
    (h : ∀ i, Z ≤ (m (.jet i (D.x i))).level (u i))
    (hp : Z ≤ (m (.pin D.cell)).level r) :
    Z ≤ ((Test.disk D).expr.eval m).level (r + val (.disk D) u) := by
  suffices ∀ l : List K, l.Nodup →
      Z ≤ ((D.listen l).eval m).level (r + D.rate * ∑ i ∈ l.toFinset, u i) from by
    simpa [Test.expr, val] using this _ (Finset.nodup_toList Finset.univ)
  rintro (_|⟨i, l⟩) hn
  · simp; exact hp
  · have s := stick_le (w:=fun _ => 1) h (fun _ => zero_lt_one) hn
    simp only [one_mul] at s
    apply le_trans _ (Score.inf_le_level_add le_rfl)
    refine le_inf hp ?_
    rw [Term.eval, Score.level_scale _ D.pos, mul_div_cancel_left₀ _ D.pos.ne']
    exact s

end

def ValidCell (F : Level) : Test P → Prop
 | .disk D => D.cell.Valid F
 | _ => True

variable [∀ i, (P i).IsArith] {L : ℝ} (c)

lemma Credit.stamp_le (p : ∀ i, (P i).AtLevel F)
    (hc : Credit F T t ε f)
    (hx : 0 ≤ X.2)
    (hs : (std X.1).Valid F) (hd : (std Y.1).Valid F)
    (hb : ∀ i, (P i).GoodPoint (point T i) F) (hv : ValidCell F T)
    (hL : t.fee ≤ L) (e : Y = X + t.enlarge L) :
    Ready c F X Y f ∧
      imageSubobject (stamp c F X Y f) ≤
        (T.expr.eval (leaf P c F Y)).level (T.threshold t L - ε) := by
  have gap : std Y.1 - std X.1 = L • Pole.H := by
    rw [e, Prod.fst_add, map_add, add_sub_cancel_left]
    exact std_pin (Pole.isPin_H.smul _)
  obtain ⟨rf, u, z, l, h, b⟩ := hc
  have rr : Ready c F X Y f :=
    rf.ready p hs hd (gap.symm ▸ smul_le_smul_of_nonneg_right hL Pole.H_nonneg) _
  have g : Girth f (Y.2-X.2) := by rw [e, Prod.snd_add, add_sub_cancel_left]; exact rf.girth
  have jet := fun i => image_jet rr hx g h i (hb i)
  refine ⟨rr, ?_⟩
  rw [Test.threshold]
  cases T with
  | divisor S =>
    have bz : 0 ≤ z := b
    rw [Test.slope, zero_mul, zero_add]
    exact (slice_le S jet).trans (Score.antitone _ (by linarith))
  | disk D =>
    rw [Test.slope]
    rw [Bonus] at b
    apply le_trans _ (Score.antitone _ (show _ ≤ D.alpha * L-z + val (.disk D) u from by linarith))
    apply disk_le D jet
    apply image_pin rr hv D.cell_pos
    rw [sub_right_comm, gap]
    have r' : Receipt F f (sale D L z, t.width) := b.raise (sale_mono D hL z) rfl
    exact r'.ink_bound p c _ _

variable (X)

/-- Both tests on a single axis of the ordinary model. -/
public lemma mu_test (h : t.fee ≤ L) (T : Test P) :
    ∀ᶠ F in atTop,
      imageSubobject (mu c F X (X + t.enlarge L) t) ≤
        (T.expr.eval (leaf P c F _)).level (T.threshold t L) := by
  let Y := X + t.enlarge L
  have hb : ∀ᶠ F in atTop, ∀ i, (P i).GoodPoint (point T i) F :=
    eventually_all.mpr fun _ => Pencil.eventually_goodPoint ..
  have hv : ∀ᶠ F in atTop, ValidCell F T := by
    cases T with
    | divisor => exact Eventually.of_forall fun _ => trivial
    | disk D => exact D.cell.eventually_atLevel.mono fun _ h => ⟨D.isPin, h⟩
  filter_upwards [pen_lvl P, hb, hv, std_valid X.1, std_valid Y.1, win T t] with F p hb hv hs hd k
  by_cases hx : 0 ≤ X.2
  swap
  · rw [(short_tape hx).eq_of_src (mu ..) 0, imageSubobject_zero]; exact bot_le
  rw [Score.left, mu_play _ _ rfl]
  refine le_iInf₂ fun b bl => ?_
  obtain ⟨ι, _, f, e, hf⟩ := k _ (sub_pos.mpr bl)
  have good i := (hf i).stamp_le c p hx hs hd hb hv h rfl
  rw [← stamp_congr e]
  exact stamp_sum_le (fun i _ => (good i).1) (fun i _ => by simpa using (good i).2)

end Cheap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
