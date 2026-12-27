module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Tonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Experiments measuring quotient entropies

We read a transported label quotient at a large temperature t to
estimate a Busemann (and hence length) by squared distances. In a
calibrated shot the location in the main factor is revealed by such
measurements with an additional external offset of quadratic size.

The experiment itself uses the original quotient on arithmetic
labels. Its measurement thus also accessible to sampling theory.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath Info

/-! ## Templates -/

private def crossbar (A B C D M : Slot) :
    Reindex ((B*D)*(M*(A*C))) (M*((A*B)*(C*D))) :=
  fun _ => {
    toFun := fun ((x,y),m,z,w) => (m,(z,x),(w,y))
    invFun := fun (m,(z,x),(w,y)) => ((x,y),m,z,w)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private lemma crossbar_points {S : World} {A B C D : Slot} [Live A] [Live B] [Live C]
    [Live D] (M : Slot) [Live M] (x : S.Air B) (y : S.Air D) :
    crossbar A B C D M ◂ₛ ((x ⊗ₛ y) ⊗ₛ 0) =
      (0 : S.Air M) ⊗ₛ (((0 : S.Air A) ⊗ₛ x) ⊗ₛ ((0 : S.Air C) ⊗ₛ y)) := by
  rw [← Air.ten_zero_zero (A:=M) (B:=A*C), ← Air.ten_zero_zero (A:=A) (B:=C)]
  dance [3,5,1,2,4]
  intros; rfl

section Slide

variable {L : Latch} {p : Tip L.U} {a : Arc p.base L.one}
    {b : Batch L p a} {T : Tile}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

private def joinKey (e : T.mail b.I ≃ X × Y) :
    Reindex (spine.reg X * spine.reg Y) (spine.reg (T.mail b.I)) :=
  (Block.join spine.lam X Y).trans (Block.letters spine.lam e.symm)

variable (j : ℕ) (e : T.mail b.I ≃ X × Y) (t s : ℝ)

private def slide : Template (T.board b.I j) where
  X := spine.reg Y
  Y := spine.reg (Hi b T)
  Z := T.Mode j * (spine.reg X * spine.reg (Lo b T))
  tx := T.k*t
  ty := T.k*(s/2)
  perm := (crossbar _ _ _ _ _).trans ((Reindex.refl _).mul
    (((joinKey e).mul (joinKey (extKey b T))).trans (Block.join _ _ _)))

private lemma join_air (ω : Draw spine) :
    joinKey e ◂ₛ ((0 : (T.world ω).Air (spine.reg X)) ⊗ₛ
      (T.world ω).air (ω.ambient.ghz (spine.reg Y) 0 (T.k*t))) =
        ((T.world ω).focus e t).air := by
  rw [joinKey, Air.perm_trans,focus,breeze_eq]
  rfl

private lemma slide_seat (ω : Draw spine) :
    (T.world ω).air ((slide j e t s).point ω.ambient) =
      seat j ((T.world ω).focus e t) (flare b T ω s) := by

  simp only [slide,Template.point]
  erw [air_perm,Air.perm_trans,air_ten,air_ten,air_zero,crossbar_points,
    Air.perm_mul,Air.perm_zero,Air.perm_trans,Air.perm_mul,join_air,join_air]
  rfl

end Slide

/-! ## Quotient probe -/

section Probe

variable {X : Type} [AddCommGroup X]

private def qFlag (U : AddSubgroup X) : Flag X (X ⧸ U) U :=
  Flag.ofExact U.subtype (QuotientAddGroup.mk' U) U.subtype_injective
    (QuotientAddGroup.mk'_surjective _) (fun x => by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨z,rfl⟩; exact z.property⟩)

private def qKey (U : AddSubgroup X) : X ≃ U × (X ⧸ U) :=
  (qFlag U).e.trans (Equiv.prodComm ..)

variable [Finite X] {S : World} {t : ℝ}

private lemma qCaps (U : AddSubgroup X) (ht : 0 ≤ t) :
    (S.read (QuotientAddGroup.mk' U) 0 t).Caps 0 t := by
  change (S.read (qFlag U).proj 0 t).Caps 0 t
  rw [Sky.read_flag _ ht]
  exact Sky.caps_probe _ _ ht

private lemma q_recenter (U : AddSubgroup X) (ht : 0 ≤ t) :
    (S.read (QuotientAddGroup.mk' U) 0 t).recenter t = S.focus (qKey U) t := by
  change (S.read (qFlag U).proj 0 t).recenter t = _
  rw [Sky.read_flag _ ht,Sky.recenter_flag _ _ ht]
  simp [focus,qKey,Flight.perm_trans,Flight.ten_swap]

lemma probe_entropy {A : Type} (y : S.Sky X) (f : X → A) (ht : 0 ≤ t) :
    |dist (S.read f 0 t) y ^ 2 - t^2 * shannon f - 2*t*y.h f| ≤
      dist y (S.beacon X 0) ^ 2 := by
  rw [dist_comm]
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := (abs_le.mp (y.abs_h_sub (S.read f 0 t) f)).2
    rw [S.h_read f ht] at h
    have k := sq_nonneg (dist y (S.read f 0 t) - t * √(shannon f))
    rw [sub_sq, mul_pow,Real.sq_sqrt (shannon_nonneg _)] at k
    linarith only [mul_le_mul_of_nonneg_left h ht,k,sq_nonneg (dist y (S.beacon X 0))]
  · have h := y.prox_h (S.beacon X 0) f ht
    rw [S.flow_lamp_zero f _ ht,h_beacon] at h
    linarith only [h]

lemma caps_bound {x y : S.Sky X} (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
    dist x y ^ 2 ≤ t^2 * bits X := by
  simpa [mul_pow,Real.sq_sqrt (bits_nonneg _)] using
    pow_le_pow_left₀ dist_nonneg (hx.diam hy) 2

private lemma q_dist {y : S.Sky X} (hy : y.Caps 0 t)
    (U : AddSubgroup X) (e : X ≃+ X) :
    dist (e.toEquiv ◂ₛ S.focus (qKey U) t) (y.recenter t) =
      dist (S.read (QuotientAddGroup.mk' U) 0 t) (e.symm.toEquiv ◂ₛ y) := by
  rw [← Flight.dist_perm e.toEquiv.symm,Flight.perm_symm_perm,←q_recenter _ hy.le]
  have h : e.toEquiv.symm ◂ₛ y.recenter t = (e.symm.toEquiv ◂ₛ y).recenter t :=
    (Sky.recenter_perm e.symm hy).symm
  rw [h]
  exact Sky.dist_recenter (qCaps _ hy.le) (hy.perm e.symm)

end Probe

variable {L : Latch} {q : Tip L.U} {a : Arc q.base L.one}
    {b : Batch L q a} {T : Tile} {j : ℕ}

/-- Marker measurement for quotient probe at temperature t. -/
def echo (G : Drum b T j) (U : AddSubgroup (T.mail b.I)) (t : ℝ) :
    Experiment where
  A := _
  source := slide j (qKey U) 0 1
  target := slide j (qKey U) t (t^2+1)
  G := G

variable {ω : Draw spine}

private lemma measure_eq (G : Drum b T j) (U : AddSubgroup (T.mail b.I)) (t : ℝ)
    (f : Address b T) :
    dist (shot G f (flare b T ω 1))
        (seat j (f ◂ₛ (T.world ω).focus (qKey U) t) (flare b T ω (t^2+1))) =
      (T.world ω).μ * (echo G U t).measure ω := by
  have h := slide_seat j (qKey U) 0 1 ω
  rw [focus_zero] at h
  rw [shot_dist,←h,←slide_seat,←air_act,dist_air]
  rfl

/-! ## Accuracy -/

/-- Normalized echo level, twice square of normalized measured distance. -/
@[expose] def level (G : Drum b T j) (U : AddSubgroup (T.mail b.I)) (t : ℝ) (ω : Draw spine) :=
  2 * ((echo G U t).measure ω / T.R)^2

/-- Deterministic offset due to probe length and external marker. -/
def offset (U : AddSubgroup (T.mail b.I)) (t : ℝ) :=
  ((t^2+1)^2 * shin b T + t^2 * shannon (QuotientAddGroup.mk' U)) / T.r

/-- Signal: entropy in arithmetic coordinates, normalized by r. -/
@[expose] def signal (f : Address b T) (y : Pitch b T ω) (U : AddSubgroup (T.mail b.I)) :=
  (f.symm ◂ₛ y).h (QuotientAddGroup.mk' U) / T.r

lemma level_eq (G : Drum b T j) (U : AddSubgroup (T.mail b.I)) (t : ℝ) :
    level G U t ω = ((T.world ω).μ * (echo G U t).measure ω)^2 / T.r := by
  rw [level,div_pow,mul_pow,T.R_sq,(T.world ω).μ_sq,T.k_world]; ring

variable {G : Drum b T j} {t σ C δ P acc : ℝ} {u v : Position b}
    {p : ℤ} {g : L.G}

private lemma normalize_echo {m t s A D r d H : ℝ}
    (hr : 0 < r)
    (h : |m^2 - (t^2+1)^2*A - d^2| ≤ 9*(D*r))
    (k : |d^2 - t^2*s - 2*t*H| ≤ D*r) :
    |m^2/r - ((t^2+1)^2*A + t^2*s)/r - 2*t*(H/r)| ≤ 10*D := by
  rw [←mul_div_assoc,←sub_div,←sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  rw [abs_le] at h k ⊢
  constructor <;> linarith

private lemma Hit.echo {y : Pitch b T ω} {e : T.mail b.I ≃+ T.mail b.I}
    (h : Hit (1/t^4) (shot G e.toEquiv (flare b T ω 1))
      (y.recenter t) (flare b T ω 1))
    (hy : y.Caps 0 (1/2)) (ht : 1 ≤ t) (U : AddSubgroup (T.mail b.I)) :
    |level G U t ω - offset U t - 2*t*signal e.toEquiv y U| ≤ 10*density b T.l T.h := by
  have ht' := one_pos.trans_le ht
  have hyt := hy.weaken le_rfl (by linarith : (1:ℝ)/2 ≤ t)
  let x := e.symm.toEquiv ◂ₛ y
  let c : Pitch b T ω := (T.world ω).beacon _ 0
  have hc : dist x c ^ 2 ≤ threshold b T := calc
    _ ≤ (1/2)^2 * bits (T.mail b.I) := caps_bound (hy.perm e.symm) (cold_caps _ _ _ (by norm_num))
    _ ≤ _ := by linarith only [bits_le b T,threshold_pos b T]
  let z := e.toEquiv ◂ₛ (T.world ω).focus (qKey U) t
  have hd : dist z (y.recenter t) ^ 2 ≤ t^2 * threshold b T := by
    rw [q_dist hyt U e]
    exact (caps_bound (qCaps U ht'.le) (hyt.perm e.symm)).trans
      (mul_le_mul_of_nonneg_left (bits_le ..) (sq_nonneg _))
  have k := h.measure (marker ..) (one_le_pow₀ ht) z hd (shin_le ..) (by positivity)
    (le_trans (le_of_eq (by field_simp)) (threshold_ge ..))
  unfold z at k
  rw [measure_eq,q_dist hyt] at k
  have l := (probe_entropy x (QuotientAddGroup.mk' U) ht'.le).trans hc
  rw [level_eq]
  exact normalize_echo T.r_pos k l

/-- Uniform target for mode and geometric accuracy. -/
@[expose] def Tune (C D t δ P : ℝ) :=
  Setting C (tailBudget D t) (1/t^4) δ P

lemma Tune.exists (hc : 1 ≤ C) {D : ℝ} (hd : 1 ≤ D) (ht : 1 ≤ t) :
    ∃ δ > 0, ∃ P > 0, Tune C D t δ P :=
  Setting.exists hc ((zero_le_one.trans hd).trans (tailBudget_lower (zero_le_one.trans hd) _))
    (by have := one_pos.trans_le ht; positivity)

/-- Reading arithmetic probes using a geometric field on one tile.
Accuracy, mode choice and scale separation depend on t; error constant
does not. -/
theorem accuracy (ht : 1 ≤ t) (hd : 0 < δ)
    (tune : Tune C (density b T.l T.h) t δ P) (hj : eta j ≤ δ)
    (focal : Focal b T t δ) (hp : P*T.R ≤ acc)
    (song : Song σ C acc u p g ω G)
    {y : Position b → Pitch b T ω} (hy : Tonic σ C (slack δ j) y)
    (near : dist (y u) (y v) ≤ slack δ j * T.w)
    (U : AddSubgroup (T.mail b.I)) :
    |level G U t ω - offset U t - 2*t*signal (dst b T p g) (y v) U| ≤
      10*density b T.l T.h :=
  Hit.echo (e := move b T p g) (song.hit tune hp
    (hy.ready ht hj focal (near.trans
      (mul_le_mul_of_nonneg_right (slack_le_self hd j) T.w_pos.le)))) (hy.caps _) ht U

/-! ## Sampling cost -/

lemma rated_board (T : Tile) (b : Batch L q a) (j : ℕ) :
    spine.Rated (T.board b.I j) :=
  spine.rated_iff.mpr ⟨_,T.tendsto_board_card _⟩

lemma rate_board (T : Tile) (b : Batch L q a) (j : ℕ) :
    spine.rate (T.board b.I j) ≤ 2*density b T.l T.h*T.r := by
  rw [Place.rate_eq (p:=spine) (T.tendsto_board_card _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (bits_le ..) (by norm_num)

def echoCost (C D t : ℝ) := max C ((t^2+1)*(2*D))

lemma echoCost_pos (hc : 0 < C) (D t : ℝ) : 0 < echoCost C D t := hc.trans_le (le_max_left ..)

theorem echo_bounded {K : SubNF} {ρ M : ℝ} {ι : Type} {s : ι → Set (GalAbs ℚ)}
    (hc : 1 ≤ C) (hm : T.r ≤ M)
    (ha : Affordable spine K G M)
    (hw : ∀ i f, f ∈ s i → ∀ z : ℕ → ℂ, (∀ l, ‖z l‖ = ρ) → Works spine G f z (C*T.R))
    (U : AddSubgroup (T.mail b.I)) (ht : 1 ≤ t) :
    (echo G U t).Bounded spine K ρ s
      (echoCost C (density b T.l T.h) t * M)
      (echoCost C (density b T.l T.h) t * T.R) := by
  let D := density b T.l T.h
  let B := echoCost C D t
  have hd : 1 ≤ 2*D := by
    have : 1 ≤ D := one_le_density ..
    linarith
  have cb : C ≤ B := le_max_left ..
  have tb : (t^2+1)*(2*D) ≤ B := le_max_right ..
  have db : 2*D ≤ B := (le_mul_of_one_le_left (zero_le_one.trans hd)
    (by nlinarith : 1 ≤ t^2+1)).trans tb
  have cool {x : ℝ} (hx : x ≤ t^2+1) :
      T.k * x * √(spine.rate (T.board b.I j)) ≤ B*T.R := calc
    _ ≤ T.k * (t^2+1) * (2*D*T.w) := mul_le_mul
      (mul_le_mul_of_nonneg_left hx T.k_pos'.le)
      (by
        apply Real.sqrt_le_iff.mpr
        refine ⟨mul_nonneg (zero_le_one.trans hd) T.w_pos.le,(rate_board ..).trans ?_⟩
        rw [mul_pow,T.w_sq]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide)) T.r_pos.le)
      (by positivity) (by positivity)
    _ = (t^2+1)*(2*D) * T.R := by rw [←T.k_w]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right tb T.R_pos.le
  have tn := zero_le_one.trans ht
  have k := T.k_pos'.le
  exact ⟨rated_board ..,(rate_board ..).trans
      (mul_le_mul db hm T.r_pos.le (zero_le_one.trans (hc.trans cb))),
    ⟨mul_nonneg k le_rfl,mul_nonneg k (by positivity),cool (by nlinarith),cool (by nlinarith)⟩,
    ⟨mul_nonneg k tn,mul_nonneg k (by positivity),cool (by nlinarith),cool (by nlinarith)⟩,
    ha.mono (le_mul_of_one_le_left (T.r_pos.le.trans hm) (hc.trans cb)),
    fun i f hf z hz => (hw i f hf z hz).mono (mul_le_mul_of_nonneg_right cb T.R_pos.le)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
