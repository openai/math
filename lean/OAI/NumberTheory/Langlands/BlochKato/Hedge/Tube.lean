module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Stagger
public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Shift
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit.Deep

/-!
# Tubes from translated coupons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {s c d : ℝ}
  {X Y Z : Strip F p}

def cone (p : Nat.Primes) (M : F.Model) (c s : ℝ) (a : ℝ) (x : F) (t : ℝ) :=
  F.triangle p s (t+c) M.val ⊔ F.triangle p s (t-a) x

def tube (M : F.Model) (c s a : ℝ) (k : PhasePair G p → F) : Strip F p :=
  fun z => cone p M c s a (k z)

variable {a : ℝ} {k : PhasePair G p → F}

private lemma rolls (M : F.Model) (p : Nat.Primes) (c s a : ℝ) (x : F) (z : PhasePair G p) :
    F.Rolls p s (cone p M c s a x) :=
  Permit.rolls_plus (rolls_floor M p c s z) a x

private lemma cone_house (hc : 0 ≤ c) {x : F} (hx : x ≤ M.val) (z : PhasePair G p) :
    Housed M p s (max c a) (cone p M c s a x) :=
  Permit.housed_plus (floor_housed M p s hc z) hx a

private lemma span_go (f : Here R M p s) (z) {t} (l : Permit.Band s t) {u v : ℕ → F}
    (h : Tendsto (fun n => R.j p z (u n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => R.j p z (Permit.span p l (u n)) (Permit.span p l (v n))) atTop (𝓝 0) := by
  induction l using Finset.induction_on with
  | empty => simp [Permit.span]
  | @insert i l _ ih =>
    have b := h.add ih
    rw [add_zero] at b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b (fun _ => zero_le)
      fun n => ?_
    unfold Permit.span
    rw [Finset.sup_insert,Finset.sup_insert]
    exact ((R.j p z).sup_cross ..).trans (add_le_add ((f.film z).cut ..).le le_rfl)

private lemma cone_lip (f : Here R M p s) (hc : 0 ≤ c) (a t : ℝ)
    {x : F} (hx : x ≤ M.val) (z) {δ} (hd : 0 ≤ δ) :
    R.j p z (cone p M c s a x t) (cone p M c s a x (t+δ)) ≤
      ENNReal.ofReal (δ * (max (t+δ+c) 0 / s)) :=
  lip f (rolls M p c s a x z) ((cone_house hc hx z).le) (fun _ => le_sup_left) hd t z

-- At fixed depth the cone operation is continuous here:
-- approximate by fixed list translations at arbitrarily fine pitch.
-- This will let us preserve softness.
private lemma cone_go (f : Here R M p s) (hc : 0 ≤ c) (a t : ℝ) (z)
    {u v : ℕ → F} (hu : ∀ n, u n ≤ M.val)
    (h : Tendsto (fun n => R.j p z (u n) (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => R.j p z (cone p M c s a (u n) t) (cone p M c s a (v n) t))
      atTop (𝓝 0) := by
  let g := R.j p z
  rcases le_total (t-a) 0 with ta|ta
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => ?_)
    simp only [cone, F.triangle_nonpos p s ta]
    exact (g.sup_cross ..).trans_eq (by simp [g])
  refine tendsto_order.2 ⟨fun _ hb => False.elim ((not_lt_of_ge zero_le) hb), fun b hb => ?_⟩
  let e (δ : ℝ) := ENNReal.ofReal (δ * (max (t+δ+c) 0 / s))
  have cont : Continuous e := ENNReal.continuous_ofReal.comp (by fun_prop)
  have l : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    simpa [e] using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨δ,d,db⟩ := ((eventually_mem_nhdsWithin).and (l.eventually (gt_mem_nhds hb))).exists
  change 0 < δ at d
  change e δ < b at db
  obtain ⟨list,vlist⟩ := Permit.net F p f.pos d (t-a)
  have lim := (span_go f z list h).const_add (e δ)
  rw [add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds db)] with n hn
  refine lt_of_le_of_lt ((g.triangle _ (cone p M c s a (u n) (t+δ)) _).trans
    (add_le_add (cone_lip f hc a t (hu n) z d.le) ?_)) hn
  unfold cone
  refine (g.sup_cross ..).trans ?_
  rw [g.zero (F.triangle_anti p s (show t+c ≤ t+δ+c by linarith) _), zero_add,
    show t+δ-a = t-a+δ by ring]
  exact g.mono (vlist ta _) (Permit.span_le f.pos list)

lemma path_tube (f : Here R M p s) (hc : 0 ≤ c) (hk : Permit.Allowed R M k) (a) :
    Path R M (max c a) s (tube M c s a k) where
  soft t := by
    obtain ⟨u,h⟩ := hk.soft
    refine ⟨fun n => (u n).map (fun x => cone p M c s a (x ⊓ M.val) t), ?_⟩
    filter_upwards [hk.le,h] with z hz ⟨h₁,h₂⟩
    simp only [SimpleFunc.map_apply,tube]
    constructor
    · refine cone_go f hc a t z (fun _ => inf_le_right)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
          (fun _ => zero_le) (fun _ => (R.j p z).mono_left inf_le_left))
    · exact cone_go f hc a t z (fun _ => hz) (h₂.congr fun _ => ((R.j p z).trim_inf hz _).symm)
  housed := hk.le.mono fun z hz => cone_house hc hz z
  rolls := Eventually.of_forall fun z => rolls M p c s a _ z

lemma reaches_tube (k : PhasePair G p → F) (z) :
    k z ≤ tube M c s a k z a := by simp [tube,cone]

-- To test if a tube fits: shift a bit deeper into the tube, with controlled
-- loss, then translate into a deeper triangle with no loss. Now the gap
-- is bounded by what is tested in Read via spans.
private lemma gap_span (f : Here R M p s) (hc : 0 ≤ c)
    {t δ} (ht : 0 < t) (hd : 0 ≤ δ) (ha : 0 ≤ a)
    (z) (hk : k z ≤ M.val)
    (hx : Housed M p s c (X z)) (q : F)
    (hq : F.triangle p s (t+δ) (k z) ≤ q) :
    R.j p z (tube M c s a k z t) (X z t) ≤
      ENNReal.ofReal (δ * ((t+δ+c) / s)) + R.j p z q (shift M c s X a z t) := by
  let g := R.j p z
  have l := cone_lip f hc a t hk z hd
  rw [max_eq_left (by positivity)] at l
  refine (g.triangle _ (tube M c s a k z (t+δ)) _).trans (add_le_add l ?_)
  refine (no_loss f (by positivity) ha ((cone_house hc hk z).le _) (hx.le t) (hx t).1 z).trans ?_
  unfold cone
  rw [OrderIso.map_sup]
  have up : F.monoCut p a 0 (F.triangle p s (t+δ+c) M.val) ≤ shift M c s X a z t :=
    le_sup_of_le_left ((F.monoCut p a 0).monotone
      ((F.triangle_anti p s (by linarith : t+c ≤ t+δ+c) _).trans (hx t).1))
  unfold shift at up
  rw [sup_comm (F.monoCut p a 0 (F.triangle ..)), g.trim_sup _ up]
  refine g.mono_left (le_trans ?_ hq)
  simpa using (F.rolls_triangle p s (k z)).step (t+δ-a) ha (le_refl (0:ℝ))

lemma tube_fits (f : Here R M p s) (deep : L ≤ atTop) (hc : 0 ≤ c)
    (hk : Permit.Allowed R M k) (x : Box R M c s X)
    (ha : 0 ≤ a) (r : Read R M L c s X a k) :
    Fits R L s (tube M c s a k) X := by
  let δ := fun t : ℝ => if 0 < t then t⁻¹ else 1
  have d t : 0 < δ t := by unfold δ; split <;> positivity
  choose l hl using fun t => Permit.net F p f.pos (d t) t
  let Z : Strip F p := fun z t => Permit.span p (l t) (k z)
  have v : Under R M Z :=
    ⟨fun t => hk.soft.span (SimpleFunc.const _ (l t)) f.jet f.good,
      hk.le.mono fun _ hz t =>
        (Permit.span_le f.pos (l t)).trans ((F.triangle_le ..).trans hz)⟩
  have w := shift_box f hc x ha
  let e := fun t : ℝ => t⁻¹ * (1+(t⁻¹+c)/t)
  have lim : Tendsto e L (𝓝 0) := by
    have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have j := i.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((i.add_const c).div_atTop tendsto_id))
    rw [zero_mul] at j
    exact j.mono_left deep
  have lz : Fits R L s Z (shift M c s X a) := r l
  unfold Fits at lz
  have b := (lim.const_mul ((legMeasure G p).real Set.univ)).add lz
  rw [mul_zero,add_zero] at b
  refine fits_of_bound deep f.pos b (Eventually.of_forall fun t ht => ?_)
  rw [← smul_eq_mul, ← integral_const, ← integral_add (integrable_const _) (gap_int f v w t)]
  refine integral_mono_ae (gap_int f (path_tube f hc hk a).toBox.under x t)
    ((integrable_const _).add (gap_int f v w t)) ?_
  filter_upwards [hk.le, x.housed, v.le, w.housed] with z hkz hx hv hw
  have hs := f.pos
  have hd := d t
  have fin := bounded f z (hv t) (hw t).1
  have g := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,fin⟩)
    (gap_span f hc ht hd.le ha z hkz hx (Z z t) (hl t ht.le _))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (by positivity)] at g
  unfold gap
  refine (mul_le_mul_of_nonneg_left g (show 0 ≤ s/t by positivity)).trans_eq ?_
  rw [mul_add]
  suffices s/t * (δ t * ((t + δ t + c) / s)) = e t by rw [this]
  simp only [δ, ite_eq_left ht, e]
  field_simp
  ring

end OAI.NumberTheory.Langlands.BlochKato.Hedge
