module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Spend.Cold
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Diagonal

/-!
# Detection after translate

Accumulated savings beat the Arch cost to query both centers
provided enough samples. Used for upper bound on rank of joint
reading. Use JS units: depth 1 = valuation of residue prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio _root_.NumberField Filter Real

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {L : LField} (T : Tile) (J : ℕ)

abbrev Samples := Fin (J * T.count)

variable (K) in
/-- Pin at v of given duration (in valuation units). -/
def stud (v : FinPlace L) (D : ℝ) : Pole K :=
  Pole.pin K ((D * log v.p.val) • Pin.stud L v.toPlace)

/-- λ-unit proximity to sample. -/
def Hit (a : L) (v : FinPlace L) (i : Samples T J) (u : ℝ) : Prop :=
  1 ≤ u ∧ v.toPlace.abv (a-(i.val : L)) ≤ exp (-u * log v.p.val)

/-- J suffices at prices R (per unit aperture, both axes), C (paying y offsets),
when hits grant depth at rate g. -/
structure Enough (g R C : ℝ) : Prop where
  pos : 0 < J
  rate : 0 < g
  cost : 0 ≤ R
  transfer : 0 ≤ C
  lt : (1 + C) * R < g * J / 2


lemma enough_exists {g R C} (hg : 0 < g) (hr : 0 ≤ R) (hc : 0 ≤ C) : ∃ J, Enough J g R C := by
  obtain ⟨J,h⟩ := exists_nat_gt (2*((1+C)*R)/g)
  have pos := lt_of_le_of_lt (by positivity : 0 ≤ 2*((1+C)*R)/g) h
  exact ⟨J, by exact_mod_cast pos, hg, hr, hc, by linarith only [(div_lt_iff₀ hg).mp h]⟩

private lemma logp (v : FinPlace L) : 0 < log v.p.val :=
  log_pos (by exact_mod_cast v.p.property.one_lt)

lemma stud_nonneg {v : FinPlace L} {D : ℝ} (h : 0 ≤ D) : 0 ≤ stud K v D := by
  rw [stud, Pole.pin_nonneg]
  intro x
  exact mul_nonneg (mul_nonneg h (logp v).le) (Pin.stud_nonneg _ _ x)

private lemma stud_inf {v w : FinPlace L} {d e : ℝ} (h : 0 ≤ d) (k : 0 ≤ e) (ne : v ≠ w) :
    stud K v d ⊓ stud K w e = 0 := by
  apply le_antisymm _ (le_inf (stud_nonneg h) (stud_nonneg k))
  rw [stud, stud, ← Pole.pin_inf, ← map_zero (Pole.pin K), Pole.pin_le_pin]
  intro x
  have vw : v.toPlace ≠ w.toPlace := by simpa [FinPlace.toPlace] using ne
  by_cases hx : x.place L = v.toPlace
  · simp [hx,vw]
  · simp [hx]

private lemma procure (hJ : 0 < J) {g : ℝ} (hg : 0 < g) (a : L) :
    ∀ᶠ m : ℕ in atTop, ∃ (s : Finset (FinPlace L)) (u : FinPlace L → ℝ),
      (∀ v ∈ s, ∃ i, Hit (L := L) T J (a+m) v i (u v)) ∧
      (g * J / 2) * aperture T.x * log m ≤ ∑ v ∈ s, Pole.width (stud K v (g * T.w * u v)) := by
  have : Nonempty (Samples T J) := ⟨⟨0,mul_pos hJ T.count_pos⟩⟩
  have hinj : Function.Injective (fun i : Samples T J => (i.val : L)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  filter_upwards [diagonal_hits a hinj] with m hm
  obtain ⟨s,r,hr,paid⟩ := hm
  refine ⟨s,fun v => r v / log v.p.val, fun v hv => ?_, ?_⟩
  · obtain ⟨h,i,hi⟩ := hr v hv
    refine ⟨i, (one_le_div (logp v)).mpr h, ?_⟩
    rwa [neg_mul, div_mul_cancel₀ _ (logp v).ne']
  have ineq := mul_le_mul_of_nonneg_left paid (mul_pos hg T.pos).le
  rw [Finset.mul_sum, Fintype.card_fin, Nat.cast_mul] at ineq
  apply le_trans _ (ineq.trans_eq _)
  · rw [← T.total]
    exact le_of_eq (by ring)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [stud, Pole.width_pin, map_smul, Pin.width_stud, mul_assoc _ (_ / _) (log _),
    div_mul_cancel₀ _ (logp v).ne', smul_eq_mul]
  ring

variable {J}
  {S : Type} [Ring S] {F : Fabric S (Paint K)}
  {P : Packets K} {b : ℕ → ℝ} {x y : ℕ} {c : Paint K} {C R g : ℝ}

theorem Spend.hits (h : Spend F (P.bed b) x y c C) (hj : Enough J g R C)
    (a : L) (d₀ : Paint K) :
    ∀ᶠ m : ℕ in atTop, ∀ {d : Paint K}, d.2 = d₀.2 →
      (P.bed b).w d x ≤ (P.bed b).w d₀ x + R * log m * aperture T.x →
      (P.bed b).w d y ≤ (P.bed b).w d₀ y + R * log m * aperture T.x →
      ∀ z : (F.slot {c} d).cycles 0,
        (∀ v i u, Hit (L := L) T J (a+m) v i u →
          (F.cut {c} (mark x (stud K v (g * T.w * u))) d).f z = 0) →
        z = 0 := by
  obtain ⟨D,base⟩ := h.detect d₀.2
  let start := (P.bed b).w d₀ x + C * max 0 ((P.bed b).w d₀ y) - D
  filter_upwards [procure (K := K) T J hj.pos hj.rate a, eventually_ge_atTop 1,
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (mul_pos (sub_pos.mpr hj.lt) (aperture_pos T.x))).eventually
      (eventually_ge_atTop start)] with m hits hm growth
  intro d hd hx hy z van
  obtain ⟨s,u,found,paid⟩ := hits
  have pos v (hv : v ∈ s) : 0 ≤ g * T.w * u v :=
    mul_nonneg (mul_pos hj.rate T.pos).le (zero_le_one.trans (found v hv).choose_spec.1)
  refine base s (fun v => stud K v (g * T.w * u v)) (fun v hv => stud_nonneg (pos v hv))
    (fun v hv w hw => stud_inf (pos v hv) (pos w hw)) hd ?_ z
    (fun v hv => van _ _ _ (found v hv).choose_spec)
  have yn : max 0 ((P.bed b).w d y) ≤ max 0 ((P.bed b).w d₀ y) + R * log m * aperture T.x :=
    max_le
      (add_nonneg (le_max_left ..) (mul_nonneg (mul_nonneg hj.cost
        (log_nonneg (by exact_mod_cast hm))) (aperture_pos T.x).le))
      (hy.trans (add_le_add_left (le_max_right ..) _))
  simp only [Packets.bed_pole]
  have margin : start ≤ (g * J / 2 - (1+C)*R) * aperture T.x * log m := growth
  unfold start at margin
  linarith only [paid,margin,hx,mul_le_mul_of_nonneg_left yn hj.transfer]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
