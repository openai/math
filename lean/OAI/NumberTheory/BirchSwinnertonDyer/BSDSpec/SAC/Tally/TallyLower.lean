module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally.TallyBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Matchbook
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Rebase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally.TallyUpper

/-! Lower comparison: tighten ordinary lists to literal tests with tolerance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally

open Ordinary Filter Topology
open scoped ENNReal

variable {I D : Type} {s : I → Slot} {F : FieldOfWork} {G : Bases s}
variable {p : Pole} {c : D → Condition s}

open BSD Classical P2.Canvas
open P2.Count hiding Lists rate tendsto_rate

variable [Fintype I] {u : P2.Factorial} {L : ℕ → Type} {a : Lists G L}

/-! ## An equivalent cost scale -/

section

variable (u F G)

private abbrev vol (s : I → Slot) := volume (Album.apertures s)
private abbrev factor (s : I → Slot) := vol s * degree F
private abbrev σ (s : I → Slot) := u.scale (Nat.card I) (factor F s)

private lemma deg_pos : 0 < (degree F : ℝ) := by
  exact_mod_cast (show 0 < degree F from Module.finrank_pos)

private lemma frame_gain :
    Tendsto (fun n => (n.factorial : ℝ) * Nat.card (Frame s G n) / (σ F u s).s n)
      u.f (𝓝 (1 / degree F : ℝ)) := by
  obtain ⟨M⟩ := tickets_exist
  change Album at M
  have hv : 0 < vol s := volume_pos fun i => (s i).pos
  have hf : 0 < factor F s := mul_pos hv (deg_pos F)
  have he : 1 / degree F = vol s / factor F s := by
    rw [factor, ← div_div, div_self hv.ne']
  rw [he]
  have h := tendsto_card_box (M.models s) (Album.apertures s) u
  rw [posPart_of_nonneg (fun i => (s i).pos.le)] at h
  refine (h.div_const (factor F s)).congr fun n => ?_
  have hk : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [frame_card G (M.split s), ← Nat.card_congr (M.frameE s n),
    show (σ F u s).s n = _ from u.scale_s _ hf n, pow_succ', mul_assoc,
    mul_div_mul_left _ _ hk, div_div, ← Nat.card_eq_fintype_card]

private abbrev coords (F : FieldOfWork) (G : Bases s) (u : P2.Factorial) : Coords (σ F u s) where
  val := Ordinary.Frame s G
  fits := Index.fits_of_tendsto (x := 1 / degree F) (by
    simpa only [Index.card,Nat.card_eq_fintype_card] using! frame_gain F G u)

private lemma cost_rate (a : Lists G L) :
    cost (σ F u s) a = rate u.u F G a := by
  let d (n : ℕ) := n.factorial * (Nat.card (Frame s G n) : ℝ) * degree F
  have rat : Tendsto (fun n => d n / (σ F u s).s n) u.f (𝓝 1) := by
    have h := (frame_gain F G u).mul_const (degree F : ℝ)
    rw [div_mul_cancel₀ _ (deg_pos F).ne'] at h
    exact h.congr fun n => (mul_div_right_comm ..).symm
  have tt := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal rat) (by simp)
    (tendsto_rate u.u F a) (by simp)
  rw [ENNReal.ofReal_one, one_mul] at tt
  refine tendsto_nhds_unique (P2.Count.tendsto_rate _ _) (tt.congr' ?_)
  filter_upwards [rat.eventually_const_lt zero_lt_one] with n hn
  rw [bp, ← ENNReal.ofReal_mul hn.le]
  congr 1
  have hd : 0 < d n := (div_pos_iff_of_pos_right ((σ F u s).s_pos n)).mp hn
  change _ * (_ / d n) = _
  rw [div_mul_div_comm,mul_comm _ (d n),mul_div_mul_left _ _ hd.ne']
  rfl

end

/-! ## Tightening -/

section

variable [∀ n, Fintype (L n)]

private lemma tighten (h : BoundedAt u.u F G p a) :
    ∀ᶠ r in pairs (σ F u s) L, delta a r ∈ box F G p r.n := by
  -- Work at a high enough level to host p's profile
  obtain ⟨E,hF,hp⟩ :=
    ((eventually_extension F).and (poles p).pin.eventually_atLevel).exists
  have hb : BB (σ F u s) E (poles p).pin a := by
    have hh := (bounded_iff u (Nat.card I) (factor F s)).mp
      (h.extend (K := work E) hF)
    exact ⟨hh.mem,hh.point,hh.outside⟩
  filter_upwards [hb.pairs_exact (coords F G u) ⟨fun _ => rfl,hp⟩,
    (pairs_tendsto (σ F u s) L).eventually h.1] with r hr hm m
  refine ⟨sub_mem (hm ..) (hm ..),fun v => ?_⟩
  obtain ⟨w,rfl⟩ := absolute.surjective v
  exact (hr m).2 w

private lemma neglig_eq {b : Lists G L} (hn : rate u.u F G (a-b) = 0) :
    ∀ᶠ r in pairs (σ F u s) L, delta a r = delta b r :=
  (cost_sub_zero_iff_pairs ..).mp ((cost_rate ..).trans hn)

private lemma delta_pass {δ : ℝ} (hd : 0 < δ) {e t}
    (hb : BoundedAt u.u F G p a) (h : weak u.u F G p e t a) :
    ∀ᶠ r in pairs (σ F u s) L, passes F G p δ r.n e t (delta a r) := by
  induction e generalizing t a with
  | atom m =>
    rcases m with d|⟨i,x⟩
    · obtain ⟨b,hn,hb⟩ := h
      filter_upwards [neglig_eq hn,tighten hb] with r he hb
      rw [he]
      exact hb
    · obtain ⟨b,hn,-,hv⟩ := h
      filter_upwards [neglig_eq hn,(pairs_tendsto (σ F u s) L).eventually hv]
        with r he hv
      rw [he]
      exact fun m => (Pencil.vanishing (G i) x _ _).sub_mem (hv r.i m) (hv r.j m)
  | const =>
    rcases h with h|h
    · exact .of_forall (fun _ => Or.inl h)
    exact (pairs_tag ((cost_rate ..).trans h)).mono fun _ he => Or.inr (sub_eq_zero.mpr he)
  | shift _ _ ih | scale _ _ _ ih => exact ih hb h
  | inf _ _ ih kh => exact (ih hb h.1).and (kh hb h.2)
  | add e f ih kh =>
    let cut (x : ℝ) := t - δ/2 - x
    let ok x (r : Pair L) :=
      ∃ b ∈ box F G p r.n, ∃ c ∈ box F G p r.n, b+c = delta a r ∧
        passes F G p δ r.n e x b ∧ passes F G p δ r.n f (cut x) c
    have split (x : ℝ) : ∀ᶠ r in pairs (σ F u s) L, ok x r := by
      obtain ⟨b,c,hn,hb,hc,h₁,h₂⟩ := h x (cut x) (by unfold cut; linarith)
      filter_upwards [tighten hb,tighten hc,neglig_eq hn,ih hb h₁,kh hc h₂] with r hb hc he kb kc
      rw [delta_add] at he
      exact ⟨_,hb,_,hc,he,kb,kc⟩
    obtain ⟨v,hv⟩ := low F G p δ e
    obtain ⟨w,hw⟩ := low F G p δ f
    let U (x : ℝ) := Set.Ioo (x-δ/2) x
    have cover : Set.Icc v (t-δ-w) ⊆ ⋃ x, U x :=
      fun y _ => Set.mem_iUnion.mpr ⟨y+δ/4, by constructor <;> linarith⟩
    obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
    filter_upwards [tighten hb,(eventually_all_finset S).mpr fun x _ => split x]
      with r hr hs y z hyz
    rcases le_total y v with hy|hy
    · exact ⟨_,hr,_,box_zero,add_zero _,passes_mono le_rfl hy (hv _ _ hr),passes_zero⟩
    rcases le_total z w with hz|hz
    · exact ⟨_,box_zero,_,hr,zero_add _,passes_zero,passes_mono le_rfl hz (hw _ _ hr)⟩
    obtain ⟨x,hx,hxy,hyx⟩ := Set.mem_iUnion₂.mp (hS ⟨hy,by linarith⟩)
    obtain ⟨b,hb,c,hc,eq,kb,kc⟩ := hs x hx
    have : z ≤ cut x := by unfold cut; linarith
    exact ⟨_,hb,_,hc,eq,passes_mono le_rfl hyx.le kb,passes_mono le_rfl this kc⟩

private lemma delta_good [Finite D] {δ : ℝ} (hd : 0 < δ) (h : Good u.u F G p c a) :
    ∀ᶠ r in pairs (σ F u s) L, delta a r ∈ sections F G p c δ r.n := by
  refine (tighten h.1).and (eventually_all.mpr fun i => ?_)
  obtain ⟨b,hn,hb,hp⟩ := h.2 i
  filter_upwards [neglig_eq hn,tighten hb,delta_pass hd hb hp] with r he hb hp
  rw [he]
  exact ⟨hb,hp⟩

end

/-! ## Lower estimate -/

variable [Finite D] {δ x y : ℝ}

private lemma lower_ultra (hd : 0 < δ)
    (h : ENNReal.ofReal x ∈ rates u.u F G p c) (hyx : y < x) (hy : 0 ≤ y) :
    ∀ᶠ n in u.u.toFilter, y < value F G p c δ n := by
  obtain ⟨L,_,a,hxa,ha⟩ := h
  obtain ⟨g,hg,hi⟩ := pairs_center (delta_good hd ha)
  have hz : ENNReal.ofReal y < rate u.u F G (center g a) := by
    rw [← cost_rate, ← cost_eq_of_sub (cost_sub_center hg a), cost_rate, hxa]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).mpr hyx
  filter_upwards [(tendsto_rate u.u F (center g a)).eventually_const_lt hz,hi] with n hz hi
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy).mp
    (hz.trans_le (bp_mono G F n
      (Set.ncard_le_ncard (Set.range_subset_iff.mpr hi) (sections_finite ..))))

lemma lower (hd : 0 < δ)
    (h : ∀ v : Ultrafilter ℕ, v.toFilter ≤ atTop →
      IsGreatest (rates v F G p c) (ENNReal.ofReal x)) (hyx : y < x) :
    ∀ᶠ n in atTop, y < value F G p c δ n := by
  rcases lt_or_ge y 0 with hy|hy
  · exact .of_forall (fun _ =>
      hy.trans_le (div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
  exact mem_iff_ultrafilter.mpr fun v hv =>
    lower_ultra (u := ⟨v,hv⟩) hd (h v hv).1 hyx hy

/-! ## Conclusion -/

omit [Finite D] in
private lemma value_mono {h : ℝ} (hδ : δ ≤ h) (n) :
    value F G p c δ n ≤ value F G p c h n := by
  have hpos : 0 < (sections F G p c δ n).ncard :=
    (Set.ncard_pos (sections_finite ..)).mpr ⟨_,sections_zero⟩
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Set.ncard_le_ncard (sections_mono hδ) (sections_finite ..))))
    (by positivity)

lemma result : TallyTheorem := by
  intro I D _ _ s F G p c x hx h
  refine ⟨fun _ _ => ⟨sections_finite ..,sections_zero⟩, fun ε he => ?_⟩
  obtain ⟨d,hd,hd'⟩ := upper h (lt_add_of_pos_right x he) (by positivity)
  refine ⟨_,hd,fun δ hδ => ?_⟩
  let := Fintype.ofFinite I
  filter_upwards [lower hδ.1 h (sub_lt_self x he),hd'] with n hn hn'
  exact abs_sub_lt_iff.mpr ⟨(sub_lt_iff_lt_add').mpr
    ((value_mono hδ.2 n).trans_lt hn'), by linarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally
