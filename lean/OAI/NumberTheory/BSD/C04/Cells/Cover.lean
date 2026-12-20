module

public import OAI.NumberTheory.BSD.C04.Cells.API
import OAI.NumberTheory.BSD.C04.Cells.Capacity
import OAI.NumberTheory.BSD.C04.Indep
public import OAI.NumberTheory.BSD.Chebotarev
import OAI.NumberTheory.BSD.C04.Slot.Maximal
import OAI.NumberTheory.BSD.C04.Cells.Basic
import OAI.NumberTheory.BSD.C04.Cells.Loss
import OAI.NumberTheory.BSD.C02.Tape.HubRad
import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.HeckeWeil.AR.GapSum
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.AR RankCircuits
open scoped Classical

namespace Cover

variable {C : ℝ} {s : Scale} {K : NF} {H : Hub C s K}
  {X : Coord s} {w : ℝ} {B T : Box} {g g' : K.Gal}

def matchAt (v : K.Pl) (g g' : K.Gal) : Prop :=
  Unram K v.1 ∧ frobeniusAt v.2 * g = g'

lemma window [Chebotarev] (g g' : K.Gal) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∃ t : Finset K.Pl,
      (∀ v ∈ t, matchAt v g g' ∧ logp v.1 ∈ Set.Icc (x+a) (x+b)) ∧
      (b-a)*(K.deg : ℝ)⁻¹ - ε ≤ ∑ v ∈ t, K.wt v * primeMass v.1 := by
  have fin : Set.Finite {p | ¬Unram K p} := cofinite_unram K
  obtain ⟨R,hR⟩ := (fin.image logp).bddAbove
  have h : (b-a)*(K.deg : ℝ)⁻¹ - ε < max (b-a) 0 / K.deg := by cash only [he]
  filter_upwards [eventually_ge_atTop (R-a),
    (Chebotarev.window_emb K.field (g' * g⁻¹) a b).eventually (lt_mem_nhds h)] with x hx hx'
  refine ⟨(primesOC (x+a) (x+b)).sigma (fun p => Finset.univ.filter
    (fun v : FinEmb K p => frobeniusAt v = g' * g⁻¹)), ?_, ?_⟩
  · intro v hv
    obtain ⟨hp,hv⟩ := Finset.mem_sigma.mp hv
    obtain ⟨hl,hr⟩ := mem_primesOC.mp hp
    exact ⟨⟨by_contra (fun hu => hl.not_ge ((hR ⟨_, hu, rfl⟩).trans (sub_le_iff_le_add.mp hx))),
      by rw [(Finset.mem_filter.mp hv).2, inv_mul_cancel_right]⟩, hl.le,hr⟩
  · rw [Finset.sum_sigma]
    exact le_of_lt hx'

def stay (B T : Box) (v : K.Pl) : ℝ :=
  primeMass v.1 * (T.h - B.h) * B.band.lower

lemma local_match (H : Hub C s K) (X : Coord s)
    {v : K.Pl} (hg : matchAt v g g') (hb : B.band.shift (-logp v.1) ≤ T.band)
    (ha : B.h * logp v.1 ≤ w) :
    H.spec v (stay B T v) (H.cell X w B ⟨K,g⟩) ≤
      H.spec v (stay B T v) (H.cell X w T ⟨K,g'⟩) := by
  let Y : Box := ⟨B.band.shift (-logp v.1), T.h, T.pos⟩
  have hy : Y ≤ T := ⟨hb, le_rfl⟩
  obtain ⟨k,he,he'⟩ := ((eventually_enough v.1 B (stay B T v)).and
    (eventually_enough v.1 Y (stay B T v))).exists
  refine le_trans ?_ (H.spec_mono _ _ (H.cell_mono_aux X w (c := ⟨K,g'⟩)
    le_rfl le_rfl hy (Finset.Subset.refl _)))
  rw [← H.send_slot_eq_aux X le_rfl he ha]
  refine le_trans (Hom.map_mono _ ?_) (H.send_slot_le_aux X w le_rfl he')
  have hr : frobeniusAt (v.restrict (le_rfl : K ≤ K)).2 = frobeniusAt v.2 := rfl
  have hf : frobeniusAt (v.restrict (le_rfl : K ≤ K)).2 ^ (-(-1) : ℤ) * g = g' := by
    rw [neg_neg, zpow_one, hr, hg.2]
  rw [← hf]
  apply H.slot_cross X he he' le_rfl hg.1 g (-1)
  · simp [Y]
  · dsimp only [stay, primeMass, Y]
    have h : Real.exp (-logp v.1) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (logp_pos v.1).le)
    rw [Band.shift_lower, min_eq_right (mul_le_of_le_one_right B.band.lower_pos.le h),
      Real.exp_neg, exp_logp]
    exact le_of_eq (by ring)
lemma sub_cost {p : Nat.Primes} (ha : B.h * logp p ≤ w)
    {U : (H.T X w).Cut} (hU : U ≤ H.cell X w B ⟨K,g⟩) :
    ↑((w - (3 * logp p) * B.h) * B.band.lower * len U : ℝ) ≤ H.cost U := by
  let u := B.h * logp p
  let d := (w - (3 * logp p) * B.h) * B.band.lower
  let f := (Tbl.radix X ℂ p (w-u)).write K w u
  have hl : len ((H.rad X w u p).map U) = len U := by
    refine Hom.len_map_eq_of_le ?_ hU
    rw [H.cell_rad_aux X p B le_rfl ha,
      H.cell_len_active X (p := p) le_rfl le_rfl, H.cell_len_active X le_rfl ha]
  refine le_trans (le_add_of_nonneg_left (H.cost_nonneg _))
    (H.cost_map_loss_prime f U p d _ (fun v hv => ?_))
  subst p
  have h : H.spec v d U ≤ H.spec v d (H.rad X w u v.1).ker := by
    obtain ⟨k,he⟩ := (eventually_enough v.1 B d).exists
    refine (H.spec_mono v d hU).trans ?_
    rw [← H.send_slot_eq_aux X le_rfl he ha, H.ker_rad X _ ha]
    exact H.send_slot_le_spec_prim X w _ he
      (mul_lt_mul_of_pos_right (by cash only [B.pos, logp_pos v.1]) B.band.lower_pos)
  rw [H.loss_of_bot f U v d hl, ← H.spec_ker d (K.wt_pos v) f,
    inf_eq_left.mpr h, H.len_spec]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (len_nonneg _)

lemma estimate {U : (H.T X w).Cut} {x : ℝ} (hU : H.cost U ≤ ↑x)
    (ha : B.h * logp cellTwo ≤ w) (S : Finset K.Pl) (d : K.Pl → ℝ)
    (hc : ∀ v ∈ S, H.spec v (d v) (H.cell X w B ⟨K,g⟩) ≤ H.spec v (d v) U) :
    let δ := gap (H.cell X w B ⟨K,g⟩) U
    (∑ v ∈ S, K.wt v * d v) * δ +
      (w - (3 * logp cellTwo) * B.h) * B.band.lower * (X.vol K / K.deg * B.m - δ) ≤
      X.vol K / K.deg * B.M *
        (w + C * B.h * Real.log (2 / B.band.ell) + (C * K.R) * B.h) + x := by
  let T := H.cell X w B ⟨K,g⟩
  have hl := H.cell_len_active X (c := ⟨K,g⟩) le_rfl ha
  have hcT := H.cost_of_nominal (c := ⟨K,g⟩) le_rfl hl
  have hi : X.vol K / K.deg * B.m - gap T U = len (T ⊓ U) := by
    rw [gap_eq, hl]
    exact sub_sub_cancel _ _
  dsimp only
  rw [hi, add_comm]
  have h := (add_le_add (sub_cost ha (inf_le_left (a := T) (b := U))) le_rfl).trans
    ((H.cost_inf_cover T U S d hc).trans (add_le_add hcT hU))
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  refine h.trans (le_of_eq ?_)
  rw [← B.m_mul_avg]
  dsimp only [Coord.mass, Box.tax]
  ring

def test [Chebotarev] {ι : Type} [Fintype ι] (T : ι → Box) (g : ι → K.Gal)
    (ha : Pairwise fun i j => g i = g j → (T i).Apart (T j))
    (hw : 0 < w) (hm : w * K.deg < ∑ i, (T i).m)
    (U : (H.T X w).Cut) {x : ℝ} (hx : H.cost U ≤ ↑x)
    (hU : ∀ i, H.cell X w (T i) ⟨K,g i⟩ ≤ U) :
    C04.MaxTest K.Pl T w (fun B g => gap (H.cell X w B ⟨K,g⟩) U) where
  rate v := logp v.1
  wt v := K.wt v * primeMass v.1
  Match v c i := matchAt v c (g i)
  compat hi hj hij := ha hij (hi.2.symm.trans hj.2)
  d := (K.deg : ℝ)⁻¹
  window _ _ := window _ _
  pos := hw
  mass := by
    rw [← div_eq_mul_inv]
    exact (lt_div_iff₀ (by exact_mod_cast K.deg_pos)).mpr hm
  ρ := X.vol K / K.deg
  nn := div_nonneg (X.vol_nonneg K) (by positivity)
  h₀ := w / logp cellTwo
  h₀_pos := div_pos hw (logp_pos _)
  C₁ := 3 * logp cellTwo
  C₂ := C
  C₃ := C * K.R
  K := x
  bound B c _ := by
    rw [gap_eq]
    exact (sub_le_self _ (len_nonneg _)).trans (H.cell_len_le X _ _ le_rfl)
  estimate B c hb S j hj := by
    let d := fun v => stay B (T (j v)) v
    have e : (∑ v ∈ S, K.wt v * primeMass v.1 * ((T (j v)).h - B.h) * B.band.lower) =
        ∑ v ∈ S, K.wt v * d v :=
      Finset.sum_congr rfl fun _ _ => by simp only [d, stay, mul_assoc]
    rw [e]
    refine estimate hx ((lt_div_iff₀ (logp_pos _)).mp hb).le S d ?_
    intro v hv
    obtain ⟨hg,hb',ha',-⟩ := hj v hv
    exact (local_match H X hg hb' ha'.le).trans (H.spec_mono _ _ (hU _))

variable (H X)

lemma send_le {v : K.Pl} {d : ℝ} {k : ℕ} {F : NF}
    (hF : F ≤ K) (hu : Unram F v.1)
    (he : Enough v.1 k B d) (V : (H.TL v d X w).Cut)
    (hV : ∀ g, H.spec v d (H.cell X w B ⟨F,g⟩) ≤ V) :
    (H.send v d k X w).map (H.slot v d k X B Finset.univ) ≤ V := by
  rw [H.slot_split X he hF hu, (H.send v d k X w).gc.l_iSup]
  exact iSup_le fun g => (H.send_slot_le_aux X w hF he).trans (hV g)

lemma period {v : K.Pl} {d x h : ℝ} {t} {F : NF}
    (hF : F ≤ K) (hu : Unram F v.1)
    (ht : Band.Parts t x (x + logp v.1)) (hh : 0 < h) (hw : h * logp v.1 = w)
    (V : (H.TL v d X w).Cut)
    (hV : ∀ I ∈ t, ∀ g, H.spec v d (H.cell X w ⟨I,h,hh⟩ ⟨F,g⟩) ≤ V) :
    V = ⊤ := by
  obtain ⟨k,he⟩ := ((eventually_all_finset t).mpr
    (fun I _ => eventually_enough v.1 ⟨I,h,hh⟩ d)).exists
  apply top_unique
  rw [← H.send_period X ht hh hw he]
  exact iSup₂_le fun I hI => send_le H X hF hu (he I hI) V (hV I hI)

variable {H X}

lemma period_bound {p : Nat.Primes} {x h : ℝ} {t}
    (hu : Unram K p)
    (ht : Band.Parts t x (x + logp p)) (hh : 0 < h) (hw : h * logp p = w)
    (U : (H.T X w).Cut) :
    gap ⊤ U ≤ ∑ I ∈ t, ∑ g, gap (H.cell X w ⟨I,h,hh⟩ ⟨K,g⟩) U := by
  let v : K.Pl := ⟨p, Classical.ofNonempty⟩
  let f I g := H.cell X w ⟨I,h,hh⟩ ⟨K,g⟩
  let V := t.sup fun I => Finset.univ.sup (f I)
  have hs : H.spec v 1 V = H.spec v 1 (⊤ : (H.T X w).Cut) := by
    rw [H.spec_top]
    refine period H X le_rfl hu ht hh hw _ (fun I hI g => H.spec_mono v 1 ?_)
    exact (Finset.le_sup (f := f I) (Finset.mem_univ g)).trans
      (Finset.le_sup (f := fun I => Finset.univ.sup (f I)) hI)
  have hV : V = ⊤ := eq_of_len_eq le_top (by
    simpa only [H.len_spec, max_eq_left (show (0:ℝ) ≤ 1 from zero_le_one), one_mul] using
      congrArg len hs)
  rw [← hV]
  exact (gap_sup_sum ..).trans (Finset.sum_le_sum fun _ _ => gap_sup_sum ..)

lemma top {ι : Type} [Fintype ι] {T : ι → Box} {U : (H.T X w).Cut}
    (M : C04.MaxTest K.Pl T w (fun B g => gap (H.cell X w B ⟨K,g⟩) U)) :
    U = ⊤ := by
  have hl : Tendsto logp cofinite atTop :=
    tendsto_atTop.mpr fun x => eventually_cofinite.mpr
      ((primesLE x).finite_toSet.subset fun p hp => mem_primesLE.mpr (lt_of_not_ge hp).le)
  by_contra h
  have hpos : 0 < gap ⊤ U :=
    (gap_nonneg ..).lt_of_ne (fun h0 => h (top_unique (gap_eq_zero.mp h0.symm)))
  obtain ⟨p, hu, hh, x, t, ht, hs⟩ :=
    ((cofinite_unram K).and (hl.eventually (M.small hpos))).exists
  exact hs.not_ge (period_bound hu ht hh (div_mul_cancel₀ _ (logp_pos p).ne') U)

end Cover

theorem capacity [Chebotarev] {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
    (X : Coord s) : H.Capacity X where
  bound w B _ hc := H.cell_len_le X w B hc
  mono w _ _ _ _ hc hc' := H.cell_mono_aux X w hc hc'
  rad p B _ hc := H.cell_rad_aux X p B hc
  cover {w} hw {ι} _ B g ha hm := by
    let U := ⨆ i, H.cell X w (B i) ⟨K,g i⟩
    have hf : H.cost U ≠ ⊤ :=
      ne_top_of_le_ne_top
        (WithTop.sum_ne_top.mpr fun _ _ => H.cell_finite X w _ le_rfl)
        (H.cost_iSup_le _)
    lift H.cost U to ℝ using hf with x hx
    exact Cover.top (Cover.test B g ha hw hm U hx.ge
      (le_iSup fun i => H.cell X w (B i) ⟨K,g i⟩))

/-! ## Boxes and assembly -/

namespace Capacity
variable {C : ℝ} {s : Scale} {K : NF} {H : Hub C s K} {X : Coord s}
  (D : H.Capacity X) {w : ℝ} {B : Box} {F : NF} {v : K.Pl} {d : ℝ} {k : ℕ}

include D

lemma send_box_le (hF : F ≤ K) (hu : Unram F v.1) (he : Enough v.1 k B d) :
    (H.send v d k X w).map (H.slot v d k X B Finset.univ) ≤
      H.spec v d (H.box X w B) :=
  Cover.send_le H X hF hu he _ fun _ => H.spec_mono _ _ (D.cell_le_box _ _ hF)

lemma spec_box_bound (w : ℝ) (B : Box) (v : K.Pl) (d : ℝ) :
    len (H.spec v d (H.box X w B)) ≤ max d 0 * (X.vol K * B.m) := by
  rw [H.len_spec, ← sum_mass X K K B, box]
  apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
  exact (len_iSup_le ..).trans (Finset.sum_le_sum fun _ _ => D.bound _ _ le_rfl)

lemma send_box_eq_len (hF : F ≤ K) (hu : Unram F v.1) (he : Enough v.1 k B d)
    (ha : B.h * logp v.1 ≤ w) :
    (H.send v d k X w).map (H.slot v d k X B Finset.univ) =
      H.spec v d (H.box X w B) ∧
    len (H.spec v d (H.box X w B)) = max d 0 * (X.vol K * B.m) := by
  have hl : len ((H.send v d k X w).map (H.slot v d k X B Finset.univ)) =
      max d 0 * (X.vol K * B.m) := by
    rw [H.len_send_inj X _ he ha, H.len_slot X _ he,
      Finset.card_univ, NF.card_gal, Coord.vol]
  have h := eq_of_len (D.send_box_le hF hu he) ((D.spec_box_bound w B v d).trans_eq hl.symm)
  exact ⟨h, h ▸ hl⟩

lemma split_indep (hF : F ≤ K) (hu : Unram F v.1)
    (ha : B.h * logp v.1 ≤ w) (d) :
    H.spec v d (H.box X w B) = (⨆ g : F.Gal, H.spec v d (H.cell X w B ⟨F,g⟩)) ∧
      iSupIndep (fun g => H.spec v d (H.cell X w B ⟨F,g⟩)) := by
  obtain ⟨k,he⟩ := (eventually_enough v.1 B d).exists
  obtain ⟨hs,hl⟩ := D.send_box_eq_len hF hu he ha
  have h : H.spec v d (H.box X w B) = ⨆ g : F.Gal, H.spec v d (H.cell X w B ⟨F,g⟩) := by
    apply le_antisymm
    · rw [← hs]
      exact Cover.send_le H X hF hu he _ (le_iSup _)
    · exact iSup_le (fun _ => H.spec_mono _ _ (D.cell_le_box _ _ hF))
  refine ⟨h, iSupIndep_of_sum_le_len_iSup ?_⟩
  rw [← h, hl, ← sum_mass X K F B, Finset.mul_sum]
  refine Finset.sum_le_sum (fun _ _ => ?_)
  rw [H.len_spec, H.cell_len_active X hF ha]

lemma spec_period (hF : F ≤ K) (hu : Unram F v.1) (d) {x h : ℝ} {t}
    (ht : Band.Parts t x (x + logp v.1)) (hh : 0 < h) (hw : h * logp v.1 = w) :
    (⨆ I ∈ t, H.spec v d (H.box X w ⟨I, h, hh⟩)) = ⊤ ∧
      iSupIndep (fun I : t => H.spec v d (H.box X w ⟨I, h, hh⟩)) := by
  have ht' : (⨆ I ∈ t, H.spec v d (H.box X w ⟨I, h, hh⟩)) = ⊤ :=
    Cover.period H X hF hu ht hh hw _ fun I hI _ =>
      le_iSup₂_of_le I hI (H.spec_mono _ _ (D.cell_le_box _ _ hF))
  refine ⟨ht', iSupIndep_of_sum_le_len_iSup ?_⟩
  rw [iSup_subtype'] at ht'
  rw [ht', Stage.Obj.len_top, H.vol_TL, ← Finset.attach_eq_univ,
    Finset.sum_attach t (fun I => len (H.spec v d (H.box X w ⟨I,h,hh⟩)))]
  refine (Finset.sum_le_sum (fun I _ => D.spec_box_bound w ⟨I,h,hh⟩ v d)).trans ?_
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hh.le (logp_pos _).le
  rw [← Finset.mul_sum, ← Finset.mul_sum, ht.sum_m hh, add_sub_cancel_left, hw,
    max_eq_left hw0]

lemma cost_cell {c : Tint} (hc : c.F ≤ K) (hw : B.m ≤ w) :
    H.cost (H.cell X w B c) ≤
      ↑(X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ) :=
  H.cost_of_nominal hc (D.len_cell hc hw)

lemma cost_box (hw : B.m ≤ w) :
    H.cost (H.box X w B) ≤ ↑(X.vol K * B.M * (w + B.tax C K) : ℝ) := by
  rw [box, ← B.m_mul_avg, ← mul_assoc, ← sum_mass X K K B,
    Finset.sum_mul, Finset.sum_mul, WithTop.coe_sum]
  exact (H.cost_iSup_le _).trans (Finset.sum_le_sum (fun _ _ => D.cost_cell le_rfl hw))

lemma kernel_bound (hw : B.m ≤ w) (q : Nat.Primes) (hu : Unram K q) :
    ∃ b : ℝ, ∀ W : ℝ, w ≤ W → B.h * logp q ≤ W →
      ∀ v : K.Pl, v.1 ≠ q → ∀ d,
        len (H.spec v d (H.box X W B) ⊓ (H.radL v d X W w q).ker) ≤ b := by
  let b := X.vol K * B.M * (w + B.tax C K)
  refine ⟨K.deg * b, fun W hW ha => ?_⟩
  refine (H.radial_estimate Finset.univ hW ha ?_ ?_ b ?_).2
  · rw [D.rad_box q B hW, D.len_box hw, D.len_box (hw.trans hW)]
  · exact fun v hv _ _ he => D.send_box_le le_rfl (hv.symm ▸ hu) he
  · refine (D.cost_box (hw.trans hW)).trans (WithTop.coe_le_coe.mpr (le_of_eq ?_))
    rw [Finset.card_univ, NF.card_gal]
    dsimp only [b, Coord.vol]
    ring

end Capacity

public theorem fillCellAPI [Chebotarev] : CellAPI where
  len_cell H X := (H.capacity X).len_cell
  cost_cell H X := (H.capacity X).cost_cell
  send_slot_le H X w _ _ hc _ _ _ he := H.send_slot_le_aux X w hc he
  send_slot_eq H X _ _ _ hc _ _ _ he := H.send_slot_eq_aux X hc he
  cell_mono' H X := (H.capacity X).mono
  cell_mono H X w _ _ _ hc hb :=
    H.cell_mono_aux X w hc hc hb (Finset.Subset.refl _)
  rad_cell H X := (H.capacity X).rad
  cell_split H X w B := (H.capacity X).cell_split w B
  cell_parts H X w := (H.capacity X).cell_parts w
  cell_indep H X := (H.capacity X).cell_indep
  color_indep H X := (H.capacity X).color_indep
  len_box H X := (H.capacity X).len_box
  box_split H X w B := (H.capacity X).box_split w B
  cell_le_box H X w B := (H.capacity X).cell_le_box w B
  box_mono H X w := (H.capacity X).box_mono w
  box_indep H X := (H.capacity X).box_indep
  send_box_le H X _ _ _ hF _ hu _ _ he := (H.capacity X).send_box_le hF hu he
  send_box_eq H X _ _ _ hF _ hu _ _ he ha := ((H.capacity X).send_box_eq_len hF hu he ha).1
  spec_box_split H X _ _ _ hF _ hu ha d := ((H.capacity X).split_indep hF hu ha d).1
  spec_color_indep H X _ _ _ hF _ hu ha d := ((H.capacity X).split_indep hF hu ha d).2
  spec_period H X _ _ hF _ hu := (H.capacity X).spec_period hF hu
  rad_kernel_bound H X := (H.capacity X).kernel_bound

end OAI.NumberTheory.BSD.C02.Hub
