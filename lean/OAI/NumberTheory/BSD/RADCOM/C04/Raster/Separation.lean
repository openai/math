module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.UnaryLocal
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact

/-!
# Wall specialization

To separate a wall from a profile on its ray, take a residual frame with
that row and express the projected wall through cloud cuts over a full
period of bare packets. Local disjointness can then be tested on one packet.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

private lemma disjoint_parts {L : Type*} [RankLat L] {ι : Type*}
    {a y : ι → L} {i : ι} {x : L}
    (ha : iSupIndep a) (hy : ∀ j, y j ≤ a j)
    (hx : x ≤ a i) (hd : Disjoint x (y i)) :
    Disjoint x (⨆ j, y j) := by
  let b := ⨆ j, ⨆ (_ : j ≠ i), a j
  have hj : (⨆ j, y j) ≤ b ⊔ y i := by
    refine iSup_le fun j => ?_
    by_cases he : j = i
    · exact he ▸ le_sup_right
    · exact (show y j ≤ b from le_iSup₂_of_le j he (hy j)).trans le_sup_left
  have h : a i ⊓ (⨆ j, y j) ≤ y i := by
    refine (inf_le_inf_left _ hj).trans ?_
    rw [← inf_sup_assoc_of_le b (hy i), show a i ⊓ b = ⊥ from (ha i).eq_bot, bot_sup_eq]
  exact fun _ hz hz' => hd hz ((le_inf (hz.trans hx) hz').trans h)

private lemma len_join_lim {ι κ : Type*} [Fintype κ] {L : ι → Type*} {M : Type*}
    [∀ i, RankLat (L i)] [RankLat M] {u : Filter ι} [u.NeBot]
    (c : RankCone u L M) (f : ∀ i, κ → L i) (h : ∀ᶠ i in u, iSupIndep (f i)) :
    len (c.lim (fun i => ⨆ j, f i j)) = ∑ j, len (c.lim (fun i => f i j)) := by
  apply tendsto_nhds_unique (c.tendsto_len' _)
  exact (tendsto_finsetSum _ (fun j _ => c.tendsto_len' _)).congr'
    (h.mono fun _ hi => hi.len_iSup.symm)

variable {x : TI} {l : Wall} {F : NF} {p : Nat.Primes} {A B : Box} {t β : ℝ}

private lemma wide_period {w : ℝ} (hw : A.h * logPrime p ≤ w) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Box) (d : ℝ) (k : ι),
      d * logPrime p = w ∧ Box.Period p d f ∧ A ≤ f k := by
  have hd := (le_div_iff₀ (logPrime_pos p)).mpr hw
  let B := A.band.box (w / logPrime p)
  have he : B.h = w / logPrime p :=
    Band.h_box_of_nonneg _ (A.h_nonneg.trans hd)
  obtain ⟨ι, hι, f, hf, k, hk⟩ := B.exists_period_mem p
  refine ⟨_, hι, f, B.h, k, ?_, hf, ?_⟩
  · rw [he, div_mul_cancel₀ _ (logPrime_pos p).ne']
  · rw [hk]
    exact ⟨le_rfl, hd.trans he.ge⟩

private lemma separate_symm {E : Curve} {P Q : E.Point KB}
    (h : Separate E p P Q) : Separate E p Q P :=
  ⟨Ne.symm h.1, fun v => by rw [← neg_sub, E.contact_neg, h.2 v]⟩

variable [GeometryAPI]

namespace Hatch
variable {s : Study} {h : Hatch s x} {j : s.Ax} {P : s.Pt}

private lemma cone_le_packet (hm : B.mass ≤ s.p.w x) (hab : A ≤ B)
    {i} (hP : P ∈ s.E.rational (s.tape i).K) (hb : 0 < β) :
    h.cone j P β A i ≤ h.packet B i := by
  have g := (h.valid i).geo
  exact (g.level_le_packet ((Box.mass_le_mass hab).trans hm) Set.univ
    (named_horiz (single_mem_rational hP j)) (Pi.single_nonneg.mpr hb.le) A.h).trans
    (g.packet_mono hm hab Set.Subset.rfl)

namespace Faced
variable (hf : h.Faced l j t)
include hf

/-- Ledge is filled by period sheets. -/
private lemma ledge_eq [ProjectionAPI] {ι : Type} [Fintype ι] {d} {f : ι → Box}
    (hw : d * logPrime p = s.p.w x) (hb : Box.Period p d f) :
    h.Y.cone.lim (fun i => ⨆ k, h.sheet i (f k) l j t) = h.ledge l t := by
  have hm := period_mass hw.le hb
  apply eq_of_len_eq
  · rw [lim_join]
    exact iSup_le fun k => hf.veil_le (hm k)
  · rw [len_join_lim, hf.len_ledge]
    · change ∑ k, len (h.veil (f k) l j t) = _
      simp_rw [h.len_veil (hm _) l j hf.pos.le hf.bound]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hb.sum_mass, hw]
    · filter_upwards [s.known l] with i hi
      exact (h.indep_packet hw.le hb i).mono (fun k => h.sheet_le (hm k) hi j t)

variable [AngleAPI.{1,0}] [LocalAPI]

omit [GeometryAPI] in
private lemma disjoint_sheet (hp : s.E.PGood p)
    (hab : A ≤ B) (hw : B.h * logPrime p ≤ s.p.w x)
    (hP : P ∈ s.E.labels) (hb : 0 < β) (ha : t + A.h / β ≤ h.r.a j) (z) :
    ∀ᶠ i in s.U, ∀ σ : PrimeEmb (s.tape i).big p,
      Disjoint (h.red σ z (h.cone j P β A i)) (h.red σ z (h.sheet i B l j t)) := by
  filter_upwards [s.k_top.eventually (cloud_separate hp.1 l hP),
    s.eventual_rational hP, s.known l] with i he hi hk σ
  apply (h.loc hp σ j).mixed hi hk _ _ hab hw hb (s.layer_nonneg i hf.pos.le)
  · rw [s.layer_total, h.span, add_comm]
    exact ha
  · intro Q Q' hne
    exact dyadic_separate hp.1 (cloud_dyadic Q.prop) (cloud_dyadic Q'.prop)
      (Subtype.val_injective.ne hne)
  · intro g Q
    exact separate_symm (he Q Q.prop g)

variable [ProjectionAPI]

lemma apart (hp : s.E.PGood p) (v : Sector F (some p)) (hm : A.h * logPrime p ≤ s.p.w x)
    (hP : P ∈ s.E.labels) (hb : 0 < β) (ha : t + A.h / β ≤ h.r.a j) :
    (s.arena x).Apart v ((s.D.shoot x l.1).cone P β A)
      (s.stem (x + TI.wall l.1 l.2 t)) := by
  obtain ⟨ι, hι, f, d, k, hw, hper, hk⟩ := wide_period hm
  have hr : h.Focus j l.1 := ⟨⟨hf.ray.toPrimitive, hf.ray.cols⟩, hf.row⟩
  rw [hr.shoot ((A.mass_le_period p).trans hm) hP hb, ← hf.comap, ← hf.ledge_eq hw hper]
  apply h.apart
  intro z _
  have ht : (f k).h * logPrime p ≤ s.p.w x := by rw [hper.thick, hw]
  filter_upwards [hf.disjoint_sheet hp hk ht hP hb ha z, s.known l, s.eventual_rational hP]
    with i hd hi hP' σ
  have hn := h.indep_packet_red hp hw.le hper σ z
  have hw' := period_mass hw.le hper
  have hg (k) : h.red σ z (h.sheet i (f k) l j t) ≤ h.red σ z (h.packet (f k) i) :=
    Arith.red_mono _ _ _ (h.sheet_le (hw' k) hi j t)
  rw [show h.red σ z (⨆ k, h.sheet i (f k) l j t) = ⨆ k, h.red σ z (h.sheet i (f k) l j t)
    from Arith.red_iSup _ _ (hn.mono hg)]
  exact disjoint_parts hn hg
    (Arith.red_mono _ _ _ (cone_le_packet (hw' k) hk hP' hb)) (hd σ)

end Faced
end Hatch

namespace Study
variable [ProjectionAPI] [AngleAPI.{1,0}] [LocalAPI]
variable (s : Study) (hx : s.p.Live s.E x) (hp : s.E.PGood p)
variable (v : Sector F (some p)) (hm : A.h * logPrime p ≤ s.p.w x)
variable (hb : 0 < β) (hr : RatReal t) (ht : 0 < t) {P : s.Pt} {u : QRow ℕ}
include hx hp hm hb hr ht

private lemma wall_pos (hu : Ray s.p.g u) (hP : P ∈ s.E.labels)
    (ha : t + A.h / β ≤ s.p.span x u) :
    (s.arena x).Apart v ((s.D.shoot x u).cone P β A) (s.stem (x + TI.wall' u 0 t)) := by
  obtain ⟨h, j, hf⟩ := s.focus hx ⟨hu.toPrimitive, hu.cols⟩
  rw [hf.span] at ha
  have hd : h.Faced (u, 0) j t :=
    ⟨hu, hf.row, hr, ht, (le_add_of_nonneg_right (div_nonneg A.h_nonneg hb.le)).trans ha⟩
  rw [TI.wall'_eq hu.toNormed]
  exact hd.apart hp v hm hP hb ha

lemma wall (hu : Probe s.p.axes u) (hP : P ∈ s.E.labels)
    (ha : t + A.h / β ≤ s.p.span x u) :
    (s.arena x).Apart v ((s.D.shoot x u).cone P β A) (s.stem (x + TI.wall' u 0 t)) := by
  rcases hu.normed_or_neg with hn | hn
  · exact s.wall_pos hx hp v hm hb hr ht ⟨hn, hu.cols⟩ hP ha
  · rw [← s.flip hu, ← TI.wall'_neg hu.rat]
    exact s.wall_pos hx hp v hm hb hr ht ⟨hn, QMat.cols_neg.mpr hu.cols⟩
      (s.E.labels.neg_mem hP) (by rwa [s.p.span_neg])

end Study

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
