module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring.Blend
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Triangle
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Measure
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Grant
import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Independent

/-!
# Transferring chart predictions, local comparisons and budgets

We do not transfer the full event charts. It is enough that even though
meets need not transfer, **pair** meet ranks transfer and **triple** meet
ranks (within one chart) can only increase.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

open Lift OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {E : Curve} {p : Triple} {T : Tariff E} {M : Bay}

namespace Station

variable {G : Bridge M p T} (s : Station G)
variable {v : QRow ℕ} {A B : Box} {k : ℕ} {P : E.Point KB} {β : ℝ}

open MeasureTheory Filter

section triple

variable {x y z : G.L} {x' y' z' : M.L}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {C : Prechart G.L μ} {e f g : Set Ω}

lemma triple (hx : G.P.Cuts x x') (hy : G.P.Cuts y y') (hz : G.P.Cuts z z')
    (xe : C.Has e x) (yf : C.Has f y) (zg : C.Has g z) :
    len (x ⊓ y ⊓ z) ≤ len (x' ⊓ y' ⊓ z') := by
  have hw : x ⊓ z ⊔ y ⊓ z = (x ⊔ y) ⊓ z :=
    ((xe.inter zg).union (yf.inter zg)).eq ((xe.union yf).inter zg)
      (by rw [Set.union_inter_distrib_right]; exact Eventually.of_forall fun _ => Iff.rfl)
  have hl : len (x' ⊓ z' ⊔ y' ⊓ z') ≤ len ((x' ⊔ y') ⊓ z') :=
    len_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [len_inf (hx.sup hy) hz, ← hw] at hl
  have h := len_val (x ⊓ z) (y ⊓ z)
  have h' := len_val (x' ⊓ z') (y' ⊓ z')
  rw [inf_inf_inf_comm, inf_idem] at h h'
  rw [len_inf hx hz, len_inf hy hz] at h'
  linarith only [hl, h, h']

/-- In particular, implication from a conjunction transfers. -/
lemma inf_le (hx : G.P.Cuts x x') (hy : G.P.Cuts y y') (hz : G.P.Cuts z z')
    (xe : C.Has e x) (yf : C.Has f y) (zg : C.Has g z)
    (h : ∀ᵐ r ∂μ, r ∈ e ∩ f → r ∈ g) : x' ⊓ y' ≤ z' := by
  have hl := triple hx hy hz xe yf zg
  rw [inf_eq_left.mpr ((xe.inter yf).le zg h), ← len_inf hx hy] at hl
  rw [← inf_eq_left]
  exact of_not_not fun hn => (strictMono_len (lt_of_le_of_ne inf_le_left hn)).not_ge hl

end triple

/-- Length under a prefix by restricting the chart law. -/
lemma prefix_rank {ι : Type} [Fintype ι] {b : ι → ℝ} {c : Color E k}
    {C : Prechart G.L (Age.law (s.tall B.band) b)} {e y}
    (hb : Backs s.R s.U k c C) (h : C.Has e y) (hB : B.mass ≤ s.R.w) :
    s.R.r (s.U.bareC k c B ⊓ y) = s.R.portion E k * (Age.law B b).real e := by
  have hu : MeasurableSet ({r | r.u < B.h} : Set (Age ι)) :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [Arena.r, ((hb.bare (A := B) rfl (s.le_tall hB rfl)).inter h).len_eq,
    hb.lo, hb.scale, add_sub_cancel_left, Set.inter_comm,
    ← measureReal_restrict_apply' hu, Age.law_restrict_u (B := s.tall _) (A := B) rfl (s.le_tall hB rfl)]

omit [OAI.NumberTheory.ShaFiniteness.FlagTheory] in
lemma slide {u y γ x z : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hy : 0 < y) (hx : u + β*y < x)
    (h : u ≤ x → (x-u)/β ≤ (z-u)/γ) : u + γ*y < z := by
  have hu : u ≤ x := ((lt_add_of_pos_right u (mul_pos hβ hy)).trans hx).le
  rw [← lt_sub_iff_add_lt', ← lt_div_iff₀' hβ] at hx
  rw [← lt_sub_iff_add_lt', ← lt_div_iff₀' hγ]
  exact hx.trans_le (h hu)

lemma ripe_cone (hv : Probe p.axes v) (hP : P ∈ E.labels) :
    RipeCone s.R' (s.a v) s.U' ((s.S' v).cone P) where
  le hB hβ := (s.cone_over hv hB hP hβ).le
  bare hB hβ := s.cone_bare hv hB hP hβ
  mono hB hβ := s.cone_mono hv hB hP hβ
  length {β B X} hB hX hβ hx := by
    obtain ⟨k, hP⟩ := hP
    rw [((s.bare_blend k hB rfl).inf (s.cone_blend hv hX hx hP hβ)).rank]
    change _ = s.R.ρ * B.mass * _
    rw [mul_assoc, ← s.sum_portion k]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨_, _, _, _, _, hb, hc⟩ := (s.ua hv).path k c hP (s.tall_ok B.band)
    rw [s.r_inf (s.bareC k c hB) (s.coneC hv c hX hP hβ),
      s.prefix_rank hb (hc.cone hx (s.le_tall hX hx) hβ) hB,
      Age.law_real_cone B hb.pos _ hβ, hc.span]
  compare {β γ B X Y} hB hX hY hβ hγ hx hy h := by
    obtain ⟨k, hP⟩ := hP
    refine le_inf inf_le_left
      (((s.bare_blend k hB rfl).inf (s.cone_blend hv hX hx hP hβ)).le
        (s.cone_blend hv hY hy hP hγ) (fun c => ?_))
    obtain ⟨_, _, _, _, i, hb, hc⟩ := (s.ua hv).path k c hP (s.tall_ok B.band)
    refine inf_le (s.bareC k c hB) (s.coneC hv c hX hP hβ) (s.coneC hv c hY hP hγ)
      (hb.bare (A := B) rfl (s.le_tall hB rfl))
      (hc.cone hx (s.le_tall hX hx) hβ) (hc.cone hy (s.le_tall hY hy) hγ) ?_
    filter_upwards [Age.ae_rectangle _ _] with r hr
    rintro ⟨(hu : r.u < B.h), hrx⟩
    exact slide hβ hγ (hr.2.2 i).1 hrx (h _ hr.2.1.1.le hu.le)
  escape {β γ B X Y} hB hX hY hβ hγ hx hy h := by
    obtain ⟨k, hP⟩ := hP
    refine (s.cone_blend hv hX hx hP hβ).le
      ((s.bare_blend k hB rfl).sup (s.cone_blend hv hY hy hP hγ)) (fun c => ?_)
    obtain ⟨_, _, _, _, i, hb, hc⟩ := (s.ua hv).path k c hP (s.tall_ok B.band)
    apply ((s.coneC hv c hX hP hβ).le_iff
      ((s.bareC k c hB).sup (s.coneC hv c hY hP hγ))).mp
    refine (hc.cone hx (s.le_tall hX hx) hβ).le
      ((hb.bare (A := B) rfl (s.le_tall hB rfl)).union (hc.cone hy (s.le_tall hY hy) hγ)) ?_
    filter_upwards [Age.ae_rectangle _ _] with r hr hrx
    rcases lt_or_ge r.u B.h with hu | hu
    · exact .inl hu
    · exact .inr (slide hβ hγ (hr.2.2 i).1 hrx (h _ hu))

open QMat

public lemma ripe_pair {i j : ℕ} {n : ℤ}
    (hd : (p.A s.x).Diagonal) (hi : i ∈ p.axes) (hj : j ∈ p.axes)
    (hne : i ≠ j) (hn : n = 1 ∨ n = -1) :
    RipePair s.R' (s.a (unitRow i)) (s.a (unitRow j)) s.U'
      (s.S' (unitRow i)) (s.S' (unitRow j))
      (s.S' (unitRow i + n • unitRow j)) n := by
  have vi := probe_unitRow hi
  have vj := probe_unitRow hj
  constructor
  · intro P Q β X Y V hP hQ hβ hx hy hsum hV
    have hv := s.cone (probe_pair hi hj hne hn) hV
      (E.labels.add_mem hP (E.labels.zsmul_mem hQ n)) hβ
    have lx : X.h ≤ V.h := hsum.symm ▸ le_add_of_nonneg_right Y.h_nonneg
    have ly : Y.h ≤ V.h := hsum.symm ▸ le_add_of_nonneg_left X.h_nonneg
    have hX : X.mass ≤ s.R.w := (Box.mass_le_mass ⟨hx.le, lx⟩).trans hV
    have hY : Y.mass ≤ s.R.w := (Box.mass_le_mass ⟨hy.le, ly⟩).trans hV
    obtain ⟨k, hp, hq⟩ := ((E.eventually_label hP).and (E.eventually_label hQ)).exists
    rw [((s.cone_blend vi hX hx hp hβ).inf (s.cone_blend vj hY hy hq hβ)).eqn]
    refine iSup_le fun c => ?_
    obtain ⟨_, _, _, _, _, _, _, _, hcx, hcy, add⟩ :=
      s.here.pair k c hd hi hj hne hV hp hq hn
    obtain ⟨z, hz, tag, le⟩ := add β hβ
    refine le_trans ?_ (((G.cuts tag).le_iff hv).mp le)
    refine inf_le (s.coneC vi c hX hp hβ) (s.coneC vj c hY hq hβ) (G.cuts tag)
      (hcx.cone hx lx hβ) (hcy.cone hy ly hβ) hz ?_
    filter_upwards [Age.ae_rectangle _ _] with r hr
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rintro ⟨rx, ry⟩
    linarith only [rx, ry, hsum, hr.2.1.1]
  · intro P Q β B X Y hB hX hY hP hQ hβ hx hy
    obtain ⟨k, hp, hq⟩ := ((E.eventually_label hP).and (E.eventually_label hQ)).exists
    rw [inf_inf_inf_comm, inf_idem, ((s.bare_blend k hB rfl).inf
      ((s.cone_blend vi hX hx hp hβ).inf (s.cone_blend vj hY hy hq hβ))).rank]
    change s.R.ρ * _ * _ * _ ≤ _
    rw [mul_assoc (s.R.ρ) B.mass, mul_assoc (s.R.ρ), ← s.sum_portion k]
    refine Finset.sum_le_sum fun c _ => ?_
    obtain ⟨_, _, b, C, ci, cj, cij, hb, hcx, hcy, _⟩ :=
      s.here.pair k c hd hi hj hne (s.tall_ok B.band) hp hq hn
    have ex := hcx.cone hx (s.le_tall hX hx) hβ
    have ey := hcy.cone hy (s.le_tall hY hy) hβ
    have h := triple (s.bareC k c hB) (s.coneC vi c hX hp hβ) (s.coneC vj c hY hq hβ)
      (hb.bare rfl (s.le_tall hB rfl)) ex ey
    rw [inf_assoc, inf_assoc] at h
    have hmass := Age.law_pair_lower B hb.pos cij hβ X.h Y.h
    rw [hcx.span, hcy.span] at hmass
    have hnn : 0 ≤ s.R.portion E k := by rw [← hb.scale]; exact C.scale_nonneg
    refine (mul_le_mul_of_nonneg_left hmass hnn).trans ?_
    exact (s.prefix_rank hb (ex.inter ey) hB).ge.trans
      (sub_le_sub h s.base.len_eq.ge)

/-! ### Local transfer -/

variable {x y : G.L} {x' y' : M.L} {l : Nat.Primes} {F : NF}
  {σ : Sector F (some l)}

/-- Matched cuts of finite cost above base. -/
structure Link (x : G.L) (x' : M.L) : Prop where
  cuts : G.P.Cuts x x'
  ok : M.Over s.R'.base x'

lemma Link.le {s : Station G} (h : s.Link x x') : s.R.base ≤ x :=
  (s.base.le_iff h.cuts).mpr h.ok.le

lemma Link.fin {s : Station G} (h : s.Link x x') : G.h x ≠ ⊤ := by
  rw [G.cost h.cuts]
  exact h.ok.fin

lemma link_base : s.Link s.R.base s.R'.base :=
  ⟨s.base, s.base_over⟩

lemma link_inc {e} (h : p.Index E e) :
    s.Link (G.D.stem (s.x + e)) (G.out.stem (s.x + e)) :=
  let hx := s.live.index
  let he := hx.add h
  ⟨G.cuts_stem he, Bay.over_of_free (G.stem_le hx he (le_add_of_nonneg_right h.nonneg))
    (G.stem_cost he)⟩

lemma apart (hx : s.Link x x') (hy : G.P.Cuts y y') (hyb : s.R.base ≤ y) :
    s.R.Apart σ x y → s.R'.Apart σ x' y' :=
  ((G.loc l F σ).transverse s.base hy hx.cuts hyb hx.le s.link_base.fin hx.fin).mp

lemma free {ι : Type} [Fintype ι] {x : ι → G.L} {x' : ι → M.L}
    (h : ∀ i, s.Link (x i) (x' i)) (hfree : s.R.Free σ x) :
    s.R'.Free σ x' := by
  intro i
  apply s.apart (h i) _ le_sup_left (hfree i)
  exact s.base.sup (G.cuts_iSup fun j => G.cuts_iSup fun _ => (h j).cuts)

/-- Series with profile representation. -/
structure Pattern (f : Box → G.L) (f' : Box → M.L) : Prop where
  link {B : Box} : B.mass ≤ s.R.w → s.Link (f B) (f' B)
  profile {B : Box} : B.mass ≤ s.R.w → 0 < B.h → Profile G.Z s.R.base f B

lemma root_pattern : s.Pattern s.U.bare s.U'.bare :=
  ⟨fun hB => ⟨s.bare hB, s.bare_over hB⟩, fun hB => s.here.profile_bare hB⟩

lemma cone_pattern (hv : Probe p.axes v) (hP : P ∈ E.labels) (hβ : 0 < β) :
    s.Pattern ((s.S v).cone P β) ((s.S' v).cone P β) :=
  ⟨fun hB => ⟨s.cone hv hB hP hβ, s.cone_over hv hB hP hβ⟩,
    fun hB => s.here.profile_cone hv hB hP hβ⟩

namespace Pattern
variable {s} {f : Box → G.L} {f' : Box → M.L} {I : Band} {t m : ℝ}

lemma active (h : s.Pattern f f') (hB : B.h * logPrime l ≤ s.R.w) :
    s.Link (f B) (f' B) :=
  h.link ((B.mass_le_period l).trans hB)

/-- Transfer through active thickness t via tall profile, shifted then dilated. -/
lemma flows (h : s.Pattern f f') (ht : 0 ≤ t) (hw : t * logPrime l ≤ s.R.w)
    (hm : 0 < m) (hy : s.Link y y')
    (hf : s.R.Flows σ f I t m y) :
    s.R'.Flows σ f' I t m y' := by
  have ht' : t ≤ (s.tall I).h :=
    s.le_tall (((Box.mk I t ht).mass_le_period l).trans hw) rfl
  have htall : 0 < (s.tall I).h := by
    rw [s.h_tall]; exact div_pos s.live.pos I.ell_pos
  obtain ⟨a, ha, hpa⟩ := h.profile (s.tall_ok I) htall
  obtain ⟨a', hrel⟩ := G.paired a ha
  let r := t - (s.tall I).h
  let g := dil m (shift a r)
  let g' := dil m (shift a' r)
  have hg : G.P.Rel g g' := G.P.rel_dil (G.P.rel_shift hrel r) hm
  have src (z) (hz : 0 < z) :
      s.R.base ⊔ strictCut g z = f (I.box (t - z/m)) := by
    have hz' : 0 < z/m - r := sub_pos.mpr
      (lt_of_le_of_lt (sub_nonpos.mpr ht') (div_pos hz hm))
    rw [strictCut_dil hm, strictCut_shift, hpa _ hz',
      show (s.tall I).h - (z/m - r) = t - z/m by dsimp only [r]; abel]
    rfl
  have tgt (z) (hz : 0 < z) :
      s.R'.base ⊔ strictCut g' z = f' (I.box (t - z/m)) := by
    have hb : I.box (t - z/m) ≤ s.tall I :=
      ⟨le_rfl, max_le ((sub_le_self _ (div_pos hz hm).le).trans ht') htall.le⟩
    have hl := h.link ((Box.mass_le_mass hb).trans (s.tall_ok I))
    exact ((s.base.sup (hg.cuts z)).eq_iff hl.cuts).mp (src z hz)
  intro z hz
  dsimp only
  rw [← tgt z hz]
  refine ((G.loc l F σ).include_levels s.base hy.cuts hg hy.le hy.fin).mp ?_ z hz
  intro u hu
  rw [src u hu]
  exact hf u hu

end Pattern

omit [OAI.NumberTheory.ShaFiniteness.FlagTheory] in
lemma pos_factor (l : Nat.Primes) (I J) : 0 < factor l I J :=
  mul_pos (logPrime_pos _) (lt_min I.nuLo_pos J.nuLo_pos)

lemma ripe_local (hv : Probe p.axes v) (hl : E.PGood l) :
    UnaryLocal s.R' (s.a v) s.U' (s.S' v) σ := by
  have h := (s.ua hv).loc σ hl
  have hp := logPrime_pos l
  constructor
  · intro ι _ f t ht hw hf
    exact s.free (fun i => s.root_pattern.active (B := f i) (l := l)
      (by rw [hf.thick]; exact hw)) (h.period ht hw hf)
  · intro ι _ P B I β hP hsep hI hw hβ hsum
    exact s.free (fun i => (s.cone_pattern hv (hP i) hβ).active (hw i))
      (h.free hP hsep hI hw hβ hsum)
  · intro I r hr hw
    exact s.root_pattern.flows (div_pos hr hp).le
      ((div_mul_cancel₀ _ hp.ne').le.trans hw.le)
      (mul_pos hp I.nuLo_pos) (s.link_inc (TI.legal_digit hl hr.le))
      (h.flows_digit I hr hw)
  · intro I B n hn hI hw
    exact s.root_pattern.flows B.h_nonneg hw (pos_factor ..) (s.root_pattern.active hw)
      (h.flows_bare hn hI hw)
  · intro I B n P Q β hn hI hw hP hQ hc hβ
    exact (s.cone_pattern hv (E.dyadic_labels hP) hβ).flows B.h_nonneg hw
      (pos_factor ..) ((s.cone_pattern hv (E.dyadic_labels hQ) hβ).active hw)
      (h.flows_cross hn hI hw hP hQ hc hβ)
  · intro B P Q r hw hP hQ hr hc
    exact (s.cone_pattern hv hP one_pos).flows B.h_nonneg hw
      (mul_pos B.nuLo_pos hr) ((s.cone_pattern hv hQ one_pos).active hw)
      (h.flows_contact hw hP hQ hr hc)

public lemma ripe_shoot (hv : Probe p.axes v) :
    RipeShoot T s.R' (s.a v) s.U' (s.S' v) where
  cone := s.ripe_cone hv
  cost _ _ _ _ hB := s.cone_cost hv hB
  unary _ _ _ _ _ hh := s.unary hv hh
  loc _ := s.ripe_local hv

public lemma local_wall (σ : Sector F (some l)) {t} (hv : Probe p.axes v)
    (hl : E.PGood l) (hw : B.h * logPrime l ≤ s.R.w)
    (hP : P ∈ E.labels) (hβ : 0 < β) (htr : RatReal t) (ht : 0 < t)
    (ha : t + B.h / β < s.a v) :
    s.R'.Apart σ ((s.S' v).cone P β B) (G.out.stem (s.x + TI.wall' v 0 t)) := by
  have h := s.link_inc (TI.legal_wall' hv.rat hv.ne hv.cols 0 ht.le htr)
  exact s.apart ((s.cone_pattern hv hP hβ).active hw) h.cuts h.le
    (s.here.local_wall σ hv hl hw hP hβ htr ht ha)

end Station
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

end

/-!
### Budgets for the second-side grids

Construct grants color by color using actual fees here; the input paired
defect bounds suffice. Then sum.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

open OAI.NumberTheory.HeckeWeil.AR Budget
open scoped ENNReal

/-- Cover plus independence modulo x implies intersection pieces cover. -/
lemma cover_meets {L : Type*} [RankLat L] {J : Type*} [Fintype J]
    {x : L} {y : J → L}
    (hc : x ≤ ⨆ j, y j)
    (hi : len (x ⊔ ⨆ j, y j) - len x = ∑ j, (len (x ⊔ y j) - len x)) :
    x ≤ ⨆ j, x ⊓ y j := by
  have hle : (⨆ j, x ⊓ y j) ≤ x := iSup_le fun _ => inf_le_left
  by_contra hn
  apply (strictMono_len (lt_of_le_not_ge hle hn)).not_ge
  have e (j) : gap (y j) (x ⊓ y j) = len (x ⊔ y j) - len x := by
    rw [gap_eq, inf_eq_right.mpr (inf_le_right (a := x))]
    linarith only [len_val x (y j)]
  have h := gap_iSup_le_sum y (fun j => x ⊓ y j)
  simp only [e] at h
  rw [gap_eq, inf_eq_right.mpr (hle.trans hc), ← hi, sup_eq_right.mpr hc] at h
  exact (sub_le_sub_iff_left _).mp h

variable [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {E : Curve} {p : Triple} {T : Tariff E} {M : Bay}

namespace Station

variable {G : Bridge M p T} (s : Station G) {I : Type} {k : ℕ} {B : Box}

section color
variable {x : G.L} {x' : M.L}

/-- Grid cover transfers; the pieces cover even though the meets
need not be mates. -/
lemma pieces {a} {y : grid E k → G.L} {y' : grid E k → M.L}
    (hx : G.P.Cuts x x') (hy : ∀ j, G.P.Cuts (y j) (y' j))
    (h : GridCharge T s.R a k B x y) :
    x' ≤ ⨆ j, x' ⊓ y' j := by
  have hY := G.cuts_iSup hy
  apply cover_meets ((hx.le_iff hY).mp h.cover)
  rw [← (hx.sup hY).len_eq, ← hx.len_eq, h.indep]
  exact Finset.sum_congr rfl (fun j _ => by rw [(hx.sup (hy j)).len_eq])

variable {y : I → grid E k → G.L} {y' : I → grid E k → M.L}

/-- Grant for meets upon transfer. -/
lemma fee_grant (a : I → ℝ)
    (hx : G.P.Cuts x x') (hy : ∀ i j, G.P.Cuts (y i j) (y' i j))
    (ox : M.Over s.R'.base x') (oy : ∀ i j, M.Over s.R'.base (y' i j))
    (hfee : M.fee x' ≤ s.R'.r x' * boxRate T.C k B s.R.w)
    (h : ∀ i, GridCharge T s.R (a i) k B x (y i)) :
    let z := Term.eval s.R'.base x' (fun i j => x' ⊓ y' i j)
    Grant (boxRate T.C k B s.R.w) (deal B s.R.w) (fun i => margin T.C k B (a i))
      (s.R'.r x') (fun t => s.R'.r (z t)) (fun t => M.fee (z t)) := by
  intro z
  have oz (t) : M.Over s.R'.base (z t) :=
    Term.eval_invariant (M.Over s.R'.base) s.base_over ox
      (fun i j => ox.inf (oy i j)) (fun _ _ => Bay.Over.sup) (fun _ _ => Bay.Over.inf) t
  refine ⟨⟨Bay.fee_eq_zero s.base_cost, ?_, ?_⟩, fun _ => M.fee_nonneg _, hfee, ?_⟩
  · intro t u
    rw [add_comm]
    exact Bay.fee_submod (oz t).fin (oz u).fin
  · intro i t
    exact congrArg M.fee (Term.eval_cover_eq ox.le
      (fun i j => ⟨(ox.inf (oy i j)).le, inf_le_left⟩) i
      (fun _ _ hz => (s.pieces hx (hy i) (h i)).trans (iSup_le hz)) t)
  · intro i
    rw [defect, sub_le_iff_le_add']
    simp only [z, Term.eval, s.r_eq hx]
    rw [show M.fee x' = (s.R.cost x).toReal from congrArg _ (s.cost_eq hx)]
    refine le_trans (Finset.sum_le_sum ?_) (h i).bill
    intro j _
    rw [s.r_inf hx (hy i j)]
    exact sub_le_sub (s.flaw_pays hx (hy i j) ox.fin (oy i j).fin) le_rfl

end color

public lemma ripe_grid (v : I → QRow ℕ) (hv : ∀ i, Probe p.axes (v i)) :
    RipeGrid T s.R' (fun i => s.a (v i)) s.U' (fun i => s.S' (v i)) := by
  intro k B β hk hh hβ hB hr hg z₀
  let a := fun i => s.a (v i)
  let V := fun i => roof B β (pitch k (a i))
  let x := fun c => s.U'.bareC k c B
  let y := fun c i (j : grid E k) => (s.S' (v i)).coneC k c j β (V i)
  let z := fun c => Term.eval s.R'.base (x c) (fun i j => x c ⊓ y c i j)
  have lab (j : grid E k) : j.val ∈ fieldLabels E k := E.grid_le_packetField k j.2
  have g (c) : Grant (boxRate T.C k B s.R.w) (deal B s.R.w)
      (fun i => margin T.C k B (a i)) (s.R'.r (x c))
      (fun t => s.R'.r (z c t)) (fun t => M.fee (z c t)) :=
    s.fee_grant a (s.bareC k c hB)
      (fun i j => s.coneC (hv i) c (hr i) (lab j) hβ)
      (s.bareC_over k c hB) (fun i j => s.coneC_over (hv i) c (hr i) (lab j) hβ)
      (s.bareC_cost k c hB).2
      (fun i => (s.ua (hv i)).cost.grid k c hk hh hβ (hr i) (hg i))
  have hx := s.bare_blend k hB rfl
  have hz (t) : s.Blend k B.band (z₀ t) (fun c => z c t) := by
    induction t with
    | bot => exact s.base_blend ..
    | top => exact hx
    | atom i j => exact hx.inf (s.cone_blend (hv i) (hr i) (band_roof ..) (lab j) hβ)
    | sup _ _ ht hu => exact ht.sup hu
    | inf _ _ ht hu => exact ht.inf hu
  refine ⟨fun t => ∑ c, M.fee (z c t), ?_, fun t => (hz t).pays le_rfl⟩
  have hmass : s.R'.ρ * B.mass = ∑ c, s.R'.r (x c) :=
    (s.bare_rank hB).symm.trans hx.rank
  rw [hmass, funext (fun t => (hz t).rank)]
  exact Grant.sum g

end Station
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring
