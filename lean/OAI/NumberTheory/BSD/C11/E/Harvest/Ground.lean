module
public import OAI.NumberTheory.BSD.C11.H.W.Raw
public import OAI.NumberTheory.BSD.C11.E.Harvest.Reach
public import OAI.NumberTheory.BSD.C11.E.Conv.API
public import OAI.NumberTheory.BSD.C11.A.Slate.Group
public import OAI.NumberTheory.BSD.C11.A.Bridge.GradeAPI
import OAI.NumberTheory.BSD.C11.A.Slate.Surface

/-!
# Arithmetic assumptions ensured by Blue slates; threshing
-/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11.Slate.Blue

open E D

variable {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
  {X : C.Obj} {ι : Type} [Fintype ι] [DecidableEq ι]
  {β : Set.Ioc (0 : ℝ) 1}

section

variable {S : Slate X ι} (h : S.Blue β)

include h

lemma chart_basic (w : Word X ι) : (chart S w).Basic where
  total := h.word_vol w
  top := h.top w (.one _)
  mass x _ _ hab ha hb := h.law_spec.mass w x ha hb hab
  mean x _ _ hab ha hb := h.law_spec.mean w x ha hb hab
  all_sq := h.whole_sq w
  zero := by
    have hv : len (⊤ : w.obj.Cut) = 1 := h.word_vol w
    refine (h.law_spec.bLaw_zero w (S.col w).base.reg_bot (S.col w).base.reg_top bot_le).trans ?_
    rw [hv, len_bot, sub_zero]
    exact Law.ext (by simp [Law.μ_amp])

lemma accountable [BridgeGrade] (w : Word X ι) : (chart S w).Accountable β where
  toBasic := h.chart_basic w
  cost x g _ p := by
    have k := h.law_spec.bound w x p.reg p.finite
    exact ⟨k.1, k.2.trans p.energy_le⟩

lemma chart_pair (u v : Word X ι) :
    (chart S u).Pair (u.obj.rect v.obj) (chart S v) (chart S (u.add v)) where
  grid := h.warps.grid u v
  toll_add x y z t := by
    simp only [HChart.toll, chart]
    rw [h.e_split, h.e_split u, h.e_split v, Fintype.sum_sum_type]
    rfl
  diamond x _ _ d := h.law_spec.diamond (u.add v) x d.left d.right d.eq
  cell x y _ _ _ _ hab hcd ha hb hc hd := h.law_spec.tensor u v x y ha hb hab hc hd hcd

lemma chart_match [Word.Coherence] (w : Word X ι) :
    (chart S w).Match (chart (S.group w) (.one ..)) where
  degree := congrArg (fun T => T.base) (h.group_base w)
  toll x y := by
    simp only [HChart.toll, chart]
    rw [h.group_e_one]
  law x _ _ e ha hb := h.group_bLaw_one w x ha hb e

end

lemma spacer [Word.Coherence] {ℓ : Type} {P : Pick C ℓ} (h : P.S.Blue β) :
    Spacer P where
  basic := h.chart_basic (.one ..)
  pair := (h.chart_pair (.one ..) (.one ..)).transfer (h.chart_match P.twice)

end OAI.NumberTheory.BSD.C11.Slate.Blue

namespace OAI.NumberTheory.BSD.C11.E

open Walk D

section

variable {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
  {β : Set.Ioc (0 : ℝ) 1}

lemma Scene.Grid.fieldwork [BridgeGrade] [PowGrid.ConvAPI] [Word.Coherence]
    {s : Scene C} {σ} (g : s.Grid σ) (h : s.slate.Blue β) : s.Fieldwork β where
  lines := g.lines
  accountability := h.accountable s.atom
  pair := h.chart_pair
  byword := h.chart_match
  atom Y := funext fun x => g.coherent.wdeg_one g.lines (s.ticker Y *ᵥ x)
  tensor u v Y Z x := g.coherent.wdeg_add g.lines u v (s.splice u v Y Z *ᵥ x)

lemma Level.good {ℓ : Type} {P : Pick C ℓ} (h : Level P) (b : P.S.Blue β) :
    P.Good β where
  blue := b
  flat _ _ := P.net.flat_of_linear _ (P.net.reg_of_hi _ h.hi)
  bVar l x := (Law.eVar_lt_top.mpr (h.sq x l)).ne

end

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]

structure Stored (R : RawW C) (β : Set.Ioc (0 : ℝ) 1) (a : ℝ) (F : ∀ n, Store (C n)) :
    Prop where
  blue (n) : (R.P n).S.Blue β
  has (n) : (F n).has (R.P n).S
  stats : Stats R β a

variable {σ : ∀ n, (C n).KLin Kalg} {β : Set.Ioc (0 : ℝ) 1} {a : ℝ}
  {F : ∀ n, Store (C n)}
  {s : ∀ n, Scene (C n)}

theorem Stored.pad [Word.Coherence] {R} (r : Stored R β a F) (i : ∀ n, (F n).Issued β) :
    Stored R.pad β a F where
  blue n := (r.blue n).group (R.P n).twice
  has n := i n _ (r.blue n) (r.has n) _
  stats := r.stats.pad (fun n => (r.blue n).spacer)

theorem Stored.good {R} (r : Stored R β a F)
    (ha : 0 < a) (hb : β.val = a⁻¹) :
    R.Good a β where
  pos := ha
  beta := hb
  stage n := (r.stats.level n).good (r.blue n)
  tag := retag r.stats.tag wFilter_le (fun _ _ => rfl) (fun _ _ _ => rfl)
  calib i j := (r.stats.calib i j).mono_left wFilter_le
  bVar i := (r.stats.pen i).mono_left wFilter_le

lemma store [AtlasGap]
    (blue : ∀ n, (s n).slate.Blue β) (g : ∀ n, (s n).Grid (σ n))
    (has : ∀ n, (F n).has (s n).slate)
    {y : ∀ n, Yield (s n)} {B : ℕ → ℕ} (t : ∀ n, (y n).Sound (B n))
    (win : Success β a (fun n => (y n).f.pack)) :
    ∃ R, Stored R β a F ∧ ∃ p : PreAmp R, p.Good σ :=
  ⟨granary y, ⟨blue, has, granary_stats t win (fun n => (blue n).chart_basic (s n).atom)⟩,
    load y B, load_good t win g⟩

theorem Warm.thresh [Word.Coherence] [AtlasGap] [Lines.PowerAPI] [BridgeGrade]
    [Germination] [PowGrid.ConvAPI]
    {α} {f : ∀ n, Sowing (s n)} (h : Warm β α f) (ha : 0 < a)
    (blue : ∀ n, (s n).slate.Blue β) (g : ∀ n, (s n).Grid (σ n))
    (has : ∀ n, (F n).has (s n).slate) (i : ∀ n, (F n).Issued β) :
    ∃ R, Stored R β a F ∧ ∃ p : PreAmp R, p.Good σ := by
  obtain ⟨w, y, B, t, win⟩ := h.reap β.2.1 ha (fun n => (g n).fieldwork (blue n))
  exact store
    (fun n => (blue n).group (w n))
    (fun n => (g n).group (blue n).warps.toCovariant (w n))
    (fun n => i n _ (blue n) (has n) (w n))
    t win

end OAI.NumberTheory.BSD.C11.E
