module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthAndReplayHelpers
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Screen
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# Alignment: playing a single edge, in exact charts

Fast or reversed pulse, with exact endpoint prescriptions. The elementary
pulse is scaled and rotated about the vertical, including an optional
twist at the base. The prefix (also with this twist) may have substantial depth.

We prove:
* single-step playback (good, uniform, anchored on collars);
* geometry: under this played ambient motion the two rooms are carried onto
  the prescribed spools up to a common rotation; covariance along prefixes.

For playback of a schedule, see `LaunchDepth.SeriesComparison`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol Asymptotic.Hyper

/-- Multiplicative budgeting for inverse rescaling of time. -/
public lemma _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Good.retime
    [Scale] [Play.Laws] {W ε T L : ℝ}
    {P : Play} (h : P.Good W ε T L univ)
    (a : 𝓡) {b : 𝓡} {d : ℝ} (dp : 0 < d) (d1 : d ≤ 1) (hb : d ≤ ‖b‖) :
    (P.inTime a b⁻¹).Good W ε (d * T) L univ := by
  apply h.inTime _ (mul_pos dp h.time_pos) (mul_le_of_le_one_left h.time_pos.le d1)
  rw [norm_inv, inv_mul_le_iff₀ (dp.trans_le hb)]
  exact mul_le_mul_of_nonneg_right hb h.time_pos.le

lemma Deck.pre_pre [Scale] (P : Play) (e v k l) :
    (P.pre e v).pre k l = P.pre (e ∘ k) (l ∘ v) := rfl

lemma Deck.pre_time [Scale] (P : Play) (a b e v) :
    (P.inTime a b).pre e v = (P.pre e v).inTime a b := rfl

namespace Deck

variable [Scale] {D : Deck} {W ε : ℝ} {r : 𝓡}

def childNode (s : Excursion.HSpot) := s.anc ++ s.angle.pureList

section
omit [Scale]

public lemma anc_length (s : Excursion.HSpot) : s.anc.length = s.depth := by transfer i; rfl

lemma src_down {s : Excursion.HSpot} (hs : s.down = .std true) :
    s.src = s.anc ∧ s.dst = childNode s := by
  constructor <;> transfer i [hs] <;> simp [Excursion.Spot.src, Excursion.Spot.dst, hs]

lemma src_up {s : Excursion.HSpot} (hs : s.down ≠ .std true) :
    s.src = childNode s ∧ s.dst = s.anc := by
  constructor <;> transfer i [hs] <;> simp [Excursion.Spot.src, Excursion.Spot.dst, hs]

end

variable {s : Excursion.HSpot} (h : D.Law W ε) (hr : ‖r‖ = 1)

include hr

public lemma norm_size (hs : D.s.fits s.depth) : ‖D.size r s‖ = 1 := by
  rw [size, norm_mul, hr, D.s.norm_size hs, one_mul]

lemma size_ne (hs : D.s.fits s.depth) : D.size r s ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_size hr hs).symm ▸ one_ne_zero)

/-- Anchor relation: the child is the endpoint prescribed by
the replayed pulse. -/
lemma anchor_child (h : D.Law W ε) (δ) (hs : D.s.fits s.depth) :
    (fun x => D.size r s • (O2.proper (D.eta δ s)).act
      (D.twin.move.f 1 ((D.size r s)⁻¹ • (O2.proper (D.eta δ s))⁻¹.act x)))
      ∘ D.anchor r δ s.anc =
    D.anchor r δ (childNode s) := by
  obtain ⟨_, ht⟩ := h.twin
  rw [← anc_length] at hs
  have hn : r ≠ 0 := norm_ne_zero_iff.mp (hr.symm ▸ one_ne_zero)
  funext x
  simp only [Function.comp_apply, anchor, childNode, rehearse, ht.recur hs, size, eta,
    ← anc_length, O2.proper_add, mul_inv_rev, O2.mul_act, map_smul, mul_smul,
    inv_smul_smul₀ hn]
  simp [O2.rotate, O2.proper_neg]

variable [Play.Laws]
include h

public lemma Law.edge (δ) (hs : D.s.fits s.depth) :
    (D.edge r δ s).Good W ε D.width 1 univ := by
  have g := h.pulse.good.conj (O2.proper (D.eta δ s)) (norm_size hr hs)
  unfold Deck.edge
  dsimp only
  split
  · exact g
  · exact g.inTime 1 g.time_pos le_rfl (by simp)

lemma good (δ) (hs : D.s.fits s.depth) :
    (D.play r δ s).Good W ε D.width ‖D.s.len s.depth‖⁻¹ univ := by
  obtain ⟨_, ht⟩ := h.twin
  have g := h.edge hr δ hs
  rw [← anc_length] at hs ⊢
  have a := g.pre ((ht.warp hs).rehearse hr (-δ)).asPrefix
  rwa [one_mul] at a

lemma rests (δ) (hs : D.s.fits s.depth) (t : 𝓡) :
    (t ≤ 1 / 3 → (D.play r δ s).Rest t (D.anchor r δ s.src)) ∧
    (2 / 3 ≤ t → (D.play r δ s).Rest t (D.anchor r δ s.dst)) := by
  let k := O2.proper (D.eta δ s)
  let down := (D.pulse.conj k (D.size r s)).pre (D.anchor r δ s.anc) (D.inv r δ s.anc)
  have n := size_ne hr hs
  have left u (hu : u ≤ 1 / 3) : down.Rest u (D.anchor r δ s.anc) := by
    have l := (h.pulse.before hu).conj k (D.size r s)
    simpa [n] using! l.pre (D.anchor r δ s.anc) (D.inv r δ s.anc)
  have right u (hu : 2 / 3 ≤ u) :
      down.Rest u (D.anchor r δ (childNode s)) := by
    rw [← anchor_child hr h δ hs]
    exact ((h.pulse.after hu).conj k (D.size r s)).pre _ _
  simp only [play, edge]
  split
  next hd =>
    rw [(src_down hd).1, (src_down hd).2]
    exact ⟨left t, right t⟩
  next hd =>
    rw [(src_up hd).1, (src_up hd).2, pre_time]
    exact ⟨fun ht => .inTime (right _ (by linarith only [ht])),
      fun ht => .inTime (left _ (by linarith only [ht]))⟩

omit h

omit hr [Play.Laws] in
lemma conj_pre (P : Play) (δ : 𝓡) (l) :
    (P.pre (D.anchor r 0 l) (D.inv r 0 l)).conj (.proper (-δ)) =
    (P.conj (.proper (-δ))).pre (D.anchor r δ l) (D.inv r δ l) := by
  simp only [Play.pre, Play.conj, anchor, inv, rehearse, Function.comp_def]
  simp [O2.rotate, O2.proper_neg]

omit hr [Play.Laws] in
lemma edge_time (δ) (s : Excursion.HSpot) :
    D.edge r δ s = (D.pulse.conj (.proper (D.eta δ s)) (D.size r s)).inTime
      (Excursion.Screen.time s 0) (1 - 2 * Excursion.Screen.time s 0) := by
  simp only [edge, Excursion.Screen.time]
  split
  · simp [Play.inTime]
  · norm_num

omit hr in
lemma conj (δ) :
    D.play r δ s = (D.play r 0 s).conj (.proper (-δ)) := by
  rw [play, play, conj_pre, edge_time, edge_time, Play.conj_inTime,
    Play.conj_conj]
  simp only [eta, neg_zero, zero_add, O2.proper_add, one_mul]

/-! ## Uniform near-internality -/

section
omit hr [Play.Laws]

def branches (D : Deck) : Set (𝓡 × Excursion.HSpot) :=
  {p | D.s.fits p.2.depth}

lemma ni_eta : NearlyInternalOn (Function.uncurry D.eta) D.branches := by
  have off := D.s.ni_off.comp
    (show NearlyInternalOn (fun p => p.2.anc) D.branches by ni_hyper; fun_prop)
    (fun p hp => show D.s.fits _ by rw [anc_length]; exact hp)
  exact NearlyInternalOn.id.fst.neg.add
    (off.sub (Asymptotic.Hyper.ni_colAng.after (by ni_hyper; fun_prop)))

lemma ni_size : NearlyInternalOn (fun p => D.size r p.2) D.branches :=
  (.mul (.const r) (D.s.ni_size.comp (by ni_hyper; fun_prop) (fun _ hp => hp)))

lemma ni_anchor
    {f : Hyper (List Ang) → AsymptoticVector3 → AsymptoticVector3}
    (hf : NearlyInternalOn (Function.uncurry f) {p | D.s.fits p.1.length}) :
    NearlyInternalOn (fun p => rehearse r (-p.1.1) (f p.1.2.anc) p.2) (D.branches ×ˢ univ) := by
  unfold rehearse
  refine (NearlyInternalOn.const r).smul
    (NearlyInternalOn.actO2 (NearlyInternalOn.proper NearlyInternalOn.id.fst.fst.neg) ?_)
  have anc : NearlyInternalOn (fun p => p.1.2.anc)
    (D.branches ×ˢ (univ : Set AsymptoticVector3)) := by ni_hyper; fun_prop
  refine hf.comp (.prod anc
    (NearlyInternalOn.actO2 (NearlyInternalOn.proper NearlyInternalOn.id.fst.fst.neg.neg)
      ((NearlyInternalOn.const _).smul NearlyInternalOn.id.snd))) ?_
  intro p hp
  change D.s.fits p.1.2.anc.length
  rw [anc_length]
  exact hp.1

end
include h

lemma family :
    Play.Family (fun p => D.play r p.1 p.2) (D.branches ×ˢ univ) := by
  obtain ⟨_, ht⟩ := h.twin
  have c := Play.family_conj (h.pulse.good.family_const D.branches)
    (NearlyInternalOn.proper (ni_eta (D := D)))
      (ni_size (D := D) (r := r)) (fun _ hp => norm_size hr hp)
  have n : NearlyInternalOn (fun p => Excursion.Screen.time p.2 0) D.branches :=
    Screen.ni_time NearlyInternalOn.id.snd (.const 0)
  simp only [play, edge_time]
  exact Play.family_pre (Play.family_inTime c n
    ((NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul n)))
    (ni_anchor (f := fun l => D.twin.ambient l) ht.ni)
    (ni_anchor (f := fun l => (D.twin.ambient l).symm) ht.ni_symm)

public lemma Law.playback : D.Playback W ε r where
  good δ {_} := good h hr δ
  before δ {_} hs {_} := (rests h hr δ hs _).1
  after δ {_} hs {_} := (rests h hr δ hs _).2
  family := family h hr
  conj δ {_} _ := conj δ

end Deck

/-! ## Geometry; alignment -/

namespace Deck
open Metric

variable [Scale] {D : Deck} {W ε : ℝ}

public lemma room_disc (b) : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} (room b) 1 := by
  refine DiscMap.of_cjet ⟨?_, fun _ _ _ _ _ _ => trivial⟩ (room_regular b)
    (fun p _ => room_jet b p)
  exact continuous_norm.continuousAt (Iic_mem_nhds (by simp))

lemma Law.backdrop_good (h : D.Law W ε) : D.backdrop.Good := by
  have g := h.pulse.good
  refine ⟨g.time_pos, g.time_le, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun b t n hn p => congrArg (D.pulse.f t) (room_repeats b n hn p)
  · intro b
    have H : NearlyInternal (fun p : 𝓡 × AsymptoticVector3 => (p.1, room b p.2)) := by
      have := (room_regular b).ni
      fun_prop
    exact g.ni_f.comp H (fun _ _ => ⟨trivial, trivial⟩)
  · rintro b ⟨t, p⟩ _ ⟨v, w⟩ ⟨hv, hw⟩
    have hp := (room_jet b p).norm
    have ha := (g.atAll t).on_f hp zero_lt_one (le_refl 1)
    simp only [mul_one] at ha
    have hq := WDisc.of_bdisc ((room_disc b) (mem_univ p) hw) (show _ = room b p by simp)
    exact (ha (WDisc.line t hv) hq).bdisc (g.control_f.norm_le t hp le_rfl)
  · intro i j t p q hp hq e
    have E : room i p = room j q := (g.atAll t).left.injective e
    have eq : j = i := room_separate hp hq (by simp [E])
    subst j
    refine ⟨rfl, (ring_eq (strip_subset_rim hp) (strip_subset_rim hq)).mp ?_⟩
    rw [← sub_eq_zero, ← room_sub i, E, sub_self]
  · intro i t p hp
    change (jacobianWithin univ (D.pulse.f t ∘ room i) p).det = 1
    exact det_jacobianWithin_comp_one ((g.atAll t).det _)
      (room_det i (strip_subset_rim hp))

public lemma anchor_nil' (h : D.Law W ε) {r : 𝓡} (hr : ‖r‖ = 1) (δ) :
    D.anchor r δ .nil = id := by
  obtain ⟨_, ht⟩ := h.twin
  rw [anchor, ht.nil]
  exact funext (lens hr (-δ)).apply_symm_apply

/-- Anchored room in the twin geometry. -/
public lemma Law.anchor_room (h : D.Law W ε) {r : 𝓡} (hr : r ≠ 0) (δ)
    {l : Hyper (List Ang)} (hl : D.s.fits l.length) (b) {p} (hp : p ∈ strip 1) :
    D.anchor r δ l (r • room b p) =
      (r * D.s.size l.length) • room b (shift (-δ + D.s.off l) (D.s.fold l (shift δ p))) := by
  obtain ⟨_, ht⟩ := h.twin
  rw [anchor, rehearse, inv_smul_smul₀ hr, neg_neg, room_rotate,
    ht.room hl b _ (shift_mem_strip δ hp), map_smul, smul_smul, room_rotate, ← shift_add]

lemma play_room (h : D.Law W ε) {r : 𝓡} (hr : ‖r‖ = 1) (δ)
    {s : Excursion.HSpot} (hs : D.s.fits s.depth)
    (t b) {p} (hp : p ∈ strip 1) :
    (D.play r δ s).f t (r • room b p) =
      O2.rotate (D.eta δ s) (D.Y r δ s t b p) := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  have hv : D.s.fits s.anc.length := by rwa [anc_length]
  -- Even before the current pulse, anchorage of the two rooms is precisely
  -- the appropriate folded configuration, by the twin winding rule.
  have he :
      D.anchor r δ s.anc (r • room b p) =
      D.size r s • O2.rotate (D.eta δ s)
        (room b (shift (Asymptotic.Hyper.colAng s.angle) (D.s.fold s.anc (shift δ p)))) := by
    rw [h.anchor_room hr0 δ hv b hp, size, anc_length, room_rotate, ← shift_add, eta,
      Single.tilt, add_assoc, sub_add_cancel]
  have hs0 : D.size r s ≠ 0 := size_ne hr hs
  rw [Y, Backdrop.Y, anc_length, map_smul]
  simp only [play, edge, Excursion.Screen.time]
  split <;>
    simp only [Play.pre, Play.inTime, Play.conj, Function.comp_apply,
      neg_one_mul, ← sub_eq_add_neg, he, map_smul, inv_smul_smul₀ hs0,
      O2.rotate, O2.inv_act_cancel] <;> rfl

public lemma inv_anchor {r : 𝓡} (hr : ‖r‖ = 1) (δ l x) :
    D.inv r δ l (D.anchor r δ l x) = x :=
  (withLens hr (-δ) (D.twin.ambient l)).symm_apply_apply x

public lemma anchor_inv {r : 𝓡} (hr : ‖r‖ = 1) (δ l x) :
    D.anchor r δ l (D.inv r δ l x) = x :=
  (withLens hr (-δ) (D.twin.ambient l)).apply_symm_apply x

public lemma Law.anchor_fixes (h : D.Law W ε) {r : 𝓡} (hr : ‖r‖ = 1) (δ)
    {l : Hyper (List Ang)} (hl : D.s.fits l.length)
    {x} (hx : 1 < ‖x‖) : D.anchor r δ l x = x := by
  obtain ⟨_, ht⟩ := h.twin
  exact ((ht.warp hl).rehearse hr (-δ)).fixes x hx

public lemma Law.anchor_append (h : D.Law W ε) {r : 𝓡} (hr : r ≠ 0)
    {l k : Hyper (List Ang)} (hl : D.s.fits l.length) (hk : D.s.fits k.length)
    (z : D.s.off l = 0) :
    D.anchor r 0 (l ++ k) = D.anchor (r * D.s.size l.length) 0 k ∘ D.anchor r 0 l := by
  obtain ⟨_, ht⟩ := h.twin
  funext x
  simp only [anchor, rehearse, neg_zero, O2.rotate, O2.proper_zero, O2.one_act,
    Function.comp_apply]
  rw [ht.append hl hk]
  simp only [rehearse, z, neg_zero, O2.rotate, O2.proper_zero, O2.one_act,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hr]

public lemma Law.inv_append (h : D.Law W ε) {r : 𝓡} (hr : ‖r‖ = 1)
    {l k : Hyper (List Ang)} (hl : D.s.fits l.length) (hk : D.s.fits k.length)
    (z : D.s.off l = 0) :
    D.inv r 0 (l ++ k) = D.inv r 0 l ∘ D.inv (r * D.s.size l.length) 0 k := by
  funext x
  apply Function.LeftInverse.injective (fun y => D.inv_anchor hr 0 (l ++ k) y)
  have hr0 : r ≠ 0 := norm_pos_iff.mp (one_pos.trans_eq hr.symm)
  have n : ‖r * D.s.size l.length‖ = 1 := by rw [norm_mul, hr, D.s.norm_size hl, one_mul]
  rw [anchor_inv hr, h.anchor_append hr0 hl hk z,
    Function.comp_apply, Function.comp_apply, anchor_inv hr,
    anchor_inv n]

section
omit [Scale]
variable (s : Excursion.HSpot) (l : Hyper (List Ang))

lemma prepend_anc : (s.prepend l).anc = l ++ s.anc := by transfer i; rfl

lemma prepend_depth : (s.prepend l).depth = l.length + s.depth := by
  transfer i
  exact List.length_append

lemma prepend_down : (s.prepend l).down = s.down := by transfer i; rfl

lemma prepend_angle : (s.prepend l).angle = s.angle := by transfer i; rfl

end

public lemma Law.aligned (h : D.Law W ε) : D.Alignment := by
  refine ⟨h.backdrop_good, anchor_nil' h, play_room h, ?_, ?_⟩
  · intro r hr s hs l hl z
    have hr0 := norm_ne_zero_iff.mp (hr.symm ▸ one_ne_zero : ‖r‖ ≠ 0)
    have hk : D.s.fits s.anc.length := by rwa [anc_length]
    have e : D.edge r 0 (s.prepend l) = D.edge (r * D.s.size l.length) 0 s := by
      simp only [Deck.edge, eta, Single.tilt, size, prepend_depth,
        prepend_angle, prepend_anc, prepend_down, D.s.off_append hl hk,
        z, zero_add, D.s.size_add hl hs, mul_assoc]
    rw [play, play, pre_pre, e, prepend_anc, h.anchor_append hr0 hl hk z,
      h.inv_append hr hl hk z]
  · intro r s hs l hl t b p
    have hk : D.s.fits s.anc.length := by rwa [anc_length]
    rw [Y, Y, Backdrop.Y, Backdrop.Y, anc_length, anc_length, prepend_depth,
      D.s.size_add hl hs, mul_assoc, prepend_anc,
      D.s.fold_append hl hk, prepend_angle, shift_zero, shift_zero]
    simp only [Excursion.Screen.time, prepend_down]

end Deck

namespace Theater

variable [Scale] {r : 𝓡}

variable {T : Theater} {W ε : ℝ}

public lemma Frame.anchor_stem (f : T.Frame W ε)
    (hr : 0 < r) {i} (hi : i < T.L.passes) (b) {x} (hx : x ∈ strip 1) :
    T.D.anchor (T.base r (i + 1)) 0 (T.L.stem 1) (T.base r (i + 1) • room b x) =
      T.base r i • room b (T.D.s.fold (T.L.stem 1) x) := by
  have hp := f.loom.passes
  rw [f.deck.anchor_room (f.base_pos hr _).ne' 0 (f.fits_stem hp) b hx, f.off_stem hp,
    neg_zero, add_zero, shift_zero, shift_zero, Excursion.Loom.length_stem,
      Excursion.Loom.steps_one, ← f.base_eq _ hi]

end Theater

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
