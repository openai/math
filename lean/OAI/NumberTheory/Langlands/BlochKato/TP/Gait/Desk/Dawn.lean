module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Digit
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sunrise
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Morning
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Digit

/-!
# Dawn: the crop at digit resolution

Take compatible blinded lanes through varying pages. Crop the given
lanes over varying depths at infinity. If the page batch pulse is
in room, then so is the crop pulse, and there is a Wing pairing
between the page codec class and crop digit (`Valid.dawn`).
Structure of proof:
* digit relation from cut
* blindness by slicing
* Wing comparison via `Morning`.

`Valid.dawn_rise` specializes and compares across suffixes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Studio Scale Amp _root_.Filter
open scoped TargetRingTC

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target) (W : D.Swivel dye) (R : Rates K)
  (I : Batch)

namespace Desk

local notation "A" => W.aura (T.zoom U)
set_option quotPrecheck false in
local notation "F" => ((A).dust I).X
local notation "∞ₚ" => Place.infinite (K := ℚ) default

variable (d : Desk K)

-- Fee sequences
abbrev sheetsSeq (x : ℕ) (k : ℕ → ℕ) (n : ℕ) := d.page x (k n)
abbrev sunsSeq (x : ℕ) (t : ℕ → ℝ) (n : ℕ) := d.sun x (t n)

local notation "P" => sheetsSeq
local notation "S" => sunsSeq
local notation "play" => B.play T U I
local notation "digit" => B.digit T U W R I
local notation "ascent" => B.ascent T U I
local notation:max "ice " v:max => U.ice (B.troupe T I v)

variable {B T U W R I}

def Together {x : ℕ} {k : ℕ → ℕ} {t : ℕ → ℝ}
    (p : play (P d x k)) (y : play (S d x t)) : Prop :=
  ∀ᶠ ω in U.env, let n := U.idx ω
    ∀ i, ∃ z, d.Clips B T x z ∧ d.Blind B T x z ∧ z (k n) = U.rep p ω i ∧
      d.crop B T x (t n) z = U.rep y ω i

abbrev pageCodec (W : D.Swivel dye) (R : Rates K) {x : ℕ} {k : ℕ → ℕ} (p : play (P d x k)) :=
  d.codec ((W.aura (T.zoom U)).dust I).X x (d.stripe I k) (B.digit T U W R I _ _ p)

/-! ### Cutting in room -/

section
variable {v s w : ℕ → (ℕ →₀ Pole K)}
  {V S' W' : HD I K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem row_rep (s w : ℕ → (ℕ →₀ Pole K)) (x : play v) :
    ∀ᶠ ω in U.env, let n := U.idx ω
      ∀ i, U.rep (rowCut B T U I v s w x) ω i = B.cut T (v n) (s n) (w n) (U.rep x ω i) :=
  (U.rep_lin (fun n => LinearMap.piMap fun _ => B.cut T (v n) (s n) (w n)) x).mono
    (fun _ h i => congrFun h i)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem rise_rep (s : ℕ → (ℕ →₀ Pole K)) (x : play v) :
    ∀ᶠ ω in U.env, let n := U.idx ω
      ∀ i, U.rep (ascent v s x) ω i = B.rise T (v n) (s n) (U.rep x ω i) :=
  (U.rep_lin (fun n => LinearMap.piMap fun _ => B.rise T (v n) (s n)) x).mono
    (fun _ h i => congrFun h i)

private lemma wing_sub {r δ : Type} [Ring r] [PartialOrder δ] (φ : Fabric r δ)
    {s w v : δ} (ls : s ≤ v) (lw : w ≤ v)
    {x a b : φ.W v} {y : φ.W s} {z : φ.W w}
    (h : x = a + b) (ha : a = φ.Wup ls y) (hb : b = φ.Wup lw z) :
    (x : φ.A) - y ∈ φ.W w := by
  rw [h, ha, hb]
  change (y : φ.A) + z - y ∈ φ.W w
  rw [add_sub_cancel_left]
  exact z.property

private theorem digital_cut (he : B.Endorsed T) {shine : (A).Shines R}
    (pe : B.Performing T U W R shine)
    (tv : Braid.Backdrop T U W I v V)
    (ts : Braid.Backdrop T U W I s S') (tw : Braid.Backdrop T U W I w W')
    (ls : S' ≤ V) (lw : W' ≤ V) (g : Hinged v s w D.b)
    {x : play v} (hx : x ∈ ice v room)
    {y : play s} (heq : rowCut B T U I v s w x = y) :
    y ∈ ice s room ∧ (digit v V x : (F).A) - digit s S' y ∈ (F).W W' := by
  let z := rowCut B T U I v w s x
  have hy : y ∈ ice s room := heq ▸ rowCut_ice he g (qp_boxVol D.pos W.P ts.draw) hx
  have g' : Hinged v w s D.b := by
    filter_upwards [g] with n h
    obtain ⟨_, _, _, h⟩ := h
    exact ⟨_, _, _, h.symm⟩
  have hz : z ∈ ice w room := rowCut_ice he g' (qp_boxVol D.pos W.P tw.draw) hx
  have hsum : ascent s v y + ascent w v z = x := by
    apply U.ext
    filter_upwards [U.eventually g, U.rep_add (ascent s v y) (ascent w v z),
      rise_rep v y, rise_rep v z, row_rep s w x, row_rep w s x] with ω hg h₀ h₁ h₂ h₃ h₄
    obtain ⟨_, _, _, hg⟩ := hg
    rw [heq] at h₃
    funext i
    rw [h₀, Pi.add_apply, h₁ i, h₂ i, h₃ i, h₄ i]
    exact he.cut_add hg _
  refine ⟨hy, ?_⟩
  have hs := pe ts
  have hw := pe tw
  exact wing_sub F ls lw
    ((congrArg (digit v V) hsum.symm).trans
      ((pe tv).add (hs.rise_ice tv ls hy) (hw.rise_ice tv lw hz)))
    (hs.rise tv ls hy) (hw.rise tv lw hz)

private theorem digital_crop (he : B.Endorsed T) {shine : (A).Shines R}
    (pe : B.Performing T U W R shine)
    {p : ℕ → (ℕ →₀ Pole K)} {page : HD I K} (tp : Braid.Backdrop T U W I p page)
    (tv : Braid.Backdrop T U W I v V)
    (ts : Braid.Backdrop T U W I s S') (tw : Braid.Backdrop T U W I w W')
    (lp : page ≤ V) (ls : S' ≤ V) (lw : W' ≤ V) (g : Hinged v s w D.b)
    {x : play p} (hx : x ∈ ice p room)
    {y : play s} (heq : rowCut B T U I v s w (ascent p v x) = y) :
    y ∈ ice s room ∧ (digit p page x : (F).A) - digit s S' y ∈ (F).W W' := by
  have dp := pe tp
  have h := digital_cut he pe tv ts tw ls lw g (dp.rise_ice tv lp hx) heq
  rw [dp.rise tv lp hx, Fabric.Wup_val] at h
  exact h

end

namespace Valid

variable {d} (h : d.Valid) (g : ∞ₚ ∈ d.S) (e : D.b = d.b)
variable (he : B.Endorsed T) {shine : (W.aura (T.zoom U)).Shines R}
  (pe : B.Performing T U W R shine)
variable {x : ℕ} {k : ℕ → ℕ} (hk : swift k) (deep : isDeep k)
variable {t : ℕ → ℝ} {u : HB I}

include h e he pe hk deep

/-! ### Blindness -/

theorem dawn_zero (l : d.bill I x k ≤ d.Hill I x)
    {p : play (P d x k)} (hp : p ∈ ice (P d x k) room)
    (blind : ∀ᶠ ω in U.env, ∀ i, ∃ z, d.Blind B T x z ∧ z (k (U.idx ω)) = U.rep p ω i) :
    ((F).up ∅ l).H 1 (d.pageCodec W R p) = 0 := by
  have c := h.mist_cutout I x
  have c' := d.cutout_stripe I hk
  have le := h.mist_le_stripe I x hk deep
  have a : (A).b = d.b := e
  have s := h.slicer_digit e he pe x c c' le hp
  let f (n : ℕ) := d.flush x (reachN n)
  let f' n := d.run (k n)
  have z : d.rowSlicer B T U I x f f' p = 0 := by
    apply U.ext
    let X n := I n → B.Plot T (d.pad x (f n))
    filter_upwards [
      U.rep_lin (fun n => LinearMap.piMap fun _ => d.slicer (B.cut T) x (f n) (f' n)) p,
      U.rep_zero (X := X),
      U.eventually ((c.le c').mp le), U.eventually (reachN_ge (d.width x)), blind]
      with ω es ez ok hw b
    refine es.trans (Eq.trans ?_ ez.symm)
    funext i
    obtain ⟨y, h₁, h₂⟩ := b i
    exact (congrArg (d.slicer (B.cut T) x (f (U.idx ω)) (f' (U.idx ω))) h₂.symm).trans
      (h₁ hw ok)

  have dt := pe (d := fun n => d.pad x (f n)) (h.tableau_Pad a x c.neat.1 c.draw)
  have dz := (congrArg (digit (fun n => d.pad x (f n)) _) z).trans dt.zero
  revert l
  rw [← leaf_mist]
  intro _
  exact s.trans ((congrArg (d.codec F x (d.Mist I x)) dz).trans (map_zero _))

include g

/-! ### Dawn -/

theorem dawn (dt : Draw u (fun n _ => t n)) (hu : 0 ≤ u) (lu : u ≤ reach I)
    (l : d.bill I x k ≤ d.Valley x u)
    {p : play (P d x k)} {y : play (S d x t)}
    (hp : p ∈ ice (P d x k) room) (tog : d.Together p y) :
    y ∈ ice (S d x t) room ∧
      Wing.Pairs F (d.Valley x u) (d.Hill I x) (d.Sky x u)
        (((F).up ∅ l).H 1 (d.pageCodec W R p))
        (digit (S d x t) (d.Sky x u) y) := by
  have a : (A).b = d.b := e
  have ht : ∀ᶠ n in uf.f, 0 ≤ t n ∧ t n ≤ days (k n) := by
    filter_upwards [(draw_zero.le dt).mp hu, (dt.le (reach_draw I)).mp lu, deep] with n hn hn' hd
    exact ⟨hn (I.first n), (hn' (I.first n)).trans hd⟩
  let v n := d.dome x (k n) (t n)
  let w n := v n - Finsupp.single x (glow K (t n))
  have hg : Hinged v (S d x t) w D.b :=
    ht.mono fun _ b => ⟨_, _, _, h.crop_split g e x _ b.1⟩
  have eq : rowCut B T U I v (S d x t) w (ascent (P d x k) v p) = y := by
    apply U.ext
    filter_upwards [row_rep (S d x t) w (ascent (P d x k) v p), rise_rep v p,
      U.eventually ht, tog] with ω hs hr hn b
    funext i
    obtain ⟨z, c, -, hp', hy⟩ := b i
    rw [hs i, hr i, ← hp', ← hy]
    exact (h.crop_eq g e he c hn.1 hn.2).symm
  obtain ⟨hy, hxy⟩ := digital_crop he pe (p := P d x k) (v := v) (s := S d x t) (w := w)
    (h.tableau_Page I a x hk) (h.tableau_Dome a x hk hu dt)
    (h.tableau_sky a x hu dt) (h.tableau_rim a x hk dt)
    (d.page_le_Dome x k hu) (d.sky_le_Dome x hk u)
    (sub_le_self _ (mark_nonneg.mpr (Glow_nonneg K hu))) hg hp eq
  refine ⟨hy, (h.framed_dust shine a I).pairs_sky g hk hu l
    (h.dawn_zero e he pe hk deep _ hp ?_) hxy⟩
  filter_upwards [tog] with ω b i
  obtain ⟨z, -, bl, hp', -⟩ := b i
  exact ⟨z, bl, hp'⟩

/-! ### Suffix comparison -/

end Valid

private lemma digital_rise {shine : (A).Shines R} (pe : B.Performing T U W R shine)
    {s s' : ℕ → (ℕ →₀ Pole K)} {v v' : HD I K}
    (ts : Braid.Backdrop T U W I s v) (ts' : Braid.Backdrop T U W I s' v')
    {y : play s} {y' : play s'} (hy : y ∈ ice s room) (hy' : y' ∈ ice s' room)
    (le : v ≤ v')
    (eq : Submodule.inclusion ((F).W_mono le) (digit s v y) = digit s' v' y') :
    ascent s s' y - y' ∈ ice s' pitch⁻¹ := by
  have g := pe ts
  have g' := pe ts'
  have a := g.rise_ice ts' le hy
  refine (g'.ker ((ice s' room).sub_mem a hy')).mp ?_
  exact (g'.sub a hy').trans (sub_eq_zero.mpr ((g.rise ts' le hy).trans eq))

namespace Valid

variable {d} (h : d.Valid) (g : ∞ₚ ∈ d.S) (e : D.b = d.b)
variable (he : B.Endorsed T) {shine : (W.aura (T.zoom U)).Shines R}
  (pe : B.Performing T U W R shine)
variable {x : ℕ} {k k' : ℕ → ℕ}
variable (hk : swift k) (deep : isDeep k) (hk' : swift k') (deep' : isDeep k')
include h g e he pe hk deep hk' deep'

local notation "fixed" => fun d t => S d x (fun _ => t)

set_option backward.isDefEq.respectTransparency.types false in
theorem dawn_rise {t j : ℝ} (ht : 0 ≤ t)
    {d' : Desk K} (r : d.Suffix x j d')
    (l : d.bill I x k ≤ d.Valley x (HB.const I t))
    (l' : d'.bill I x k' ≤ d.Valley x (HB.const I t))
    {p : play (P d x k)} {y : play (fixed d t)}
    {p' : play (P d' x k')} {y' : play (fixed d' (t+j))}
    (hp : p ∈ ice (P d x k) room) (tog : d.Together p y)
    (hp' : p' ∈ ice (P d' x k') room) (tog' : d'.Together p' y')
    (eq : ((F).up ∅ l).H 1 (d.pageCodec W R p) =
      ((F).up ∅ l').H 1 (d'.pageCodec W R p')) :
    ascent (fixed d t) (fixed d' (t+j)) y - y' ∈ ice (fixed d' (t+j)) pitch⁻¹ := by
  have h' := r.valid h
  have g' : ∞ₚ ∈ d'.S := r.pins ▸ g
  have e' := e.trans r.basis
  have a : (A).b = d.b := e
  have a' : (A).b = d'.b := e'
  have hn : 0 ≤ HB.const I t :=
    (draw_zero.le (HB.draw_const t)).mpr (.of_forall fun _ _ => ht)
  have hn' : 0 ≤ HB.const I (t+j) :=
    (draw_zero.le (HB.draw_const _)).mpr (.of_forall fun _ _ => add_nonneg ht r.nn)
  obtain ⟨hy, c⟩ := h.dawn g e he pe hk deep (HB.draw_const t) hn (le_reach ..) l hp tog
  obtain ⟨hy', c'⟩ := h'.dawn g' e' he pe hk' deep' (HB.draw_const (t+j)) hn' (le_reach ..)
    (l'.trans (r.valley I t).ge) hp' tog'
  refine digital_rise pe (h.tableau_sky a x hn (HB.draw_const t))
    (h'.tableau_sky a' x hn' (HB.draw_const (t+j))) hy hy' (r.sky_le I t)
    ((h'.framed_dust shine a' I).suffix_sky r hn' c ?_)
  rw [eq, Wing.up_H_up_H]
  exact c'

end Valid
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
