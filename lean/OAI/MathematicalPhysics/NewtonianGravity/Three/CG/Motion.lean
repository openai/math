module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CG.Sheet
import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow

/-!
# Flow estimates for wrapping a traversal

In normalized phase coordinates, the command part has complete
flow even when varying. We use BCH realization and ad transport
to estimate the action with its command put last.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Filter Cal Asymptotics Topology PolyHam
open scoped FastCore
open LMap (Near vprod Short)

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {D : Dim} {M : Model D l} {p : ℝ}

abbrev Motion (D : Dim) (l : Filter ι) := LGEnd l D.phaseDom
abbrev Frame (D : Dim) (l : Filter ι) := (Motion D l)ˣ

def drift (M : Model D l) (H : NHam D l) : Motion D l := (M.exp H).val

def act (M : Model D l) (η : ι → ℝ) (a : ι → Cmd D.d) (H : NHam D l) : Motion D l :=
  (M.nom η a).val * drift M H

def pullFrame (h : Tendsto ρ u l) (F : Frame D l) : Frame D u :=
  Units.map (LMap.reidxHom h) F

/-- Typical near-identity scale, on raw logs and flows. -/
def light : ℝ := -0.0008

abbrev Light (M : Model D l) (H : NHam D l) := M.Weight light H

theorem light_neg : light < 0 := by norm_num [light]

theorem Light.complete {H} (h : Light M H) : GComplete (M.field H) :=
  (h.small light_neg).complete

theorem Light.gauge {H} (h : Light M H) : M.Gauge (M.exp H) :=
  .exp (h.mono (by norm_num [light]))

theorem Light.exp_neg {H} (h : Light M H) :
    M.exp (-H) = (M.exp H)⁻¹ :=
  Model.exp_neg h.complete

theorem Light.reidx_drift {H} (h : Light M H) (t : Tendsto ρ u l) :
    (drift M H).reidx t = drift (M.reindex t) (H.reidx t) :=
  Model.reidx_exp h.complete t

theorem Light.reidx_act {H} (h : Light M H) {η : ι → ℝ} (hb : η =O[l] (1 : ι → ℝ))
    (a) (t : Tendsto ρ u l) :
    (act M η a H).reidx t = act (M.reindex t) (η ∘ ρ) (a ∘ ρ) (H.reidx t) :=
  (map_mul (LMap.reidxHom t) ..).trans
    (congrArg₂ _ (M.reidx_nom t hb a) (h.reidx_drift t))

theorem Light.close {H K} (h : Light M H) (h' : Light M K)
    (hd : M.Weight p (H - K)) :
    Near (M.w p) (drift M H) (drift M K) := by
  apply flow_near h.complete h'.complete
  rw [← map_sub]
  exact hd.field

theorem act_congr (M : Model D l) (η) {a b : ι → Cmd D.d} (e : a =ᶠ[l] b) (H) :
    act M η a H = act M η b H := by rw [act, M.nom_congr η e, act]

def lifts (M : Model D l) {n : ι → ℕ} (H : NHam D (cols l n)) :=
  drift (stretched M n) H

/-- Product of small flows, column size possibly variable. -/
def runFlows (M : Model D l) {n : ι → ℕ} (H : NHam D (cols l n)) :=
  vprod n (lifts M H)

theorem Few.mul_w {n} (hn : Few M n) {a b} (e : 0.00001 + a ≤ b) :
    (fun i => (n i : ℝ) * M.w a i) =O[l] M.w b := by
  refine IsBigO.trans ?_ (M.big e)
  rw [M.w_add]
  exact IsBigO.mul hn (isBigO_refl ..)

theorem Few.mul_light {n} (hn : Few M n) :
    (fun i => (n i : ℝ) * M.w light i) =O[l] M.w (-0.0007) :=
  hn.mul_w (by norm_num [light])

theorem Light.short {n} {H : NHam D (cols l n)}
    (h : Light (stretched M n) H) (hn : Few M n) :
    Short n (M.w light) (lifts M H) where
  near := flow_near_one h.complete h.field
  small := hn.mul_light.trans_tendsto (M.tendsto_w_neg (by norm_num))

/-! ## Realization -/

/-- Room for errors: both BCH and ad truncations affordable. -/
structure Room (depth trunc d : ℕ) (p : ℝ) : Prop where
  p_le : p ≤ -1
  bch : -0.0007 * ((trunc + 1 : ℕ) : ℝ) ≤ p
  tail : ∀ d' : ℕ, d' ≤ d → light - 0.001 * ((depth - 1 - d' : ℕ) : ℝ) ≤ p

abbrev Kit.Room (k : Kit D l) (d : ℕ) (p : ℝ) := CG.Room k.depth k.trunc d p

theorem Light.bch (B : BCH.Results) {n} {H : NHam D (cols l n)}
    (h : Light (stretched M n) H) (hn : Few M n) {trunc : ℕ}
    (he : -0.0007 * ((trunc + 1 : ℕ) : ℝ) ≤ p) :
    Near (M.w p) (runFlows M H)
      (drift M (vtrunc M.tensor trunc n H)) := by
  unfold drift Model.exp
  rw [M.field_vtrunc]
  refine (B.vrealize trunc n _ (Eventually.of_forall (M.w_pos _))
    (M.tendsto_w_neg (by norm_num)) hn.mul_light h.field).mono ?_
  rw [← M.w_mul_nat]
  exact M.big he

variable {d : ℕ}

namespace Kit
variable (k : Kit D l)

def spin (a : ι → Cmd D.d) : Frame D l := k.M.nom k.η a

theorem spin_blank {a} (h : ∀ᶠ i in l, a i = .blank) :
    k.spin a = 1 :=
  k.M.nom_blank k.η h

theorem spin_congr {a b} (h : a =ᶠ[l] b) : k.spin a = k.spin b :=
  k.M.nom_congr k.η h

theorem pull_spin (a : ι → Cmd D.d) (t : Tendsto ρ u l) :
    pullFrame t (k.spin a) = (k.reindex t).spin (a ∘ ρ) :=
  Units.ext (k.M.reidx_nom t k.bounded a)

theorem pass (B : BCH.Results) (r : k.Room d p) (a : ι → Cmd D.d)
    {H} (h : Light k.M H) (hd : Degree d H) :
    Near (k.M.w p)
      (drift k.M H * (k.spin a).val)
      ((k.spin a).val * drift k.M (k.turn a H)) := by
  let g := k.M.gen k.η a
  let := k.M.tensor.poisson
  have eit : k.M.field (pbIter k.depth (k.ad a) H) =
      BCH.vecIter k.depth (-(k.M.field g)) (k.M.field H) := by
    rw [ad, ← map_neg]
    exact fieldPh_pbIter ..
  have e : k.M.field (k.turn a H) =
      BCH.vecExp k.depth (-(k.M.field g)) (k.M.field H) := by
    rw [turn_def, ad, ← map_neg]
    exact fieldPh_pbExp ..
  unfold drift Model.exp
  rw [e]
  refine B.transport (h.small light_neg) (k.M.complete_nom k.bounded a) ?_
  rw [← eit]
  exact ((k.tail h a).mono (r.tail _ hd)).field

/-- Rotate one transition. -/
theorem rotate (B : BCH.Results) (r : k.Room d p) {a b c : ι → Cmd D.d}
    (e : k.spin a * k.spin b = k.spin c)
    {H} (h : Light k.M H) (hd : Degree d H) :
    Near (k.M.w p)
      ((k.spin c)⁻¹.val * act k.M k.η a H * (k.spin b).val)
      (drift k.M (k.turn b H)) := by
  let X := (k.spin c)⁻¹.val * (k.spin a).val
  have hX : X * (k.spin b).val = 1 :=
    (mul_assoc ..).trans <| (congrArg ((k.spin c)⁻¹.val * ·) (congrArg Units.val e)).trans
      (k.spin c).inv_val
  have hp := (Near.refl _ X).mul (k.pass B r b h hd)
  rw [← mul_assoc, ← mul_assoc X (k.spin b).val, hX, one_mul] at hp
  rw [act, ← mul_assoc]
  exact hp

/-! ## Prefix identity -/

private theorem fixed_spin {a : ι → Cmd D.d} {c} (h : ∀ᶠ i in l, a i = c) :
    k.spin a = k.M.exp (k.M.fixed k.η c) := by
  rw [spin, Model.nom, k.M.gen_eq_fixed k.η h]

private theorem jump_fixed (c : Cmd D.d) (s t : Bool) :
    k.M.exp (k.M.fixed k.η (symbols.jump c s t)) *
      k.M.exp (k.M.fixed k.η (gate c s)) =
      k.M.exp (k.M.fixed k.η (gate c t)) := by
  let X (d : Cmd D.d) := k.M.exp (k.M.fixed k.η d)
  have e : X .blank = 1 := (congrArg k.M.exp (k.M.fixed_blank k.η)).trans k.M.exp_zero
  have r : X c.rev = (X c)⁻¹ :=
    (congrArg k.M.exp (k.M.fixed_rev k.η c)).trans
      (Model.exp_neg (k.M.complete_fixed k.bounded c))
  cases s <;> cases t
  · change X .blank * X .blank = X .blank
    rw [e, one_mul]
  · change X c * X .blank = X c
    rw [e, mul_one]
  · change X c.rev * X c = X .blank
    rw [e, r, inv_mul_cancel]
  · change X .blank * X c = X c
    rw [e, one_mul]

private theorem frame_parts {α : Type} [Finite α] (a : ι → α)
    {X Y : Frame D l}
    (h : ∀ c, pullFrame (tendsto_part a c) X = pullFrame (tendsto_part a c) Y) :
    X = Y :=
  Units.ext <| LMap.ext <| AGerm.eq_of_parts a fun c =>
    congrArg (fun F => F.val.toG) (h c)

private theorem pull_const {α : Type} (a : ι → α) (c : α) (f : α → Cmd D.d) :
    let k' := k.reindex (tendsto_part a c)
    pullFrame (tendsto_part a c) (k.spin (f ∘ a)) =
      k'.M.exp (k'.M.fixed k'.η (f c)) :=
  (k.pull_spin _ _).trans ((k.reindex _).fixed_spin (part_eq.mono fun _ h => congrArg f h))

theorem jump (a : ι → Cmd D.d) (s t : ι → Bool) :
    k.spin (fun i => symbols.jump (a i) (s i) (t i)) *
      k.spin (fun i => gate (a i) (s i)) =
      k.spin (fun i => gate (a i) (t i)) := by
  let pack i := (a i, s i, t i)
  refine frame_parts pack fun c => ?_
  refine (map_mul (Units.map (LMap.reidxHom (tendsto_part pack c))) _ _).trans ?_
  exact ((congrArg₂ (· * ·)
    (k.pull_const pack c fun z => symbols.jump z.1 z.2.1 z.2.2)
    (k.pull_const pack c fun z => gate z.1 z.2.1)).trans
      ((k.reindex _).jump_fixed c.1 c.2.1 c.2.2)).trans
    (k.pull_const pack c fun z => gate z.1 z.2.2).symm

end Kit

/-! ## Wrapping -/

private theorem lifts_pick {n : ι → ℕ} {H : NHam D (cols l n)}
    (h : Light (stretched M n) H) (i : ∀ j, Fin (n j)) :
    (lifts M H).pick i = drift M (H.reidx (tendsto_widen_pick i)) :=
  h.reidx_drift _

private theorem lifts_cols {n m : ι → ℕ} {H : NHam D (cols l n)}
    (h : Light (stretched M n) H) (i : ∀ j, Fin (m j) → Fin (n j)) :
    (lifts M H).cols i = lifts M (H.reidx (tendsto_widen_cols i)) :=
  h.reidx_drift _

variable {n : Len ι} {s : Sheet D l n}

private theorem bookend (h : Light (stretched M n.plus) s.pack) (hn : Few M n.plus) :
    runFlows M s.pack = drift M s.post * runFlows M s.mid * drift M s.pre := by
  refine ((h.short hn).vprod_bookend (n := n.val)).trans ?_
  rw [lifts_pick h, lifts_pick h, lifts_cols h (m := n.val),
    s.pack_post, s.pack_pre, s.pack_mid]
  rfl

private theorem wrap_near {X Y Z X' g f : Motion D l} {ε}
    (h : Near ε (X * g) (g * X')) (t : Near ε (X' * Y * Z) f) :
    Near ε (X * (g * Y) * Z) (g * f) := by
  refine Near.trans ?_ ((Near.refl ε g).mul t)
  rw [← mul_assoc X, ← mul_assoc g, ← mul_assoc g]
  exact (h.mul (.refl _ _)).mul (.refl _ _)

/-- Finish a wrapped traversal. The middle logs have already been
transported past their prefix commands, and now we also transport
the post-log past the final command. -/
theorem Kit.wrap (k : Kit D l) (B : BCH.Results) (r : k.Room d p)
    (h : s.Small k.M) (hn : Few k.M n.val) (a : ι → Cmd D.d) {E}
    (he : Light k.M E) (hd : Degree d E) (e : s.post = k.turn a E) :
    Near (k.M.w p)
      (drift k.M E * ((k.spin a).val * runFlows k.M s.mid) * drift k.M s.pre)
      (act k.M k.η a (s.fuse k)) := by
  refine wrap_near (k.pass B r a he hd) ?_
  have hp : Few k.M n.plus := hn.add (.const ..)
  rw [← e, ← bookend h.pack hp]
  exact Light.bch B h.pack hp r.bch

/-! ## Ports and changes of frame -/

open Mech

abbrev Ports (D : Dim) (ι : Type) := ι → D.NPhase → D.State

abbrev herePhase (D : Dim) (l : Filter ι) := (ADom.local l D.phaseDom).filter

def PortEq (l : Filter ι) (src dst : Ports D ι) : Prop :=
  ∀ᶠ z in herePhase D l, src z.1 z.2 = dst z.1 z.2

/-- Equality of ports after changing frame. -/
def Link (src dst : Ports D ι) (F : Frame D l) : Prop :=
  ∀ᶠ z in herePhase D l, src z.1 z.2 = dst z.1 (F.val.rep z.1 z.2)

variable {src dst src' dst' mid : Ports D ι} {F G : Frame D l}

theorem PortEq.refl : PortEq l src src := Eventually.of_forall fun _ => rfl

theorem PortEq.eventually (h : src =ᶠ[l] dst) : PortEq l src dst :=
  (ADom.tendsto_local_fst.eventually h).mono fun _ e => congrFun e _

namespace Link

theorem trans (h : Link src mid F) (g : Link mid dst G) : Link src dst (G * F) := by
  filter_upwards [h, Tendsto.eventually F.val.into g,
    (LMap.Rep.mul G.val.rep_ok F.val.rep_ok).rep_eq] with z hs ht e
  exact (hs.trans ht).trans (congrArg _ e.symm)

theorem inv (h : Link src dst F) : Link dst src F⁻¹ := by
  have hmul := LMap.Rep.mul F.val.rep_ok F⁻¹.val.rep_ok
  rw [Units.mul_inv] at hmul
  filter_upwards [Tendsto.eventually F⁻¹.val.into h, hmul.eventually LMap.one_rep] with z hz e
  exact (hz.trans (congrArg _ e)).symm

theorem tracks (h : Link src dst F) (g : M.Gauge F) (q : ι → ℝ) :
    Tracks (M.bench q) (fun _ => false) 0 src dst F.val :=
  (g.natural q).tracks h

end Link

/-! ## Positive traces -/

def bill (m : ι → ℕ) (c : ι → ℝ) (i : ι) : ℝ := m i * c i

/-- Run with an allowance of `m` ticks at the given cost per tick `c` and accuracy `p`.
In particular the shadow error allowance is `m * X^p`. This
multiplicative count is convenient under variable-length composition. -/
structure Reach (M : Model D l) (q c : ι → ℝ) (p : ℝ)
    (m : ι → ℕ) (src dst : Ports D ι) (f : Motion D l) : Prop where
  pos : ∀ᶠ i in l, 0 < m i
  shadows : Shadows (M.bench q) (fun _ => true)
    (bill m c) src dst (bill m (M.w p)) f

variable {q c : ι → ℝ} {m m' : ι → ℕ} {f g : Motion D l}

theorem bill_one (c : ι → ℝ) : bill (fun _ => 1) c = c := by
  funext i
  rw [bill, Nat.cast_one, one_mul]

theorem bill_add (m m' : ι → ℕ) (c : ι → ℝ) :
    bill (m + m') c = bill m c + bill m' c := by
  funext i
  rw [bill, Pi.add_apply, Nat.cast_add, add_mul]
  rfl

theorem bill_mul (m m' : ι → ℕ) (c : ι → ℝ) :
    bill (m * m') c = bill m (bill m' c) := by
  funext i
  rw [bill, Pi.mul_apply, Nat.cast_mul, mul_assoc]
  rfl

theorem bill_bound (h : m ≤ᶠ[l] m') (c : ι → ℝ) :
    bill m c =O[l] bill m' c := by
  refine isBigO_iff.mpr ⟨1, h.mono fun i hi => ?_⟩
  rw [one_mul, bill, bill, norm_mul, norm_mul, Real.norm_natCast, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (norm_nonneg _)

theorem bill_lower (h : ∀ᶠ i in l, 0 < m i) (c : ι → ℝ) : c =O[l] bill m c := by
  have e := bill_bound (m := fun _ => 1) h c
  rwa [bill_one] at e

theorem Few.bill_light (h : Few M m) (hp : p ≤ -1) :
    bill m (M.w p) =O[l] M.w light :=
  h.mul_w ((add_le_add (le_refl _) hp).trans (by norm_num [light]))

namespace Reach

theorem ports (h : Reach M q c p m src dst f)
    (hs : PortEq l src src') (hd : PortEq l dst dst') :
    Reach M q c p m src' dst' f :=
  ⟨h.pos, h.shadows.ports hs hd⟩

theorem replace (h : Reach M q c p m src dst f) (e : Near (M.w p) f g) :
    Reach M q c p m src dst g :=
  ⟨h.pos, h.shadows.replace (e.mono (bill_lower h.pos _))⟩

theorem count (h : Reach M q c p m src dst f) (e : m =ᶠ[l] m') :
    Reach M q c p m' src dst f := by
  refine ⟨(h.pos.and e).mono fun _ hi => hi.2 ▸ hi.1, ?_⟩
  refine (h.shadows.mono (bill_bound e.le _)).relax
    (Eventually.of_forall fun _ => le_rfl) ?_
  exact e.mono fun _ hi => by rw [bill, bill, hi]

theorem reindex (h : Reach M q c p m src dst f) (t : Tendsto ρ u l) :
    Reach (M.reindex t) (q ∘ ρ) (c ∘ ρ) p (m ∘ ρ) (src ∘ ρ) (dst ∘ ρ) (f.reidx t) :=
  ⟨t.eventually h.pos, h.shadows.reidx t⟩

theorem enter (h : Reach M q c p m mid dst f)
    (g : M.Gauge F) (e : Link src mid F) :
    Reach M q c p m src dst (f * F.val) := by
  have h' := ((e.tracks g q).shadows _).trans h.shadows
  rw [zero_add] at h'
  exact ⟨h.pos, h'⟩

theorem leave (h : Reach M q c p m src mid f)
    (g : M.Gauge F) (e : Link mid dst F) :
    Reach M q c p m src dst (F.val * f) := by
  have h' := h.shadows.trans ((e.tracks g q).shadows _)
  rw [add_zero] at h'
  exact ⟨h.pos, h'⟩

theorem trans (h : Reach M q c p m src mid f) (h' : Reach M q c p m' mid dst g) :
    Reach M q c p (m + m') src dst (g * f) := by
  have hl : m ≤ᶠ[l] m + m' := Eventually.of_forall fun _ => Nat.le_add_right ..
  have hr : m' ≤ᶠ[l] m + m' := Eventually.of_forall fun _ => Nat.le_add_left ..
  refine ⟨(h.pos.and hl).mono fun _ hi => hi.1.trans_le hi.2, ?_⟩
  rw [bill_add _ _ c]
  exact (h.shadows.mono (bill_bound hl _)).trans (h'.shadows.mono (bill_bound hr _))

private theorem of_product {w : ι → ℕ} (hm : ∀ᶠ i in l, 0 < m i)
    (hw : ∀ᶠ i in l, 0 < w i)
    (h : Shadows (M.bench q) (fun i => true && decide (0 < w i)) (bill w (bill m c))
      src dst (bill w (bill m (M.w p))) f) :
    Reach M q c p (w * m) src dst f := by
  refine ⟨(hw.and hm).mono fun _ hi => Nat.mul_pos hi.1 hi.2, ?_⟩
  rw [bill_mul, bill_mul]
  exact h.relax (hw.mono fun _ hi => by simp [hi])
    (Eventually.of_forall fun _ => le_rfl)

section
variable {w : ι → ℕ}
  (port : ∀ i, Fin (w i + 1) → D.NPhase → D.State)

private def Back (M : Model D l) (q c : ι → ℝ) (p : ℝ) (m : ι → ℕ)
    (step : Motion D (cols l w)) :=
  Reach (stretched M w) (q ∘ Sigma.fst) (c ∘ Sigma.fst) p (m ∘ Sigma.fst)
    (fun j => port j.1 j.2.succ) (fun j => port j.1 j.2.castSucc) step

variable (hp : p ≤ -1) (hm : ∀ᶠ i in l, 0 < m i) (hw : ∀ᶠ i in l, 0 < w i)
  (hf : Few M m)
include hp hm hw hf

private theorem batch {step : Motion D (cols l w)}
    (hs : Short w (M.w light) step)
    (h : Back port M q c p m step) :
    Reach M q c p (w * m) (fun i => port i (Fin.last _)) (fun i => port i 0)
      (vprod w step) :=
  of_product hm hw (Shadows.product hs (hf.bill_light hp) port h.shadows)

private theorem batch_rotated {step model : Motion D (cols l w)}
    (hs : Short w (M.w light) model)
    (h : Back port M q c p m step)
    (F : Frame D (cols l (fun i => w i + 1)))
    (e : Near (M.w p ∘ Sigma.fst)
      ((F⁻¹.val.cols fun _ => Fin.castSucc) * step * (F.val.cols fun _ => Fin.succ)) model) :
    Reach M q c p (w * m) (fun i => port i (Fin.last _)) (fun i => port i 0)
      ((F.val.pick fun _ => 0) * vprod w model * (F⁻¹.val.pick fun _ => Fin.last _)) :=
  of_product hm hw
    (Shadows.product_rotated (B := M.bench q) (a := fun _ => true) (c := bill m c)
      hs (hf.bill_light hp) port h.shadows _ _ F.val_inv
      (e.mono ((bill_lower hm _).comp_tendsto tendsto_widen_fst)))

end
end Reach

/-! ## Traversal in chronological indexing -/

variable {w : ι → ℕ}

/-- Time index in the traversal. -/
abbrev now (j : Col w) := j.2.rev.val

def Across (M : Model D l) (q c : ι → ℝ) (p : ℝ) (m : ι → ℕ)
    (port : ι → ℕ → D.NPhase → D.State) (step : Motion D (cols l w)) :=
  Reach (stretched M w) (q ∘ Sigma.fst) (c ∘ Sigma.fst) p (m ∘ Sigma.fst)
    (fun j => port j.1 (now j)) (fun j => port j.1 (now j + 1)) step

variable {port : ι → ℕ → D.NPhase → D.State} {step : Motion D (cols l w)}

private theorem Across.rev (h : Across M q c p m port step) :
    Reach.Back (fun i t => port i t.rev.val) M q c p m step := by
  simp only [Reach.Back, Fin.rev_succ, Fin.rev_castSucc]
  exact h

theorem Across.chain (h : Across M q c p m port step)
    (hp : p ≤ -1) (hm : ∀ᶠ i in l, 0 < m i) (hw : ∀ᶠ i in l, 0 < w i)
    (hf : Few M m) (hs : Short w (M.w light) step) :
    Reach M q c p (w * m) (fun i => port i 0) (fun i => port i (w i)) (vprod w step) := by
  have hh := Reach.batch _ hp hm hw hf hs h.rev
  simp only [Fin.rev_last, Fin.rev_zero] at hh
  exact hh

namespace Kit
variable (k : Kit D l)

private theorem pick_spin (x : Col w → Cmd D.d) (i : ∀ j, Fin (w j)) :
    ((k.wide w).spin x).val.pick i = (k.spin (fun j => x ⟨j, i j⟩)).val :=
  congrArg Units.val ((k.wide w).pull_spin x (tendsto_widen_pick i))

private theorem pick_spin_inv (x : Col w → Cmd D.d) (i : ∀ j, Fin (w j)) :
    ((k.wide w).spin x)⁻¹.val.pick i = (k.spin (fun j => x ⟨j, i j⟩))⁻¹.val :=
  congrArg (fun f => f⁻¹.val) ((k.wide w).pull_spin x (tendsto_widen_pick i))

private theorem cols_spin {w' : ι → ℕ} (x : Col w → Cmd D.d)
    (i : ∀ j, Fin (w' j) → Fin (w j)) :
    ((k.wide w).spin x).val.cols i =
      ((k.wide w').spin (fun j => x ⟨j.1, i j.1 j.2⟩)).val :=
  congrArg Units.val ((k.wide w).pull_spin x (tendsto_widen_cols i))

private theorem cols_spin_inv {w' : ι → ℕ} (x : Col w → Cmd D.d)
    (i : ∀ j, Fin (w' j) → Fin (w j)) :
    ((k.wide w).spin x)⁻¹.val.cols i =
      ((k.wide w').spin (fun j => x ⟨j.1, i j.1 j.2⟩))⁻¹.val :=
  congrArg (fun f => f⁻¹.val) ((k.wide w).pull_spin x (tendsto_widen_cols i))

variable (a : ι → Cmd D.d) (flip : ι → ℕ → Bool)
  {H : NHam D (cols l w)}

/-- Assemble consecutive ticks in a traversal. The prefix spin
rotates each transition to near-identity, so their product works
even for growing traversal length. -/
theorem traverse (B : BCH.Results) (r : k.Room d p)
    (hm : ∀ᶠ i in l, 0 < m i) (hw : ∀ᶠ i in l, 0 < w i)
    (hf : Few k.M m) (hf' : Few k.M w)
    (hl : Light (k.wide w).M H) (hd : Degree d H)
    (hf₀ : ∀ᶠ i in l, flip i 0 = false)
    (hf₁ : ∀ᶠ i in l, flip i (w i) = true)
    (h : Across k.M q c p m port
      (act (k.wide w).M (k.wide w).η
        (fun j => symbols.jump (a j.1) (flip j.1 (now j)) (flip j.1 (now j + 1))) H)) :
    Reach k.M q c p (w * m) (fun i => port i 0) (fun i => port i (w i))
      ((k.spin a).val * runFlows k.M
        ((k.wide w).turn (fun j => gate (a j.1) (flip j.1 (now j))) H)) := by
  let nw i := w i + 1
  let F := (k.wide nw).spin (fun j => gate (a j.1) (flip j.1 (now j)))
  let K := (k.wide w).turn (fun j => gate (a j.1) (flip j.1 (now j))) H
  have hk : Light (stretched k.M w) K := (k.wide w).weight_turn hl _
  have e₀ : (F⁻¹.val.pick fun _ => Fin.last _) = 1 := by
    refine (k.pick_spin_inv ..).trans ?_
    rw [spin_blank, inv_one]
    · rfl
    · exact hf₀.mono fun i hi => by
        change gate _ (flip _ (Fin.last _).rev.val) = _
        rw [Fin.rev_last, Fin.val_zero, hi]
        rfl
  have e₁ : (F.val.pick fun _ => 0) = (k.spin a).val := by
    refine (k.pick_spin ..).trans (congrArg Units.val (k.spin_congr ?_))
    exact hf₁.mono fun i hi => by
      change gate _ (flip _ (Fin.rev 0).val) = _
      rw [Fin.rev_zero, Fin.val_last, hi]
      rfl
  have hg := Reach.batch_rotated _ r.p_le hm hw hf (hk.short hf') h.rev F (by
    unfold F
    rw [k.cols_spin_inv (w' := w), k.cols_spin (w' := w)]
    simp only [now, Fin.rev_castSucc, Fin.rev_succ]
    exact (k.wide w).rotate B r
      ((k.wide w).jump (fun j => a j.1) (fun j => flip j.1 (now j))
        (fun j => flip j.1 (now j + 1))) hl hd)
  rw [e₁, e₀, mul_one] at hg
  simp only [Fin.rev_last, Fin.rev_zero] at hg
  exact hg

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
