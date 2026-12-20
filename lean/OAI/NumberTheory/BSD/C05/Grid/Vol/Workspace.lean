module

public import OAI.NumberTheory.BSD.C05.Mark.Rich
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Light
public import OAI.NumberTheory.BSD.C05.Grid.Probe.Axes
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Trial
import OAI.NumberTheory.BSD.C05.Grid.Vol.Join
import OAI.NumberTheory.BSD.C05.Grid.Sect.Limit
import OAI.NumberTheory.BSD.C13.CashRat
import OAI.NumberTheory.BSD.C05.Grid.Pad.Join

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness Filter Topology

abbrev Deck (W : Type) := Fin 2 ⊕ W

abbrev dot (A : Type) : DPairing (Ax A) := DPairing.std A

abbrev panelDot : DPairing Panel := DPairing.std (Fin 2)

variable {A B T W : Type} [Finite A] [Finite B] [Finite T] [Finite W]

def slot (e : QIso (T ⊕ A) W) :
    DSplit (Ax (Deck T)) (Ax A) (Ax (Deck W)) :=
  frame (advance (Fin 2) e)

lemma slot_std (e : QIso (T ⊕ A) W) :
    (slot e).joinPair (dot (Deck T)) (dot A) = dot (Deck W) :=
  frame_std _

lemma slot_scale (e : QIso (T ⊕ A) W) : (slot e).scale = 1 :=
  frame_scale _

variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg}

namespace GD

variable [C.Full] [CanSplit] (X : GD M k (dot (Deck W)))

def panel (z : Spot (Ax W)) : GD M k panelDot :=
  X.atSpot (probe_std W) z

def line (z : Spot (Ax W)) : GD M k (dot Unit) :=
  (X.panel z).atSpot Probe.split_joinPair .base

def reading (x : ℚ) : ℝ :=
  (X.line .base).rel (thin x)

/-- Profile value with determinant included. -/
abbrev peak : ℚ → ℝ := raw X.reading

/-- Diagram frozen to active block. Choice of tail spot won't matter:
we read its volume from that of X by taking tail widths to infinity. -/
def active (e : QIso (T ⊕ A) W) : GD M k (dot A) :=
  X.atSpot (swapped (slot_std e)) .base

def profile : Profile W :=
  fun e => (X.active e).val

/-- Residual diagram after freezing at a spot on the active block.
Keeps panel; allows use with the conditioning constructions.
Freezing further down to the panel is the same as freezing directly
to the panel at an appropriate spot in the workspace. -/
def child (e : QIso (T ⊕ A) W) (z : Spot (Ax A)) : GD M k (dot (Deck T)) :=
  X.atSpot (slot_std e) z

lemma panel_test (z z' : Spot (Ax W)) (t : DTest Panel) (U) :
    t.vol (X.panel z).d U / (X.panel z).m =
    t.vol (X.panel z').d U / (X.panel z').m :=
  X.at_test (probe_std W) z z' t U

lemma panel_pos_iff [Light] (z : Spot (Ax W)) : 0 < (X.panel z).m ↔ 0 < X.m :=
  mul_pos_iff_of_pos_right (factor_pos (probe W) z)

variable [Light]

lemma active_pos (h : 0 < X.m) (e : QIso (T ⊕ A) W) : 0 < (X.active e).m :=
  X.at_pos _ _ h

lemma child_panel (e : QIso (T ⊕ A) W) (z : Spot (Ax A)) (u : Spot (Ax T)) :
    (X.child e z).panel u = X.panel (Spot.join (frame e) u z) :=
  ext ((probe_assoc e).freeze X.d u.pt u.w z.pt z.w)

private def aim (W : Type) [Finite W] := focus (Probe.split false) W

private lemma line_visible (z : Spot (Ax W)) :
    Visible X.rel (frame (aim W)) (X.line z).rel := by
  let u : Spot (Ax Unit) := .base
  have : X.line z = X.atSpot (frame_std (aim W)) (Spot.join (frame (.id (Unit ⊕ W))) u z) :=
    ext ((focus_assoc Probe.split Probe.split_dual).freeze X.d u.pt u.w z.pt z.w)
  rw [this]
  exact X.visible _ _

private lemma visible_eq_line (e : QIso (Unit ⊕ A) (Deck W)) {g}
    (vis : Visible X.rel (frame e) g) (z : Spot (Ax W)) {U} (h : DWidth.PD U) :
    g U = (X.line z).rel U :=
  vis.one (X.line_visible z) (fun f => ⟨_,X.visible (frame_std f) .base⟩) h

lemma reading_eq (z : Spot (Ax W)) {x : ℚ} (h : 0 < x) :
    X.reading x = (X.line z).rel (thin x) :=
  X.visible_eq_line _ (X.line_visible _) z (pd_thin.mpr h)

private lemma line_lift (z : Spot (Ax W)) (e : QIso Unit Unit)
    {U} (h : DWidth.PD U) :
    (X.line z).rel (U.lift (pair e).toEmb) = (X.line z).rel U := by
  have vis := X.visible (frame_std ((aim W).comp (e.block (.id _)))) .base
  apply Eq.trans _ (X.visible_eq_line _ vis z h)
  apply (X.line_visible z).pre (pair e) _ h
  convert vis using 1
  rw [frame_comp_block, pair_id]

lemma reading_fourth (z : Spot (Ax W)) {q : ℚ} (h : 0 < q) :
    X.reading (q^4) = (X.line z).rel ((q:ℝ)^2 • 1) := by
  obtain ⟨e,he⟩ := thin_fourth h.ne'
  have hq := pow_pos h 4
  rw [← he, line_lift _ _ _ (pd_thin.mpr hq), reading_eq _ z hq]

lemma reading_one (z : Spot (Ax W)) : X.reading 1 = (X.line z).rel 1 := by
  rw [X.reading_eq z one_pos, thin_one]

lemma reading_nn {x} (h : 0 < x) : 0 ≤ X.reading x :=
  (X.line _).rel_nn (pd_thin.mpr h)

lemma reading_le {x} (h : 0 < x) : X.reading x ≤ 1 :=
  (X.line _).rel_le (pd_thin.mpr h)

lemma reading_mono {x y} (h : 0 < x) (hle : x ≤ y) : X.reading x ≤ X.reading y :=
  (X.line _).rel_mono (pd_thin.mpr h) (thin_mono hle)

lemma peak_val {x} (h : 0 < x) : X.peak x = (X.line .base).val (thin x) := by
  rw [val_pd _ (pd_thin.mpr h), det_thin, mul_comm]
  rfl

open scoped BSD.CashRat

lemma peak_bound {x} (h : 0 < x) : |X.peak x| ≤ x := by
  cash only [h,X.reading_nn h,X.reading_le h] unfold [peak,raw]

lemma peak_convex (hr : M.Rich) {x δ : ℚ} (hd : 0 < δ) (h : 2*δ < x) :
    0 ≤ X.peak x - 2 * X.peak (x-δ) + X.peak (x-2*δ) := by
  rw [X.peak_val (by cash only [hd,h]), X.peak_val (by cash only [hd,h]),
    X.peak_val (sub_pos.mpr h)]
  let L := X.line .base
  have cv := thin_convex hr L.good.pencil.sections ⟨⊥,trivial⟩ x hd
  have hv : 2 * L.val (thin (x-δ)) ≤ L.val (thin (x-2*δ)) + L.val (thin x) := by
    unfold val
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right cv L.m_nn
  cash only [hv]

/-!
## Active profile
-/

omit [CanSplit] [Light] in
private lemma slot_swap (e : QIso (T ⊕ A) W) :
    (slot e).swap = frame ((advance (Fin 2) e).comp (.reindex (.sumComm ..))) := by
  apply dpair_ext
  · rfl
  · rw [frame_true, QIso.comp_dual, QIso.reindex_dual]
    rfl

lemma profile_pair (e : QIso (T ⊕ Unit) W) {x} (hx : 0 < x) :
    X.profile e (thin x) = X.peak x := by
  have h := pd_thin.mpr hx
  have vis : Visible X.rel (slot e).swap (X.active e).rel :=
    X.visible (swapped (slot_std e)) _
  rw [slot_swap] at vis
  rw [X.peak_val hx, profile, val_pd _ h, val_pd _ h, X.visible_eq_line _ vis .base h]

lemma profile_tail (m : ℝ) (e : QIso (T ⊕ A) W) {V} (h : DWidth.PD V) :
    Tendsto (fun U => X.d.vol ⊥ ((slot e).joinWidth U V) / (m * U.det))
      (ceiling _) (𝓝 (X.m / m * X.profile e V)) := by
  simpa only [DIso.swap_joinWidth,profile,active] using X.tail m
    (((slot e).swap_scale).trans (slot_scale e))
    (X.visible (swapped (slot_std e)) .base) h

lemma profile_tail_self (hx : 0 < X.m) (e : QIso (T ⊕ A) W) {V} (h : DWidth.PD V) :
    Tendsto (fun U => X.d.vol ⊥ ((slot e).joinWidth U V) / (X.m * U.det))
      (ceiling _) (𝓝 (X.profile e V)) := by
  simpa [hx.ne'] using X.profile_tail X.m e h

lemma profile_basis (hx : 0 < X.m) (e : QIso (T ⊕ A) W) (f : QIso B A)
    {V} (h : DWidth.PD V) :
    X.profile e (V.lift (pair f).toEmb) =
      X.profile (e.comp ((QIso.id T).block f)) V := by
  apply tendsto_nhds_unique (X.profile_tail_self hx e (h.lift (pair f)))
  refine (X.profile_tail_self hx _ h).congr' (Eventually.of_forall fun U => ?_)
  dsimp only [slot]
  rw [advance_basis, width_preblock, DIso.id_toEmb,DWidth.lift_id]

lemma active_mass (hx : 0 < X.m) (e : QIso (T ⊕ A) W) {V} (h : DWidth.PD V) :
    X.d.frozen (slot e).swap V * V.delta = X.m * X.profile e V :=
  X.frozen_delta (swapped (slot_std e)) .base hx h

/-!
## Mixing inequalities in the workspace
-/

variable {X}
variable {e : QIso (T ⊕ A) W} {z : Spot (Ax A)}
variable {L R : GD M k (dot (Deck T))} {c : ℝ}

lemma Mix.panel (h : Mix c (X.child e z) L R) :
    ∃ u, Mix c (X.panel u) (L.panel .base) (R.panel .base) := by
  refine ⟨Spot.join (frame e) .base z,?_⟩
  rw [← child_panel]
  exact h.atSpot (probe_std _) .base

lemma Mix.reading (h : Mix c (X.child e z) L R) {x} (hx : 0 < x) :
    X.reading x ≤ c * L.reading x + (1-c) * R.reading x := by
  obtain ⟨u,hm⟩ := h.panel
  rw [X.reading_eq u hx]
  exact (hm.atSpot Probe.split_joinPair .base).rel (pd_thin.mpr hx)

end GD

lemma exists_slot (h : Nat.card A ≤ Nat.card W) :
    ∃ (T : Type) (_ : Finite T), Nonempty (QIso (T ⊕ A) W) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
  cases nonempty_fintype W
  cases nonempty_fintype A
  simp only [Nat.card_eq_fintype_card] at hn
  exact ⟨Fin n, inferInstance, ⟨.reindex (Fintype.equivOfCardEq (by simp [hn,add_comm]))⟩⟩

variable [C.Tensor] {b : Type} [Fintype b]

/-- Feasible diagrams admit the fixed padding. -/
def GD.Feasible (X : GD M k (dot A)) (Y : Pad b C) : Prop :=
  ∃ D : GFam M A A Y, D.Good k X.m (dot A) ∧ D.tier .lo = X.d

end OAI.NumberTheory.BSD.C05.Vol

/-!
## Trials from good families
-/

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness ShaFiniteness.Stage

variable {M : MarkAlg} {C : Stage} [C.Tensor] [C.TensorVol]
variable {b : Type} [Fintype b] {Y : Pad b C}

private lemma value_plus (hok : Y.OK) (D : EFam M b b Y) (m : ℝ) (e : Edge)
    (cap : (⊥ : Face (e.layer.axes b) ℝ).cap 1 = 1) (U : DWidth (e.src.axes b b b)) :
    value D m e.dst ((e.pad b b b).iso.joinWidth U 1) = value D m e.src U := by
  have hw : PadEdge.asWidth (α := e.layer.axes b) 1 = 1 :=
    dpair_ext rfl (by exact Subsingleton.elim _ _)
  let v := (e.pad b b b).iso.joinWidth U 1
  let f := D.pads.split e (x := ⟨⟨⊥,rfl⟩, U⟩) (y := ⟨⊥, 1⟩) (z := ⟨⟨⊥,rfl⟩, v⟩)
    ⟨(e.pad b b b).joinFace_bot.symm, congrArg ((e.pad b b b).iso.joinWidth U) hw.symm⟩
  unfold value
  congr 1
  exact f.vol_eq.trans ((TensorVol.vol_tens _ _).trans (by
    change _ * (Y.cell e.layer ⊥ 1).vol = _
    rw [hok.vol, cap, mul_one]
    rfl))

private lemma plus_mid : stdPlus b b = (Edge.loMid.pad b b b).iso :=
  dpair_ext rfl rfl

private lemma plus_hi : stdPlus b (b ⊕ b) = (Edge.loHi.pad b b b).iso :=
  dpair_ext rfl rfl

private lemma matches_of_visible {J : Type} [Finite J] {v : DWidth (Ax b) → ℝ}
    {w F : DWidth (Big b J) → ℝ}
    (fac : ∀ W, DWidth.PD W → w W = F W * W.delta)
    (hc : ∀ W, DWidth.PD W → ContinuousAt F W)
    (vis : ∀ t : DSplit (Ax b) (Extra J) (Big b J),
      t.left = (stdPlus b J).left → ∃ f, Visible F t f)
    (onSplit : ∀ U, w ((stdPlus b J).joinWidth U 1) = v U) :
    Matches J v w := by
  intro W h
  have hp : DWidth.PD (1 : DWidth (Extra J)) := fun _ => Herm.pd_one
  have sc : (stdPlus b J).scale = 1 := by simp [stdPlus, DIso.scale]
  have one : (1 : DWidth (Extra J)).delta = 1 := by simp [DWidth.delta,Herm.delta_one]
  rw [fac _ h, pad_schur vis h (hc _ h) hp, schur_delta, ← onSplit,
    fac _ ((stdPlus b J).pd_joinWidth.mpr ⟨schur_pd h,hp⟩), DIso.delta_joinWidth,
    sc, one, mul_one, one_mul, mul_assoc]

variable [C.Full] [Light] [CanSplit]

omit [C.Tensor] [C.TensorVol] in
private lemma matches_of_pad {J : Type} [Finite J] {v : DWidth (Ax b) → ℝ}
    {p : DPairing (Big b J)} {k : C.Scalars Kalg} (X : GD M k p)
    (hp : p = DPairing.lift (dot b) (stdPlus b J).left)
    (onSplit : ∀ U, X.val ((stdPlus b J).joinWidth U 1) = v U) :
    Matches J v X.val := by
  refine matches_of_visible ?_ (fun _ => X.rel_cont) ?_ onSplit
  · intro W h
    rw [h.delta]
    exact X.val_pd h
  · intro t ht
    have hs : t.joinPair (dot b) 0 = p := by rw [DIso.joinPair, DPairing.lift_zero,add_zero, ht, hp]
    exact ⟨_,X.visible hs .base⟩

variable [C.TensorFlat] {k : C.KLin Kalg}

namespace GD.Feasible

variable {q : ℚ} {ε : ℝ} {S : Finset ℚ} {η : ℝ}

lemma to_trial (hok : Y.OK)
    {X : GD M k.toScalars (dot b)} (hx : X.Feasible Y) (hm : 0 < X.m)
    {h : ℚ → ℝ} (step : Step h q ε S η)
    (vol : ∀ (e : QIso b b) (v : b → ℚ), (∀ i, v i ∈ S) →
      |X.val ((diag v).lift (pair e).toEmb) - ∏ i, raw h (v i)| ≤
        Nat.card b * η * (diag v).det) :
    Nonempty (Trial M k.toScalars Y q ε S η) := by
  obtain ⟨D,hd,hdlo⟩ := hx
  obtain ⟨B,hreg,hv⟩ := CanSplit.bare k hok hd
  let G (t) : GD M k.toScalars _ := ⟨_,_,hd t⟩
  have eq (t) : value B X.m t = (G t).val :=
    funext fun W => congrArg (· / X.m) (hv t W)
  have lo : value B X.m .lo = X.val := funext fun W => by
    rw [value,hv,hdlo]
    rfl
  refine ⟨⟨h,step,B,hreg,X.m,hm,?_,?_,?_,?_,?_⟩⟩
  · intro t W h
    rw [eq]
    exact (G t).val_nonPD h
  · intro U V _ h
    rw [lo]
    exact X.val_mono h
  · rw [eq .mid]
    apply matches_of_pad (G .mid)
    · rw [DPairing.pad_eq_lift]
      congr 1
      rw [plus_mid, PadEdge.iso_left]
      exact dpair_ext rfl rfl
    · rw [← eq, plus_mid]
      exact value_plus hok B X.m .loMid Light.cap_one
  · rw [eq .hi]
    apply matches_of_pad (G .hi)
    · rw [DPairing.pad_eq_lift]
      congr 1
      rw [plus_hi, PadEdge.iso_left]
      exact dpair_ext rfl rfl
    · rw [← eq, plus_hi]
      exact value_plus hok B X.m .loHi Light.cap_one
  · rw [lo]
    exact vol

variable {W A T : Type} [Finite W] [Finite A] [Finite T]
variable {X : GD M k.toScalars (dot (Deck W))}

omit [Light] in
lemma active (hx : X.Feasible Y) (e : QIso (T ⊕ A) W) : (X.active e).Feasible Y := by
  obtain ⟨D,hd,he⟩ := hx
  let z : Spot (Ax (Deck T)) := .base
  have hd : D.Good k.toScalars X.m ((slot e).swap.joinPair (dot A) (dot (Deck T))) :=
    by rw [swapped (slot_std e)]; exact hd
  obtain ⟨B,hb,hlo⟩ := (CanSplit.family k _ hd z.pt z.w).freeze
  rw [he] at hlo
  exact ⟨B,hb,hlo⟩

lemma trial (hok : Y.OK) (hx : X.Feasible Y) (hm : 0 < X.m)
    {cost : ℕ} (hc : Nat.card b ≤ cost) (hw : Nat.card b ≤ Nat.card W)
    (hs : ∀ x ∈ S, 0 < x)
    (step : Step X.reading q ε S η)
    (peels : Peels cost S η X.profile X.peak) :
    Nonempty (Trial M k.toScalars Y q ε S η) := by
  obtain ⟨_,_,⟨e⟩⟩ := exists_slot hw
  refine to_trial hok (hx.active e) (X.active_pos hm e) step ?_
  intro f v hv
  have pd : (diag v).PD := pd_diag.mpr fun i => hs _ (hv i)
  change |X.profile e _ - _| ≤ _
  rw [X.profile_basis hm _ _ pd]
  exact peels.prod hc _ v hv

end GD.Feasible

end OAI.NumberTheory.BSD.C05.Vol

/-!
## Conditioning estimates

Workspace model satisfying a stability condition. Slot with axes
tail + active (active block within loss budget).
Forgetting padding at this level, the diagram `X.child` on
the tail is just freezing at a chosen point in the active block.
By `CanSplit`, we can also condition on sections there, getting a
feasible subdiagram of the child with feasible quotient. Or,
we can condition on the pencil image.

Focus on a pair *still in the tail*, taking the spectator widths large.
By the stability hypothesis, the profile on this pair
after conditioning must agree approximately with the profile
of X (weighing by the fraction conditioned). We apply this
estimate both for the product formula and to the cut comparison
for conditioning on the pencil image.
-/

namespace OAI.NumberTheory.BSD.C05.Vol

open ShaFiniteness Filter Topology
open scoped BSD.CashRat

variable {M : MarkAlg} {C : Stage}

private def ramp {a b c : Bool → Type}
    [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Finite (c i)]
    {d : GDiag M c C} {s : DSplit a b c}
    (x : Nib M (b true)) {V}
    {H : ∀ U, (d.sect ⊥ (s.joinWidth U V)).Cut}
    (h : d.Saturated s (x.label false) (x.label true) V H) :
    Ramp d.sections ⟨⊥,trivial⟩ s x V where
  cut := H
  le U := by
    rw [Nib.spread, Nib.op, Nib.op, Nib.label_lift,Nib.label_lift]
    exact h.ranges U
  detects y U U' he := by
    rw [Nib.Detects]
    simp only [Nib.op,Nib.label_lift]
    intro a
    exact h.reflect y.pencil (by rwa [Nib.deg_label]) (by rwa [Nib.deg_label])

variable [CanSplit] [C.Full] [C.Tensor] {k : C.KLin Kalg}
variable {b : Type} [Fintype b] {W : Type} [Finite W]

/-- Feasible diagram with profile stability in workspace and fixed finite tests. -/
structure Ready (X : GD M k.toScalars (dot (Deck W))) (Y : Pad b C)
    (cost : ℕ) (S : Finset ℚ) (η : ℝ) : Prop where
  pos : 0 < X.m
  feasible : X.Feasible Y
  ok : Y.OK
  samples (y) : y ∈ S → 0 < y
  stable {T A : Type} [Finite T] [Finite A] {e : QIso (T ⊕ A) W}
    {z : Spot (Ax A)} (hc : Nat.card A ≤ cost)
    {L R : GD M k.toScalars (dot (Deck T))} {c}
    (hl : L.Feasible Y) (hr : R.Feasible Y)
    (hmix : GD.Mix c (X.child e z) L R) :
    ∀ y ∈ S, |c * (L.reading y - X.reading y)| ≤ η

namespace Ready

variable {T A B : Type} [Finite T] [Finite A] [Finite B]
variable {Y : Pad b C}
variable {cost : ℕ} {S : Finset ℚ} {η : ℝ}
variable {X : GD M k.toScalars (dot (Deck W))}
variable (h : Ready X Y cost S η)

variable [Light]

include h in
/-- Error controlled by stability as we send spectator widths to infinity. -/
private lemma estimate
    (e : QIso (B ⊕ A) W) (z : Spot (Ax A)) (hc : Nat.card A ≤ cost)
    (d : Family.Daughters Y k.toScalars (X.child e z).d (X.child e z).m (dot (Deck B)))
    {p : ℝ} (hm : d.subMass = X.m * p)
    (f : QIso (T ⊕ Unit) B) (y) (hy : y ∈ S) :
    Estimate X.m (fun U => (d.sub.tier .lo).vol ⊥ ((slot f).joinWidth U (thin y)))
      (p * X.peak y) (z.f.b * y * η) := by
  let L : GD M k.toScalars _ := ⟨_,_,d.good_sub.lo⟩
  let R : GD M k.toScalars _ := ⟨_,_,d.good_quotient.lo⟩
  let c := p / z.f.b
  have hb := Light.b_pos z.pt
  have hc_eq : c * z.f.b = p := div_mul_cancel₀ _ hb.ne'
  have mx : GD.Mix c (X.child e z) L R := by
    have he : d.subMass = c * (X.child e z).m := by
      rw [hm, GD.child, GD.at_m, DIso.factor, slot_scale, one_mul, mul_left_comm c, hc_eq]
    exact ⟨X.at_pos _ _ h.pos,he,
      show (X.child e z).m - d.subMass = (1-c) * (X.child e z).m by rw [he, sub_mul, one_mul],
      d.i,d.π,d.short.lexact⟩
  have hj := h.stable hc ⟨d.sub,d.good_sub,rfl⟩ ⟨d.quotient,d.good_quotient,rfl⟩ mx y hy
  have hy' := h.samples y hy
  refine ⟨_,L.profile_tail X.m f (pd_thin.mpr hy'),?_⟩
  have hratio : L.m / X.m = p := by
    rw [show L.m = _ from hm, mul_div_cancel_left₀ _ h.pos.ne']
  rw [hratio, L.profile_pair f hy', ← hc_eq]
  cash -zeta only [hb,hj,hy'] unfold [GD.peak, raw]

variable [C.TensorFlat] [C.TensorVol]

include h

omit [Light] in
private lemma cond (e : QIso (B ⊕ A) W) {p : DFace (Ax A)} (hp : p.Point) (V) :
    ∃ D : GFam M (Deck W) (Deck W) Y, D.tier .lo = X.d ∧
      D.Condition k.toScalars X.m (slot e) (dot (Deck B)) hp V := by
  obtain ⟨D,hd,he⟩ := h.feasible
  exact ⟨D,he,CanSplit.family k _ (Q := dot A) (by rw [slot_std]; exact hd) hp V⟩

private lemma roomVol
    (e : QIso (B ⊕ A) W) (hc : Nat.card A ≤ cost) (f : QIso (T ⊕ Unit) B)
    (v : A → ℚ) (hv : ∀ i, 0 < v i) (y) (hy : y ∈ S) :
    Estimate X.m
      (fun U => X.d.vol ⊥ ((slot e).joinWidth ((slot f).joinWidth U (thin y)) (diag v)))
      (X.profile e (diag v) * X.peak y)
      ((diag v).det * y * η) := by
  obtain ⟨p,hp,hcost,hb⟩ := Light.point hv
  obtain ⟨D,he,hd⟩ := h.cond e hp (diag v)
  have hex := hd.sections h.ok hcost
  rw [he] at hex
  obtain ⟨d,hm,hvol⟩ := hex
  have pd := pd_diag.mpr hv
  conv at hm => rhs; rw [DIso.factor, slot_scale, one_mul, hb, ← pd.delta, X.active_mass h.pos _ pd]
  rw [← hb]
  simp only [← hvol]
  exact h.estimate e ⟨p,hp,diag v⟩ hc d hm f y hy

private lemma peels : Peels cost S η X.profile X.peak where
  bound _ hy := X.peak_bound (h.samples _ hy)
  base {A _} _ _ hA e := by
    have : ∀ i, IsEmpty (Ax A i) := fun i => by cases i <;> exact hA
    exact (X.active e).val_empty (X.active_pos h.pos e)
  step {A T B} _ _ _ e g hc y hy v hv := by
    let f : QIso (T ⊕ Unit) (T ⊕ Unit) := .id _
    have hy' := h.samples y hy
    have hv' := fun i => h.samples (v i) (hv i)
    have he := h.roomVol (graft e g) hc f v hv' y hy
    have a : Assoc (slot f) (slot (graft e g)) (frame g) (slot e) := advance_assoc e g
    simp only [a.width] at he
    exact he.bound (X.profile_tail_self h.pos e ((frame g).pd_joinWidth.mpr
      ⟨pd_thin.mpr hy',pd_diag.mpr hv'⟩))

omit [C.TensorFlat] [C.TensorVol] in
private lemma frozen_pair (e : QIso (B ⊕ Unit) W) {x} (hx : 0 < x) :
    X.d.frozen (slot e).swap (thin x) * (thin x).delta = X.m * X.peak x := by
  rw [X.active_mass h.pos _ (pd_thin.mpr hx), X.profile_pair e hx]

private lemma turnData (hc : Nat.card Unit ≤ cost)
    (f : QIso (T ⊕ Unit) B) (e : QIso (B ⊕ Unit) W) :
    TurnData X.d.sections ⟨⊥,trivial⟩ X.m X.peak S η (slot f) (slot e) where
  volume {x y} hx _ hy := by
    rw [← X.profile_pair e hx, ← det_thin]
    exact h.roomVol e hc f (fun _ => x) (fun _ => hx) y hy
  pencil {δ x y} a ha hd hx _ hy := by
    have hx0 : 0 < x := by cash only [hd,hx]
    obtain ⟨p,hp,hcost,hb⟩ := Light.point (fun _ : Unit => hx0)
    obtain ⟨D,he,hcnd⟩ := h.cond e hp (thin x)
    have hex := hcnd.pencil h.ok hcost a.pencil (by rw [Nib.deg_label,Nib.deg_label])
      (V₁ := thin (x-δ)) (V₂ := thin (x-2*δ))
      (by rw [Nib.deg_label, Nib.thin_step ha]) (by rw [Nib.deg_label,Nib.thin_step' ha])
    rw [he] at hex
    obtain ⟨d,hm,H,hs,hv⟩ := hex
    have hm' : d.subMass = X.m * pencilPart X.peak x δ := by
      rw [hm, h.frozen_pair _ (by cash only [hd,hx]), h.frozen_pair _ (sub_pos.mpr hx),
        slot_scale, mul_one, pencilPart, mul_sub, mul_left_comm (2:ℝ)]
    refine ⟨ramp (s := slot e) a hs,?_⟩
    have hz : p.b = x := hb.trans (det_thin _)
    change Estimate _ (fun U => HeckeWeil.AR.len (H ((slot f).joinWidth U (thin y)))) _ _
    rw [← hz]
    simp only [hv]
    exact h.estimate e ⟨p,hp,thin x⟩ hc d hm' f y hy

variable {q : ℚ} {ε : ℝ}

private lemma step (rich : M.Rich) (hη : 0 ≤ η)
    (hc : 1 ≤ cost) (hw : 2 ≤ Nat.card W)
    (gap : ε ≤ X.reading q - X.reading 1) : Step X.reading q ε S η where
  nn := X.reading_nn
  le_one := X.reading_le
  mono := X.reading_mono
  gap := gap
  convex := X.peak_convex rich
  rot hd hs hsS hyS := by
    have hc : Nat.card Unit ≤ cost := by simpa
    have hw : Nat.card Two ≤ Nat.card W := by simpa [Two, Nat.card_sum]
    obtain ⟨T,_,⟨e⟩⟩ := exists_slot hw
    let f : QIso (T ⊕ Unit) (T ⊕ Unit) := .id _
    have a (g : QIso Two Two) :
        Assoc (slot f) (slot (graft e g)) (frame g) (slot e) := advance_assoc e g
    exact turn_bound X.good.rels.sections X.good.pencil.sections h.pos hη rich
      (a _) (a _) (h.turnData hc _ _) (h.turnData hc _ _) hd hs hsS hyS

lemma trial (rich : M.Rich) (hη : 0 ≤ η)
    (hc : max (Nat.card b) 1 ≤ cost) (hw : max (Nat.card b) 2 ≤ Nat.card W)
    (gap : ε ≤ X.reading q - X.reading 1) :
    Nonempty (Trial M k.toScalars Y q ε S η) := by
  obtain ⟨hc',hc''⟩ := max_le_iff.mp hc
  obtain ⟨hw',hw''⟩ := max_le_iff.mp hw
  exact h.feasible.trial h.ok h.pos hc' hw' h.samples (h.step rich hη hc'' hw'' gap) h.peels

end Ready
end OAI.NumberTheory.BSD.C05.Vol
