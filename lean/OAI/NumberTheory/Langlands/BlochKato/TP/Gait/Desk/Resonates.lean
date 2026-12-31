module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Performs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Digit
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Calm
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Carrier

/-!
# Amplified digitization at each vertex

This proves `Performs`, moving analytic vertex inputs (in batches)
to degree-one cohomology. The passage to vectors runs componentwise:
e.g. the ice bounds split (by `decant_ice`) because we handle only standard finite
coefficient dimension. Compatibility with dosing is proved first
on sections, then passed through the codec by naturality; we use
this same naturality for batches supported in one row.

In the depth variable, compatibility of prefixing and digitization
uses the scalar law `slicer_digit`. Separately, spectator increases
are handled by the rise law. We work
with `part`, exposing coordinates while still in batches; `decant_row`
expresses compatibility with applying a fixed map on each coordinate.

We often unfold `Page`, `Mark`, `bill` alongside `emit` to keep defeq
tests cheap.

In particular, to trace the **digit kernel** step in the method:
`resonates` takes `B.Performing` (`OAI.NumberTheory.Langlands.BlochKato.TP.Digit`), among other
hypotheses.
At vertex x, swift depth k, apply it (`Ready.backdrop`). An input in room ice
is broken up into its J components (still batches) by `part`, and
ice membership is equivalent to componentwise ice membership at any given scale.
Read `emit` (in `Emit`) literally: digit on each component, then an
injective linear map (codec; bijection in `Ready.linear`). So `emit` vanishes
iff all those digit values vanish. By `Digital.ker`, used as a test on the full
room-ice domain, this is equivalent to the input being in ice at inverse pitch.
That is exactly how `LinearCode.vector` and `Ready.linear` give us `Performs.ker`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

section

variable (R : Type) [Ring R] {V W : Type}
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A linear presentation of W on a domain in V, with kernel cut out by Q. -/
private structure LinearCode (P Q : V → Prop) (f : V → W) : Prop where
  surj (w) : ∃ v, P v ∧ f v = w
  ker {v} : P v → (f v = 0 ↔ Q v)
  zero : f 0 = 0
  add {u v} : P u → P v → f (u + v) = f u + f v
  sub {u v} : P u → P v → f (u - v) = f u - f v
  smul (a : R) {v} : P v → f (a • v) = a • f v

variable {R} {V' W' J : Type}
  [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']

private lemma LinearCode.vector {P Q : V → Prop} {f : V → W}
    (h : LinearCode R P Q f)
    (e : V' ≃ₗ[R] (J → V)) {P' Q' : V' → Prop}
    (p : ∀ v, P' v ↔ ∀ j, P (e v j))
    (q : ∀ v, Q' v ↔ ∀ j, Q (e v j))
    (g : W →ₗ[R] W') (bg : Function.Bijective g) :
    LinearCode R P' Q' (fun v j => g (f (e v j))) where
  surj w := by
    choose a ha using fun j => bg.2 (w j)
    choose u hu hu' using fun j => h.surj (a j)
    obtain ⟨v, hv⟩ := e.surjective u
    refine ⟨v, (p v).mpr (by rwa [hv]), funext fun j => ?_⟩
    rw [hv, hu', ha]
  ker := by
    intro v hv
    rw [q, funext_iff]
    exact forall_congr' fun j => (map_eq_zero_iff g bg.1).trans (h.ker ((p v).mp hv j))
  zero := by funext; simp only [map_zero, Pi.zero_apply, h.zero]
  add := by
    intro u v hu hv
    funext j
    simp only [map_add, Pi.add_apply, h.add ((p u).mp hu j) ((p v).mp hv j)]
  sub := by
    intro u v hu hv
    funext j
    simp only [map_sub, Pi.sub_apply, h.sub ((p u).mp hu j) ((p v).mp hv j)]
  smul := by
    intro a v hv
    funext j
    simp only [map_smul, Pi.smul_apply, h.smul a ((p v).mp hv j)]

end

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

section

variable {E : Point} (U : Zoom E) (I : Batch) {J : Type} [Fintype J]
  {X Y : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]

private lemma decant_row (f : ∀ n, X n →ₗ[E.R] Y n) (v) (j : J) :
    U.decant I J Y (row U I (fun n => LinearMap.piMap fun _ => f n) v) j =
      row U I f (U.decant I J X v j) := by
  let map n := LinearMap.piMap fun _ : J => f n
  apply U.ext
  filter_upwards [U.rep_decant I J Y (row U I map v), rep_row U map v,
    rep_row U f (U.decant I J X v j), U.rep_decant I J X v] with ω h k e a
  funext i
  rw [e, a, h]
  exact congrFun (k i) j

private lemma sparse_summon (v) (j : J) :
    ∀ᶠ ω in U.env, ∀ i ≠ I.first _, U.rep (U.decant I J X (U.summon I v) j) ω i = 0 := by
  filter_upwards [U.rep_summon I v, U.rep_decant I J X (U.summon I v)] with ω h e i hi
  rw [e, h]
  beta_reduce
  rw [Pi.single_eq_of_ne hi]; rfl

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  {W : D.Swivel dye} {R : Rates K} {I : Batch} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
  {J : Type} [Fintype J]

section

private structure Ready : Prop where
  pl : d.Plays D S
  he : B.Endorsed T
  pe : B.Performing T U W R bat.a.toShines

variable {d B T U bat}
  {x y : ℕ} {m k : ℕ → ℕ} {e : Desk K} {r : HR}

local notation:max "rackIce " x:arg k:arg => Zoom.ice U (rack d B T I J x k)
local notation "play" => emit (J := J) d B T U W R I
local notation "solo" => Braid.digit B T U W R I

private abbrev line (d : Desk K) (x : ℕ) (k : ℕ → ℕ) :=
  fun n => d.page x (k n)

private abbrev part :
    d.Rack B T U I J x k ≃ₗ[U.target.R] (J → B.play T U I (line d x k)) :=
  U.decant I J _

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma ice_parts {v : d.Rack B T U I J x k} :
    v ∈ rackIce x k r ↔ ∀ j, part v j ∈ U.ice (B.troupe T I (line d x k)) r :=
  (U.decant_ice I J (fun n => B.cloud T (d.page x (k n))) _ _).symm

namespace Ready

variable (h : Ready d B T U bat)
include h

private lemma framed : d.Framed ((W.aura (T.zoom U)).dust I).X :=
  h.pl.toValid.framed_dust bat.a.toShines h.pl.b.symm I

private lemma backdrop (x : ℕ) (hk : swift k) :
    Braid.Backdrop T U W I (line d x k) (d.Pad x (d.stripe I k)) :=
  h.pl.toValid.tableau_Page I h.pl.b.symm x hk

/-! ### Linearity, kernel and surjectivity on room ice -/

private lemma linear (x) (hk : swift k) :
    LinearCode U.target.R (· ∈ rackIce x k room) (· ∈ rackIce x k pitch⁻¹) (play x k) := by
  have hv := h.pe (h.backdrop x hk)
  delta emit Page Mark bill
  exact LinearCode.vector ⟨hv.surj, hv.ker, hv.zero, hv.add, hv.sub, hv.smul⟩ part
    (fun _ => ice_parts) (fun _ => ice_parts) _ (h.framed.codec_bij x (d.neat_stripe I hk))

/-! ### Depth and spectator changes -/

local notation "down" => rackDown d B T U I J

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma part_down (v) (j) :
    part (down x m k v) j = d.rowSlicer B T U I x (fun n => d.run (m n)) (fun n => d.run (k n))
      (part v j) :=
  decant_row U I (fun n => d.snipper (B.cut T) x (m n) (k n)) v j

private lemma down_ice (hk : swift k) (hm : swift m) (le : m ≤ᶠ[uf.f] k)
    {u} (hu : u ∈ rackIce x k r) :
    down x m k u ∈ rackIce x m r := by
  have lt := ((d.cutout_stripe I hm).le (d.cutout_stripe I hk)).mp (d.stripe_le I hm hk le)
  refine ice_parts.mpr fun j => ?_
  rw [part_down]
  exact h.pl.toValid.slicer_ice h.pl.b.symm h.he W.P x (d.cutout_stripe I hm) lt (ice_parts.mp hu j)

private lemma down_play (hk : swift k) (hm : swift m) (le : m ≤ᶠ[uf.f] k)
    {u} (hu : u ∈ rackIce x k room) :
    play x m (down x m k u) = d.lower x k m (play x k u) := by
  rw [lower_eq (d.bill_anti I x hk hm le)]
  funext j
  delta emit Page Mark bill
  rw [part_down]
  exact (h.pl.toValid.slicer_digit h.pl.b.symm h.he h.pe x
    (d.cutout_stripe I hm) (d.cutout_stripe I hk) (d.stripe_le I hm hk le)
    (ice_parts.mp hu j)).symm

local notation "over" => rackTo d B T U I J

omit h [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma part_over (v) (j) :
    part (over e x k v) j = B.ascent T U I (line d x k) (line e x k) (part v j) :=
  decant_row U I (fun n => B.rise T (d.page x (k n)) (e.page x (k n))) v j

private lemma over_backdrop (s : d.Shared x e) (hk : swift k) :
    Braid.Backdrop T U W I (line e x k) (e.Pad x (e.stripe I k)) :=
  (s.valid h.pl.toValid).tableau_Page I (h.pl.b.symm.trans s.basis) x hk

private lemma over_ice (s : d.Shared x e) (hk : swift k)
    {u} (hu : u ∈ rackIce x k r) :
    over e x k u ∈ U.ice (e.rack B T I J x k) r := by
  refine ice_parts.mpr fun j => ?_
  rw [part_over]
  exact (h.pe (h.backdrop x hk)).rise_ice (h.over_backdrop s hk) (s.Page I k)
    (ice_parts.mp hu j)

private lemma over_play (s : d.Shared x e) (hk : swift k)
    {u} (hu : u ∈ rackIce x k room) :
    e.emit B T U W R I x k (over e x k u) = voiceUp (s.bill I k) (play x k u) := by
  funext j
  delta emit Page Mark bill
  rw [part_over,
    (h.pe (h.backdrop x hk)).rise (h.over_backdrop s hk) (s.Page I k) (ice_parts.mp hu j)]
  exact (s.codec_up_of_eq h.framed (d.neat_stripe I hk) (s.stripe I k) (s.bill I k)
    (s.Page I k) _).symm

/-! ### First-row dot and dosing -/

private lemma dot (hk : swift k) {v} (hv : U.summon I v ∈ rackIce x k room)
    (j) : play x k (U.summon I v) j ∈ bat.spin.dot ∅ _ 1 := by
  delta emit Page Mark bill
  refine single_dot bat.a.toShines bat.a.toAlloy (h.backdrop x hk) ?_ _ (fun p => ?_)
  · obtain ⟨w, hw, hw'⟩ := (h.pe (h.backdrop x hk)).sparse (ice_parts.mp hv j)
      (sparse_summon U I v j)
    exact ⟨w, hw, hw'.mono fun _ sparse i hi => congrArg Subtype.val (sparse i hi)⟩
  · refine (h.framed.codec_op h.framed p (d.neat_stripe I hk) _ _ ?_).symm
    exact (p.castZ_Wmap_val (add_zero _).le _).symm

private lemma digit_dose {t w} (tb : Braid.Backdrop T U W I t w)
    {v} (hv : v ∈ U.ice (B.troupe T I t) room)
    {a} (qa : QP a) {c : Aqp I} (eq : ∀ f : Selector I, f.eval c.val = a) :
    ((bat.a.coef I c).diag w).f (Wing.res _ ∅ _ (solo t w v)) =
      Wing.res _ ∅ _ (solo t w (U.dose (B.troupe T I t) a v)) := by
  have hu := uniform_action bat.a.toShines bat.a.toAlloy tb eq fun _ hz _ hp =>
    (h.pe tb).dose qa hz hv hp
  rw [hu]
  exact ((bat.a.coef I c).castZ_Wmap_val (add_zero _).le _).symm

private lemma codec_dose {u t} (hu : d.Neat u)
    (tb : Braid.Backdrop T U W I t (d.Pad x u))
    {v} (hv : v ∈ U.ice (B.troupe T I t) room)
    {a} (qa : QP a) {c : Aqp I} (eq : ∀ f : Selector I, f.eval c.val = a) :
    d.codec _ x u (solo t _ (U.dose (B.troupe T I t) a v)) =
      ((bat.a.coef I c).diag _).H 1 (d.codec _ x u (solo t _ v)) :=
  (h.framed.codec_op h.framed _ hu _ _ (h.digit_dose tb hv qa eq)).symm

private lemma play_dose (hk : swift k) {v} (hv : v ∈ rackIce x k room)
    {a} (qa : QP a) {c : Aqp I} (eq : ∀ f : Selector I, f.eval c.val = a) :
    play x k (U.dose (d.rack B T I J x k) a v) =
      fun j => ((bat.a.coef I c).diag _).H 1 (play x k v j) := by
  funext j
  have top : part (U.dose (d.rack B T I J x k) a v) j =
      U.dose (B.troupe T I (line d x k)) a (part v j) :=
    U.decant_dose I J (fun n => B.cloud T (d.page x (k n))) a (U.ice_tame _ _ hv) j
  delta emit Page Mark bill
  rw [top]
  exact h.codec_dose (d.neat_stripe I hk) (h.backdrop x hk) (ice_parts.mp hv j) qa eq

variable {p : ℕ} [Fact p.Prime] [DecidableEq J] {rot : Rotor K p J}

private lemma match_dose (sa : Sailing rot ℓ)
    (st : Station (W.aura (T.zoom U)).panel d (bat.fleet.roll rot) bat.spin)
    (ne : x ≠ y) {l} (dr : Drive l k)
    {u v} (hu : u ∈ rackIce x k room) (hv : v ∈ rackIce y (following l k) room)
    (hm : d.Match (bat.fleet.roll rot) x y l k (play x k u) (play y _ v))
    {a} (qa : QP a) :
    d.Match (bat.fleet.roll rot) x y l k
      (play x k (U.dose (d.rack B T I J x k) a u))
      (play y _ (U.dose (d.rack B T I J y (following l k)) a v)) := by
  let c : Aqp I := ⟨fun n _ => a.rep n, fun f => by rw [f.eval_repeat]; exact qa⟩
  have eq : ∀ f : Selector I, f.eval c.val = a := fun f => f.eval_repeat _
  rw [h.play_dose dr.swift hu qa eq, h.play_dose dr.following_swift hv qa eq]
  refine st.act ne dr hm _ ?_
  rw [h.pl.seats]
  exact bat.works.calm c sa.sound sa.lesser

end Ready
end

variable {p : ℕ} [Fact p.Prime] [DecidableEq J] (rot : Rotor K p J)

private lemma const_eval (c : ℝ) (f : Selector I) : f.eval (Aqp.const I c).val = uf.std c :=
  f.eval_uniform (fun _ => c)

/-- Vector vertex laws for amplified digitization. -/
public theorem resonates
    (sa : Sailing rot ℓ) (pl : d.Plays D S) (he : B.Endorsed T)
    (st : Station (W.aura (T.zoom U)).panel d (bat.fleet.roll rot) bat.spin)
    (pe : B.Performing T U W R bat.a.toShines) :
    d.Performs B T U bat rot :=
  have h : Ready d B T U bat := ⟨pl, he, pe⟩
  { surj := fun x _ hk => (h.linear x hk).surj
    ker := fun hk => (h.linear _ hk).ker
    zero := fun x _ hk => (h.linear x hk).zero
    add := fun hk => (h.linear _ hk).add
    sub := fun hk => (h.linear _ hk).sub
    smul := fun hk => (h.linear _ hk).smul
    rackDown_ice := fun hk hm le _ _ _ hu => h.down_ice hk hm le hu
    lower := h.down_play
    rackTo_ice := fun s _ hk _ _ _ hu => h.over_ice s hk hu
    to_emit := fun s _ hk => h.over_play s hk
    dot := h.dot
    digit_dose := h.digit_dose
    codec_dose := fun hu tb _ hv c => h.codec_dose hu tb hv (qp_std c) (const_eval c)
    emit_dose := fun hk _ hv c => congrFun (h.play_dose hk hv (qp_std c) (const_eval c))
    match_dose := fun ne _ _ dr => h.match_dose sa st ne dr }

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
