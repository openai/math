module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.LightVoltage

/-!
# Balanced perturbation (emission)

For the mode solver at emission stations (ADS demit), the perturbation
is small **in square energy** at balanced scale. We use two forms:

* Direct inversion if there is a gap off at most one voice.
* Inversion modulo a lower band if there is a gap off the lower band.
  This lets us vary the gap with oscillator height.

Then we give emission inversion at original scale and calibrate
the impedance of a ground tone, using parity at zero transverse
frequency and analytic variation in that frequency. See `Lamp.laws`
for the emission conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]

variable [EnergyTheory]
open Emission

variable {p : Plane} {w P R g e : ℝ} {l : Label} {G : Rest}
variable {f u v Y : MF}

theorem Span.tile_L (h : Span p w P R l) (hu : Tile P R l u)
    (k : G.Coat 0 w) : Tile P R l (G.L u) :=
  ⟨(k.mono le_rfl h.geometry).fieldCloth.window_L hu.w
    (h.low.mono (by karith [h.nonneg])), k.toValid.field.sym_L hu.reg hu.sym⟩

theorem Span.feed (h : Span p w P R l) (k : G.Coat 0 w) (hu : Tile P R l u) :
    Tile P R l (diff p.rest G u) :=
  (h.tile_L hu k).sub (h.tile_L hu (h.plane.fieldTape.coat 0))

theorem diff_sub {H : Rest} (hG : G.Valid) (hH : H.Valid)
    (hu : Reg u) (hv : Reg v) : diff G H (u-v) = diff G H u - diff G H v := by
  rw [diff,hG.field.L_sub hu hv,hH.field.L_sub hu hv,diff,diff]
  exact sub_sub_sub_comm ..

/-- Perturbation hypotheses at balanced scale, with e the gain of the
coefficient correction, g a cost of spectral separation. The window
only sees bounded normal coordinate at this scale. The decisive
inequality pays for differentiated input and energy inversion. -/
structure Detuned (p : Plane) (G : Rest) (w P R : ℝ) (l : Label)
    (g e : ℝ) : Prop extends Balanced w P R l, G.Coat 0 w where
  plane : p.Valid w
  base (X : K4) : Price 0 (X 2) →
    Price 0 (G.base X) ∧ Price 0 (p.rest.base X) ∧ Price e (G.base X - p.rest.base X)
  nonneg_g : 0 ≤ g
  step : 0 < e - R - g

namespace Detuned

variable (h : Detuned p G w P R l g e)
include h

theorem R_nonneg : 0 ≤ R := h.nonneg.trans h.radial

theorem span : Span p w P R l :=
  ⟨h.toFitsWindow, h.plane, h.scale.price, h.scale.low.mono (neg_nonpos.mpr h.R_nonneg)⟩

theorem oracle : InBalance p w P R l :=
  (LightTheory.plane h.plane).balance h.toBalanced

theorem feed (hu : Tile P R l u) : Tile P R l (diff p.rest G u) :=
  h.span.feed h.toCoat hu

theorem of_price (hu : Tile P R l u) {r} : Price r u → Energies r u :=
  h.power.of_priceM hu.w

theorem to_price (hu : Tile P R l u) {r} : Energies r u → Price (r-2*R) u :=
  h.power.priceM h.oracle hu.w

theorem improves (hu : Tile P R l u) {r} :
    Energies r u → Energies (r-2*R+e) (diff p.rest G u) :=
  h.power.sub_L h.toValid h.span.valid h.base hu.w

theorem feed_price (hu : Tile P R l u) {r} (pu : Price r u) :
    Price (r-4*R+e) (diff p.rest G u) :=
  (h.to_price (h.feed hu) (h.improves hu (h.of_price hu pu))).mono (by karith)

theorem price_L (hu : Tile P R l u) {r} (pu : Price r u) :
    Price (r-4*R) (G.L u) :=
  (h.to_price (h.span.tile_L hu h.toCoat)
    (h.power.L h.toValid (fun _ hp => (h.base _ hp).1) hu.w (h.of_price hu pu))).mono
      (by karith)

/-! ## Gapped perturbation -/

theorem reverb (gp : Gapped p P R l Y g) :
    Reverb p.rest P R l Y (g+4*R) (diff p.rest G) Energies (2*R) (e-R-g) where
  toPass := gp.pass
  valid := h.span.valid
  charge := h.charge
  nonneg := by karith [h.R_nonneg]
  pos := h.step
  of_price hu := h.of_price hu
  to_price hu := h.to_price hu
  zero := by rw [diff, h.toValid.field.L_zero, h.span.valid.field.L_zero, sub_self]
  feeds := h.feed
  improves hu hv _ pu := by
    rw [← diff_sub h.span.valid h.toValid hu.reg hv.reg]
    have k := h.feed (hu.sub hv)
    have d := h.improves (hu.sub hv) pu
    exact ⟨(gp.gain k.w k.sym d).mono (by karith),
      (gp.second k.w k.sym d).mono (by karith [h.R_nonneg,h.nonneg_g])⟩

theorem route (gp : Gapped p P R l Y g) : Route G P R l Y (g+6*R) :=
  ((h.reverb gp).route h.toValid).mono (by karith)

end Detuned

/-! ## Gapped modulo low -/

structure LowGap (p : Plane) (l : Label) (w P S g : ℝ) : Prop where
  small : S ≤ P
  fit : FitsWindow w S S l
  gap : ∀ i : Voice, i.Valid l → Price (-P) i.level →
    Price g (p.Λ (l.note i)) → Price (-S) i.level

/-- Solve modulo a lower window. -/
def Leftover (G : Rest) (l : Label) (P R S loss : ℝ) : Prop :=
  ∀ ⦃f⦄, Tile P R l f → ∀ ⦃r⦄, Price r f →
    ∃ u, Window P R l u ∧ Light u ∧ Price (r-loss) u ∧
      Tile S S l (keepOff 1 (G.L u + f)) ∧ Price (r-loss) (keepOff 1 (G.L u + f))

theorem chain {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] [PriceComplete A]
    {P : ℝ → A → Prop} {r} (z : P r 0) {e loss : ℝ} (he : 0 < e)
    (step : ∀ p x, P p x → ∃ x', P (p+e) x' ∧ Price (p-loss) (x'-x)) :
    ∃ y, Price (r-loss) y ∧ ∀ a, ∃ p, a ≤ p ∧ ∃ x, P p x ∧ Price (p-loss) (y-x) := by
  let B (n : ℕ) := {x | P (r+n*e) x}
  have next (n : ℕ) (x : B n) : ∃ x' : B (n+1), Price (r-loss+n*e) (x'.1-x.1) := by
    obtain ⟨x',h',pr⟩ := step _ x.val x.property
    have h : P (r+((n+1 : ℕ):ℝ)*e) x' := by
      rwa [Nat.cast_succ, add_mul,one_mul,← add_assoc]
    exact ⟨⟨x',h⟩, pr.mono (by karith)⟩
  choose F pr using next
  let seed : B 0 := ⟨0, by simpa [B] using z⟩
  let x (n) : B n := Nat.rec (motive := fun n => ↥(B n)) seed F n
  obtain ⟨y,hy⟩ := complete_steps (x := fun n => (x n).1) he (fun n => pr n (x n))
  have hp : Price (r-loss) y := by
    have hx : (x 0).1 = 0 := rfl
    simpa [hx] using hy 0
  refine ⟨y, hp, fun a => ?_⟩
  obtain ⟨n,hn⟩ := (grows he r a).exists
  exact ⟨_, hn, _, (x n).2, (hy n).mono (by karith)⟩

namespace Detuned

variable {S : ℝ} (h : Detuned p G w P R l g e)
include h

private structure State (G : Rest) (P R S : ℝ) (l : Label)
    (f : MF) (r : ℝ) (u : MF) : Prop extends Tile P R l u where
  light : Light u
  err : ∃ v, Tile P R l v ∧ Energies r v ∧ Wide S l (keepOff 1 (G.L u + f - v))

private theorem zero (hf : Tile P R l f) {r} (pf : Price r f) :
    State G P R S l f r 0 :=
  ⟨.zero, Pinned.zero, f, hf, h.of_price hf pf, by
    rw [h.toValid.field.L_zero,zero_add,sub_self,keepOff_zero]
    exact Window.zero⟩

private theorem next (k : LowGap p l w P S g)
    (r u) (hu : State G P R S l f r u) :
    ∃ u', State G P R S l f (r+(e-R-g)) u' ∧ Price (r-(g+R)) (u'-u) := by
  obtain ⟨v,hv,pv,hvl⟩ := hu.err
  obtain ⟨b,hw,hl,pb,hbl⟩ := h.oracle.modulo_low k.small k.fit h.nonneg_g k.gap hv.w hv.sym pv
  have hb : Tile P R l b := ⟨hw,hl.sym⟩
  refine ⟨u+b, ⟨hu.add hb, hu.light.add hl, _, h.feed hb,
    (h.improves hb pb).mono (by karith), ?_⟩, ?_⟩
  · rw [h.toValid.field.L_add hu.reg hb.reg,diff,
      show G.L u + G.L b + f - (G.L b - p.rest.L b) =
        (G.L u + f - v) + (p.rest.L b + v) by abel, keepOff_add]
    exact hvl.add hbl
  · rw [add_sub_cancel_left]
    exact (h.to_price hb pb).mono (by karith)

theorem leftover (k : LowGap p l w P S g) :
    Leftover G l P R S (g+5*R) := by
  intro f hf r pf
  obtain ⟨u,pu,cl⟩ := chain (h.zero hf pf) h.step (h.next k)
  have hu : Tile P R l u := by
    refine Tile.closed h.charge fun a => ?_
    obtain ⟨b,le,x,hx,px⟩ := cl (a+g+R)
    exact ⟨x, hx.toTile, px.mono (by karith [le])⟩
  have hl : Light u := by
    refine ⟨hu.sym, fun X i => eq_of_price fun a => ?_⟩
    obtain ⟨b,le,x,hx,px⟩ := cl (a+g+R)
    rw [← hx.light.row X i]
    exact ((px.apply X).entry 1 i).mono (by karith [le])
  have hs := ((h.span.tile_L hu h.toCoat).add hf).sym.keepOff 1
  refine ⟨u, hu.w, hl, pu.mono (by karith [h.R_nonneg]), ⟨?_, hs.sym⟩,
    price_keepOff (((h.price_L hu pu).mono (by karith)).add
      (pf.mono (by karith [h.R_nonneg,h.nonneg_g]))) _⟩
  refine Window.of_approx h.charge fun a => ?_
  obtain ⟨b,le,x,hx,px⟩ := cl (a+g+5*R)
  obtain ⟨v,hv,pv,hvl⟩ := hx.err
  refine ⟨_, hvl, ?_⟩
  rw [← keepOff_sub, ← sub_add, add_sub_add_right_eq_sub,
    ← h.toValid.field.L_sub hu.reg hx.reg]
  exact price_keepOff (((h.price_L (hu.sub hx.toTile) px).mono (by karith [le])).add
    ((h.to_price hv pv).mono (by karith [le,h.R_nonneg,h.nonneg_g]))) _

end Detuned

variable {d : K} {S : ℝ}

theorem shrunk_low (hd : d ≠ 0) (k : LowGap p l w P S g) :
    LowGap p (l.pen d) w P S g :=
  ⟨k.small, ⟨k.fit.geometry,k.fit.nonneg,k.fit.radial,
    mul_ne_zero (pow_ne_zero _ hd) k.fit.charge,
    by rw [shrunk_offset hd]; exact k.fit.offset⟩, fun i hi h hΛ =>
      k.gap i (shrunk_valid.mp hi) h (by rwa [shrunk_note_Λ hd] at hΛ)⟩

theorem Cost.leftover (hd : Cost R d) (hG : (G.pen d).Valid) {loss loss'}
    (k : Leftover (G.pen d) (l.pen d) P R S loss) (hle : loss + 3*R ≤ loss') :
    Leftover G l P R S loss' := by
  intro f hf r pf
  obtain ⟨u, hw, hl, pu, hv, pv⟩ := k (hf.penDen hd.ne) (hd.source pf)
  refine ⟨_, unscale_field hd.ne hw, hl.penF _, (hd.field pu).mono (by karith [hle]), ?_⟩
  rw [unscale_L hd.ne hG hw.reg hl.sym, ← pen_back hd.ne f, ← penDen_add, ← penDen_keepOff]
  exact ⟨⟨unscale_den hd.ne hv.w, hv.sym.penDen _⟩, (hd.den pv).mono (by karith [hle,hd.nonneg])⟩

/-! ## Analytic dependence -/

section Strip

variable {k : K → K} {f v : K → MF}

theorem strip_congr (hf : StripArc k f) (e : Set.EqOn f v delta) :
    StripArc k v :=
  fun x s => (hf x s).congr fun _ h => by simp only [e h]

theorem strip_zero : StripArc k (fun _ => 0) :=
  fun _ _ => by simp only [Pi.zero_apply,smul_zero]; exact .const _

theorem strip_add (hf : StripArc k f) (hv : StripArc k v) :
    StripArc k (fun z => f z + v z) :=
  fun x s => by simp only [Pi.add_apply, smul_add]; exact (hf x s).add (hv x s)

theorem strip_sub (hf : StripArc k f) (hv : StripArc k v) :
    StripArc k (fun z => f z - v z) :=
  fun x s => by simp only [Pi.sub_apply, smul_sub]; exact (hf x s).sub (hv x s)

theorem strip_smul (hf : StripArc k f) (c : K) :
    StripArc k (fun z => c • f z) :=
  fun x s => ((Arc.const c).smul (hf x s)).congr fun _ _ => smul_comm ..

theorem strip_approx (h : ∀ p, ∃ v, StripArc k v ∧ ∀ z ∈ delta, Price p (f z - v z)) :
    StripArc k f := by
  intro x s
  refine arc_of_approx fun _ hr p => ?_
  obtain ⟨u,hu,hp⟩ := h p
  refine ⟨_, hu x s, fun z hz => ?_⟩
  rw [← smul_sub]
  exact (Price.smul (show Price 0 _ from by zprice []) ((hp z (hz.high hr)).apply _)).mono
    (by karith)

private theorem dil_section (d x s : K) :
    dil d (section4 x s) = section4 (d*x) s := by
  funext i
  fin_cases i
  · exact mul_zero _
  · exact mul_zero _
  · rfl
  · exact one_mul _

theorem strip_penDen (hf : StripArc k f) (d : K) :
    StripArc k (fun z => penDen d (f z)) := by
  intro x s
  refine arc_matrix_iff.mpr fun i j => ?_
  simp only [Matrix.smul_apply, penDen_apply,dil_section]
  simp only [smul_comm (KC.phase _) (_ : K)]
  exact (Arc.const _).smul ((hf _ _).entry i j)

theorem strip_penF (hf : StripArc k f) (d : K) :
    StripArc k (fun z => penF d (f z)) := by
  intro x s
  refine arc_matrix_iff.mpr fun i j => ?_
  simp only [Matrix.smul_apply, penF_apply,dil_section]
  simp only [smul_comm (KC.phase _) (_ : K)]
  exact (Arc.const _).smul ((hf _ _).entry i j)

end Strip

theorem arc_shrink {n : K → Note} (h : Arc n) (d : K) :
    Arc (fun z => shrink d (n z)) :=
  (((Arc.const d).mul h.fst.fst).pair ((Arc.const (d^2)).mul h.fst.snd)).pair h.snd

/-- Analytic inversion along a family of notes. -/
structure GlowArc (p : Plane) (G : Rest) (R : ℝ) (n : K → Note) (loss : ℝ) : Prop where
  route : ∀ z ∈ delta, Route G 0 R (n z).lab (p.dual (n z)) loss
  dual : StripArc (fun z => (n z).key) (fun z => p.dual (n z))
  arc {f : K → MF} {a : K → KC}
    (source : ∀ z ∈ delta, Tile 0 R (n z).lab (f z))
    (hf : StripArc (fun z => (n z).key) f) (ha : Arc a)
    {r} (hp : ∀ z ∈ delta, Price r (f z) ∧ Price r (a z)) :
    let ans z := G.answer (p.dual (n z)) (f z) (a z)
    StripArc (fun z => (n z).key) (fun z => (ans z).1) ∧ Arc (fun z => (ans z).2)

/-- Near voice in balanced ground hypotheses. -/
structure Near (p : Plane) (G : Rest) (w R : ℝ) (n : Note)
    (g e : ℝ) : Prop extends Detuned p G w 0 R n.lab g e where
  member : Member 0 R n
  level : n.level = 0
  key : Price 0 n.key
  close : Price g (p.Λ n)
  gap : GapOff p 0 n.lab n.2 g

namespace Near

section Single
variable {n : Note} (h : Near p G w R n g e)
include h

theorem pinGap : Gapped p 0 R n.lab (p.dual n) g :=
  h.oracle.retained (self_voice h.member.valid) h.member h.nonneg_g h.gap

theorem compat {a : KC} (e : p.dual n = 0) : a = 0 :=
  (Tone.ne ⟨h.span,h.member⟩ e).elim

end Single

variable {n : K → Note} (hn : Arc n) (h : ∀ z ∈ delta, Near p G w R (n z) g e)
variable {f : K → MF} {a : K → KC}
include hn h

local notation "key" => (fun z => Note.key (n z))

private theorem strip_diff
    (hu : ∀ z ∈ delta, Tile 0 R (n z).lab (f z))
    (hf : StripArc key f) :
    StripArc key (fun z => diff p.rest G (f z)) := by
  have h0 := h 0 zero_mem_delta
  have hl : Arc (fun z => (n z).lab) := hn.fst.pair hn.snd.snd.snd
  have H {F : Rest} (v : F.Valid) : StripArc key (fun z => F.L (f z)) :=
    EnergyTheory.stripArc_L v hl (fun z hz =>
      ⟨(h z hz).toBalanced, (h z hz).key, (hu z hz).w⟩) hf
  exact strip_sub (H h0.toValid) (H h0.span.valid)

local notation:max "sol" z:max => relax p.rest (p.dual (n z)) (diff p.rest G) (f z) (a z)

private theorem iter (oracle : BalanceArc p R n)
    (source : ∀ z ∈ delta, Tile 0 R (n z).lab (f z))
    (hf : StripArc key f) (ha : Arc a)
    {r} (hp : ∀ z ∈ delta, Price r (f z) ∧ Price r (a z))
    (i) :
    StripArc key (fun z => (sol z i).1) ∧ Arc (fun z => (sol z i).2) := by
  induction i with
  | zero =>
    simp only [relax]
    exact ⟨strip_zero, Arc.const _⟩
  | succ i ih =>
    have hv z (hz : z ∈ delta) : Tile 0 R (n z).lab (sol z i).1 :=
      let k := h z hz
      (k.reverb k.pinGap).tile (source z hz) k.compat i
    simp only [relax]
    refine oracle.answer ?_ (strip_add hf (strip_diff hn h hv ih.1)) ha ?_
    · intro z hz
      have t := (source z hz).add ((h z hz).feed (hv z hz))
      exact ⟨t.w,t.sym⟩
    · refine ⟨r-g-10*R, fun z hz => ?_⟩
      have k := h z hz
      obtain ⟨pf,pa⟩ := hp z hz
      have le : r-g-10*R ≤ r := by karith [k.R_nonneg,k.nonneg_g]
      have pv := (k.reverb k.pinGap).uniform (source z hz) k.compat pf pa i
      exact ⟨(pf.mono le).add ((k.feed_price (hv z hz) pv.fst).mono
        (by karith [k.R_nonneg,k.nonneg_g,k.step])), pa.mono le⟩

theorem glow (spin : ∀ z ∈ delta, (n z).spin = (n 0).spin) :
    GlowArc p G R n (g+6*R) := by
  have h0 := h 0 zero_mem_delta
  have oracle := (LightTheory.plane h0.plane).arc hn h0.nonneg_g fun z hz =>
    let k := h z hz
    ⟨k.toBalanced,k.member,k.level,spin z hz,k.close,k.gap⟩
  refine ⟨fun z hz => (h z hz).route (h z hz).pinGap,oracle.dual,?_⟩
  intro f a source hf ha r hp ans
  have hi := iter hn h oracle source hf ha hp
  let x z := relax p.rest (p.dual (n z)) (diff p.rest G) (f z) (a z)
  have cl b : ∃ i, ∀ z ∈ delta, Price b (ans z - x z i) := by
    obtain ⟨i,le⟩ := (grows h0.step (r-(g+4*R)-2*R) b).exists
    refine ⟨i, fun z hz => ?_⟩
    have k := h z hz
    exact ((k.reverb k.pinGap).estimate (source z hz) k.compat
      (((k.route k.pinGap).ans (source z hz) k.compat).to_diff p.rest)
      (hp z hz).1 (hp z hz).2 i).mono le
  exact ⟨strip_approx fun b =>
      let ⟨i,pr⟩ := cl b
      ⟨_,(hi i).1,fun z hz => (pr z hz).fst⟩,
    arc_of_approx fun _ hr b =>
      let ⟨i,pr⟩ := cl b
      ⟨_,(hi i).2,fun z hz => (pr z (hz.high hr)).snd⟩⟩

end Near

theorem GlowArc.unscale (hd : 0 < d) (k : Cost R d)
    (v : G.Valid) {n : K → Note}
    (ne : ∀ z ∈ delta, p.dual (n z) ≠ 0)
    {c} (h : GlowArc p (G.pen d) R (fun z => shrink d (n z)) c) :
    GlowArc p G R n (c+3*R) := by
  have dial z := dial_dual (p:=p) hd (n z)
  have route z (hz : z ∈ delta) := (dial z).route k v (h.route z hz)
  refine ⟨route, strip_congr (strip_penDen (strip_smul h.dual (lever d)) d⁻¹)
    (fun z _ => (dial z).slot.symm), ?_⟩
  intro f a source hf ha r hp ans
  obtain ⟨hu,hs⟩ := h.arc (fun z hz => (source z hz).penDen k.ne)
    (strip_penDen hf d) ((Arc.const (readout d)).smul ha)
    (fun z hz => ⟨k.source (hp z hz).1,
      (k.readout_price.smul (hp z hz).2).mono (by karith [k.nonneg])⟩)
  have E z (hz : z ∈ delta) := (dial z).answer (route z hz) (h.route z hz)
    (source z hz) (a:=a z) (fun e => (ne z hz e).elim)
  exact ⟨strip_congr (strip_penF hu d⁻¹) (fun z hz => congrArg Prod.fst (E z hz).symm),
    ((Arc.const (lever d)⁻¹).smul hs).congr (fun z hz => congrArg Prod.snd (E z hz).symm)⟩

/-! ## Emission hypotheses -/

structure Lamp (p : Plane) (G : Rest) (t : ℝ) (α : K) : Prop where
  pos : 0 < t
  plane : p.Valid (geometry t)
  pilot : Pilot p (geometry t) (0.5*t) G
  scale : ExactPrice (0.5*t) α

structure Width (t R : ℝ) : Prop where
  low : geometry t ≤ R
  high : R ≤ 0.201*t

/-- Allowed gap cost g after scaling to balance, still leaving a
small margin for geometry costs. -/
structure Room (t P R g : ℝ) : Prop extends Width t R where
  nonneg : 0 ≤ P
  radial : P ≤ R
  nonneg_g : 0 ≤ g
  margin : g + 1.5*R ≤ 0.499*t

structure Sun (l : Label) : Prop where
  charge : ExactPrice 0 l.q
  transverse : Price 0 l.b

variable {t : ℝ} {α : K} {n : Note}

theorem sunny (m : Ground t p n) : Sun n.lab :=
  ⟨m.charge,m.transverse⟩

theorem Width.nonneg_R (k : Width t R) : 0 ≤ R := by
  have lo := k.low
  unfold geometry at lo
  karith [lo,k.high]

def zoom (R : ℝ) := mon (-(R/2))

theorem zoom_pos : 0 < zoom R := mon_pos _

theorem Width.cost (k : Width t R) : Cost R (zoom R) :=
  ⟨k.nonneg_R, R/2, by karith [k.nonneg_R], by karith, .mon _⟩

theorem Width.glow (k : Width t R) : Room t 0 R (0.002*t) :=
  ⟨k,le_rfl,k.nonneg_R,by karith [k.nonneg_R,k.high], by karith [k.nonneg_R,k.high]⟩

namespace Lamp

variable (h : Lamp p G t α)
include h

theorem neg : Lamp p G t (-α) := ⟨h.pos,h.plane,h.pilot,h.scale.neg⟩

theorem coat : (G.pen α).Coat 0 (geometry t) :=
  (h.plane.fieldTape.coat_pen h.pilot h.scale).mono
    (by unfold geometry; karith [h.pos]) le_rfl

theorem span (k : Room t P R g) (s : Sun l) : Span p (geometry t) P R l :=
  ⟨⟨k.low,k.nonneg,k.radial,s.charge.ne_zero, by zprice [s.transverse,s.charge,k.nonneg]⟩,
   h.plane,s.charge.price.mono (neg_nonpos.mpr k.nonneg_R),s.charge.low⟩

theorem detune (k : Room t P R g) (s : Sun l) :
    Detuned p ((G.pen α).pen (zoom R)) (geometry t) P R (l.pen (zoom R))
      g (0.5*t - R/2 - 6*geometry t) := by
  have scale : ExactPrice (0.5*t-R/2) (α*zoom R) := by
    unfold zoom
    zprice [h.scale]
  have bal := (h.span k s).balance k.cost.ne (by
    change ExactPrice _ (zoom R^2 * l.q)
    unfold zoom
    zprice [s.charge])
  rw [← Rest.pen_mul]
  refine ⟨bal, (h.plane.fieldTape.coat_pen h.pilot scale).mono
    (by unfold geometry; karith [k.high,h.pos]) le_rfl, h.plane, ?_, k.nonneg_g,
    by unfold geometry; karith [k.margin,h.pos]⟩
  intro X hx
  have b := (h.plane.fieldTape.tape_pen h.pilot scale (by karith [k.nonneg_R]) (le_refl 0)
    (by unfold geometry; karith [k.high,h.pos]) (X:=X) (by rwa [neg_zero])).base
  rw [mul_zero,sub_zero] at b
  exact ⟨b.plus,b.center, by simpa using b.gap⟩

theorem key (m : Ground t p n) : Price 0 n.key := by
  rw [← sub_add_cancel n.key (p.baseKey n.flat)]
  refine (m.near.mono (by karith [h.pos])).add ?_
  have ps : Price 0 n.spin := by
    rcases show n.spin = 1 ∨ n.spin = -1 from m.valid.spin with e|e <;> rw [e] <;> zprice []
  have k := h.plane.bounds
  change Price 0 (-(p.c*n.b^2 / n.q + n.spin*p.Ω + |n.q|/n.q*p.Φ*(n.level+1/2)))
  rw [m.level]
  zprice [k.c.exactPrice,m.transverse,m.charge,ps,k.Ω.price,k.Φ.exactPrice]

theorem member (k : Room t P R g) (m : Ground t p n) : Member P R n :=
  ⟨m.valid,by rw [m.level]; exact .zero, (h.key m).mono (neg_nonpos.mpr k.nonneg_R)⟩

theorem tone (k : Width t R) (m : Ground t p n) :
    ClearTone p (geometry t) 0 R n :=
  ⟨⟨h.span k.glow (sunny m), h.member k.glow m⟩, m.charge.price.mono (by karith)⟩

theorem vacant (k : Room t P R g) (s : Sun l) (gp : Gap p P l g) :
    Route (G.pen α) P R l 0 (g+9*R) :=
  let b := h.detune k s
  let b' := b.route (b.oracle.vacant k.nonneg_g (shrunk_gap k.cost.ne gp))
  ((Dial.vacant k.cost.ne).route k.cost h.coat.toValid b').mono (by karith)

theorem retained (k : Room t P R g) {i : Voice} (hi : i.Valid l)
    (m : Ground t p (l.note i)) (gp : GapOff p P l i g) :
    Route (G.pen α) P R l (p.dual (l.note i)) (g+9*R) :=
  let b := h.detune k (show Sun l from ⟨m.charge,m.transverse⟩)
  let b' := b.route (b.oracle.retained (shrunk_valid.mpr hi)
    (shrunk_member (h.member k m) _) k.nonneg_g (shrunk_gapOff k.cost.ne gp))
  ((dial_dual (p:=p) (zoom_pos (R:=R)) (l.note i)).route k.cost h.coat.toValid b').mono (by karith)

theorem leftover (k : Room t P R g) (s : Sun l)
    (gp : LowGap p l (geometry t) P S g) :
    Leftover (G.pen α) l P R S (g+8*R) :=
  let b := h.detune k s
  k.cost.leftover b.toValid (b.leftover (shrunk_low k.cost.ne gp)) (by karith)

/-! ## Narrow glow -/

omit h in
theorem ground_gap {i : Voice} (hi : i.Valid l)
    (m : Ground t p (l.note i)) : GapOff p 0 l i (0.002*t) := by
  intro j hj ne hp
  have e : IntK (j.key-i.key) := by
    have v := hj.twist.sub hi.twist
    rwa [sub_sub_sub_cancel_right] at v
  exact m.other ⟨hj.spin,hj.int,hj.nonneg,e⟩ ne (by rwa [neg_zero] at hp)

theorem ground_route (k : Width t R) (m : Ground t p n) :
    Route (G.pen α) 0 R n.lab (p.dual n) (0.002*t+9*R) :=
  let v := self_voice m.valid
  h.retained k.glow v m (ground_gap v m)

theorem near (k : Width t R) (m : Ground t p n) :
    Near p ((G.pen α).pen (zoom R)) (geometry t) R (shrink (zoom R) n)
      (0.002*t) (0.5*t - R/2 - 6*geometry t) :=
  ⟨h.detune k.glow (sunny m), shrunk_member (h.member k.glow m) _, m.level, h.key (n:=n) m,
    by rw [shrunk_Λ k.cost.ne]; exact m.near.mono (by karith [h.pos]),
    shrunk_gapOff k.cost.ne (ground_gap (self_voice m.valid) m)⟩

theorem arc (k : Width t R) {n : K → Note}
    (m : ∀ z ∈ delta, Ground t p (n z))
    (spin : ∀ z ∈ delta, (n z).spin = (n 0).spin) (hn : Arc n) :
    GlowArc p (G.pen α) R n (0.002*t+6*R+3*R) :=
  GlowArc.unscale zoom_pos k.cost h.coat.toValid (fun z hz => (h.tone k (m z hz)).ne)
    (Near.glow (arc_shrink hn _) (fun z hz => h.near k (m z hz)) spin)

theorem glow (k : Width t R) : Glow t R p (G.pen α) where
  pass hi m := ((h.retained k.glow hi m (ground_gap hi m)).mono
    (by karith [k.high,h.pos])).toPass
  arc_pin m spin hn := (h.arc k m spin hn).dual
  arc m spin hn source hf ha hp :=
    let ⟨_,pr⟩ := hp
    (h.arc k m spin hn).arc (fun z hz => ⟨(source z hz).1,(source z hz).2⟩) hf ha pr

end Lamp

/-! ## Combining passes -/

/-- Solve a leftover in a lower window. -/
theorem Leftover.route {c c'} (lo : Route G S S l Y c)
    (hi : Leftover G l R R S c')
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hs : S ≤ R)
    (sp : Span p w R R l) (py : Price 0 Y) :
    Route G R R l Y (c'+R+c) := by
  have wy := lo.slot.mono hs hs
  refine Route.of_exists lo.valid wy lo.slot_light ?_
  intro f a hf ha r pf pa
  obtain ⟨u,hw,hl,pu,hv,pv⟩ := hi hf pf
  have cmp (e : Y = 0) : a - listen Y u = 0 := by rw [ha e,e,listen_zero_left,sub_zero]
  have cost : Price (r-c'-R) (a-listen Y u) :=
    (pa.mono (by karith [hc',sp.nonneg])).sub
      ((price_pairings wy.reg hw.reg (sp.support wy.within) py pu).1.mono (by karith))
  have k := lo.ans hv cmp
  have q := lo.quote k hv (pv.mono (by karith [sp.nonneg])) cost
  refine ⟨_,_,Plays.mk' (hw.add (k.w.mono hs hs)) (hl.add k.light) ?_ ?_ k.noSlot, ?_⟩
  · rw [lo.valid.field.L_add hw.reg k.w.reg, add_right_comm, add_comm (G.L u + f),
      ← k.eqn, keepOff_add, keepOff_add 1 _ (keepOff 1 _),keepOff_idem]
  · rw [listen_add_right,k.obs,add_sub_cancel]
  · exact ((pu.mono (by karith [sp.nonneg,hc])).add (q.fst.mono (by karith))).pair
      (q.snd.mono (by karith))

theorem Plays.smul (v : G.Valid) {a s : KC}
    (h : Plays G P R l Y f a u s) (b : KC) :
    Plays G P R l Y (b • f) (b*a) (b • u) (b*s) :=
  Plays.mk' (h.w.const_smul _) (h.light.const_smul _)
    (by rw [v.field.L_smul h.w.reg,← smul_add,keepOff_smul,h.eqn,smul_smul])
    (by rw [listen_smul_right,h.obs])
    (fun e => by rw [h.noSlot e,mul_zero])

/-- Remove slot by canceling its residual via the column. -/
theorem Route.free {c} (h : Route G P R l Y c) (ne : Y ≠ 0)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (gp : Low g (G.impedance Y)) :
    Route G P R l 0 (2*c+g) := by
  refine Route.of_exists h.valid .zero Pinned.zero ?_
  intro f a hf ha r pf _
  rw [ha rfl]
  have gp' : Low g (G.impedance Y : KC) := by zprice [gp]
  have k := h.ans hf (fun _ => rfl)
  have pr := h.quote k hf pf .zero
  let b := (G.answer Y f 0).2 / (G.impedance Y : KC)
  have pb : Price (r-c-g) b := pr.snd.div gp'
  have eb : b * (G.impedance Y : KC) = (G.answer Y f 0).2 := div_mul_cancel₀ _ gp'.ne_zero
  have v := k.sub ((h.col ne).smul h.valid b) h.valid
  rw [smul_zero,sub_zero,eb,sub_self,mul_one] at v
  have pv := h.quote v hf (pf.mono (by karith [hc,hg])) (Price.zero.sub pb)
  exact ⟨_, 0, Plays.mk' v.w v.light (by rw [v.eqn,zero_smul,zero_smul])
    (listen_zero_left _) (fun _ => rfl), pv.mono (by karith)⟩

/-! ## Broad: two inversions -/

namespace Lamp

variable (h : Lamp p G t α)
variable (lo : 0.2*t ≤ R) (hi : R ≤ 0.201*t)
include h

local notation "S₀" => (0.11*t)

theorem lowRoom : Room t S₀ S₀ (0.276*t) :=
  ⟨⟨by unfold geometry; karith [h.pos], by karith [h.pos]⟩, by karith [h.pos], le_rfl,
    by karith [h.pos], by karith [h.pos]⟩

include lo hi

theorem highRoom : Room t R R (0.171*t) :=
  ⟨⟨by unfold geometry; karith [h.pos,lo], hi⟩, by karith [h.pos,lo], le_rfl,
    by karith [h.pos], by karith [h.pos,hi]⟩

private theorem join (s : Sun l)
    (r : Route (G.pen α) S₀ S₀ l Y (0.276*t+9*S₀))
    (gp : ∀ j : Voice, j.Valid l → Price (-R) j.level →
      Clear t p (l.note j) ∨ Price (-S₀) j.level)
    (py : Price 0 Y) :
    Route (G.pen α) R R l Y (4*t) := by
  have le : S₀ ≤ R := by karith [h.pos,lo]
  have k : LowGap p l (geometry t) R S₀ (0.171*t) := by
    refine ⟨le, (h.span h.lowRoom s).toFitsWindow, fun j hj hp he => ?_⟩
    rcases gp j hj hp with c|b
    · by_contra hno
      have hc := c.high hno
      exact hc (he.high (by karith [h.pos]))
    · exact b
  have m := h.highRoom lo hi
  exact ((h.leftover m s k).route r (by karith [h.pos]) (by karith [lo,h.pos]) le
    (h.span m s) py).mono (by karith [hi,h.pos])

theorem join_vacant (s : Sun l)
    (gp : ∀ j : Voice, j.Valid l → Price (-R) j.level → Clear t p (l.note j)) :
    Route (G.pen α) R R l 0 (4*t) :=
  h.join lo hi s (h.vacant h.lowRoom s fun j hj hp =>
    (gp j hj (hp.mono (by karith [lo,h.pos]))).gap)
    (fun j hj hp => .inl (gp j hj hp)) .zero

theorem join_retained {i : Voice} (v : i.Valid l) (m : Ground t p (l.note i))
    (gp : ∀ j : Voice, j.Valid l → j ≠ i → Price (-R) j.level → Clear t p (l.note j)) :
    Route (G.pen α) R R l (p.dual (l.note i)) (4*t) :=
  h.join lo hi ⟨m.charge,m.transverse⟩
    (h.retained h.lowRoom v m fun j hj ne hp =>
      (gp j hj ne (hp.mono (by karith [lo,h.pos]))).gap)
    (fun j hj hp => if e : j = i then .inr (e.symm ▸ (h.member h.lowRoom m).level)
      else .inl (gp j hj e hp))
    ((h.tone h.lowRoom.toWidth m).price_dual.mono (by karith))

theorem broad
    (laws : ∀ n, Ground t p n → GroundLaws t p (G.pen α) n) :
    Broad t R p (G.pen α) where
  vacant hq hb gp :=
    ((h.join_vacant lo hi ⟨hq,hb⟩ gp).mono (by karith [h.pos])).toPass
  retained v m gp :=
    ((h.join_retained lo hi v m gp).mono (by karith [h.pos])).toPass
  freed {l i} v m gp gb sep := by
    have q := laws _ m
    have close := q.impedance_close (v:=0.37*t) (by karith [h.pos]) (by karith [h.pos]) gb
    have low : Low (0.77*t) ((G.pen α).impedance (p.dual (l.note i))) := by
      zprice [m.charge,close,sep,h.pos]
    exact (((h.join_retained lo hi v m gp).free q.pin_ne (by karith [h.pos])
      (by karith [h.pos]) low).mono (by karith [h.pos])).toPass

end Lamp

/-! ## Ground calibration -/

/-- Difference from plane impedance. -/
def drift (p : Plane) (G : Rest) (n : Note) :=
  G.impedance (p.dual n) - 2 * n.q * p.Λ n

def bump (p : Plane) (G : Rest) (n : Note) :=
  diff p.rest G (p.wave n)

/-- A ground test at emission scale t. Use geometry cost as
angular cost in the calibration window. -/
structure Lit (p : Plane) (G : Rest) (t : ℝ) (α : K) (n : Note) : Prop
    extends Lamp p G t α where
  ground : Ground t p n

theorem Lamp.narrow (h : Lamp p G t α) : Width t (geometry t) :=
  ⟨le_rfl, by unfold geometry; karith [h.pos]⟩

namespace Lit

variable (h : Lit p G t α n)
include h

local notation "M" => G.pen α
local notation "W" => geometry t

theorem minus : Lit p G t (-α) n := ⟨h.neg,h.ground⟩

theorem clear : ClearTone p W 0 W n := h.tone h.narrow h.ground

theorem wave_price : Price 0 (p.wave n) :=
  h.clear.price_wave.mono (by karith)

theorem dual_price : Price 0 (p.dual n) :=
  h.clear.price_dual.mono (by karith)

theorem pass : Route M 0 W n.lab (p.dual n) (0.003*t) :=
  (h.ground_route h.narrow h.ground).mono (by unfold geometry; karith [h.pos])

theorem tile : Tile 0 W n.lab (bump p M n) :=
  h.clear.feed h.coat h.clear.plays.tile

theorem tape :
    Bridge (0-2*W) (0.5*t-0-6*W)
      (p.rest.L (p.wave n)) ((M).L (p.wave n)) ((G.pen (-α)).L (p.wave n)) := by
  refine Bridge.pi fun X => Bridge.matrix fun i j => ?_
  rw [h.clear.valid.expand_L,h.coat.toValid.expand_L,h.minus.coat.toValid.expand_L]
  refine Bridge.sum fun a _ => ?_
  by_cases hz : jet4 (p.wave n) X = 0
  · simp only [hz,Pi.zero_apply,mul_zero]
    exact .zero
  have base := (h.plane.fieldTape.tape_pen h.pilot h.scale le_rfl (le_refl 0)
    (by unfold geometry; karith [h.pos])
    (h.clear.support (h.clear.wave.jet4 h.clear.charge).within X hz)).base
  rw [mul_zero] at base
  have hc := (Invoice.kernel_L a i j).recipe.bridge le_rfl base
  rw [mul_zero] at hc
  exact (hc.mul (.constant
    (((h.clear.jet h.clear.wave h.wave_price).apply X).apply a))).mono (by karith)

theorem bump_price : Price (0.499*t) (bump p M n) :=
  h.tape.gap.mono (by unfold geometry; karith [h.pos])

theorem bump_even : Price (0.99*t) (bump p M n + bump p (G.pen (-α)) n) :=
  h.tape.even.mono (by unfold geometry; karith [h.pos])

theorem col :
    Plays M 0 W n.lab (p.dual n) 0 1 (column p M n) ((M).impedance (p.dual n) : KC) :=
  h.pass.col h.clear.ne

theorem correction :
    Plays M 0 W n.lab (p.dual n) (bump p M n) 0
      (column p M n - p.wave n) (drift p M n : KC) := by
  have b := h.clear.plays.to_diff M
  have k := h.col.sub b h.pass.valid
  rw [zero_add,zero_sub,diff,neg_sub,sub_self] at k
  rw [drift,KC.ofK_sub]
  exact k

theorem coarse :
    Price (0.49*t) (column p M n - p.wave n) ∧ Price (0.49*t) (drift p M n) :=
  let hp := h.pass.quote h.correction h.tile h.bump_price .zero
  ⟨hp.fst.mono (by karith [h.pos]), price_ofK_iff.mp (hp.snd.mono (by karith [h.pos]))⟩

/-- First impedance correction, to quadratic accuracy. -/
theorem first :
    Price (0.98*t) ((drift p M n : KC) - listen (p.wave n) (bump p M n)) := by
  rw [h.pass.valid.field.sec_solution h.correction.toSolution h.col.toSolution,
    mul_zero,add_zero, ← listen_sub_left]
  exact (price_pairings h.correction.w.reg h.tile.reg (h.clear.support h.correction.w.within)
    h.coarse.1 h.bump_price).1.mono (by karith [h.pos])

theorem even : Price (0.98*t) (drift p M n + drift p (G.pen (-α)) n) := by
  have v := h.first.add h.minus.first
  rw [← add_sub_add_comm, ← listen_add_right, ← KC.ofK_add] at v
  have pr := v.add ((price_pairings h.clear.wave.reg (h.tile.add h.minus.tile).reg
    (h.clear.support h.clear.wave.within) h.wave_price h.bump_even).1.mono (by karith [h.pos]))
  rwa [sub_add_cancel, price_ofK_iff] at pr

theorem lab_parity (z : n.b = 0) : n.lab.pen (-1) = n.lab := by
  have z' : n.lab.1.1 = 0 := z
  rw [Label.pen, neg_one_sq,one_mul,z',mul_zero,← z']

theorem dial (z : n.b = 0) : Dial (-1) (p.dual n) (p.dual n) := by
  have hd : (-1:K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine dial_dual_of_basis hd rfl fun X => ?_
  have pitch : n.pitch = 0 := by rw [Note.pitch,z,zero_div]
  have even (x) : Hermite.scaled n.q n.level (-x) = Hermite.scaled n.q n.level x := by
    have e (y) : Hermite.H 0 (-y) = Hermite.H 0 y :=
      (LightTheory.hermite.ground _).trans
        (by rw [neg_sq]; exact (LightTheory.hermite.ground _).symm)
    simp only [h.ground.level,Hermite.scaled,mul_neg,e]
  simp only [Plane.basis, abs_neg, abs_one,K.sqrt_one,one_smul,
    show dil (-1) X 3 = X 3 from one_mul _, show dil (-1) X 2 = -X 2 from neg_one_mul _,
    pitch, zero_mul, sub_zero, neg_div, even, p.phase_dil hd,h.lab_parity z]

theorem axis (z : n.b = 0) : Price (0.98*t) (drift p M n) := by
  have e : (M).pen (-1) = G.pen (-α) := by rw [← Rest.pen_mul,mul_neg_one]
  have r : Route ((M).pen (-1)) 0 W (n.lab.pen (-1)) (p.dual n) (0.003*t) := by
    rw [e,h.lab_parity z]
    exact h.minus.pass
  have a := (h.dial z).answer h.pass r .zero (a:=1) (fun u => (h.clear.ne u).elim)
  have lev : lever (-1) = 1 := by simp [lever]
  rw [e,penDen_zero,readout,lev,abs_neg,abs_one,inv_one,one_mul,one_smul] at a
  have d := congrArg Prod.snd a
  simp only [one_smul] at d
  have dr : drift p M n = drift p (G.pen (-α)) n :=
    congrArg (· - 2 * n.q * p.Λ n) (congrArg KC.re d)
  have v := h.even
  rw [← dr,← two_mul] at v
  zprice [v]

end Lit

/-! ## Varying transverse frequency -/

def transposeFee (p : Plane) (n : Note) (z : K) :=
  p.c*n.b^2/n.q - p.c*z^2/n.q

def upKey (a : K) (i : Voice) : Voice :=
  (i.spin,i.level,i.key+a)

/-- Transpose transverse momentum and pay by shifting the key,
to stay at constant plane divisor. -/
def transpose (p : Plane) (n : Note) (z : K) : Note :=
  ((z,n.q), upKey (transposeFee p n z) n.2)

theorem arc_transpose : Arc (transpose p n) := by
  have fee : Arc (transposeFee p n) := by
    unfold transposeFee
    simp only [div_eq_mul_inv]
    exact (.sub (.const _) (.mul (.mul (.const _) (.pow .id 2)) (.const _)))
  exact (.pair (.pair .id (.const _))
    (.pair (.const _) (.pair (.const _) (.add (.const _) fee))))

theorem transpose_self : transpose p n n.b = n := by
  simp only [transpose,upKey,transposeFee,sub_self,add_zero]

theorem transpose_Λ (z) : p.Λ (transpose p n z) = p.Λ n := by
  let t := |n.q|/n.q*p.Φ*(n.level+1/2)
  change n.key + (p.c*n.b^2/n.q - p.c*z^2/n.q) - -(p.c*z^2/n.q+n.spin*p.Ω+t) =
    n.key - -(p.c*n.b^2/n.q+n.spin*p.Ω+t)
  abel

theorem ground_transpose (m : Ground t p n) {z} (hz : Price 0 z) :
    Ground t p (transpose p n z) := by
  refine ⟨⟨m.valid.spin,m.valid.int,m.valid.nonneg⟩,m.level,m.charge,hz,
    by rw [transpose_Λ]; exact m.near, ?_⟩
  intro i hi ne le
  let a := transposeFee p n z
  obtain ⟨j,rfl⟩ : ∃ j, i = upKey a j :=
    ⟨(i.spin,i.level,i.key-a), by
      change _ = (_,_,i.key-a+a)
      rw [sub_add_cancel]⟩
  have tw : IntK (j.key + a - (n.key + a)) := hi.twist
  rw [add_sub_add_right_eq_sub] at tw
  change Low _ (p.Λ (transpose p (n.lab.note j) z))
  rw [transpose_Λ]
  exact m.other ⟨hi.spin,hi.int,hi.nonneg,tw⟩ (fun e => ne (congrArg (upKey a) e)) le

namespace Lit

variable (h : Lit p G t α n)
include h

local notation "M" => G.pen α

theorem shift {z} (hz : z ∈ delta) : Lit p G t α (transpose p n z) :=
  ⟨h.toLamp,ground_transpose h.ground (mem_delta.mp hz).price⟩

theorem arc_drift : Arc (fun z => drift p M (transpose p n z)) := by
  have k := h.arc h.narrow (fun _ hz => (h.shift hz).ground)
    (fun _ _ => rfl) arc_transpose
  have v := (k.arc (fun _ _ => Tile.zero) strip_zero (Arc.const 1)
    (fun _ _ => ⟨Price.zero,Price.one⟩)).2
  simp only [drift,transpose_Λ]
  exact v.re.sub (.const (2*n.q*p.Λ n))

theorem sharp {v} (hv : 0 ≤ v) (hv' : v ≤ 0.4*t) (hb : Price v n.b) :
    Price (0.48*t+v) (drift p M n) := by
  rcases hv.eq_or_lt with e|e
  · exact h.coarse.2.mono (by karith [e,h.pos])
  · have step := h.arc_drift.price_sub (fun _ hz => (h.shift hz).coarse.2)
      (hb.high e) zero_mem_delta (hb.sub .zero)
    have k := step.add (((h.shift zero_mem_delta).axis rfl).mono (by karith [h.pos,hv']))
    rw [sub_add_cancel,transpose_self] at k
    exact k.mono (by karith [h.pos])

theorem laws : GroundLaws t p M n where
  pin_ne := h.clear.ne
  pin_price := h.dual_price
  price := by
    rw [← sub_add_cancel (column p M n) (p.wave n)]
    exact (h.coarse.1.mono (by karith [h.pos])).add h.wave_price
  column_close := h.coarse.1.mono (by karith [h.pos])
  impedance_sec := h.pass.impedance h.clear.ne
  impedance_close := h.sharp
  meter s := by
    have q := (price_pairings h.pass.slot.reg h.correction.w.reg
      (h.clear.support h.pass.slot.within) h.dual_price h.coarse.1).2
    rw [meter_sub_right] at q
    rw [← h.clear.analysis.meter]
    exact (q.apply s).mono (by karith [h.pos])
  opp := by
    have k := h.pass.valid.field
    have b := k.clean_bar (h.pass.colClean h.clear.ne)
    rw [← h.clear.analysis.opp_dual,bar_zero,map_one] at b
    exact congrArg Prod.fst (k.answer_of_clean b)
  rev e := by
    have k := h.pass.valid.field
    have c := h.pass.colClean h.clear.ne
    have b := k.clean_bar c
    have r := k.clean_rev e c
    rw [bar_zero,map_one] at b
    rw [h.clear.analysis.rev_dual, revF_zero] at r
    exact congrArg Prod.fst ((k.answer_of_clean r).symm.trans (k.answer_of_clean b))

end Lit

/-- Emission mode solver. -/
theorem Lamp.laws (h : Lamp p G t α) : Emission.Laws t p (G.pen α) where
  ground m := Lit.laws ⟨h,m⟩
  glow lo hi := h.glow ⟨by unfold geometry; karith [lo,h.pos],hi⟩
  broad lo hi := h.broad lo hi fun _ m => Lit.laws ⟨h,m⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
