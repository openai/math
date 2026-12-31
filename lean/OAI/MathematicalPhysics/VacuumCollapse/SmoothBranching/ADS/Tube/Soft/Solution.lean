module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Advance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardMargin

/-!
# Soft solver

Proof of `SoftAPI` (solver for the soft field and speed gain), using
the linear theory `LinearAPI`, kernel estimates `KernelRodAPI`,
and geometry/algebra of tube continuation.

We iterate corrections for profile errors; diagonalize; then invoke
smooth linear estimates for the remainder. Apply for two tests, an
overall profile estimate at a possibly shorter scale and a speed
test at a late tube point. The latter uses deep cancellation via
the explicit leading correction in `Advance`.

See ADS atube, “Retarded solution for the soft fields”, “Variation
on the tube”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow Ultra.Plateau.Tac
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open Panel Rules
open Filter Topology

/-! ## Ellipticity of the transverse planes -/

section
open scoped PolyFamily

open Plane

private lemma bright_lb {d : Hy Sym.Prism} (h : Within Sym.Bright d) :
    ∃ c : ℝ, 0 < c ∧ Ev (c ≤ Wave.quad d.m d.v) := by
  obtain ⟨K,hk,hb,he⟩ := h
  have hc : ContinuousOn (fun p : Sym.Prism => Wave.quad p.m p.v) K := by
    intro p hp
    have hi : ContinuousAt (fun r : Sym.Prism => r.m⁻¹) p := by
      apply ContinuousAt.comp (g := Inv.inv) _ continuous_fst.continuousAt
      apply continuousAt_matrix_inv
      simpa only [Ring.inverse_eq_inv'] using! continuousAt_inv₀ (hb p hp).light.1.det
    have cv : ContDiff ℝ ∞ (fun x : Mat 4 4 × V 4 => mdot (pull₁ x.1 x.2) (pull₁ x.1 x.2)) := by
      poly_fam
    exact (cv.continuous.continuousAt.comp
      (hi.prodMk continuous_snd.snd.continuousAt)).continuousWithinAt
  obtain ⟨c,hc,l⟩ := hk.exists_forall_le' hc (fun _ hp => (hb _ hp).spacelike)
  exact ⟨c,hc,he.mono fun h => l _ h⟩

private def rotate (v : V 2) : V 2 := ![v 1, -v 0]

private lemma norm_rotate (v : V 2) : ‖rotate v‖ = ‖v‖ := by
  apply le_antisymm <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_) <;>
    fin_cases i
  · exact norm_le_pi_norm v 1
  · exact (norm_neg _).le.trans (norm_le_pi_norm v 0)
  · exact (norm_neg _).ge.trans (norm_le_pi_norm (rotate v) 1)
  · exact norm_le_pi_norm (rotate v) 0

private lemma rotate_plate [Setup] [Load] (s : Bool) {x : V 4} (hx : frame x ∈ port.range)
    (v : V 2) :
    Wave.quad (frame x) (rotate v 0 • across s 2 x + rotate v 1 • across s 3 x) =
      (plate s x).quad v := by
  have comm (p q : V 4) : mdot p q = mdot q p := by
    simp [mdot,dot,mul_comm]
  simp only [Wave.quad, plate, shaft, wire, Gram.quad, legInv_eq hx,
    show rotate v 0 = v 1 from rfl, show rotate v 1 = -v 0 from rfl,
    bi.pull₁.add_right, bi.pull₁.smul_right,
    bi.mdot.add_left, bi.mdot.add_right, bi.mdot.smul_left, bi.mdot.smul_right,
    comm, smul_eq_mul]
  ring

variable [Setup] [Ready] [Pick]

lemma plates : Plates := by
  refine ⟨fun s => Gram.floor fun z v h => ?_⟩
  have hd : Ev (middleRay z ∈ disc (r*0.8)) := .of_forall (by
    intro _
    show ‖transverse _‖ < _
    rw [transverse_middle,norm_zero]
    linarith only [Setup.r_pos])
  have hl : r*0.8 ≤ r := by linarith only [Setup.r_pos]
  have hz : Ev (middleRay z ∈ slab ∩ disc r) :=
    filter_all _ => ⟨(¡h).1,disc_mono hl ¡hd⟩
  have p := RayPt.of_chart s hz
  have hx : Ev (chart s (middleRay z) ∈ slab ∩ Lines.collar s) :=
    filter_all _ => ⟨¡p.slabX,((¡p.onRay).inTube ¡loaded hl).mpr ¡hd⟩
  have hv : Ev (‖rotate v‖ = 1) := filter_all _ => (norm_rotate _).trans (¡h).2
  obtain ⟨c,hc,h⟩ := bright_lb (Lines.within_angle s hv hx)
  exact ⟨c,hc,filter_all _ => (¡h).trans (rotate_plate s ((¡sound).mem ¡p.slabX) v).le⟩

end

variable [Setup] [Ready] [Pick]
variable {α v : ℝ} {e s : Bool}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} {f : HF E}

lemma Mist.halo (hf : Mist α e s j v f) (ha : Short α) : Fog α j v 1.975 f := by
  obtain ⟨_,h,k⟩ := hf.split
  exact (((h.toRod.slow ha.lo.le).fog.add k.fog).congr (.of_forall (add_sub_cancel ..)))

lemma clear (ha : Short α) {c : ℝ} (h : ∀ n : ℕ, Fog α j n c f) : Spot slab α c f := by
  refine ⟨(h 0).fine, fun l x hx => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (c - α*l.length + l.length + j)
  obtain ⟨_,_,_,p,r,d,rfl⟩ := (h n).casesSum
  have hs := (p.spot (qstep.trans ha.lo.le) ha.one.le).add
    (r.spot (qstep.trans ha.lo.le) ha.one.le)
  refine (((hs.est l x hx).mono (by rarith [hn])).add (d.est l x hx)).congr ?_
  exact filter_all _ => (pds_add (¡hs.fine).low (¡d.fine).low).symm

end

/-! ## Testing solving errors -/

/-- A test for states: stable under saturation and addition,
automatic on remainders controlled to exponent 1.95 at the
scale α. -/
structure Reads (α : ℝ) (P : HF State → Prop) : Prop where
  stable : Plateau P
  add {y z : HF State} : P y → P z → P (y+z)
  tail {y : HF State} : Spot slab α 1.95 y → P y

variable {P : HF State → Prop} {R : Response}
  {y : HF State} {d : HF Error} {f : HF Res}

omit [Ready] in
lemma Reads.additive (t : Reads α P) (R : Response) :
    Additive (fun f => P (R param f)) := by
  intro f g hf hg
  simp only [map_add]
  exact t.add hf hg

section
variable [KernelRodAPI] [ReductionAPI] [Plates]

variable (t : Reads α P) (ha : Short α) (hv : 2 ≤ v)
  (p : ∀ z, Well α e s v z → P z)
include t ha hv p

lemma steps (h : Ev (Fault y d)) (hd : Target α e s v d) (n : ℕ) :
    ∃ z : HF State, ∃ k : HF Error,
      P z ∧ Target α e s (v+n*(α-q)) k ∧ Ev (Fault (y-z) k) := by
  induction n with
  | zero =>
    exact ⟨0,d,t.tail .zero, by simpa using hd, by simpa only [sub_zero]⟩
  | succ n ih =>
    obtain ⟨z,k,hz,hk,he⟩ := ih
    have l : v ≤ v+n*(α-q) :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha.lo.le))
    obtain ⟨a,b,g,u,d⟩ := advance ha (hv.trans l) hk
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine ⟨_,_, t.add hz (p _ (g.mono l)),u,?_⟩
    simp only [sub_add_eq_sub_sub]
    exact filter_all _ => (¡he).pay ¡sound ¡d

variable [LinearAPI]

/-- Fault estimate via iteration and saturation. -/
lemma test_fault (h : Ev (Fault y d)) (hd : Target α e s v d) : P y := by
  let Q (n : ℕ) (r : Hy (Fld State × Fld Error)) :=
    P r.1 ∧ Fog α 2 n 1.975 r.2 ∧ Ev (Quiet r.2) ∧ Ev (Fault (y-r.1) r.2)
  have sq (n : ℕ) : Plateau (Q n) := by
    refine (t.stable.pull Prod.fst).and ?_
    plateau [plateau_fog]
  have fin (n : ℕ) : ∃ r, ∀ m ≤ n, Q m r := by
    obtain ⟨k,l⟩ := exists_nat_ge ((n-v)/(α-q))
    rw [div_le_iff₀ (sub_pos.mpr ha.lo)] at l
    obtain ⟨z,g,hz,hg,he⟩ := steps t ha hv p h hd k
    have mist := hg.all ha
    exact ⟨(z,g),fun m hm =>
      ⟨hz,(mist.halo ha).mono ((Nat.cast_le.mpr hm).trans (by rarith [l])) le_rfl,
        mist.quiet,he⟩⟩
  obtain ⟨r,hr⟩ := Plateau.diag sq fin
  obtain ⟨hp,_,hq,he⟩ := hr 0
  have c := LinearAPI.tame he hq ha.lo.le (clear ha (fun n => (hr n).2.1))
  have l : 1.95 ≤ 1.975 - 8*α := by
    have h := ha.hi
    unfold q at h; linarith only [h]
  simpa only [add_sub_cancel] using t.add hp (t.tail (c.mono l))

end

lemma Responds.fault [ReductionAPI] (hR : Responds R) (hf : Ev (Quiet f)) :
    Ev (Fault (R param f) (rhs f 0)) := by
  filter_upwards [sound,hf,hR.solves] with _ L hf h
  exact fixed_fault L hf (h f hf).1 (h f hf).2.1

lemma test_input [ReductionAPI] [KernelRodAPI] [LinearAPI] [Plates]
    (t : Reads α P) (ha : Short α) (hv : 2 ≤ v)
    (p : ∀ z, Well α e s v z → P z)
    (hR : Responds R) (hf : Input α e s v f) :
    P (R param f) :=
  test_fault t ha hv p (hR.fault hf.whole.quiet) (hf.target ha (by linarith only [hv]))

/-! ## First test: profiles -/

omit [Setup] [Ready] [Pick] in
lemma vlin : IsLinearMap ℝ State.V := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma profiles (α : ℝ) :
    Reads α (fun y => FogVector α 2 1.95 (State.V ∘ y)) where
  stable := by plateau [plateau_fogVector]
  add h g := h.add g
  tail h :=
    let s := h.map vlin
    ⟨(s.map linear.Split.I).fog,(s.map linear.Split.U).fog,
     (s.map linear.Split.b).fog,(s.map linear.Split.a).fog⟩

lemma Well.profiles (ha : Short α) (h : Well α e s 2 y) :
    FogVector α 2 1.95 (State.V ∘ y) := by
  have a := (h.low.halo ha).mono le_rfl (show (1.95:ℝ) ≤ 1.975 by norm_num)
  have b := ((h.all.map vlin).halo ha).mono le_rfl (show (1.95:ℝ) ≤ 1.975 by norm_num)
  have i := a.map (LinearMap.fst ℝ Tcr (Frm TAlg)).isLinear
  have j := a.map (LinearMap.snd ℝ Tcr (Frm TAlg)).isLinear
  exact ⟨i, j,
    b.map linear.Split.b, b.map linear.Split.a⟩

lemma Responds.softens [ReductionAPI] [KernelRodAPI] [LinearAPI] [Plates]
    (hR : Responds R) (hq : Ev (Quiet f)) (hp : Ev (past.EqOn f 0))
    (hf : FogSource q 2 1.98 f) :
    FogVector q 2 1.95 (State.V ∘ R param f) := by
  have h : ∃ᶠ α in 𝓝[>] q, FogVector α 2 1.95 (State.V ∘ R param f) := by
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT (show q < q + q/4 from by norm_num [q])] with α hi
    have ha : Short α := ⟨hi.1,hi.2⟩
    exact ((profiles α).additive R).source ha (fun s _ =>
      test_input (profiles α) ha le_rfl (fun _ => Well.profiles ha) hR) hq hp hf
  exact ⟨Fog.close_rate (h.mono (fun _ t => t.iFog)), Fog.close_rate (h.mono fun _ t => t.uFog),
    Fog.close_rate (h.mono fun _ t => t.bFog), Fog.close_rate (h.mono fun _ t => t.aFog)⟩

/-! ## Second test: speed variation after separation -/

def fineRate : ℝ := q+q/4

omit [Setup] [Ready] [Pick] in
lemma fineShort : Short fineRate := ⟨by norm_num [fineRate,q],le_rfl⟩

def Test (t : Bool) (z : Hy (V 4)) (y : HF State) : Prop :=
  Size (2+b/10) (shift t (State.V ∘ y) z - shift t (State.V ∘ y) (middleRay z))

variable (t : Bool) {z : Hy (V 4)} (hz : RayCore z) (ht : Ev (separated ≤ z 0))

include hz

lemma test [SymAPI] : Reads fineRate (Test t z) where
  stable := by
    unfold Test
    plateau [plateau_size]
  add := by
    intro y u h g
    unfold Test at *
    refine (h.add g).congr (.of_forall ?_)
    intro _
    simp only [shift,Function.comp_apply,Pi.add_apply,vlin.map_add,linear.Split.e.map_add,map_add]
    exact (add_sub_add_comm ..).symm
  tail := by
    intro y hy
    have hp := qstep.trans fineShort.lo.le
    have he := (hy.map (L := State.V) vlin).map linear.Split.e
    have hs := (Firm.ofStatic (SymAPI.speed t)).spot.rate hp
    exact ((hs.bi bi_app he).delta hp t hz).mono
      (by unfold fineRate q; linarith only [Setup.b_le])

include ht

lemma early {g : HF ℝ} (h : Puff fineRate true s 0 v g) :
    Ev (g (chart t z) = 0) := by
  obtain ⟨c,_,k⟩ := h.early rfl
  have hp : w^q ≺ w^(b/3) :=
    (wp_strict (by unfold q; linarith only [Setup.b_le])).strict
  have hl : c*w^q ≺ w^(b/3) := by vgrow [hp]
  have p := RayPt.of_chart t hz.1
  filter_upwards [k,hl.lt,p.slabX,p.onRay,loaded,ht] with _ k hl hx hp L ht
  by_contra hn
  have hu := k _ hx hn
  rw [hp.time L] at hu
  rw [abs_of_pos (wppos _)] at hl
  exact not_lt.mpr (le_of_add_le_add_left (ht.trans hu))
    ((le_abs_self _).trans_lt hl)

lemma delta {g : HF ℝ} (hv : 2 ≤ v)
    (cond : e = true ∨ t ≠ s ∨ 2+b/10 ≤ v) (h : Mist fineRate e s 0 v g) :
    Size (2+b/10) (g (chart t z) - g (chart t (middleRay z))) := by
  obtain ⟨r,p,d⟩ := h.split
  have k : Size (2+b/10) (r (chart t z) - r (chart t (middleRay z))) := by
    rcases cond with rfl|hn|hi
    · exact Size.zero.congr (filter_all _ => by rw [¡(early t hz ht p),
        ¡(early t hz.middle ht p),sub_zero])
    · exact (p.toRod.delta_across qstep (by norm_num [q]) hn hz ht).mono
        (by linarith only [Setup.b_le,hv])
    · have hp := p.toRod.spot qstep (by norm_num [q])
      exact (hp.delta (by norm_num [q₀]) t hz).mono (by simpa)
  have gd := (d.delta (qstep.trans fineShort.lo.le) t hz).mono
    (show 2+b/10 ≤ _ by unfold fineRate q; linarith only [Setup.b_le])
  refine (k.add gd).congr (.of_forall ?_)
  intro _
  rw [← add_sub_add_comm, Pi.sub_apply, Pi.sub_apply, add_sub_cancel, add_sub_cancel]

variable [SymAPI]

lemma Well.test (hv : 2 ≤ v) (cond : e = true ∨ t ≠ s ∨ 2+b/10 ≤ v)
    (h : Well fineRate e s v y) : Test t z y := by
  have hs := (Firm.ofStatic (SymAPI.speed t)).spot.rate qstep
  have l : IsLinearMap ℝ (fun x : First => legs x.2) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have e := delta t hz ht hv cond ((h.low.map l).bi fineShort bi_app hs)
  exact e

omit ht in
lemma illum : Ev (Lines.Illuminated t (chart t z)) := by
  have hd := smallDisc zero_lt_one hz.2 (show 0 < r*0.8 by linarith [Setup.r_pos])
  have hl : r*0.8 ≤ r := by linarith [Setup.r_pos]
  have p := RayPt.of_chart t hz.1
  exact filter_all _ => (¡SymAPI.illuminates) _ _
    ⟨¡p.slabX, ((¡p.onRay).inTube ¡loaded hl).mpr ¡hd⟩

lemma test_flash (h : Mist fineRate e s 0 v
      (fun x => onOne flash (Lines.inside t x) (y x).V.U))
    (hv : 2 ≤ v) (hi : 2+b/10 ≤ v) : Test t z y := by
  have d := h.bi fineShort bi.contract4 ((beam_spot t).rate qstep)
  refine (delta t hz ht hv (.inr (.inr hi)) d).congr ?_
  filter_upwards [illum t hz, illum t hz.middle] with _ a b
  simp only [shift, Split.e, speed_flash a, speed_flash b]
  rfl

variable [Sym.API] [ReductionAPI] [KernelRodAPI] [LinearAPI] [Plates]

lemma Head.gain (hR : Responds R) (hf : Head fineRate t f) : Test t z (R param f) := by
  obtain ⟨y,_,hd,he,hg⟩ := hf.advance fineShort
  have qh := hR.fault hf.whole.quiet
  have hv : 2 ≤ 2+(fineRate-q) := by rarith [fineShort.lo]
  have hi : 2+b/10 ≤ 2+(fineRate-q) := by
    unfold fineRate Tube.q
    linarith only [Setup.b_le]
  have a := test_flash t hz ht hg hv hi
  have d : Test t z (R param f - y) :=
    test_fault (test t hz) fineShort hv
      (fun _ => Well.test t hz ht hv (.inr (.inr hi)))
      (filter_all _ => (¡qh).pay ¡sound ¡he) hd
  simpa only [sub_add_cancel] using (test t hz).add d a

lemma Responds.variation (hR : Responds R)
    (hq : Ev (Quiet f)) (hp : Ev (past.EqOn f 0)) (hf : Directed f) :
    Test t z (R param f) := by
  have use {v : ℝ} (hv : 2 ≤ v) {e s : Bool}
      (hc : e = true ∨ t ≠ s ∨ 2+b/10 ≤ v) {g} :=
    test_input (test t hz) fineShort hv (fun _ => Well.test t hz ht hv hc) hR (f := g)
  have hi : 2+b/10 ≤ 2.5 := by linarith only [Setup.b_le]
  refine ((test t hz).additive R).directed fineShort
    (fun _ _ => use (by norm_num) (.inr (.inr hi)))
    (fun _ _ => use le_rfl (.inl rfl))
    (fun s _ h => ?_) hq hp hf
  rcases eq_or_ne t s with rfl | hn
  · exact h.gain t hz ht hR
  · exact use le_rfl (.inr (.inl hn)) h.input

omit hz ht [Pick]

/-! ## Conclusion -/

/-- Physical response (drop auxiliary fields). -/
def physical (R : Response) : Solver := fun p =>
  { toFun := fun g => State.V ∘ R p g
    map_add' := fun _ _ => by rw [map_add]; rfl
    map_smul' := fun _ _ => by rw [map_smul]; rfl }

lemma Responds.works (hR : Responds R) : Works (physical R) where
  family := by
    filter_upwards [hR.family] with _ h g hg hq
    exact (h g hg hq).map (L := State.V) vlin
  solves := by
    intro _
    filter_upwards [hR.solves,sound] with _ h L g hq
    obtain ⟨hy,hfix,hp⟩ := h g hq
    rw [show physical R param g = State.V ∘ R param g from rfl]
    refine ⟨hy.map (L := State.V) vlin, ?_, fun hg x hx => congrArg State.V (hp hg hx)⟩
    have safe : ∀ x ∈ slab, coframe 0 refSol (R param g) x ∈ port.range := by
      rw [coframe_ref]; exact fun _ => L.mem
    have red := ReductionAPI.reduced L.toSpan 0 L.refFine hq hy safe hfix
    rw [coframe_ref,ReductionAPI.diffT_zero] at red
    exact red
  softens := by
    intro _ _
    have := plates
    exact hR.softens
  variation := by
    intro _ _ hq hpast hf s _ hz ht
    have := plates
    exact hR.variation s hz ht hq hpast hf

omit [Setup] [Ready]

lemma proof : SoftAPI := by
  refine ⟨?_⟩
  intro _ _
  obtain ⟨_,h⟩ := LinearAPI.solve
  exact ⟨_,h.works⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Soft.proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft
