module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Pigment
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Leading response

We finish analyzing the clean reel.

* `Day.Scene` gives balance with any reader. Thus given such scenes on
  a speck (`Light`), full control of the clean sharp Wick plate.
* At unit q the diffuse ray action is exactly a sum of short brushes.
* The contribution from each slot to first order in the reader
  is nearly i times brush times seed; these add over the slots in
  the normalized product.
* Higher contractions and fringe don't figure in the leading
  prediction. With enough frequency, this gives the desired
  gain of accuracy, even differentiating once.
* Reader polynomiality at mark.
* Exact echo invariance and stability of raw prediction.

Also some helpers for leading slot normalization in comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY
open Cal Stab Code Geo
variable [Scale] [Fact Scale.Ok]

lemma Match.mono {X : Type} [NormedAddCommGroup X] {x y : Hy X} {p q : Hy ℝ}
    (h : Match p x y) (e : Ev (q ≤ p)) : Match q x y :=
  ⟨h.one,h.two,h.cost.mono e⟩

namespace Roll

section
variable {n : ℕ} (D : Roll n) (z : W)

/-- Normalization at slot center; doesn't include any frost. -/
def lit (i : ℕ) := Real.exp (-D.light z i) * D.pull i (z,D.p z i)

def pick (A : Cast) (i : ℕ) := A (D.pulse i) (D.atMix z i)

omit [Scale] [Fact Scale.Ok] in
lemma lit_eq (A : Cast) (i : ℕ) :
    D.leading z A i = D.frost z i (D.p z i) • D.lit z i • D.pick z A i := by
  rw [leading, slot, lit, mul_smul, smul_comm]; rfl

end

variable [Gait] {n i : Hy ℕ} {p q : Prop} {o d : Hy ℝ} {D E : Family (Roll n)} {z : Hy W}

lemma Rig.lit (h : Rig p o D z) (e : Ev (i ≤ n)) :
    Silk p (fun z => D.lit z i) z :=
  ((h.light e).act (.of_lim (h.limited e))
    (fun _ _ => contDiffAt_id.neg.exp)).mul
    ((h.pull (.refl _)).after ((Silk.id h.here).prod (h.p i)) (.of_forall rfl))

lemma Sync.lit (h : Sync p q o d D E z) (e : Ev (i ≤ n)) :
    Match d (D.lit z i) (E.lit z i) :=
  (match_smooth h.rate (h.light e).cost (.of_lim (h.l.limited e))
    (fun _ _ => contDiffAt_id.neg.exp)).mul (h.atP e).pull

end Roll

namespace Day

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

omit [Scale] [Fact Scale.Ok]

def dip (m : Fld) (i : ℕ) := brush D.τ m ((D.white n).atMix z i)

def swab (m : Fld) := (D.white n).leading z (D.sw m)

lemma lit (A : Cast) (i : ℕ) :
    (D.white n).leading z A i = (D.white n).lit z i • (D.white n).pick z A i := by
  rw [Roll.lit_eq,D.frost,one_smul]

lemma tile (m : Fld) :
    (fun i => (D.roll n m).reel.tile z i 0) = D.swab n z 0 := by
  funext i
  rw [Roll.tile_zero,D.roll_leading,D.roll_cast]; rfl

lemma tilt (m : Fld) (i : ℕ) :
    (D.roll n m).reel.tilt z i 0 = D.swab n z m i - D.swab n z 0 i := by
  rw [Roll.tilt_zero,D.roll_leading,D.roll_flash]
  simp only [swab,D.lit,Roll.pick,Pi.sub_apply,smul_sub]

end

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}
namespace Scene
variable [Tempo] [BuiltOK] (h : Scene o D n z)
include h

lemma seed_jet (e : Ev (i ≤ n)) : Thread fine 0 0 (fun z => D.seeds n z i) z :=
  ((h.white.lit e).smul (h.white.run i (h.main (h.ready e) _))).sharp.congr
    (.of_forall (.of_forall (fun _ => D.lit ..)))

lemma little (e : Ev (i ≤ n)) : Ev (rad ((D.white n).atMix z i).2.2.1 ≤ 0.13) :=
  (h.frame e).ahead.mono fun e => e.trans (by norm_num)

lemma dip (r : ReadCost 0 m) (e : Ev (i ≤ n)) :
    Thread fine 0 0 (fun z => D.dip n z m i) z :=
  (h.white.run i (.pen (h.story.brush_jet (h.ready e).asking r (h.little e)))).sharp

lemma swab (r : ReadCost 0 m) (e : Ev (i ≤ n)) :
    Cost 1 (D.swab n z m i - (1 + Complex.I * ↑(D.dip n z m i)) • D.seeds n z i) := by
  have a := ((h.pigment (h.ready e) ((D.white n).pulse i)).compare r (h.little e)).val
  refine ((h.white.lit e).val.smul_left a).of_eq ?_
  refine Ev.of_forall ?_
  intro
  rw [Day.swab,seeds,D.lit,D.lit,smul_comm (1 + _),← smul_sub]
  rfl

lemma paler (e : Ev (i ≤ n)) : Cost 1 (D.swab n z 0 i - D.seeds n z i) := by
  simpa [Day.dip,brush_zero] using h.swab .zero e

lemma length : ↑(n+1 : ℕ) ≲[sub] 1 := h.white.lens.length_sub

variable [AngleAPI]

lemma swab_held : Held n (D.swab n z 0) :=
  h.held.transfer h.length (scaleOk.strict_rpow (.const 1) (.of_forall one_pos))
    (fun _ e => (h.paler e).bound)

lemma strand :
    Match 1 (strand 0 (n+1) (D.swab n z 0)) (strand 0 (n+1) (D.seeds n z)) :=
  let e : Ev (0 ≤ n+1 ∧ n+1 ≤ n+1) := .of_forall ⟨Nat.zero_le _, le_rfl⟩
  ⟨.of_one (h.swab_held _ _ e), .of_one (h.held _ _ e),
    h.held.strand_diff h.swab_held h.length (fun _ e => (h.paler e).bound) e⟩

lemma balance (r : ReadCost 0 m) : Reel.Balanced (D.roll n m).reel z := by
  refine (h.stocked r).lens.balanced ?_ ?_
  · simp only [Day.roll_aura]; exact h.aura.1.mono level_le_sub
  · simp only [Day.roll_leading,Day.roll_cast]; exact h.swab_held

end Scene

def Light (o : Hy ℝ) (D : Hy Day) (n : Hy ℕ) (z : Hy W) : Prop :=
  ∀ w : Hy W, Speck z w → Scene o D n w

lemma Success.light [NegAPI] (g : Success o D n) : Aperture (Light o D n) :=
  g.scene.loupe.mono fun _ w y s => w y s.mic

namespace Light
variable (h : Light o D n z)
include h

section

omit [Fact Scale.Ok]
lemma scene : Scene o D n z := h _ (.refl _)

lemma move {w : Hy W} (s : Speck z w) : Light o D n w := fun _ t => h _ (s.trans t)

end
variable [Tempo] [BuiltOK]

lemma loupe (r : ReadCost 0 m) : Roll.Loupe False (D.roll n m) z :=
  fun w s => ((h w s).stocked r).lens

lemma gain (r : ReadCost 0 m) : (D.roll n m).reel.gain⁻¹ ≲[sub] 1 := (h.loupe r).lens.gain

variable [AngleAPI]

lemma grain (r : ReadCost 0 m) :
    Reel.Grain (D.roll n m).reel z 1 (giant 1413) :=
  (h.loupe r).sharp (h.scene.balance r)

lemma plate (r : ReadCost 0 m) : Jet (giant 1410) 0 0 (D.plate n m) z :=
  (h.grain r).plate (h.gain r)

lemma primary : Thread fine 0 0 (D.primary n) z := by
  intro k s
  have p := sub_powers (s.mono fine.hi)
  let X : Hy (W → W) := zoom z (hh ^ (0 : ℝ))
  have b : Threaded sub k (n+1) (fun w => D.seeds n (X w)) := by
    refine .of_anchor p h.scene.length _ h.scene.held ?_ (X := 0) (by ugrow []) ?_
    · intro i e
      simpa only [X,zoom,Real.rpow_zero] using
        (h.scene.seed_jet (e.mono Nat.lt_succ_iff.mp) k s).zoom
    · intro i _
      simp only [X,zoom_zero,sub_self,norm_zero]; exact .rfl
  apply Jet.of_zoom
  exact (mend_csmul p ((h.loupe .zero).grain
    (h.scene.balance .zero) .sharp s).aura_jet b.whole).mono
    (by simp only [Real.rpow_zero]; ugrow [])

end Light
end Day
namespace Day
open Bichar EAlg.Reduced

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

omit [Scale] [Fact Scale.Ok]

def flush (m : Fld) := (z .q) * D.bow.diffuse (blank D.τ) m (pose z)

def variation (m : Fld) (z : V 4) := fderiv ℝ decode (blank D.τ z) (m z)

def part (m : Fld) (i j : ℕ) :=
  action (picture (blank D.τ)) (D.variation m) (D.atTime n z i) (D.point n z i) (D.atTime n z j)

namespace Path
variable {D n z} {m : Fld} {i j : ℕ} (h : Path D n z)
include h

lemma thru (a : i ≤ n+1) :
    Bichar.Through (picture (blank D.τ)) strip (D.atTime n z 0) (D.point n z 0) (D.atTime n z i) :=
  h.carrier.picture_iff.mpr (h.through (Nat.zero_le _) a)

lemma variation (r : Continuous m) {x : V 4} (hx : x ∈ strip) :
    ContinuousAt (D.variation m) x := by
  have a : ContinuousAt (blank D.τ) x := by
    simpa only [picture, encode_decode] using
      (encode_cd (h.carrier.reg_picture hx).cd (decode_pos _).ne').continuousAt
  have c : ContDiffAt ℝ 1 decode (blank D.τ x) := decode_cd contDiffAt_id
  exact ((c.continuousAt_fderiv one_ne_zero).comp a).clm_apply r.continuousAt

lemma part (r : Continuous m) (a : i ≤ n+1) (b : j ≤ n+1) :
    D.part n z m i j = D.part n z m 0 j - D.part n z m 0 i := by
  have e := (h.thru a).lives.action_comp (h.thru b).lives
    (fun _ g => h.variation r ((h.thru a).mem _ g))
    (fun _ g => h.variation r ((h.thru b).mem _ g))
  rw [h.carrier.ray_picture (h.through (Nat.zero_le _) a),h.ray] at e
  exact eq_sub_of_add_eq' e

lemma dip (m : Fld) (e : i ≤ n) :
    D.dip n z m i = -(z .q) * D.part n z m i (i+1) := by
  rw [Day.dip, brush]
  change -action _ _ _ (D.launch n z i) _ = _
  rw [h.launch i e,action_rescale h.q,neg_mul]
  rfl

open Finset in
lemma flush (r : Continuous m) : D.flush z m = ∑ i ∈ range (n+1), D.dip n z m i := by
  have zero : D.part n z m 0 0 = 0 :=
    (h.part r (Nat.zero_le _) (Nat.zero_le _)).trans (sub_self _)
  symm
  calc
    _ = ∑ i ∈ range (n+1), -(z .q) * (D.part n z m 0 (i+1) - D.part n z m 0 i) :=
      sum_congr rfl fun i e => by
        have a := mem_range.mp e
        rw [h.dip m (Nat.lt_succ_iff.mp a),h.part r a.le a]
    _ = _ := by
      rw [← mul_sum, sum_range_sub,zero,sub_zero,Day.part,point,line,Bow.path,
        D.left,D.right,Bichar.ray_self,Day.flush,Bow.diffuse,neg_mul,mul_neg]
      rfl

end Path
end
end Day

namespace Day
open scoped FilterAll

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}
variable [Tempo] [BuiltOK]

lemma Scene.flush (h : Scene o D n z) (r : ReadCost 0 m) :
    Ev (D.flush z m = ∑ i ∈ Finset.range (n+1), D.dip n z m i) :=
  filter_all _ => (¡h.path).flush (¡r.cd).continuous

lemma Light.flush (h : Light o D n z) (r : ReadCost 0 m) :
    Thread fine 0 0 (fun z => D.flush z m) z := by
  intro k s
  refine ((Jet.sum (s := Finset.range (n+1)) (f := fun i z => D.dip n z m i) (b := 0)
    (fun i e => h.scene.dip r (e.mono fun e => Nat.lt_succ_iff.mp (Finset.mem_range.mp e)) k s)
    (by simpa using h.scene.length)).congr_cost (.of_forall (add_zero _))).congr ?_
  exact Speck.eventually fun _ s => (h _ s).flush r

end Day
namespace Day
def vert : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

omit [Scale] [Fact Scale.Ok]

def lift (m : Fld) := 1 + vert (D.flush z m)

def response (m : Fld) := D.lift z m • D.primary n z

end

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}
variable [Tempo] [BuiltOK] [AngleAPI]
namespace Light

variable (h : Light o D n z)
include h

omit [AngleAPI] in
lemma lift (r : ReadCost 0 m) : Thread fine 0 0 (fun z => D.lift z m) z :=
  (Thread.const (.const _)).add ((h.flush r).map vert)

lemma response (r : ReadCost 0 m) : Thread fine 0 0 (fun z => D.response n z m) z :=
  (h.lift r).left (ContinuousLinearMap.lsmul ℝ ℂ) h.primary

omit [AngleAPI] in
lemma tilt (r : ReadCost 0 m) (e : Ev (i ≤ n)) :
    Cost 1 ((D.roll n m).reel.tilt z i 0 - vert (D.dip n z m i) • D.swab n z 0 i) := by
  have b := (Cost.const 1).add ((h.scene.dip r e).map vert).val
  refine ((h.scene.swab r e).sub (b.smul_left (h.scene.paler e))).of_eq (.of_forall ?_)
  intro
  rw [D.tilt,smul_sub]
  rw [show Complex.I * ↑(D.dip n z m i) = vert (D.dip n z m i) from rfl]
  rw [sub_sub_sub_cancel_right,add_smul,one_smul,sub_add_eq_sub_sub]

lemma lead (r : ReadCost 0 m) :
    Match 1
      (thread 0 (n+1) (D.swab n z 0) (fun i => (D.roll n m).reel.tilt z i 0))
      (D.lift z m • strand 0 (n+1) (D.seeds n z)) := by
  have w := (Match.same (h.lift r).val).smul h.scene.strand
  refine (Saving.match_of ⟨.const _,.of_forall one_pos⟩ w.one
    ((Cost.of_bound (Reel.lead_thread h.scene.length h.scene.swab_held
      (d := fun i => (D.roll n m).reel.tilt z i 0) (fun i => vert (D.dip n z m i))
      (fun i e => (h.tilt r e).bound))).of_eq ?_)).tri w
  filter_upwards [h.scene.flush r] with _ f
  rw [Day.lift,f,map_sum]

lemma sheen (r : ReadCost 0 m) : Match overshoot ((D.roll n m).reel.sheen z)
    ((D.white n).reel.aura z) := by
  have f := (h.loupe r).lens.fringe
  have b := Saving.match_of (d := overshoot) ⟨by upar,by upar⟩ (.const _)
    (Roll.cis_diff (f.sub .zero))
  refine ((Match.same (.of_one (h.scene.balance r).aura)).smul b).congr (.of_forall rfl)
    (.of_forall ?_)
  intro; rw [D.roll_aura n m,show cis 0 = 1 by simp [cis],smul_eq_mul,mul_one]

lemma leading (r : ReadCost 0 m) :
    Cost overshoot ((D.roll n m).reel.rub z 0 - D.response n z m) := by
  refine ((h.sheen r).smul ((h.lead r).mono (by upar))).cost.of_eq (.of_forall ?_)
  intro; rw [Reel.rub_zero,D.tile,Day.response,Day.primary,Roll.primary,smul_comm (D.lift z m)]
  rfl

lemma color (r : ReadCost 0 m) (b : ExactCost (-1) D.K) :
    Cost overshoot (D.plate n m z - D.response n z m) := by
  have x : Cost overshoot ((D.roll n m).reel.gain⁻¹) :=
    ((b.mul ((b.rpow (.const (-0.4))).pow (.const 2))).inv.cost.mono (by upar))
  refine Cost.tri ?_ (h.leading r)
  have w := ((h.grain r).rubs_tail (d := 0) (j := inkDepth) (h.gain r)
    (by upar) (by upar)).val
  simp only [zoom_zero] at w
  exact w.trans x.real

end Light

namespace Success

variable [NegAPI] (h : Success o D n)
include h

lemma paint (r : ReadCost 0 m) (b : ExactCost (-1) D.K) :
    Jet 1 0 pigmentGain (fun z => D.plate n m z - D.response n z m) mark :=
  rebate (b := overshoot) (a := 0) (0.01 / Param.Λ) (by upar) (.const 6) (by upar)
    (by upar) (by upar) (fun z e =>
      let g := h.light.mark e
      ⟨((g.plate r).of_le (by upar)).sub (g.response r 6 (.const _)), (g.color r b).bound⟩)

omit [Tempo] [BuiltOK] [AngleAPI] in
lemma light_mark : Light o D n mark :=
  h.light.mark (by simp only [sub_self,norm_zero]; ugrow [])

lemma coeff (r : ReadCost 0 m) (l : Hy (Multiset Arg)) (e : Ev (l.card ≤ inkDepth)) :
    ‖(D.plate n m).coeff l‖ ≲[sub] 1 := by
  simpa only [Real.rpow_zero] using Reel.coeff_bound ((h.light_mark.plate r).of_le (by upar)) l e

end Success
end Day
namespace Day

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

omit [Scale] [Fact Scale.Ok]

def dazzle (m : Fld) : Reel.Wand := fun z => (D.white n).slot z (D.sw m - D.sw 0)

lemma reel (m : Fld) :
    (D.roll n m).reel = (D.white n).reel.tint (D.dazzle n m) := by
  rw [D.roll_eq n m, Roll.tinted_reel]; rfl

end

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}

namespace Success
variable [NegAPI] [Tempo] [BuiltOK] [AngleAPI] (h : Success o D n)
include h

lemma poly (l : Hy (Multiset Arg)) (e : Ev (l.card ≤ inkDepth)) :
    ReadPoly (fun m => (D.plate n m).coeff l) := by
  suffices a : ReadPoly (fun m => ((D.white n).reel.tint (D.dazzle n m)).plate.coeff l) by
    simpa only [plate,← Day.reel] using a
  refine Reel.tint_poly _ (h.light_mark.gain .zero) (fun z s m r => ?_) ?_ l e
  · simp only [← Day.reel]; exact (h.light.mark s).grain r
  intro u v t a b _ z s i e x p
  have g := (h.light.mark s).scene.white.frame e (.of_cost p.bound (.const 1) (.of_forall one_pos))
  let y : Hy Args := (D.white n).track i (z,x)
  let j : Hy Bool := (D.white n).pulse i
  have w : Ev (D.sw (t • u + v) j y = t • (D.sw u j y - D.sw 0 j y) + D.sw v j y) :=
    ((h.pigment g.ready j).affine a b t).mono fun r => r.eq_of_nhds
  filter_upwards [w] with _ r
  change D.sw (t • u + v) _ ((D.white n).N.mix _ _ _) = _ at r
  simp only [dazzle,Roll.slot,Pi.sub_apply,D.frost,one_smul]
  rw [r,sub_self,smul_zero,sub_zero,add_sub_assoc,smul_add,smul_comm]
  rfl

end Success
end Day

section

omit [Scale] [Fact Scale.Ok]
lemma repack_zero : repack 1 0 = mark := by simp [repack, mark]

lemma repack_tint (src : Bool) (x : ℝ) :
    repack 1 (tintAim src x) = mark + x • Pi.single (tintArg src) 1 := by
  funext a
  cases src <;> cases a <;> simp [repack,tintAim,tintArg,pack,mark,Pi.single_apply]
  all_goals
    rename_i i
    cases i using Fin.cases <;> simp [Pi.single_apply]
    rename_i i
    fin_cases i <;> rfl

lemma repack_add (w : Aim) :
    repack 1 w = mark + repackCLE (0,w) := by
  rw [← repack_zero, show repack 1 0 = repackCLE (1,0) from rfl,← map_add]
  simp; rfl

private lemma pigment_first {f g : Spool} {p : Aim → Proc}
    (a : DifferentiableAt ℝ f mark) (b : DifferentiableAt ℝ g mark)
    (e : p =ᶠ[𝓝 0] fun w => g (repack 1 w)) (src : Bool) :
    f.coeff {tintArg src} - deriv (fun x => p (tintAim src x)) 0 =
      pds [tintArg src] (f-g) mark := by
  let v : W := Pi.single (tintArg src) 1
  let l : ℝ → W := fun x => mark + x • v
  have dl : HasDerivAt l v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add mark)
  have t : Filter.Tendsto (tintAim src) (𝓝 0) (𝓝 0) := by
    have q := poseL.continuous.continuousAt.comp dl.continuousAt
    have w : tintAim src 0 = 0 := by simp [tintAim]
    simpa only [ContinuousAt,Function.comp_def,l,v,poseL_apply,← repack_tint,pose_repack,w] using q
  have c : HasFDerivAt g (fderiv ℝ g mark) (l 0) := by simpa [l] using b.hasFDerivAt
  rw [Spool.coeff_apply, HasDerivAt.deriv ((c.comp_hasDerivAt 0 dl).congr_of_eventuallyEq ?_)]
  · simp [pds_cons,pd,fderiv_sub a b,v]
  · filter_upwards [t.eventually e] with x h
    rw [h,repack_tint]
    rfl

end

variable {w : Hy Aim}

omit [Fact Scale.Ok] in
lemma tinyCost (e : ‖w‖ ≺[yc] 1) : Cost 0 w :=
  .of_one (e.bound.mono level_le_sub)

omit [Fact Scale.Ok] in
lemma repackNear (e : ‖w‖ ≺[yc] 1) : ‖repack 1 w - mark‖ ≺[yc] 1 := by
  let X := repackCLE.toContinuousLinearMap.comp (.inr ℝ ℝ Aim)
  have a : Mic 0 (X 0) (X w) := (Mic.of_zero (by simpa)).map X
  simpa only [repack_add,add_sub_cancel_left,map_zero,sub_zero] using! a.tiny

lemma repackJet (e : ‖w‖ ≺[yc] 1) :
    Thread fine 0 0 (repack 1) w :=
  ((Thread.const (.const 1)).prod (Thread.id (tinyCost e))).map repackCLE.toContinuousLinearMap
namespace Day

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

omit [Scale] [Fact Scale.Ok]

def raw (w : Aim) := D.primary n (repack 1 w)

omit [Built] [Master] in
lemma flush_repack (m : Fld) (w : Aim) :
    D.flush (repack 1 w) m = D.bow.diffuse (blank D.τ) m w := by
  simp [flush]

lemma response_eq (m : Fld) {w : Aim} {p : Aim → Proc} (e : p w = D.raw n w) :
    pigmentResponse p D.bow (blank D.τ) m w = D.response n (repack 1 w) m := by
  rw [pigmentResponse,e,response,lift,flush_repack]; rfl

end
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}
namespace Success
variable [NegAPI] [Tempo] [BuiltOK] [AngleAPI]
variable (h : Success o D n)
include h

lemma raw (e : ‖w‖ ≺[yc] 1) : Thread fine 0 0 (D.raw n) w :=
  (h.light.mark (repackNear e)).primary.comp (repackJet e)

omit [AngleAPI] in
lemma diffuse (r : ReadCost 0 m) (e : ‖w‖ ≺[yc] 1) :
    Thread fine 0 0 (D.bow.diffuse (blank D.τ) m) w :=
  (((h.light.mark (repackNear e)).flush r).comp (repackJet e)).congr
    (.of_forall (.of_forall fun _ => (D.flush_repack ..).symm))

lemma visible [Ink] [Pigment] (b : ExactCost (-1) D.K) (s : Hy Span) (i : Hy ℤ)
    (p : ∀ w : Hy Aim, ‖w‖ ≺[yc] 1 → Ev (Pigment.raw D.τ s w = D.raw n w))
    (f : Ev (∀ m l, Ink.jet D.τ s i m l = (D.plate n m).coeff l)) :
    Visible D.τ s i D.bow (clip (clean D.τ)) (blank D.τ) := by
  have g (m : Hy Fld) :
      Ev (pigmentResponse (Pigment.raw D.τ s) D.bow (blank D.τ) m =ᶠ[𝓝 0]
        fun w => D.response n (repack 1 w) m) :=
    Speck.eventually fun w e => (p w (by simpa using e.mic.tiny)).mono fun t => D.response_eq _ _ t
  refine ⟨fun {w} e => ?_,fun r _ e => (h.diffuse r e).atOne (.const 3),fun {m} r => ?_,
    fun {m} r a => ?_⟩
  · obtain ⟨k,kb,v⟩ := (h.light.mark (repackNear e)).scene.primary
    refine ⟨k,kb,?_⟩
    filter_upwards [p w e,v] with _ m t
    rw [m,Day.raw,t,pose_repack]
  · refine .trans (.of_ev_eq ?_) (h.paint r b).val
    filter_upwards [g m,f] with _ v f
    rw [f,v.eq_of_nhds,repack_zero,Spool.coeff_apply]
    simp
  · have w := (h.paint r b).val_pds (l := [tintArg a]) (.of_forall le_rfl)
    simp only [mul_zero,sub_zero] at w
    refine .trans (.of_ev_eq ?_) w
    filter_upwards [g m,f,((h.light_mark.plate r).of_le (show Ev (1 ≤ _) by upar)).cd,
      (h.light_mark.response r).cd 1] with _ v f x y
    rw [f,pigment_first (x.differentiableAt (by simp)) (y.differentiableAt (by simp)) v]
    rfl

end Success
end Day
/-! ## Echo of leading term -/
namespace Day

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

omit [Scale] [Fact Scale.Ok]

/-- Simple day echo data; D shifted from E. -/
structure MatchDay (D E : Day) (r : ℝ) : Prop where
  trial : D.τ = E.τ
  ask : D.ask = E.ask
  imp : D.imp = E.imp
  tick (i : ℕ) : D.tick i = E.tick i + r
  src : D.bow.src = E.bow.src.echo r
  dst : D.bow.dst = E.bow.dst.echo r
  start : D.bow.start = E.bow.start
  u : D.bow.u = E.bow.u

structure Reprise (D E : Day) (r : ℝ) : Prop extends MatchDay D E r where
  shift : Bichar.shift r D.bow.g = E.bow.g
  phase (s t : ℝ) : Master.phase (clean E.τ) (s+r) (t+r) = Master.phase (clean E.τ) s t
  lead (s t : ℝ) (x k : V 3) (imp : Bool) : k ≠ 0 →
    E.main imp (s+r,t+r,x,k) = E.main imp (s,t,x,k)

namespace Reprise
variable {D} {E : Day} {r : ℝ} (h : Reprise D E r)
include h

lemma srcFace : (D.film n).src = (E.film n).src.echo r := h.src

lemma dstFace : (D.film n).dst = (E.film n).dst.echo r := h.dst

lemma time (i : ℕ) : (D.film n).time z i = (E.film n).time z i + r := by
  rw [Negative.time,Negative.time,h.srcFace,h.dstFace]
  simp only [Face.center_echo,Pi.add_apply,tx_zero]
  split_ifs
  · exact add_right_comm ..
  · exact add_right_comm ..
  · exact h.tick _

lemma path (w : Aim) (s : ℝ) : D.bow.path w (s+r) = E.bow.path w s := by
  have e : D.bow.l w = E.bow.l w + r := by
    simp only [Bow.l,h.src,Face.center_echo,Pi.add_apply,tx_zero]; exact add_right_comm ..
  rw [Bow.path,Bow.path,h.start,e,← h.shift,Bichar.ray_shift]

lemma center : D.center n z = E.center n z := by
  simp only [Day.center,Negative.center,h.u,h.time,h.path]

lemma p (i : ℕ) : (D.white n).p z i = (E.white n).p z i :=
  congrArg (focusP i) (h.center n z)

lemma x (y : Y n) (i : ℕ) : (D.film n).x z y i = (E.film n).x z y i := by
  simp only [Negative.x,Negative.left,Negative.right,h.srcFace,h.dstFace,Face.pos_echo]

lemma S (s t : ℝ) : (D.film n).S (s+r) (t+r) = (E.film n).S s t := by
  simp only [film,h.trial]; exact h.phase ..

lemma H : (D.white n).reel.H z = (E.white n).reel.H z := by
  change (D.film n).H z (D.center n z) = (E.film n).H z (E.center n z)
  have g : (D.film n).phase z = (E.film n).phase z := by
    funext y
    simp only [Negative.phase, Negative.slot,Negative.read,h.time,h.x,h.S]
  unfold Negative.H Negative.grad
  rw [g,h.center]

omit h in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Day.white_N (F : Day) : (F.white n).N = F.film n := rfl

lemma mix (i : ℕ) : (D.white n).atMix z i =
    let y := (E.white n).atMix z i
    (y.1+r,y.2.1+r,y.2.2) := by
  simp only [Roll.atMix,white_N,Negative.mix,h.time,Negative.snd,Negative.right,h.dstFace,
    Face.pos_echo,h.p]

lemma j (i : ℕ) : (D.white n).j z i = (E.white n).j z i := by
  simp only [Roll.j,white_N,h.mix,sideJ,Band.J]
  unfold Band.y
  rw [h.S]

lemma light : (D.white n).light z = (E.white n).light z := by
  funext i; simp only [Roll.light,h.j,white_N,Negative.timer,h.time,add_sub_add_right_eq_sub]

lemma lit (i : ℕ) : (D.white n).lit z i = (E.white n).lit z i := by
  simp only [Roll.lit,h.light,h.p,Roll.pull,white_N,Negative.pull,h.srcFace]
  rfl

lemma aura : (D.white n).reel.aura z = (E.white n).reel.aura z := by
  have a : (D.white n).reel.ask = (E.white n).reel.ask := h.ask
  have b : (D.white n).reel.light z = (E.white n).reel.light z := h.light n z
  rw [Reel.aura,Reel.aura,Reel.total,Reel.total,h.H,a,b]

lemma primary (a : ∀ i ≤ n, ((E.white n).atMix z i).2.2.2 ≠ 0) :
    D.primary n z = E.primary n z := by
  rw [Day.primary,Day.primary,Roll.primary,Roll.primary,h.aura]
  refine congrArg _ (strand_congr fun i _ e => ?_)
  have m : D.main = E.main := by unfold main; rw [h.trial]
  have b : (D.white n).imp = (E.white n).imp := h.imp
  rw [D.lit,E.lit,h.lit,Roll.pick,Roll.pick,Roll.pulse,Roll.pulse,b,m,h.mix]
  exact congrArg _ (h.lead _ _ _ _ _ (a i (Nat.lt_succ_iff.mp e)))

end Reprise
end

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}

lemma echo [MasterSym] [Tempo] [BuiltOK] [NegAPI]
    {E : Hy Day} {r : Hy ℝ} {i : Hy ℤ}
    (a : Success o D n) (b : Success r E n) (p : Ev (MatchDay D E (cal.time i)))
    (e : ‖w‖ ≺[yc] 1) :
    Ev (D.raw n w = E.raw n w) := by
  have nz : Ev (∀ j ≤ n, ((E.white n).atMix (repack 1 w) j).2.2.2 ≠ 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun j => ((b.scene.mark (repackNear e)).ready j).nz
  filter_upwards [nz,p,a.bright.metric,b.bright.metric,b.story.echo,b.story.echo_phase,
    b.story.echo_lead] with _ nz p m d c v l
  refine Reprise.primary _ _ ⟨p,?_,v i,l i⟩ nz
  rw [m,d,p.trial,metric,← WJ.LC.met_shift,c]

end Day
/-! ## Moving the leading prediction -/

lemma ReadyArgs.near_lead [Gait] [Master]
    {o d : Hy ℝ} {c c' : Hy Coeff} {x y : Hy Args} {i j : Hy Bool}
    (a : ReadyArgs o x) (b : ReadyArgs o y)
    (g : Saving d) (n : ArtNear o c c' d) (r : Art o c')
    (p : Cost d (x - y)) (e : Ev (i = j)) :
    Match d (Ch.lead c i x) (Ch.lead c' j y) :=
  let s := a.pair g b p (fun _ u => (u.lead r i).sharp)
  ((g.match_of s.one (n.lead a.near a.asking i).val).tri s).congr
    (.of_forall rfl) (e.mono fun e => by rw [e])

omit [Fact Scale.Ok] in
lemma Negative.Gap.faces [Gait] [Master] {n : Hy ℕ} {M N : Family (Negative n)}
    {o d : Hy ℝ} {c c' : Hy Coeff} (h : Negative.Gap M N o c c' d)
    (a : Negative.Pre M o c) (b : Negative.Pre N o c') :
    Aperture (fun z =>
      PairFaces (FaceGear.Gap d M.src N.src) (FaceGear.Gap d M.dst N.dst) (pose z)) :=
  .of_patch (pair_faces (FaceGear.gap a.src b.src h.src) (FaceGear.gap a.dst b.dst h.dst))

namespace Day

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}

structure Shift (o : Hy ℝ) (D E : Hy Day) (n : Hy ℕ) : Prop where
  l : Success o D n
  r : Success o E n
  gap : Negative.Gap (D.film n) (E.film n) o (clean D.τ) (clean E.τ) 0.7
  K : Ev (D.K = E.K)
  ask : Ev (D.ask = E.ask)
  δ : Ev (D.δ = E.δ)
  imp : Ev (D.imp = E.imp)

namespace Shift
variable [Tempo] [BuiltOK] [NegAPI]
variable {E : Hy Day} (h : Shift o D E n) (s : ‖w‖ ≺[yc] 1)
include h s

lemma sync : Roll.Sync False False o 0.7 (D.white n) (E.white n) (repack 1 w) := by
  have p : Saving 0.7 := ⟨.const _,by upar⟩
  obtain ⟨a,c,d,e⟩ := NegAPI.compare h.r.base h.l.base h.gap p.tiny
  have t := repackNear s
  exact ⟨(h.l.scene.mark t).white, (h.r.scene.mark t).white, p, e _ (Aperture.marked c d t),
    h.K,h.ask,h.δ,h.imp,(h.gap.faces h.l.base.toPre h.r.base.toPre).mark t,
    fun u => Thread.pen (h.gap.art.phase u.near u.asking)⟩

lemma seed (e : Ev (i ≤ n)) :
    Match 0.7 (D.seeds n (repack 1 w) i) (E.seeds n (repack 1 w) i) :=
  let g := h.sync s
  ((g.lit e).smul ((g.l.ready e).near_lead (g.r.ready e) g.rate h.gap.art
    (h.r.story.art o) (g.mix e) (g.pulse i))).congr
    (.of_forall (D.lit ..)) (.of_forall (E.lit ..))
variable [AngleAPI]

lemma cost : Cost 0.6 (D.raw n w - E.raw n w) :=
  let l := h.l.scene.mark (repackNear s)
  let r := h.r.scene.mark (repackNear s)
  let e : Ev (0 ≤ n+1 ∧ n+1 ≤ n+1) := .of_forall ⟨Nat.zero_le _, le_rfl⟩
  Roll.smul_cost_diff (.of_one (l.balance .zero).aura)
    (.of_one (r.held _ _ e)) (((h.sync s).register.aura (r.balance .zero)).mono (by upar))
    (Cost.mono (r.held.strand_diff l.held r.length (fun _ e => (h.seed s e).cost.bound)
      e : Cost 0.7 _) (by upar))

lemma stable : JetAt sub 1 (hh ^ (0.1 : ℝ)) (D.raw n - E.raw n) w := by
  rw [← Jet.zero_iff]
  refine Thread.improve (t := fine) ?_ (.const 0) (.const 0.6) (.const _) (by upar) 1 (.const _)
  have b : Mic 0 0 w := Mic.of_zero (by simpa using s)
  intro y e
  have u : ‖y‖ ≺[yc] 1 := by simpa using (b.trans e.mic).tiny
  exact ⟨(h.l.raw u).sub (h.r.raw u), h.cost u⟩

end Shift
end Day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
