module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Vary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.CartoonClose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUTrialLip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumReaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The clean cartoon, polarization, and the actual coefficients

Here the clean coefficient satisfies the slab estimates at every time
and we can perturb by the reader variation. So we get clean wave
fronts and symbol estimates, along with the echo symmetry. To
identify the leading symbol in a wash we transport the phase
variation formula to the decoded metric on the chamber.

Next, we obtain `AngleAPI` by using the lease: we arrange
compactness for the energy data, then apply the sharp transport and
polarization identities on passages through the chamber.

We give the actual coefficient estimates for use in the sketches,
set up the collar, and compare against a clean station, also
for the predicted variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab WJ Filter Set WJ.LC WKB
open scoped ContDiff Topology
local notation "sm" => Budget.level YY

section
attribute [local instance] makeGait makeTempo makeMaster

/-! ## On the strip -/

open EAlg.Reduced (decode body den psym)

structure Striped (c : Coeff) (u : Fld) : Prop where
  good {z} : z ∈ strip → Reduced.Good (u z)
  reg {z} : z ∈ strip → ContDiffAt ℝ 2 u z
  principal {z} : z ∈ strip → (clip c z).a = psym (u z)

variable {c : Coeff} {u : Fld}
namespace Striped
variable (h : Striped c u) {z : V 4}
include h

lemma normalized (hz : z ∈ strip) :
    metric c z = den (u z) • costume u z := by
  rw [metric,met,h.principal hz,Reduced.inv_psym (h.good hz)]

lemma carrier : Carrier (metric c) u where
  good := h.good
  normalized := h.normalized
  reg_costume hz :=
    ⟨mat.contDiff.comp_contDiffAt _ (Reduced.body_cd (h.reg hz)),
      (isOpen_strip.eventually_mem hz).mono fun _ hy => h.good hy⟩
  reg_picture hz :=
    ⟨Reduced.decode_cd (h.reg hz),
      (isOpen_strip.eventually_mem hz).mono fun _ hy =>
        Sliced.smul (h.good hy) (Real.exp_pos _)⟩
  reg hz := by
    have c1 := mat.contDiff.comp_contDiffAt _ (Reduced.body_cd (h.reg hz))
    have c2 := Reduced.den_cd (h.reg hz) (h.good hz)
    refine ⟨(c2.smul c1).congr_of_eventuallyEq
      ((isOpen_strip.eventually_mem hz).mono fun _ hy => h.normalized hy), ?_⟩
    filter_upwards [isOpen_strip.eventually_mem hz] with y hy
    rw [h.normalized hy]
    exact Sliced.smul (h.good hy) (h.good hy).den_pos

end Striped

private lemma ham_diff {p : V 3} (np : p ≠ 0) {u : Ten ℝ}
    {g : Ten ℝ → Mat 4 4} (dg : DifferentiableAt ℝ g u)
    (sg : ∀ᶠ x in 𝓝 u, Sliced (g x)) (v : Ten ℝ) :
    hamVar (g u) p (fderiv ℝ g u v) =
      fderiv ℝ (fun y => ham (g y) p) u v := by
  simpa using (fderiv_ham_apply dg (differentiableAt_const p) sg np v).symm

private lemma ham_decode {u : Ten ℝ} (h : Reduced.Good u) {p : V 3} (np : p ≠ 0)
    (v : Ten ℝ) :
    hamVar (psym u)⁻¹ p (fderiv ℝ (fun x => (psym x)⁻¹) u v) =
    hamVar (decode u) p (fderiv ℝ decode u v) := by
  have good : ∀ᶠ x in 𝓝 u, Reduced.Good x := Reduced.isOpen_good.eventually_mem h
  have ps : DifferentiableAt ℝ psym u :=
    (Reduced.psym_cd (n := 1) contDiffAt_id h).differentiableAt one_ne_zero
  have iv := differentiableAt_matrix_inv h.goodA.1.det_ne
  rw [ham_diff np (g := fun x => (psym x)⁻¹) (iv.comp u ps) _,
    ham_diff np (g := decode) _ _]
  · congr 1
    apply EventuallyEq.fderiv_eq
    filter_upwards [good] with x hx
    rw [Reduced.inv_psym hx, ham_scale hx.den_pos,decode, ham_scale (Real.exp_pos _)]
  · exact (Reduced.decode_cd (n := 1) contDiffAt_id).differentiableAt one_ne_zero
  · exact good.mono fun _ h => h.sliced.smul (Real.exp_pos _)
  · filter_upwards [good] with x hx
    rw [Reduced.inv_psym hx]
    exact hx.sliced.smul hx.den_pos
namespace Striped

variable (h : Striped c u) {d : Coeff} {m : Fld}
include h

lemma ham_eq {p : V 3} (np : p ≠ 0) {z : V 4} (hz : z ∈ strip)
    (sym : (d z).a = fderiv ℝ psym (u z) (m z)) :
    hamVar (metric c z) p (varMet (fun r => met (bend (clip c) d r)) 0 1 z) =
    hamVar (picture u z) p (fderiv ℝ decode (u z) (m z)) := by
  have hu := h.good hz
  unfold metric varMet met picture
  rw [h.principal hz, ← ham_decode hu np]
  change hamVar _ p (fderiv ℝ (fun r => ((clip c z).a + r • (d z).a)⁻¹) (0 : ℝ) 1) = _
  have ps : DifferentiableAt ℝ psym (u z) :=
    (Reduced.psym_cd (n := 1) contDiffAt_id hu).differentiableAt one_ne_zero
  have iv := differentiableAt_matrix_inv hu.goodA.1.det_ne
  rw [h.principal hz, fderiv_fun_comp _ iv ps]
  congr 1
  rw [ContinuousLinearMap.comp_apply, ←sym]
  have line : HasDerivAt (fun r : ℝ => psym (u z) + r • (d z).a) (d z).a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (d z).a).const_add (psym (u z))
  exact (HasFDerivAt.comp_hasDerivAt _ (l := fun y => y⁻¹) (by simpa using iv.hasFDerivAt)
    line).deriv

lemma action_eq {s t : ℝ} {e : Phase}
    (p : Through (metric c) strip s e t)
    (sym : ∀ r ∈ uIcc s t, let z := tx r (ray (metric c) s e r).1
      (d z).a = fderiv ℝ psym (u z) (m z)) :
    action (metric c) (varMet (fun r => met (bend (clip c) d r)) 0 1) s e t =
    action (picture u) (fun z => fderiv ℝ decode (u z) (m z)) s e t := by
  apply intervalIntegral.integral_congr
  intro r hr
  have p' := p.sub hr
  dsimp only
  rw [h.carrier.ray_picture p']
  exact h.ham_eq p'.lives.finish.2 p'.finish (sym r hr)

end Striped

/-! ## Clean estimates -/

lemma paper_health : Ev (paper+1 ≤ health+100) := by upar
lemma paper_reader : Ev (paper+1 ≤ kReader - 2) := by upar

lemma border_mark : Border 0.1303 0.1308 where
  std1 := .const _
  std2 := .const _
  range := .of_forall (by intro; norm_num [Rcpu])

variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.Program] [DrumClean]
  {τ : Hy Trial} {s t : Hy ℝ} {z : Hy (V 4)}

abbrev Seed (τ : Hy Trial) : Prop := IsTiny τ.req

namespace Seed

variable (h : Seed τ)
include h

omit [DrumClean] [Scope] in
lemma ticket : CleanTicket (factory τ.req) := cleanTicket h

omit [DrumClean] [Scope] in
lemma inside (a : Ev (rad (sp z) ≤ 0.1329)) : CleanAt (factory τ.req) z :=
  h.ticket.atPoint (a.mono fun i => i.trans (by norm_num))

lemma striped : Ev (Striped (clean τ) (blank τ)) := by
  have a : Ev (∀ z ∈ strip, Reduced.Good (blank τ z) ∧ ContDiffAt ℝ 2 (blank τ) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun ez => by
      have g := h.inside (ez.mono fun e => (le_of_lt e).trans (by norm_num))
      exact g.good.ev_good.and ((g.field.of_le (j := 2) (.of_forall (by omega))).cd)
  exact a.mono fun i => ⟨fun e => (i _ e).1, fun e => (i _ e).2,
    fun e => by rw [clip_eq _ (le_of_lt e)]; rfl⟩

lemma echo :
    Ev (∀ i, Bichar.shift (cal.time i) (clip (clean τ)) = clip (clean τ)) := by
  filter_upwards [h.ticket.period,h.ticket.periodic_lin] with _ eq per i
  have n : Function.Periodic (clean τ) (tx (cal.time i) 0) := by
    rw [eq] at per
    simpa only [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul,smul_zero] using! per.zsmul i
  funext z
  unfold Bichar.shift clip spot
  simpa only [Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, ← tx_add] using!
    n (tx (z 0) (PDE.clipRad 0.1327 0.1328 (sp z)))

section
variable [Attic] [VaultOK] [CleanLease]

omit [DrumClean] [VaultOK] in
lemma saved (a : Ev (rad (sp z) ≤ 0.1329)) :
    Ev (Saved (clean τ) z) :=
  (CleanLease.stored h a).mono fun i => ⟨_,i⟩

variable [Scale] [Fact Scale.Ok]

lemma dew : Dew lot (clip (clean τ)) s :=
  dew_clip (fun _ _ a => ⟨h.saved a, (h.inside a).lin_jet.of_le paper_health⟩)

lemma plain : Plain (clip (clean τ)) s := h.dew.plain gate

lemma makes (o : Hy ℝ) : Art o (clean τ) :=
  art (fun _ _ => h.plain)

lemma along : Ev (∀ s e t, e.2 ≠ 0 → Along (clip (clean τ)) s e t) :=
  ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr (Deck.along_any fun _ _ => h.plain.deck)

end
end Seed

/-! ## Dye of the reader mark -/

abbrev dot : Hy (Trial → Fld → Coeff) :=
  fun τ m => clipMark (dlinT (factory τ.req) m)
namespace Seed

variable (h : Seed τ)
include h

lemma dot_sym (m : Hy Fld) :
    Ev (∀ z : V 4, rad (sp z) ≤ 0.1303 →
      (dot τ m z).a = fderiv ℝ psym (blank τ z) (m z)) :=
  ev_forall.mpr fun z => ev_imp.mpr fun a =>
    filter_all _ => by
      unfold dot
      rw [clipMark_disk ¡a]
      exact ¡((h.inside (a.mono fun i => i.trans (by norm_num))).dlin_symbol m)

abbrev dotMap : Hy (Trial → Fld →ₗ[ℝ] Coeff) :=
  fun τ => markL.comp (dlinExtT (factory τ.req))

variable {m n : Hy Fld}

lemma dot_eq (cd : Ev (ContDiff ℝ 2 m)) : Ev (dot τ m = dotMap τ m) := by
  filter_upwards [h.ticket.extends_touch,cd] with _ e c
  rw [dot, clipMark_lin,dotMap,LinearMap.comp_apply]
  congr 1
  funext x
  have a := e m x ⟨c.contDiffAt, fun _ _ _ => c.contDiffAt.of_le (by simp)⟩
  exact congrArg (fderiv ℝ Reduced.form.lin _) a.symm

lemma dot_zero : Ev (dot τ 0 = 0) := by
  simpa using (h.dot_eq (m := 0) (.of_forall contDiff_const))

variable [Scale] {a b : Hy ℝ}

omit h [DrumClean] [Scope] [Bench] [Stock] [Cal.Device] [Cal.Program] in
private lemma cd2 (e : ReadCost a m) : Ev (ContDiff ℝ 2 m) := by
  filter_upwards [e.cd,paper_reader] with _ c l
  exact c.of_le (by exact_mod_cast (show 2 ≤ kReader by omega))
lemma dot_linear (e : ReadCost a m) (f : ReadCost b n) (r : Hy ℝ) :
    Ev (dot τ (r • m + n) = r • dot τ m + dot τ n) := by
  have cd : Ev (ContDiff ℝ 2 (r • m + n)) :=
    filter_all _ => ((¡(cd2 e)).const_smul r).add ¡(cd2 f)
  exact filter_all _ => by
    rw [¡(h.dot_eq cd),¡(h.dot_eq (cd2 e)),¡(h.dot_eq (cd2 f)),map_add,map_smul]

variable [Fact Scale.Ok]

lemma dye (e : ReadCost a m) : Dye (dot τ m) s a := by
  simp only [dot, clipMark_eq]
  refine dye_crop border_mark fun z _ i => ?_
  have g := h.inside (i.mono fun x => x.trans (by norm_num))
  exact ⟨g.dlin_principal _, .of_jet (g.dlin_jet (e.voice.of_le paper_reader)) False.elim⟩

end Seed

/-! ## Recovering the brush on a short wave -/
omit [Bench] [Stock] [Scope] [Cal.Device] [Cal.Program] [DrumClean] in
lemma Crisp.displace {l : Coeff} {s t r : ℝ} {k : V 3} (x : V 3)
    (a : Crisp l s t k) (b : Crisp l s r k) :
    SmoothBranching.rad (project l s r k (label l (s,t,x,k))) ≤ SmoothBranching.rad x + 0.000002 := by
  have i := b.rad (label l (s,t,x,k))
  have j := a.rad (label l (s,t,x,k))
  rw [a.clear.forward,rad_sub_comm] at j
  linarith only [(rad_sub_rad_le _ _).trans i, (rad_sub_rad_le _ _).trans j]

section
variable [Attic] [VaultOK] [CleanLease] [Scale] [Fact Scale.Ok]
  {m n : Hy Fld} {x k : Hy (V 3)}

namespace Seed

local notation "l" => clip (clean τ)

variable (h : Seed τ) (p : Look s t x k)
include h p

lemma brush_at (e : ReadCost 0 m) (a : Ev (rad x ≤ 0.1301)) :
    Ev (brush τ m (s,t,x,k) = shade l (dot τ m) (s,t,x,k)) := by
  have q : Room l s := h.plain.room
  have cr : Ev (∀ r ∈ uIcc s t, Crisp l s r k) :=
    ev_forall.mpr fun r => ev_imp.mpr fun i => q.reaches .refl
      (filter_all _ => (abs_sub_left_of_mem_uIcc ¡i).trans ¡(p.d.bound)) p.ne
  filter_upwards [cr,a,q.stanza p.d p.ne,h.dew.mark gate (h.dye e) p.d p.ne (x := x),
      h.striped,h.dot_sym m] with _ cr a g mark col sym
  rw [mark,brush,front_eq,g.pos]
  have u (r) (i : r ∈ uIcc s t) : rad (sp (tx r
      (ray (metric (clean τ)) s (label l (s,t,x,k),k) r).1)) ≤ 0.1303 := by
    rw [sp_tx,metric]
    exact ((cr _ right_mem_uIcc).displace x (cr _ i)).trans (by linarith only [a])
  rw [show met l = metric (clean τ) by rw [metric]]
  congr 1
  refine (col.action_eq ⟨?_, fun r i => (u r i).trans_lt (by norm_num)⟩
    (fun r i => sym _ (u r i))).symm
  rw [metric]
  exact (g.clear.along _).lives

lemma brush_germ (e : ReadCost 0 m) (a : Ev (rad x ≤ 0.13)) :
    Ev (brush τ m =ᶠ[𝓝 (s,t,x,k)] shade l (dot τ m)) := by
  have eq : Ev (∀ᶠ z : Args in 𝓝 (s,t,x,k), rad z.2.2.1 ≤ 0.1301 →
      brush τ m z = shade l (dot τ m) z) :=
    Glint.eventually fun z hz => ev_imp.mpr (h.brush_at (p.move hz) e)
  filter_upwards [eq,a] with i eq a
  refine Eventually.mp ?_ eq
  exact (continuous_rad.comp continuous_snd.snd.fst).continuousAt.tendsto.eventually
    (ge_mem_nhds (a.trans_lt (by norm_num)))

lemma brush_jet (e : ReadCost 0 m) (a : Ev (rad x ≤ 0.13)) :
    Jet penOrd 0 0 (brush τ m) (s,t,x,k) :=
  ((p.shades gate h.dew (h.dye e)).congr (h.brush_germ p e a)).through pen_std (.of_forall le_rfl)

end Seed
end

/-! ## The swatch -/

omit [Cal.Device] [Cal.Program] [DrumClean] in
lemma swatch_eq [UIdx] (τ : Trial) {w : ℝ} (hw : 0 < w) (m imp) :
    swatch τ w m imp =
    dial (clip (clean τ)) (w • dot τ m) imp penDepth w⁻¹ := by
  rw [swatch, amp_eq (inv_pos.mpr hw), clipMark_lin,map_smul,dot,clipMark_lin]

section
variable [Attic] [VaultOK] [CleanLease] [Scale] [Fact Scale.Ok]
  {m n : Hy Fld} {x k : Hy (V 3)} {w : Hy ℝ}
namespace Seed

variable (h : Seed τ) (p : Look s t x k) (imp : Hy Bool)
  (pos : Ev (0 < w)) (v : w ≲[sub] hh ^ (1 : ℝ))
include h p pos v
lemma affine (e : ReadCost 0 m) (f : ReadCost 0 n) (r : Hy ℝ) :
    Ev (swatch τ w (r • m + n) imp =ᶠ[𝓝 (s,t,x,k)]
      r • (swatch τ w m imp - swatch τ w 0 imp) + swatch τ w n imp) := by
  have a := v.trans (Rate.strict (a := 1) ⟨.const _, .of_forall zero_lt_one⟩).bound
  have b := p.dial_affine gate h.dew ((h.dye e).scale a) ((h.dye f).scale a)
    (K := w⁻¹) (by simpa only [inv_inv]) r (imp := imp)
  exact filter_all _ => by
    simp only [swatch_eq _ ¡pos, ¡(h.dot_linear e f r), ¡(h.dot_zero), smul_zero, smul_add]
    rw [smul_comm w r]
    exact ¡b

lemma test : PigmentTest τ w imp s t x k where
  jet e := by
    have i := p.dial_bound gate h.dew pos v (.of_forall zero_le_one)
      (h.dye e) (imp := imp)
    refine (i.congr ?_).through pen_std (.of_forall le_rfl)
    exact pos.mono fun g => EventuallyEq.of_eq (swatch_eq _ g _ _)
  compare e a := by
    have i := p.leading_dial gate h.dew pos v (.of_forall zero_le_one)
      (h.dye e) (imp := imp)
    refine (i.congr ?_).through pen_std (.of_forall le_rfl)
    filter_upwards [pos,h.brush_germ p e a,h.plain.room.lead_eq p.d p.ne (imp := imp)]
      with _ g u v
    filter_upwards [u,v] with z b c
    simp only [Pi.sub_apply,swatch_eq _ g,wash,b,c]
  affine := h.affine p imp pos v
  poly := .of_affine fun _ _ r e f _ =>
    (h.affine p imp pos v e f r).mono fun i => i.eq_of_nhds
omit p pos v

lemma story : Story τ where
  ok := scaleOk
  tiny := h
  echo := h.echo
  art := h.makes
  recess o := recess (h.makes o).medium (fun _ _ => h.saved)
  carrier := h.striped.mono fun g => g.carrier
  along := h.along
  test q pos a imp := h.test (look q) imp pos (by simpa only [Real.rpow_one] using a.1)
  brush_jet q := h.brush_jet (look q)

end Seed

/-! ## Effect of tilt -/

lemma twist [Built] [TiltLip] {υ : Hy Trial} (ht : Trial.Live τ) (hu : Trial.Live υ)
    (h : Ev (τ.Twist υ (hh ^ (0.98 : ℝ)))) (o : Hy ℝ) :
    ArtNear o (clean τ) (clean υ) 0.7 := by
  have t : Seed τ := ht.tiny
  have u : Seed υ := hu.tiny
  have f : Ev (0.7 ≤ fade 0.98 (paper+1)) := by
    have g : Ev ((↑(paper+1) + 2 : ℝ) ≤ (health + 200) / 10) := by upar
    filter_upwards [g] with _ a
    have : ((paper+1 : ℕ) + 2 : ℝ) / (health + 200) ≤ 0.1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [a])
    unfold fade
    linarith only [this]
  have m : TicketMatch 0.98 (factory τ.req) (factory υ.req) :=
    ⟨t.ticket,u.ticket,.const _, .of_forall (by intro; norm_num),
      fun x _ => ht.twist_u hu h x⟩
  refine art_near gate ⟨.const _, .of_forall (by intro; norm_num)⟩
    (fun _ _ => u.dew) fun _ _ => ?_
  simp only [← clip_sub]
  refine dye_clip fun z _ a => ⟨?_,?_⟩
  · exact filter_all _ => Tangent.of_diff ¡(saved_good (t.saved a)) ¡(saved_good (u.saved a))
  · exact .of_jet ((m.atPoint paper_health (a.mono fun i => i.trans (by norm_num))).lin.mono_cost f)
      False.elim

end

variable [Attic] [VaultOK] [CleanLease]

theorem makeCartoon [Built] [TiltLip] : CartoonAPI where
  story ok h := by let := Fact.mk ok; exact Seed.story h
  story_twist t u := by let := Fact.mk t.ok; exact twist t u

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeCartoon

end

section
/-! ## Sharp clean law -/

open EAlg.Reduced (Passage Ready RayCompact MildFreq Energies)

local notation "Rack" => Set ((Ambient × Jet1 (Ten ℝ)) × Jet1 Energies)

section

/-- Ready to travel any distance in the strip. -/
structure Prepared (K : Rack) (c : Coeff) (u : Fld) (p : V 4 → Ambient)
    (w : V 4 → Energies) : Prop where
  carrier : Carrier (metric c) u
  ready {z} : z ∈ strip → Ready K 1 u p w Reduced.form.linB (clip c) z

/-- The constants. -/
def Fits (K : Rack) (B D : ℝ) : Prop :=
  ∀ ⦃c u p w s q t⦄, Prepared K c u p w →
    Through (metric c) strip s q t →
    MildFreq B s t (fun r => (ray (metric c) s q r).2) →
    Turnout D c u s q t

variable [CurvatureAPI] {K : Rack}

private lemma turns {g : Met} {u : Fld} {s t : ℝ} {q : Phase} {e : Spin.Pair}
    (h : Carrier g u) (p : Through g strip s q t)
    (he : Spin.Pos (costume u (tx s q.1)) q.2 e) :
    Spin.Turns (costume u) (fun r => tx r (ray g s q r).1)
      (fun r => (ray g s q r).2) (fun r => Spin.moved (costume u) s q r e) t 0 := by
  refine (Spin.turns_moved (h.costume_iff.mpr p).lives he).germ ?_
    (congrArg Prod.snd (h.ray_costume p))
  have ev : ∀ᶠ r in 𝓝 t, Through g strip s q r := by
    exact (show Continuous (fun r => (s,q,r)) from by fun_prop).continuousAt.tendsto.eventually
      (p.eventually isOpen_strip)
  filter_upwards [ev] with r i
  rw [event,h.ray_costume i]

variable [Reduced.RateAPI] [Reduced.TransportAPI]

lemma fits_exists (hk : RayCompact K) (B : ℝ) : ∃ D, Fits K B D := by
  obtain ⟨D,a,b⟩ := Reduced.transport_sharp hk B
  refine ⟨D, fun c u p w s q t h i m => ⟨a, ?_, ?_⟩⟩
  all_goals
    have v : Passage K B 1 u p w Reduced.form.linB (clip c) s q t := by
      rw [metric] at i m
      exact ⟨⟨i.lives, fun _ j => h.ready (i.mem _ j)⟩,m⟩
  · unfold metric spark
    simpa only [neg_mul,one_mul] using b v
  · intro e he
    have f r (j : r ∈ uIcc s t) := turns h.carrier (i.sub j) he
    simp only [metric] at f
    simpa only [Spin.moved_self he,neg_mul,one_mul,metric,spark] using!
      Reduced.transport_screen hk v f

end

lemma mild_exists {g : Hy Met} {s t : Hy ℝ} {q : Hy Phase}
    (h : Ratio g s q t) :
    ∃ B : Hy ℝ, Std YY B ∧
      Ev (MildFreq B s t (fun r => (ray g s q r).2)) := by
  obtain ⟨B,b,p,f⟩ := (sm).uniform (fun z : ℝ × ℝ => z.1 ∈ uIcc s t ∧ z.2 ∈ uIcc s t)
    (fun z => ‖(ray g s q z.2).2‖) (fun z => ‖(ray g s q z.1).2‖ * Real.exp |z.2 - z.1|)
    (fun z i => h _ _ (i.mono fun x => x.1) (i.mono fun x => x.2))
  obtain ⟨C,c,i⟩ := b
  refine ⟨√3*C,c.map (√3 * ·),?_⟩
  filter_upwards [p,f,i] with _ p f i r j v k
  have e := f (r,v) ⟨j,k⟩
  simp only [abs_norm, abs_mul, Real.abs_exp] at e
  have b := (le_abs_self B).trans i
  have nn := p.le.trans b
  dsimp only
  calc
    _ ≤ √3 * ‖(ray g s q v).2‖ := by simpa using rad_le (ray g s q v).2
    _ ≤ √3 * (C * (rad (ray g s q r).2 * Real.exp |v-r|)) := by
      gcongr
      apply e.trans
      gcongr
      exact norm_le_rad _
    _ = _ := by ring

/-- Project the stored data to first jets. -/
def rack (v : Vault) : Rack :=
  (fun z => ((z.1.1,z.1.2.1),z.2)) '' v.pairs

lemma rack_ok {v : Vault} (h : v.Secure) : RayCompact (rack v) where
  compact := h.pairs.image ((continuous_fst.fst.prodMk continuous_fst.snd.fst).prodMk
    continuous_snd)
  damped := by
    rintro z e ⟨⟨s,t⟩,i,j⟩
    cases j
    exact (h.damped _ _ i).2

variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.Program] [DrumClean]
  [Attic] [CleanLease]

lemma Seed.prepared {τ : Hy Trial} (h : Seed τ) :
    Ev (Prepared (rack vault) (clean τ) (blank τ)
      (envT (factory τ.req)) vault.energy) := by
  have st : Ev (∀ z ∈ strip, vault.Stored (stateT (factory τ.req) z) (clean τ) z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      CleanLease.stored h (hz.mono fun i => (le_of_lt i).trans (by norm_num))
  filter_upwards [h.striped,h.ticket.env_cd,st,CleanLease.sigma h] with i g c st sig
  refine ⟨g.carrier, fun {z} hz => ?_⟩
  have a := st z hz
  refine ⟨(g.reg hz).of_le (by simp),c.continuous.continuousAt,a.energy_cd,
    ⟨_,a.pair,rfl⟩, ?_, ?_, ?_⟩
  · rw [mul_one,sig]
    funext j; cases j using Fin.cases <;> simp
  · exact j1_congr ((isOpen_strip.eventually_mem hz).mono fun _ => g.principal)
  · rw [clip_eq _ (le_of_lt hz)]; rfl

variable [VaultOK] [CurvatureAPI] [Reduced.RateAPI] [Reduced.TransportAPI]

theorem makeAngle : AngleAPI where
  angle h i j := by
    obtain ⟨B,b,m⟩ := mild_exists j
    refine ⟨_, VaultOK.std.map₂ b (fun v r => Classical.epsilon (Fits (rack v) r)), ?_⟩
    filter_upwards [VaultOK.secure, Seed.prepared h, i, m] with _ a p i m
    exact Classical.epsilon_spec (fits_exists (rack_ok a) B) p i m

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeAngle

end

attribute [local instance] makeGait makeTempo makeMaster

/-! ## Glossy coefficients -/

def clear : Tint := ⟨b0, True, .of_forall (by intro; unfold b0; positivity)⟩
def pearl : Tint := ⟨5*b0, True, .of_forall (by intro; unfold b0; positivity)⟩
def gilt : Tint := ⟨penFee, True, .of_forall (by intro; unfold penFee b0; positivity)⟩

lemma pearl_gilt : Ev (pearl.p ≤ gilt.p) :=
  .of_forall (by intro; norm_num [pearl,gilt,penFee,b0])

/-- Order beyond this level. In `Hue` we test through standard
suborders, so `sky` asks for all orders. -/
def sky : Hy ℕ := giant (YY+1)

namespace Hue
variable [Scale] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Tint} {a : Hy ℝ}
  {f : Hy (E → F)} {x : Hy E} {k : Hy ℕ}

lemma of_all (h : ∀ k : Hy ℕ, Std YY k → Hue c k a f x) : Hue c sky a f x :=
  ⟨fun s _ => (h _ s).jet s,(h _ (.const 0)).gloss⟩

lemma typed (h : Hue c sky a f x) : Typed c.p a f x :=
  fun _ s => h.through s ((s.lt_giant (Nat.lt_succ_self _)).mono fun i => i.le)

lemma any (h : Hue c sky a f x) : Hue c k a f x :=
  ⟨fun s _ => h.typed _ s,h.gloss⟩

lemma gold [Fact Scale.Ok] (h : Hue pearl k a f x) : Hue gilt k a f x :=
  ⟨fun s e => (h.through s e).mono pearl_gilt (.of_forall le_rfl),h.gloss⟩

end Hue

section

variable [Attic] [VaultOK] [Scale] [Fact Scale.Ok]
  {s t : Hy ℝ} {x k : Hy (V 3)} {l : Hy Coeff}

/-- Slab estimates with gloss through all orders and full-strength
estimates through the paper cutoff. -/
structure Shell (l : Hy Coeff) (s : Hy ℝ) : Prop where
  dew : Dew lot l s
  clear {z : Hy (V 4)} : Soon s (z 0) → Hue clear sky 0 l z

namespace Shell

variable (h : Shell l s)
include h

lemma plain : Plain l s := h.dew.plain gate

lemma parade {k : Hy ℕ} (sk : Std YY k) :
    Parade pearl (k+1) (fun _ => l) (0 : Hy ℝ) s where
  std := sk.map _
  pos := .of_forall (by omega)
  rooms _ := h.plain.room
  palette _ hz := .fixed (h.dew.fresh hz |>.first lot_ok)
    (h.clear hz).typed ((h.clear hz).gloss trivial)
    (.of_forall (by intro; norm_num [Shop.clear,pearl,b0]))

lemma phase_smooth (d : Brief s t) (hk : Ev (k ≠ 0)) :
    Ev (ContDiffAt ℝ ∞ (tone l).all (s,t,x,k)) :=
  (h.parade (.const 0)).tone_gloss d hk trivial

lemma phase (p : Look s t x k) :
    Hue pearl sky 0 (tone l).all (s,t,x,k) :=
  .of_all fun _ sk => ((h.parade sk).tone_sub p.d p.band p.here).fix.lower
    (.of_forall (Nat.le_succ _))

end Shell
end

/-! ## Collar -/

/-- Aperture and wider cutoffs. We coordinate the special choices
for matching the reader marks. -/
structure Hem (r1 r2 r3 r4 : Hy ℝ) : Prop where
  aperture : Border r1 r2
  outer : Border r3 r4
  gap : Ev (r2 < r3)
  mark : Ev (r2 = 0.130) → Ev (r3 = 0.1303 ∧ r4 = 0.1308)
variable {r1 r2 r3 r4 s t o : Hy ℝ} {n : Hy Fld} {z : Hy (V 4)}

lemma hem (b : Border r1 r2) : ∃ r3 r4 : Hy ℝ, Hem r1 r2 r3 r4 := by
  by_cases e : Ev (r2 = 0.130)
  · exact ⟨_,_,b,border_mark,e.mono fun i => by rw [i]; norm_num,
      fun _ => .of_forall ⟨rfl,rfl⟩⟩
  · refine ⟨_, _, b, ⟨b.std2.map (fun r => (2*r+Rcpu)/3),
      b.std2.map (fun r => (r+2*Rcpu)/3),?_⟩, ?_,
      fun h => (e h).elim⟩
    · exact b.range.mono fun i => by
        obtain ⟨a,c,d⟩ := i
        exact ⟨by linarith,by linarith,by linarith⟩
    · exact b.range.mono fun i => by linarith [i.2.2]

lemma hem_inner (b : Border r1 r2) (hz : Ev (rad (sp z) ≤ r2)) : Inner z :=
  ⟨r2,b.std2,filter_all _ => ⟨(¡(b.range)).2.2,¡hz⟩⟩
lemma lc_order : Ev (paper+1 ≤ health-2) := by upar

lemma n_rate : Rate nCost := ⟨std_nCost, nCost_pos⟩

section
variable [Attic] [VaultOK] [Clock] [ClockOK] [Drum] [DrumOK] [CbLow] [ActualLease]

/-- Patched coefficient. -/
def patch : Hy (Fld → ℝ → ℝ → Coeff) :=
  fun n r3 r4 => lc 0 + crop r3 r4 (lc n - lc 0)

attribute [irreducible] patch
omit [Attic] [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease] in
lemma clip_patch_eq (n : Hy Fld) (b : Border r3 r4) :
    Ev (∀ z : V 4, rad (sp z) ≤ r3 → clip (patch n r3 r4) z = lc n z) := by
  filter_upwards [b.range] with _ i z hz
  have a := hz.trans (i.2.1.trans i.2.2).le
  rw [clip_eq _ (a.trans (by norm_num [Rcpu])),patch]
  change lc 0 z + PDE.cutRad r3 r4 (sp z) • (lc n z - lc 0 z) = _
  rw [PDE.cutRad_one ((by norm_num : (0:ℝ)<0.12).trans i.1).le i.2.1 hz,
    one_smul,add_sub_cancel]

section
variable [Scale]

omit [VaultOK] [ClockOK] [DrumOK] [CbLow] in
lemma saved_base (a : Alive (z 0)) (b : Ev (rad (sp z) ≤ 0.1329)) :
    Ev (Saved (lc 0) z) :=
  (ActualLease.stored ValidN.zero a b (.inr (.of_forall rfl))).mono fun i => ⟨_,i⟩

omit [Attic] [VaultOK] [ActualLease] in
lemma lc_clear (h : AtZ n z) : Hue clear sky 0 (lc n) z :=
  ⟨fun s _ => h.lc_typed _ s, fun _ =>
    filter_all _ => (¡(h.crisp.lin_cd)).congr_of_eventuallyEq ¡(h.lc_germ)⟩

omit [Attic] [VaultOK] [Drum] [DrumOK] [CbLow] [ActualLease] in
lemma Soon.alive (h : Soon s t) (a : Alive s) : Alive t :=
  (NearTime.of_lim a.ok h).alive a

lemma shell_base (a : Alive s) : Shell (clip (lc 0)) s := by
  let := Fact.mk a.ok
  refine ⟨dew_clip (fun z h b => ?_), fun h => ?_⟩
  · exact ⟨saved_base (h.alive a) b,
      (Parade.of_le (h.alive a) b).atZ.lc_jet.of_le lc_order⟩
  · exact (lc_clear (Parade.of_le (by simpa only [spot_time] using h.alive a)
      (.of_forall ((spot_lt _).le.trans (by norm_num)))).atZ).clip'
omit [ClockOK] [DrumOK] [CbLow] in
lemma lc_good (hn : ValidN n) (hz : InCh z) : Ev (GoodA (lc n z).a) := by
  obtain ⟨r,-,i⟩ := hz.2
  have b := i.mono fun p => p.2.trans (p.1.le.trans (by norm_num [Rcpu] :
    Rcpu ≤ 0.1329))
  exact saved_good ((ActualLease.stored hn hz.1 b (.inl hz)).mono fun e => ⟨_,e⟩)

lemma dye_patch (a : Alive s) (hn : ValidN n) (b : Border r3 r4) :
    Dye (clip (patch n r3 r4) - clip (lc 0)) s nCost := by
  let := Fact.mk a.ok
  simp only [←clip_sub,patch,add_sub_cancel_left]
  refine dye_crop b fun z h i => ?_
  have y : InCh z := ⟨h.alive a,hem_inner b i⟩
  exact ⟨(filter_all _ => Tangent.of_diff ¡(lc_good hn y) ¡(lc_good ValidN.zero y)),
    .plain (((hn.atZ y).lc_sub_jet (ValidN.zero.atZ y)).of_le lc_order)⟩

lemma shell_patch (a : Alive s) (hn : ValidN n) (b : Border r3 r4) :
    Shell (clip (patch n r3 r4)) s := by
  let := Fact.mk a.ok
  have v := shell_base a
  refine ⟨?_, fun {z} h => ?_⟩
  · simpa only [add_sub_cancel] using v.dew.add (dye_patch a hn b) n_rate
  · unfold patch
    refine ((v.clear h).add ((crop_hue (z := spot z) (d := lc n - lc 0) b ?_).clip')).eq
      (.of_forall fun _ => by unfold clip; rfl)
    intro i
    have y : InCh (spot z) :=
      ⟨by simpa only [spot_time] using h.alive a, hem_inner b i⟩
    exact (lc_clear (hn.atZ y)).sub (lc_clear (ValidN.zero.atZ y))

lemma patch_near (a : Alive o) (hn : ValidN n) (b : Border r3 r4) :
    ArtNear o (patch n r3 r4) (lc 0) nCost :=
  letI := Fact.mk a.ok
  art_near gate n_rate (fun _ h => (shell_base (h.alive a)).dew)
    (fun _ h => dye_patch (h.alive a) hn b)

lemma art_base (a : Alive o) : Art o (lc 0) :=
  letI := Fact.mk a.ok
  art (fun _ h => (shell_base (h.alive a)).plain)

end

theorem makeSoundstage : Soundstage where
  art_lc := art_base
  recess_g₀ a :=
    recess (art_base a).medium (fun _ h => saved_base (h.alive a))
  phase_typed a p := by
    let := Fact.mk a.ok
    exact ((shell_base a).phase (look p)).gold.typed
  phase_smooth a i ne := by
    let := Fact.mk a.ok
    exact (shell_base a).phase_smooth (.of_span i) ne

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeSoundstage

end

/-! ## Against the clean station -/

lemma close_rate : Rate (3 * A) := ⟨by upar,by upar⟩
lemma fidelity_gap : Ev (3 * A ≤ fidelity) := by upar
lemma close_gap : Ev (2 * nCost ≤ 3 * A) := by upar
lemma horizon_gap : Ev (paper+1 ≤ horizonK) := by upar

/-- A marked step seen by a wire reader. -/
structure Wired [Scale] (w u v s : Hy ℝ) : Prop where
  pos : Ev (0 < w)
  scale : w ≐[sub] hh
  order : Ev (u ≤ v)
  left : Lim (max 0 (u - s))
  right : Lim (max 0 (s - v))

namespace Wired
variable [Scale] {w u v : Hy ℝ} (j : Wired w u v s)
include j

lemma near : ∃ c : Hy ℝ, Ev (c ∈ Icc u v) ∧ Soon c s := by
  refine ⟨s + max 0 (u-s) - max 0 (s-v), ?_, ?_⟩
  · exact j.order.mono fun e => by constructor <;> grind
  · unfold Soon
    have e : Ev (s - (s + max 0 (u-s) - max 0 (s-v)) = max 0 (s-v) - max 0 (u-s)) :=
      .of_forall (by intro; ring)
    have a := j.left
    have b := j.right
    unfold Lim at a b
    ugrow [e,a,b]

variable [Fact Scale.Ok]

lemma germ (d : Soon s (z 0)) (a : Ev (rad (sp z) ≤ 0.1308)) :
    Ev (w • wireRead w u v n =ᶠ[𝓝 z] n) := by
  obtain ⟨c,i,g⟩ := j.near
  exact (cutRead_plateau scaleOk j.pos j.scale
    (a.mono fun e => e.trans_lt ((by norm_num : (0.1308:ℝ)<0.1311).trans_le
      (padInner_range _).1)) i (g.trans d)).mono fun e => e n

lemma echo (d : Soon s (z 0)) (a : Ev (rad (sp z) ≤ 0.1308)) :
    DrumEcho n (w • wireRead w u v n) z :=
  ⟨j.germ d a, fun _ h => j.germ (d.trans h.time)
    (h.radius.mono fun i => i.trans (by norm_num))⟩

end Wired

variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.DeviceOK] [Annual]
  {τ : Hy Trial}

omit [Scope] in
lemma predict [Scale] (h : Airing τ o) (d : NearTime o s) :
    Forecast (factory τ.req) s :=
  ⟨d.alive h.alive, o, d.moderate h.alive.ok, h.ticket.mono fun e => by rw [e,ticket]⟩

variable [Cal.Program] [Built] [AnnualOK]

omit [Bench] [Stock] [Scope] in
lemma airing_live [Scale] (h : Airing τ o) : Trial.Live τ := by
  have cy : AliveCycle (cal.cycle o) := h.alive.year
  exact cy.plate.live.congr (h.ticket.mono fun i => i.symm)

omit [Bench] [Stock] [Scope] in
lemma airing_seed [Scale] (h : Airing τ o) : Seed τ :=
  (airing_live h).tiny

variable [Drum] [Attic] [DrumOK] [CbLow] [DrumClean] [VaultOK]
  [ActualLease] [CleanLease] [DrumForecast]

section
variable [Scale] (h : Airing τ o)
include h

lemma against_base (d : NearTime o (z 0)) (a : Ev (rad (sp z) ≤ 0.1329)) :
    Ev (Tangent ((lc 0 - clean τ) z)) ∧ Jet (paper+1) 0 (3*A) (lc 0 - clean τ) z :=
  letI := Fact.mk h.alive.ok
  have al := d.alive h.alive
  ⟨(filter_all _ => Tangent.of_diff ¡(saved_good (saved_base al a))
      ¡(saved_good ((airing_seed h).saved a))),
    (((Parade.of_le al a).lc_diff (predict h d)).of_le horizon_gap).mono_cost fidelity_gap⟩

lemma dye_against (d : NearTime o s) :
    Dye (clip (lc 0) - clip (clean τ)) s (3*A) := by
  let := Fact.mk h.alive.ok
  simp only [←clip_sub]
  exact dye_clip fun _ j a =>
    have v := against_base h (d.trans (.of_lim h.alive.ok j)) a
    ⟨v.1,.plain v.2⟩

end

theorem makeCartoonClose : CartoonCloseAPI where
  live := airing_live
  art_near h :=
    letI := Fact.mk h.alive.ok
    Shop.art_near gate close_rate (fun _ _ => (airing_seed h).dew)
      (fun _ d => dye_against h d)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeCartoonClose

/-! ## Matching estimate on the collar -/

variable [Scale] {u v w : Hy ℝ}

namespace Wired

variable (j : Wired w u v s) (h : Airing τ o) (d : NearTime o s) (hn : ValidN n)
include j h d hn

local notation "m" => wireRead w u v n

lemma error_crop :
    Dye (clipMark (lc n - lc 0 - w • dlinT (factory τ.req) m)) s (2*nCost) := by
  let := Fact.mk h.alive.ok
  simp only [clipMark_eq]
  refine dye_crop border_mark fun z soon a => ?_
  have r := d.trans (.of_lim scaleOk soon)
  have y : InCh z := ⟨r.alive h.alive,hem_inner border_mark a⟩
  have i := a.mono fun q => q.trans (by norm_num : (0.1308:ℝ) ≤ 0.1329)
  constructor
  · have t := ((airing_seed h).inside i).dlin_principal m
    exact filter_all _ => (Tangent.of_diff ¡(lc_good hn y)
      ¡(lc_good ValidN.zero y)).sub (Tangent.smul ¡t w)
  · have b := (against_base h r i).2.mono_cost close_gap
    have p := ((hn.atZ y).lc_echo (predict h r) (j.echo soon a)).of_le horizon_gap
    refine Hue.plain ((p.sub b).congr (Eventually.of_forall (fun _ =>
      EventuallyEq.of_eq ?_)))
    unfold clean
    funext y
    simp only [Pi.sub_apply]
    abel

variable (hem : Hem 0.129 0.130 r3 r4)
include hem

local notation "p" => clip (patch n r3 r4)

lemma error :
    Dye (p - clip (clean τ) - w • dot τ m) s (2*nCost) := by
  let := Fact.mk h.alive.ok
  have b := (dye_against h d).mono close_gap
  refine (b.add (j.error_crop h d hn)).eq ?_
  filter_upwards [hem.mark (.of_forall rfl)] with _ a
  rw [patch,a.1,a.2,dot,clipMark_lin,map_sub,map_smul,clipMark_lin]
  have add (c d : Coeff) :
      clip (c + crop 0.1303 0.1308 d) = clip c + markL d := map_add clipL _ _
  rw [add]
  abel

lemma match_estimate {x k : Hy (V 3)} {imp : Hy Bool} {actual : Hy (Args → Mtx)}
    (q : Look s t x k)
    (trail : Hue ivory penOrd (2*nCost)
      (fun z => actual z - tune p imp penDepth w⁻¹ z) (s,t,x,k)) :
    Jet penOrd 0 matchCost
      (fun z => Micro.cis (beat w⁻¹ p (clip (lc 0)) z) • actual z - swatch τ w m imp z)
      (s,t,x,k) := by
  let := Fact.mk h.alive.ok
  have b := (dye_against h d).mono close_gap
  have pert := (dye_patch (d.alive h.alive) hn hem.outer).add
    (b.mono (show Ev (nCost ≤ 2*nCost) by upar))
  simp only [sub_add_sub_cancel] at pert
  have v' : w⁻¹ ≲[sub] hh ^ (-(1:ℝ)) := by
    ugrow [j.scale,j.pos,scaleOk.pos,show Ev (hh ^ (-(1:ℝ)) = hh⁻¹) from
      scaleOk.pos.mono fun i => by rw [Real.rpow_neg i.le,Real.rpow_one]]
  have tiny : hh ≲[sub] 1 := by
    simpa using (Rate.strict (a := 1) ⟨.const _, .of_forall zero_lt_one⟩).bound
  have w' : w⁻¹⁻¹ ≲[sub] 1 := by simpa using j.scale.1.trans tiny
  have g := q.matching gate (airing_seed h).dew n_rate v' w' (.of_forall zero_le_one)
    ⟨by upar,by upar⟩ pert (j.error h d hn hem) b trail
  refine ((g.eq ?_).mono (show Ev (matchCost ≤ 2 * (nCost - 1)) by upar)).jet pen_std
  exact j.pos.mono fun i _ => by rw [swatch_eq _ i]

end Wired

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
