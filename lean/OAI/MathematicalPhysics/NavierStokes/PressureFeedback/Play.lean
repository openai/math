module

public import OAI.Analysis.AsymptoticField.InducedField
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record
public import OAI.Analysis.AsymptoticField.CauchyInvariants


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

open MovingDomain Set Filter
open scoped FastCol

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3

/-!
## Compact changes of active fields
-/

section

namespace Glue

variable {U : Set 𝓡} {Ω W C : Set AsymptoticVector3} {K S : Set ST} {t : 𝓡}
variable {Y Z f g H : ST → AsymptoticVector3} {σ τ : ST → AsymptoticMatrix3}
  {m n : AsymptoticVector3 → AsymptoticVector3}

namespace Evolves

theorem mono (h : Evolves U Ω t Y σ m f) (e : W ⊆ Ω) :
    Evolves U W t Y σ m f :=
  ⟨fun _ hp => h.vol _ ⟨hp.1, e hp.2⟩,
   fun _ hp => h.eqn _ ⟨hp.1, e hp.2⟩,
   fun _ hx => h.launch _ (e hx)⟩

theorem union (h : Evolves U Ω t Y σ m f) (k : Evolves U W t Y σ m f) :
    Evolves U (Ω ∪ W) t Y σ m f :=
  ⟨fun _ hp => hp.2.elim (fun e => h.vol _ ⟨hp.1, e⟩) (fun e => k.vol _ ⟨hp.1, e⟩),
   fun _ hp => hp.2.elim (fun e => h.eqn _ ⟨hp.1, e⟩) (fun e => k.eqn _ ⟨hp.1, e⟩),
   fun _ hx => hx.elim (h.launch _) (k.launch _)⟩

theorem relaunch (h : Evolves U Ω t Y σ m f) (e : EqOn (ccurl univ m) (ccurl univ n) Ω) :
    Evolves U Ω t Y σ n f :=
  ⟨h.vol, h.eqn, fun _ hx => (h.launch _ hx).trans (e hx)⟩

theorem congr (h : Evolves U Ω t Y σ m f) (ht : t ∈ U)
    (ho : IsOpen (U ×ˢ Ω)) (hz : EqOn Z Y (U ×ˢ Ω))
    (hτ : EqOn τ σ (U ×ˢ Ω)) (hn : EqOn n m Ω)
    (hg : EqOn g f (U ×ˢ Ω)) :
    Evolves U Ω t Z τ n g := by
  have germ {p} (hp : p ∈ U ×ˢ Ω) := hz.eventuallyEq_of_mem (ho.mem_nhds hp)
  have d : EqOn (MovingDomain.dot Z) (MovingDomain.dot Y) (U ×ˢ Ω) :=
    dot_eqOn ho hz
  refine ⟨fun _ hp => by rw [frame_congr (germ hp), h.vol _ hp], ?_, ?_⟩
  · have d₂ : EqOn (MovingDomain.dot (MovingDomain.dot Z))
      (MovingDomain.dot (MovingDomain.dot Y)) (U ×ˢ Ω) :=
      dot_eqOn ho d
    have force : EqOn (g - sdivY Z τ) (f - sdivY Y σ) (U ×ˢ Ω) :=
      fun _ hp => congrArg₂ (· - ·) (hg hp)
        (sdivY_congr (germ hp) (hτ.eventuallyEq_of_mem (ho.mem_nhds hp)))
    intro p hp
    rw [curlY_congr (germ hp) (d₂.eventuallyEq_of_mem (ho.mem_nhds hp)),
      curlY_congr (germ hp) (force.eventuallyEq_of_mem (ho.mem_nhds hp)),
      h.eqn _ hp]
  · intro x hx
    have nb := (isOpen_fibre ho t).mem_nhds (show x ∈ fibre (U ×ˢ Ω) t from ⟨ht, hx⟩)
    rw [ccurl_congr (hn.eventuallyEq_of_mem (mem_of_superset nb fun _ hp => hp.2)),
      ← h.launch x hx]
    apply ccurl_congr
    filter_upwards [nb] with a ha
    rw [frame_congr (germ ha), d ha]

end Evolves

namespace Active

variable (h : Active U Ω t K H Y σ m f)
include h

theorem evolves (ht : t ∈ U) : Evolves U Ω t Y σ m f :=
  ⟨h.1.move.vol, h.1.eqn, fun _ hx => h.2.curl _ ⟨ht, hx⟩⟩

theorem reg : RegularOn Y (U ×ˢ Ω) := h.1.move.reg

theorem reg_m (ht : t ∈ U) : RegularOn m Ω :=
  h.2.reg_m.mono fun _ hx => ⟨ht, hx⟩

theorem open_Ω (ht : t ∈ U) : IsOpen Ω := by
  rw [← fibre_prod_of_mem ht Ω]
  exact isOpen_fibre h.1.move.isOpen t

end Active

variable [NearlyInternal.ColKernelTheory]

/-- If one can check evolution directly on the whole base, then
the only exterior matching hypothesis needed is on the motion itself. -/
theorem Evolves.change (u : Evolves U Ω t Z τ n g)
    (h : Active U Ω t K H Y σ m f)
    (hK : U ×ˢ C ⊆ K) (ho : IsOpen (U ×ˢ (Ω \ C)))
    (hz : RegularOn Z (U ×ˢ Ω)) (hτ : RegularOn τ (U ×ˢ Ω))
    (hn : RegularOn n Ω) (hg : RegularOn g (U ×ˢ Ω))
    (ez : EqOn Z Y (U ×ˢ (Ω \ C))) :
    Active U Ω t K H Z τ n g ∧ Undisturbed (U ×ˢ Ω) (U ×ˢ C) Y Z := by
  have e : U ×ˢ (Ω \ C) = U ×ˢ Ω \ U ×ˢ C := by
    simp [prod_sdiff_prod]
  rw [e] at ho ez
  obtain ⟨v, exterior, image, core⟩ := h.1.toCurrent.modify_motion hK ho hz ez u.vol
  exact ⟨⟨⟨v, hg.sub (v.move.reg_sdivY hτ), u.eqn⟩,
      v.move.place t, v.reg.freeze t, hn.mono (fun _ hp => hp.2), fun _ hp => u.launch _ hp.2⟩,
    ez, image, core, exterior⟩

/-- Updating the motion on an inner region suffices.
Verify the local momentum law there. -/
theorem Active.change (h : Active U Ω t K H Y σ m f)
    (ht : t ∈ U) (hK : U ×ˢ C ⊆ K)
    (ho : IsOpen (U ×ˢ (Ω \ C))) (hw : C ⊆ W)
    (hz : RegularOn Z (U ×ˢ Ω)) (hτ : RegularOn τ (U ×ˢ Ω))
    (hn : RegularOn n Ω) (hg : RegularOn g (U ×ˢ Ω))
    (ez : EqOn Z Y (U ×ˢ (Ω \ C))) (eτ : EqOn τ σ (U ×ˢ (Ω \ C)))
    (en : EqOn n m (Ω \ C)) (eg : EqOn g f (U ×ˢ (Ω \ C)))
    (he : Evolves U W t Z τ n g) :
    Active U Ω t K H Z τ n g ∧ Undisturbed (U ×ˢ Ω) (U ×ˢ C) Y Z := by
  classical
  have u : Evolves U Ω t Z τ n g :=
    (he.union (((h.evolves ht).mono sdiff_subset).congr ht ho ez eτ en eg)).mono
      (fun x hx => if hc : x ∈ C then Or.inl (hw hc) else Or.inr ⟨hx, hc⟩)
  exact u.change h hK ho hz hτ hn hg ez

end Glue
end

open SymbolAlgebra

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : World I} {J : ℕ} {s : Score w J}

/-!
## Covector curl, and physical divergence
-/

section

namespace Score

variable {b : I → 𝓡} {p : ST}

namespace RepC

variable {u f} (h : s.RepC b u f) (hs : s.OK)
include h hs

theorem curl (hp : p ∈ w.U ×ˢ w.W) (i) :
    (DifferentialLayer.curl s.stack.dx u i) (s.phase.seat b p) =
      (s.d0 ^ 2 * s.diag (i + 2) * s.diag (i + 1)) * labelCurl f p i := by
  have hr := h.regAt hs hp
  rw [DifferentialLayer.curl_apply, A.sub_apply,
    (h.apply _).dx_apply hs (hs.cov_nonzero _) hp hr,
    (h.apply _).dx_apply hs (hs.cov_nonzero _) hp hr, labelCurl_eq, axial_apply]
  ring

theorem curl_zero (hp : p ∈ w.U ×ˢ w.W) :
    A.vec (s.phase.seat b p) (DifferentialLayer.curl s.stack.dx u) = 0 ↔ labelCurl f p = 0 :=
  ⟨fun e => funext fun i =>
    (mul_eq_zero.mp ((h.curl hs hp i).symm.trans (congrFun e i))).resolve_left
      (mul_ne_zero (hs.cov_nonzero _) (hs.diag_pos _).ne'),
   fun e => funext fun i => (h.curl hs hp i).trans (by rw [e, Pi.zero_apply, mul_zero])⟩

end RepC

theorem RepV.oneForm {Y u y f} (hy : s.RepV b Y y) (hf : s.RepV b u f) (hs : s.OK) :
    s.RepC b ((DifferentialLayer.jacobian s.stack.dx Y)ᵀ *ᵥ u) (oneForm y f) := by
  intro _ hp
  rw [A.vec_mulVec, A.mat_transpose, hy.jac hs hp, hf _ hp, jacScale_eq, gain,
    Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
  ext
  simp [covScale, MovingDomain.oneForm, -Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  ring

namespace RepS

variable {S σ} (h : s.RepS b S σ) (hs : s.OK)
include h hs

theorem jac_row (hp : p ∈ w.U ×ˢ w.W) (i) :
    A.mat (s.phase.seat b p) (DifferentialLayer.jacobian s.stack.dx (S i)) =
      s.d0 • s.jacScale (frame (fun q => σ q i) p) := by
  have hr : RegularAt (fun q => σ q i) p := (h.regAt hs hp).row i
  refine Matrix.ext fun j k => ((h.apply i j).dx_apply hs hs.d0_sq hp hr k).trans ?_
  simp [jacScale]
  ring

theorem sdiv {Y y} (hy : s.RepV b Y y) (hv : ∀ q ∈ w.U ×ˢ w.W, (frame y q).det = 1) :
    s.RepV b (DifferentialLayer.div s.stack.dx (DifferentialLayer.jacobian s.stack.dx Y) S)
      (sdivY y σ) := by
  intro p hp
  funext i
  change (_ : w.Sym) _ = _
  rw [DifferentialLayer.div_apply, DifferentialLayer.divergence_trace, Matrix.trace_mul_comm,
    A.trace_apply, A.mat_mul, A.mat_adjugate, hy.jac hs hp, h.jac_row hs hp,
    smul_mul_assoc, hs.jacScale_adjugate (hv p hp), Matrix.trace_smul]
  rfl

end RepS
end Score
end

/-!
## The physical momentum criterion
-/

section

open Glue

namespace Score

/-! ### Sectionwise criterion

Compare the labels' vorticity to the curl of a running covector.
The running covector should include the primitive of the **total**
physical force, pulled back into label coordinates.
-/

namespace OK

variable {p : ST} {Y f g r : ST → AsymptoticVector3} {σ : ST → AsymptoticMatrix3}

/-- Kernel of pulled-back vorticity at a point (no injectivity needed). -/
private theorem swirl_iff (hy : RegularAt Y p) (hv : (frame Y p).det = 1)
    (hf : RegularAt f p) (hg : RegularAt g p) :
    swirl Y f p = swirl Y g p ↔ curlY Y f p = curlY Y g p := by
  have eq {u} (hu : RegularAt u p) : swirl Y u p = (frame Y p).adjugate *ᵥ curlY Y u p := by
    change swirl Y u p = (frame Y p).adjugate *ᵥ freeze (curlY Y u) p.1 p.2
    rw [swirl_slice, freeze_curlY, frame]
    exact piola_curl hy.freeze (show (frame Y p).det ≠ 0 by rw [hv]; exact one_ne_zero) hu.freeze
  rw [eq hf, eq hg]
  constructor
  · intro h
    have e := congrArg (frame Y p *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hv] using e
  · intro h; rw [h]

variable (hs : s.OK)
include hs

private theorem evolves_iff (hy : RegularOn Y (w.U ×ˢ w.W))
    (hv : ∀ p ∈ w.U ×ˢ w.W, (frame Y p).det = 1)
    (hf : RegularOn (f - sdivY Y σ) (w.U ×ˢ w.W)) {m : AsymptoticVector3 → AsymptoticVector3}
    (hr : RegularOn r (w.U ×ˢ w.W)) (hm : EqOn (freeze r w.start) m w.W)
    (hd : EqOn (MovingDomain.dot r) (oneForm Y (f - sdivY Y σ)) (w.U ×ˢ w.W)) :
    Evolves w.U w.W w.start Y σ m f ↔
      EqOn (swirl Y (MovingDomain.dot Y)) (labelCurl r) (w.U ×ˢ w.W) := by
  have o := hs.open_base
  have e₀ (x) (hx : x ∈ w.W) : labelCurl r (w.start, x) = ccurl univ m x :=
    ccurl_congr (hm.eventuallyEq_of_mem (hs.open_W.mem_nhds hx))
  -- Differentiate the running label-curl criterion on both sides.
  -- The kinetic term gives exactly the acceleration curl by symmetry;
  -- r is chosen so the RHS gives exactly the force curl.
  have e (p) (hp : p ∈ w.U ×ˢ w.W) :
      MovingDomain.dot (swirl Y (MovingDomain.dot Y)) p = MovingDomain.dot (labelCurl r) p ↔
      curlY Y (MovingDomain.dot (MovingDomain.dot Y)) p = curlY Y (f - sdivY Y σ) p := by
    have nb := o.mem_nhds hp
    have yr := hy.regAt nb
    have hr' : MovingDomain.dot (labelCurl r) p = swirl Y (f - sdivY Y σ) p :=
      (dirDerivWithin_labelCurl (hr.regAt nb) _).trans (labelCurl_congr (hd.eventuallyEq_of_mem nb))
    rw [dot_swirl yr, hr']
    exact swirl_iff yr (hv p hp) ((yr.cd _).cd _) (hf.regAt nb)
  constructor
  · intro h p hp
    have sy : RegularOn (oneForm Y (MovingDomain.dot Y)) (w.U ×ˢ w.W) :=
      (hy.frame o).transpose.mulVec (hy.timeDot o)
    have star (t) (ht : t ∈ uIcc w.start p.1) : (t, p.2) ∈ w.U ×ˢ w.W :=
      ⟨hs.ord.uIcc_subset hs.start hp.1 ht, hp.2⟩
    exact eq_of_dot_eq o (sy.labelCurl o) (hr.labelCurl o) star
      ((h.launch _ hp.2).trans (e₀ _ hp.2).symm)
      (fun t ht => (e _ (star t ht)).mpr (h.eqn _ (star t ht)))
  · exact fun h => ⟨hv,
      fun p hp => (e p hp).mp (dot_eqOn o h hp),
      fun x hx => (@h (w.start, x) ⟨hs.start, hx⟩).trans (e₀ _ hx)⟩

end OK

namespace RepC

variable {u f} {b : I → 𝓡}

theorem init (h : s.RepC b u f) (hs : s.OK) :
    s.RepC b (s.stack.init ∘ u) (fun p => f (w.start, p.2)) :=
  fun p hp => (hs.world.initial_vec u ⟨hp.1, hp.2, trivial⟩).trans
    (h (w.start, p.2) ⟨hs.start, hp.2⟩)

/-- Reading a covector primitive with given launch. -/
theorem primitive (hs : s.OK) {m g R}
    (h : s.RepC b (m + s.stack.prim ∘ u) R)
    (hm : s.RepC b m g) (hu : s.RepC b u f)
    (hm₀ : s.stack.init ∘ m = m) :
    EqOn (freeze R w.start) (freeze g w.start) w.W ∧
      EqOn (MovingDomain.dot R) f (w.U ×ˢ w.W) := by
  constructor
  · have he : s.stack.init ∘ (m + s.stack.prim ∘ u) = s.stack.init ∘ m := by
      funext i
      simp [stack, A.start_prim]
    have hh := h.init hs
    rw [he] at hh
    exact fun x hx => (hh.unique hs (hm.init hs)) (show (w.start, x) ∈ _ from ⟨hs.start, hx⟩)
  · have he : s.stack.velocity (m + s.stack.prim ∘ u) = u := by
      rw [← hm₀]
      funext i
      simp [Stack.velocity, stack, A.dt_start, A.dt_prim]
    have hh := h.dot hs
    rw [he] at hh
    exact hh.unique hs hu

end RepC

namespace OK

variable (hs : s.OK)
include hs

/-- Use the symbolic primitive as the running covector. -/
private theorem section_iff {Y S M G} (hM : s.stack.init ∘ M = M)
    {b y σ m g}
    (hy : s.RepV b Y y) (hσ : s.RepS b S σ)
    (hm : s.RepC b M m) (hg : s.RepV b G g)
    (hv : ∀ p ∈ w.U ×ˢ w.W, (frame y p).det = 1) :
    let F := DifferentialLayer.jacobian s.stack.dx Y
    let α := Fᵀ *ᵥ s.stack.velocity Y
    let u := Fᵀ *ᵥ (G - DifferentialLayer.div s.stack.dx F S)
    let r := M + s.stack.prim ∘ u
    Evolves w.U w.W w.start y σ (freeze m w.start) g ↔
      ∀ p ∈ w.U ×ˢ w.W,
        A.vec (s.phase.seat b p) (DifferentialLayer.curl s.stack.dx (α - r)) = 0 := by
  intro F α u r
  have ha : s.RepC b α (oneForm y (MovingDomain.dot y)) := hy.oneForm (hy.dot hs) hs
  have hf := hg.sub (hσ.sdiv hs hy hv)
  have hr := hs.repC r b
  obtain ⟨e₀, ed⟩ := hr.primitive hs hm (hy.oneForm hf hs) hM
  rw [hs.evolves_iff (hy.reg hs) hv (hf.reg hs) (hr.reg hs) e₀ ed, EqOn]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [(ha.sub hr).curl_zero hs hp]
  rw [swirl, ← sub_eq_zero, ← labelCurl_sub (ha.regAt hs hp) (hr.regAt hs hp)]
  rfl

/-- Physical PDE (in labels) for every phase offset iff the single
symbolic criterion holds. Vanishing on every section suffices to check
vanishing of a symbol. -/
theorem mom_iff {Y S M G}
    {y m g : (I → 𝓡) → ST → AsymptoticVector3} {σ : (I → 𝓡) → ST → AsymptoticMatrix3}
    (hM : s.stack.init ∘ M = M)
    (hy : ∀ b, s.RepV b Y (y b)) (hσ : ∀ b, s.RepS b S (σ b))
    (hm : ∀ b, s.RepC b M (m b)) (hg : ∀ b, s.RepV b G (g b)) :
    (DifferentialLayer.jacobian s.stack.dx Y).det = 1 ∧ Glue.Mom s.stack Y S M G ↔
      ∀ b, Evolves w.U w.W w.start (y b) (σ b) (freeze (m b) w.start) (g b) := by
  let F := DifferentialLayer.jacobian s.stack.dx Y
  let α := Fᵀ *ᵥ s.stack.velocity Y
  have eq : α + s.stack.prim ∘ DifferentialLayer.force s.stack.dx F S -
    (M + s.stack.prim ∘ (Fᵀ *ᵥ G)) =
      α - (M + s.stack.prim ∘ (Fᵀ *ᵥ (G - DifferentialLayer.div s.stack.dx F S))) := by
    rw [Matrix.mulVec_sub, DifferentialLayer.force]
    funext
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, map_sub]
    abel
  rw [hs.vol_iff hy, Glue.Mom, Stack.Momentum, DifferentialLayer.Mom, eq]
  constructor
  · rintro ⟨hv, e⟩ b
    exact (hs.section_iff hM (hy b) (hσ b) (hm b) (hg b) (hv b)).mpr
      fun _ _ => (congrArg _ e).trans (A.vec_zero _)
  · intro h
    refine ⟨fun b => (h b).vol, funext fun i => hs.seat_ext fun b _ hp => ?_⟩
    have e := (hs.section_iff hM (hy b) (hσ b) (hm b) (hg b) (h b).vol).mp (h b) _ hp
    rw [Pi.zero_apply, A.zero_apply]
    exact congrFun e i

end OK
end Score
end

/-!
## Restoring the physical motion
-/

section

open Glue

namespace Score.OK

variable (hs : s.OK)
include hs

theorem sample_phys {f} (hf : DifferentialLayer.VPred (s.stack.pref 0) f) (b) :
    sample s.phase.theta b (s.physical f) = mute (s.physical f) := by
  funext
  rw [sample, physical, hs.world.padV_mute hf]
  rfl

theorem sample_stress {f} (hf : DifferentialLayer.MPred (s.stack.pref 0) f) (b) :
    sample s.phase.theta b (s.stressAt f) = mute (s.stressAt f) := by
  funext
  rw [sample, stressAt, hs.world.padM_mute hf]
  rfl

theorem rep_phys {f} (hf : DifferentialLayer.VPred (s.stack.pref 0) f) (b) :
    s.RepV b f (mute (s.physical f)) :=
  (hs.sample_phys hf b) ▸ hs.repV f b

theorem rep_stress {f} (hf : DifferentialLayer.MPred (s.stack.pref 0) f) (b) :
    s.RepS b f (mute (s.stressAt f)) :=
  (hs.sample_stress hf b) ▸ hs.repS f b

variable {stock : LayerSplice.Stock w.Sym} {t : Terms J} {z : DifferentialLayer.Run w.Sym J}
  {j k : Node J} {Y P : ST → AsymptoticVector3} {m : AsymptoticVector3 → AsymptoticVector3}
  {f : Node J → DifferentialLayer.Vec w.Sym}
variable (hw : Weave s.stack stock t z k)
  (hl : Load s.stack z k f) (hy : s.Root z Y P)
include hw hl hy

/-- Restoring local momentum. Launch needs only be given up to curl,
so at the root we can always use the intrinsic one-form itself. -/
theorem play_core (hm : RegularOn m w.W)
    (he : Evolves w.U w.W w.start Y (mute (s.stressAt (s.stack.stress z 0)))
      m (mute (s.physical (f 0))))
    (hj : j ≤ k) (b) :
    Evolves w.U w.W w.start (sample s.phase.theta b (s.lay z Y j))
      (sample s.phase.theta b (s.stressAt (s.stack.stress z j)))
      (m + freeze (sample s.phase.theta b (s.badge z j)) w.start)
      (sample s.phase.theta b (s.physical (f j))) := by
  let T := s.tag Y
  let r := s.stack.init ∘ ((DifferentialLayer.jacobian s.stack.dx T)ᵀ *ᵥ s.stack.velocity T)
  let M (p : ST) := oneForm Y (MovingDomain.dot Y) (w.start, p.2)
  have a := hs.aligned hy
  have ry := hs.tag_rep hy.nice
  have rm (b) : s.RepC b r M := ((ry b).oneForm ((ry b).dot hs) hs).init hs
  have init : s.stack.init ∘ r = r := funext fun _ => A.start_start _
  have pref : DifferentialLayer.VPred (s.stack.pref 0) r :=
    have d := Stack.Structure.pref_inv hs.stackLaws 0
    have hp := hs.pref_tag Y 0
    fun i => d.init (d.mulVec (Cell.Inv.transpose (d.jacobian hp)) (fun l => d.dt (hp l)) i)
  -- Root fields here are independent of angles; we can test on *all*
  -- sections, giving a genuine symbol law.
  have root : Glue.Mom s.stack T (s.stack.stress z 0) r (f 0) :=
    ((hs.mom_iff init ry
      (hs.rep_stress (MPred.pref (Stack.Structure.stress_loc hs.stackLaws hw.region 0))) rm
        (hs.rep_phys (VPred.pref (hl.loc 0 (Fin.zero_le _))))).mpr
      fun _ => he.relaunch (fun _ hx => (he.launch _ hx).symm)).2
  -- Eliminate/lift relative levels in symbols.
  have layer := (hw.momentum_iff a hl pref init j hj).mp root
  have init' : s.stack.init ∘ (r + seed s.stack z j) = r + seed s.stack z j := by
    funext i
    exact (map_add _ _ _).trans
      (congrArg₂ (· + ·) (congrFun init i) (congrFun (seed_init hs.stackLaws z j) i))
  have rb (a) : s.RepC a (seed s.stack z j) (sample s.phase.theta a (s.badge z j)) :=
    hs.repC _ _
  -- And back to sections (the badge is exactly the launch increment).
  have el := (hs.mom_iff init' (hs.rep_lay z hy.nice j) (hs.repS _)
    (fun a => (rm a).add (rb a)) (hs.repV _)).mp ⟨(hw.node a j hj).vol, layer⟩ b
  refine el.relaunch fun x hx => ?_
  have hp : (w.start, x) ∈ w.U ×ˢ w.W := ⟨hs.start, hx⟩
  have d := ((rb b).regAt hs hp).freeze
  exact (((rm b).regAt hs hp).freeze.ccurl_add d).trans
    ((congrArg (· + _) (he.launch x hx)).trans
      ((hm.regAt (hs.open_W.mem_nhds hx)).ccurl_add d).symm)

/-- Restoration of Euler with exterior matching. Local work on `w.W` suffices
since changes are regular and vanish off the inset core (`Active.change`). -/
theorem play [NearlyInternal.ColKernelTheory] {Ω K H}
    (ha : Active w.U Ω w.start K H Y (mute (s.stressAt (s.stack.stress z 0)))
      m (mute (s.physical (f 0))))
    (hc : Stage s Ω K) (hj : j ≤ k) (b) :
    Played s z Ω K H Y m j (f j) b := by
  have hm := ha.reg_m hs.start
  have base := hs.play_core hw hl hy (hm.mono hc.sub)
    ((ha.evolves hs.start).mono hc.sub) hj b
  have ho := hs.open_U.prod ((ha.open_Ω hs.start).sdiff (hs.core_closed hc.inset))
  have sub : w.U ×ˢ Ω ⊆ w.U ×ˢ univ := fun _ hp => ⟨hp.1, trivial⟩
  have s_loc i := MPred.core (Stack.Structure.stress_loc hs.stackLaws hw.region i)
  have f_loc := VPred.core (hl.loc j hj)
  have b_reg : RegularOn (sample s.phase.theta b (s.badge z j)) (w.U ×ˢ univ) :=
    hs.sample_covector hc.openW hc.inset (VPred.core (hw.seed_loc j)) b
  have m_reg := hm.add ((b_reg.freeze w.start).mono (fun _ _ => ⟨hs.start, trivial⟩))
  refine (ha.change hs.start hc.core ho hc.inset.sub
    (hw.sample_lay hs hc.openW hc.inset hj ha.reg sub b)
    ((hs.sample_stressAt hc.openW hc.inset (s_loc j) b).mono sub)
    m_reg
    ((hs.sample_physical hc.openW hc.inset f_loc b).mono sub)
    (fun _ hp => hw.lay_off hj Y hp.1 hp.2.2) ?_ ?_ ?_ base).elim fun act quiet =>
    ⟨quiet, fun _ _ => hw.lay_start hs.world j Y _ _, act⟩
  · intro p hp
    unfold sample mute stressAt
    rw [seal_padM (s_loc j) hp.1 hp.2.2, seal_padM (s_loc 0) hp.1 hp.2.2]
  · intro x hx
    dsimp; rw [freeze, sample, hw.badge_off _ hs.start hx.2, add_zero]
  · intro p hp
    unfold sample mute physical
    rw [seal_padV f_loc hp.1 hp.2.2, seal_padV (VPred.core (hl.loc 0 (Fin.zero_le _))) hp.1 hp.2.2]

end Score.OK

end

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
