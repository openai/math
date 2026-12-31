module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreFold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.Sextant
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Choice of frame in a cone or plane chart

`adapter g p J w` is orthonormalization in the normalized chart coordinates.
Here `p` is the observer in space-time, not the momentum.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section
open scoped Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

def adapter (g : Mat 4 4) (p : V 4) (J : Mat 4 4) (w : V 3) : Mat 4 4 :=
  Sextant.basis (pull g J) (J⁻¹ *ᵥ p) w

def Desk.frame (D : Desk) (x : V 4) (J : Mat 4 4) (w : V 3) : Mat 4 4 :=
  J * adapter (D.g x) (D.pole x) J w

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
  {d : Hy Kit} {i : Hy Lift}

structure Gauge (h : Station d i) (β : Budget) (x : Hy (V 4))
    (J : Hy (Mat 4 4)) (w : Hy (V 3)) : Prop where
  land : Land d i x
  scale : spare ≤ β
  sound : Sound β J
  size : Ev (rad w ≤ 1)
  angle : tx 1 (-w) ⬝ᵥ (J⁻¹ *ᵥ h.D.pole x) ≐[β] 1

variable {h : Station d i} {β : Budget} {x : Hy (V 4)}
  {J : Hy (Mat 4 4)} {w : Hy (V 3)}

lemma met_eq (h : Station d i) (l : Land d i x) :
    Ev (h.D.g x = met d.g x) :=
  l.same.mono fun e => by change met d.f x = _; rw [met,e]; rfl

lemma pole_unit (h : Station d i) (l : Land d i x) :
    Ev (UnitTime (h.D.g x) (h.D.pole x)) := by
  filter_upwards [h.met_eq l,h.bank.axis,l.loc] with _ e a m
  rw [e]; exact a.unit _ m

namespace Gauge

variable (a : h.Gauge β x J w)
include a

local notation "G" => (pull (h.D.g x) J)
local notation "u" => ((J)⁻¹ *ᵥ h.D.pole x)
local notation "S" => (Sextant.gram G u w)

lemma g : Sound β G :=
  (a.sound.trans.mul ((h.bank.model.sound a.land.loc).mono a.scale)).mul a.sound

lemma lor : Ev (Lorentz G) :=
  ((h.bank.model.sliced a.land.loc).and a.sound.ne).mono fun r => r.1.toLorentz.pull r.2

lemma unit : Ev (bil G u u = -1) := by
  filter_upwards [h.pole_unit a.land,a.sound.ne] with _ t j
  rw [bil_pull,mulVec_inv_mulVec₀ j,t.1]

lemma bounded : ‖u‖ ≲[β] 1 ∧ ‖w‖ ≲[β] 1 := by
  change ‖J⁻¹ *ᵥ pole d x‖ ≲[β] 1 ∧ _
  rigrow [a.size,a.sound.inv_bound,h.bank.pole_mild.bound a.land.loc,a.scale]

lemma gram : Ev (S).PosDef ∧ Sound β S :=
  Sextant.excite a.g a.bounded.1 a.bounded.2 a.lor a.unit a.angle

lemma local_jet :
    Ev (Turn.Good (cholesky S) w) ∧
    AllJetAt β 1 (fun p : Sextant.Data => Sextant.basis p.1 p.2.1 p.2.2) (G,u,w) :=
  Sextant.basis_jet (x:=(G,u,w)) (β:=β)
    (H:=Prod.fst) («u»:=fun p : Sextant.Data => p.2.1)
    (w:=fun p => p.2.2) (.id (by rigrow [a.g.bound,a.bounded])) a.size a.gram.1 a.gram.2

lemma iso : Ev (pull (met d.g x) (h.D.frame x J w) = eta 4) := by
  filter_upwards [h.met_eq a.land,a.lor,a.unit,a.gram.1] with _ e g hu p
  rw [←e,Desk.frame,pull_mul]
  exact Sextant.iso g.isSymm hu p

lemma axis : Ev (h.D.frame x J w *ᵥ e₀ = pole d x) := by
  filter_upwards [a.sound.ne] with _ j
  rw [Desk.frame,adapter,← mulVec_mulVec,Sextant.axis,mulVec_inv_mulVec₀ j]

lemma M : Sound spare (h.D.frame x J w) :=
  h.bank.frame a.land.loc a.iso a.axis

lemma prism {B F : Hy (Mat 4 4)} {s t : Hy ℝ}
    (sub : β ≤ subp)
    (eqn : Ev (B = h.D.frame x J w))
    (e : Ev (J = t • F))
    (radial : rad x ≐[mac] s)
    (rate : t ≲[subp] s⁻¹) :
    Prism.Frame d x B F s := by
  have axis := (eqn.and a.axis).mono fun r => r.1.symm ▸ r.2
  have iso := (eqn.and a.iso).mono fun r => r.1.symm ▸ r.2
  have sound := h.bank.frame a.land.loc iso axis
  refine ⟨a.land.loc,a.land.lat_le,a.land.same,axis,iso,?_,sound.ne,?_,
    by rigrow [sound.inv_bound,spare_low,low_light,light_mac],radial⟩
  · filter_upwards [e,a.sound.ne] with _ e j
    rw [e,det_smul] at j
    exact right_ne_zero_of_mul j
  · have l : Ev (F⁻¹ = t • J⁻¹) := by
      filter_upwards [e,a.sound.ne] with _ e j
      apply inv_eq_right_inv
      rw [mul_smul_comm,← smul_mul_assoc,← e,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr j)]
    rigrow [l,rate,a.sound.inv_bound,sub]

omit a

lemma jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Hy E} {p : Hy (E → V 4)} {M : Hy (E → Mat 4 4)} {w : Hy (E → V 3)}
    (g : h.Gauge β (p t) (M t) (w t)) (j : AllJetAt β (rad (p t)) p t)
    (b : AllJetAt β 1 M t) (s : AllJetAt β 1 w t) :
    AllJetAt β 1 (fun y => h.D.frame (p y) (M y) (w y)) t := by
  have l := h.mild.plot g.scale g.land.loc j
  have r : AllJetAt β 1 (fun y => h.D.pole (p y)) t :=
    h.bank.pole_mild.plot g.scale g.land.loc j
  have k : AllJetAt β 1
      (fun y => (pull (h.D.g (p y)) (M y), (M y)⁻¹ *ᵥ h.D.pole (p y), w y)) t := by
    unfold pull; rijet [l,b,r,s,inverse_jet b g.sound]
  have v : AllJetAt β 1
      (fun y => adapter (h.D.g (p y)) (h.D.pole (p y)) (M y) (w y)) t :=
    k.comp_left g.local_jet.2
  unfold Desk.frame
  rijet [b,v]

end Gauge

end Station

lemma scale_align {A : Mat 4 4} {w : V 3} (g : Prism.Aligned A w)
    {t : ℝ} (p : 0 < t) : Prism.Aligned (t • A) w := by
  obtain ⟨⟨_,a,b⟩,_,c,d⟩ := g
  refine ⟨⟨_,mul_pos p a,?_⟩,_,mul_pos p c,?_⟩
  · rw [smul_mulVec,b,smul_smul]
  · rw [transpose_smul,smul_mulVec,d,smul_smul]

lemma Desk.frame_eq {D : Desk} {x : V 4} {J : Mat 4 4} {w : V 3}
    (j : J.det ≠ 0) :
    (D.frame x J w)⁻¹ * J = (adapter (D.g x) (D.pole x) J w)⁻¹ := by
  rw [frame,Matrix.mul_inv_rev,nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr j)]

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {h} {β : Budget} {x : Hy (V 4)} {J : Hy (Mat 4 4)} {w : Hy (V 3)}

lemma Gauge.align (a : h.Gauge β x J w) :
    Ev (∀ {f z y q} {t : ℝ}, h.D.Image f z y w q → f z = x → 0 < t → J = t • jacmat f z →
      Prism.Aligned (Prism.compare h.D.v.L (h.D.frame x J w) (jacmat f z)) w) := by
  filter_upwards [a.sound.ne,h.pole_unit a.land,h.vp,a.lor,a.unit,a.gram.1,a.local_jet.1]
    with _ j p l lor u gp turn f z y q t m e pt ej
  have r : 0 < tx 1 (-w) ⬝ᵥ (t • (J⁻¹ *ᵥ h.D.pole x)) := by
    apply m.timelike
    rw [← jacmat_mulVec,mulVec_smul,← smul_mulVec,← ej,mulVec_inv_mulVec₀ j,e]
    exact p.time
  rw [dotProduct_smul,smul_eq_mul] at r
  obtain ⟨c,hc,E⟩ := m.alignment pt
  rw [e,← ej] at E
  rw [Prism.compare, show jacmat f z = t⁻¹ • J by rw [ej, inv_smul_smul₀ pt.ne'],
    mul_smul_comm,Desk.frame_eq j]
  apply scale_align _ (inv_pos.mpr l)
  apply scale_align _ (inv_pos.mpr pt)
  exact Sextant.align lor.isSymm u gp turn m.unit (pos_of_mul_pos_right r pt.le) hc E

variable (h)

lemma by_image {f : Hy (V 4 → V 4)} {z y : Hy (V 4)} {q t : Hy ℝ}
    (l : Land d i x) (b : spare ≤ β) (j : Sound β J)
    (m : Ev (h.D.Image f z y w q)) (e : Ev (f z = x))
    (r : Ev (J = t • jacmat f z)) :
    h.Gauge β x J w := by
  let p := fun [UIdx] => Flight.mom h.D.g (h.D.N y) (h.D.note y w) q
  have n : Ev (p ≠ 0) := m.mono fun g => g.finish.2
  let k : Hy (V 4) := wav (met d.g x) p
  let c : Hy ℝ := t * h.D.pitch y w
  let P : Hy (V 4) := pole d x
  have u : Ev (Jᵀ *ᵥ k = c • tx 1 (-w)) := by
    filter_upwards [m,e,r,h.met_eq l] with _ m e r g
    have g : h.D.g x = _ := g
    unfold k p c
    rw [r,transpose_smul,smul_mulVec,← g,← e,m.value,← terminal,m.pull,smul_smul]
  have a : k ⬝ᵥ P ≐[spare] rad p := h.bank.angle l.loc n
  have s : ‖k‖ ≐[spare] rad p := h.bank.old.air.wav_norm l.loc n
  have v : Ev (k ⬝ᵥ P = c * (tx 1 (-w) ⬝ᵥ (J⁻¹ *ᵥ P))) := by
    filter_upwards [u,j.ne] with _ u ne
    rw [← smul_eq_mul,← smul_dotProduct,← u,transpose_mulVec_dot,mulVec_inv_mulVec₀ ne]
  have hw := m.mono Desk.Image.unit
  refine ⟨l,b,j,hw.mono le_of_eq,?_⟩
  change tx 1 (-w) ⬝ᵥ (J⁻¹ *ᵥ P) ≐[β] 1
  rigrow [v,a,s,u,j.trans.apply k,b,hw,n]

namespace Caliber
open SmoothBranching.Extensions

variable {h} [CurvatureAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : Hy E} {σ : Hy ℝ} {z x : Hy (E → V 4)} {J : Hy (E → Mat 4 4)}
  (a : h.Caliber σ t z x J)
include a

lemma drift : AllJetAt low (recoil σ) (fun y => (J y)⁻¹ *ᵥ h.D.pole (x y) - e₀) t := by
  have j : AllJetAt low (recoil σ)
      (fun y => (J y)⁻¹ *ᵥ (h.D.pole (x y) - J y *ᵥ e₀)) t := by
    rijet [inverse_jet a.jac a.sound,a.pole_error]
  refine j.congr ?_
  filter_upwards [a.sound.ne,(a.jac 0).cd] with _ n c
  filter_upwards [c.continuousAt.matrix_det.eventually_ne n] with _ n
  rw [mulVec_sub,inv_mulVec_mulVec₀ n]

lemma gauge (r : Ev (rad w ≤ 1)) : h.Gauge low (x t) (J t) w := by
  refine ⟨a.land,spare_low,a.sound,r,?_⟩
  have v (u : V 4) (w : V 3) :
      tx 1 (-w) ⬝ᵥ u = tx 1 (-w) ⬝ᵥ (u-e₀) + 1 := by
    rw [dotProduct_sub,e₀,dot_tx]
    simp
  conv => arg 2; intro; rw [v]
  rigrow [a.drift.val,r,a.recoil_rate]

variable {w : Hy (E → V 3)} (j : AllJetAt low 1 w t) (r : Ev (rad (w t) ≤ 1))
include j r

lemma frame : AllJetAt low 1 (fun y => h.D.frame (x y) (J y) (w y)) t :=
  (a.gauge r).jet (a.jet.mono a.radius.2) a.jac j

lemma compare :
    AllJetAt low (recoil σ) (fun y => (h.D.frame (x y) (J y) (w y))⁻¹ * J y - 1) t := by
  refine (Sextant.compare a.recoil_rate.2 (a.metric_error.mono a.recoil_rate.1) a.drift j r).congr ?_
  filter_upwards [a.sound.ne,(a.jac 0).cd] with _ n c
  exact (c.continuousAt.matrix_det.eventually_ne n).mono fun y m =>
    congrArg (· - 1) (Desk.frame_eq m)

end Caliber

lemma vertex_frame :
    Ev (∀ w, h.D.frame h.D.v.x h.D.v.E w = h.D.v.E) := by
  filter_upwards [h.vgood,h.pole_vertex,h.sound.ne] with _ g p n w
  have p : h.D.pole (d.vertex i).x = _ := p
  have g : Vertex.Good h.D.g _ := g
  rw [Desk.frame,adapter,p,g.pull,inv_mulVec_mulVec₀ n,(Sextant.level w).2,mul_one]

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
