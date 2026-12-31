module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Scene

/-!
# Continued coordinates in vanishing-height frames

If near a point **both** coordinate systems have limits, recentering plus
overlap forces an affine transition on the entire region where one of them
has limits. Thus we can continue convergence to rational profiles
(the class is closed under affine changes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

def Reads (l : Filter ℕ) (d : Device) (z : ℕ → Zoom) (b : ℕ → Frame) (y v : X) :=
  Tendsto (fun t => (b t.1).read d ((z t.1).f t.2)) (l ×ˢ 𝓝 y) (𝓝 v)

variable {l : Filter ℕ} {x : X}

/-- If a sequence of matrices takes convergent test vectors to convergent
vectors, and these test limits cover a neighborhood, it converges. -/
private lemma tested {M : ℕ → Matrix4}
    (h : ∀ᶠ v in 𝓝 x, ∃ f : ℕ → X, ∃ w, Tendsto f l (𝓝 (v - x)) ∧
      Tendsto (fun i => M i *ᵥ f i) l (𝓝 w)) :
    ∃ B, Tendsto M l (𝓝 B) := by
  have all (v : X) : ∃ f : ℕ → X, ∃ w, Tendsto f l (𝓝 v) ∧ Tendsto (fun i => M i *ᵥ f i) l (𝓝 w) := by
    have t : Tendsto (fun r : ℝ => r • v + x) (𝓝[≠] 0) (𝓝 x) := by
      have tr : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_smul,zero_add] using!
        ((tr.smul (tendsto_const_nhds (x := v))).add (tendsto_const_nhds (x := x)))
    obtain ⟨r,hr,f,w,a,b⟩ := ((eventually_mem_nhdsWithin).and (t.eventually h)).exists
    change r ≠ 0 at hr
    refine ⟨fun i => r⁻¹ • f i, r⁻¹ • w, ?_, ?_⟩
    · simpa only [add_sub_cancel_right,inv_smul_smul₀ hr] using!
        (tendsto_const_nhds (x := r⁻¹)).smul a
    · exact ((tendsto_const_nhds (x := r⁻¹)).smul b).congr fun i => (mulVec_smul ..).symm
  choose f w a b using fun j => all ((1 : Matrix4).col j)
  let A (i : ℕ) : Matrix4 := Matrix.of fun k j => f j i k
  let B : Matrix4 := Matrix.of fun k j => w j k
  have t : Tendsto A l (𝓝 1) := tendsto_matrix.mpr fun k j => tendsto_pi_nhds.mp (a j) k
  have p : Tendsto (fun i => M i * A i) l (𝓝 B) :=
    tendsto_matrix.mpr fun k j => tendsto_pi_nhds.mp (b j) k
  have d : (1 : Matrix4).det ≠ 0 := by rw [det_one]; exact one_ne_zero
  refine ⟨_,(p.matrix_mul (t.matrix_inv d)).congr' ?_⟩
  filter_upwards [t.eventually_det_ne d] with i hi
  rw [mul_assoc, mat_mul_inv hi,mul_one]

variable {d : Device} {z : ℕ → Zoom} {w : Window} {p : X} {s r : Patch}

private def offset (d : Device) (z : ℕ → Zoom) (x : X) (A : ℕ → Matrix4) (t : ℕ × X) : X :=
  (A t.1)⁻¹ *ᵥ d.log ((z t.1).f x) ((z t.1).f t.2)

private lemma slide (hs : s.Small d l w p) (land : Lands l z w x p)
    {u : X} (h : Reads l d z s.b x u) :
    ∃ A : ℕ → Matrix4, (∀ᶠ i in l, (A i).det ≠ 0) ∧
      ∀ y, Lands l z w y p → ∀ v,
        (Reads l d z s.b y v ↔ Tendsto (offset d z x A) (l ×ˢ 𝓝 y) (𝓝 (v-u))) := by
  obtain ⟨A,dA,e⟩ := hs.recenter _ u land.point (at_point h)
  exact ⟨A,dA,fun y hy v => e _ (l ×ˢ 𝓝 y) Prod.fst (fun t => (z t.1).f t.2) tendsto_fst hy v⟩

variable {F G : X → X}

/-- Find the affine transition from r to s, using overlap near x. -/
private lemma transition (hs : s.Small d l w p) (hr : r.Small d l w p)
    (both : ∀ᶠ y in 𝓝 x, Lands l z w y p ∧ Reads l d z s.b y (F y) ∧ Reads l d z r.b y (G y))
    (loc : Local G x) :
    ∃ b : X, ∃ B : Matrix4, ∀ y, Lands l z w y p → ∀ v, Reads l d z r.b y v →
      Reads l d z s.b y (b + B *ᵥ v) := by
  obtain ⟨land,fx,gx⟩ := both.self_of_nhds
  obtain ⟨A,-,e⟩ := slide hs land fx
  obtain ⟨D,hD,e'⟩ := slide hr land gx
  let M i := (A i)⁻¹ * D i
  have eq i (hi : (D i).det ≠ 0) y :
      offset d z x A (i,y) = M i *ᵥ offset d z x D (i,y) := by
    simp only [offset,M,← mulVec_mulVec, mulVec_inv_mulVec₀ hi]
  have : ∃ B, Tendsto M l (𝓝 B) := by
    apply tested (x := G x)
    rw [← loc.map]
    refine eventually_map.mpr ?_
    filter_upwards [both] with y hy
    have tf := (e y hy.1 _).mp hy.2.1
    have tg := (e' y hy.1 _).mp hy.2.2
    exact ⟨_, _, at_point tg, (at_point tf).congr' (hD.mono fun i hi => eq i hi y)⟩
  obtain ⟨B,t⟩ := this
  refine ⟨F x - B *ᵥ G x, B, fun y hy v hv => (e _ hy _).mpr ?_⟩
  rw [show F x - B *ᵥ G x + B *ᵥ v - F x = B *ᵥ (v - G x) by rw [mulVec_sub]; abel]
  refine ((t.comp tendsto_fst).matrix_mulVec ((e' _ hy _).mp hv)).congr' ?_
  exact (tendsto_fst.eventually hD).mono fun _ hi => (eq _ hi _).symm

variable {S : Set X} {q : Coeff}

structure Sight (l : Filter ℕ) (d : Device) (z : ℕ → Zoom) (w : Window) (p : X) (q : Coeff)
    (x : X) (s : Patch) (F : X → X) : Prop where
  small : s.Small d l w p
  rational : RationalMap q F
  loc : ∀ᶠ y in 𝓝 x, Local F y
  reads : ∀ᶠ y in 𝓝 x, Reads l d z s.b y (F y)

lemma Sight.continue [l.NeBot] (ho : IsOpen S) (conn : IsPreconnected S)
    (land : ∀ y ∈ S, Lands l z w y p) (pos : Positive S q)
    (cov : ∀ y ∈ S, ∃ r G, Sight l d z w p q y r G)
    (hx : x ∈ S) (h : Sight l d z w p q x s F)
    (y) (hy : y ∈ S) : Reads l d z s.b y (F y) := by
  let P x := ∀ᶠ z' in 𝓝 x, Reads l d z s.b z' (F z')
  refine (propagate conn P ?_ hx h.reads y hy).self_of_nhds
  intro a ha
  by_cases yes : P a
  · exact (eventually_eventually_nhds.mpr yes).mono fun _ hw => iff_of_true yes hw
  obtain ⟨r,G,k⟩ := cov _ ha
  have near := (eventually_mem_set.mpr (ho.mem_nhds ha)).and k.reads
  filter_upwards [near.eventually_nhds, k.loc] with t nt loc
  refine iff_of_false yes fun pt => yes ?_
  obtain ⟨b,B,e⟩ := transition h.small k.small
    ((nt.and pt).mono fun u hu => ⟨land u hu.1.1,hu.2,hu.1.2⟩) loc
  have eq : F =ᶠ[𝓝 t] (fun u => b + B *ᵥ G u) :=
    (nt.and pt).mono fun u hu => tendsto_nhds_unique hu.2 (e u (land _ hu.1.1) _ hu.1.2)
  filter_upwards [near] with u hu
  rw [h.rational.eq (k.rational.affine B b) (pos _ nt.self_of_nhds.1).ne' eq (pos _ hu.1).ne']
  exact e _ (land _ hu.1) _ hu.2

lemma Local.congr (h : Local F x) (e : F =ᶠ[𝓝 x] G) : Local G x :=
  ⟨h.1.congr_of_eventuallyEq e.symm, by rw [← e.jacmat_eq]; exact h.2⟩

open SmoothBranching.Coord

lemma Patch.Valid.sight [CurvatureAPI] [ConformalAPI] {c : Cell}
    (h : s.Valid c d l z x w p) (t : Tendsto (fun i => (s.b i).A) l (𝓝 0))
    (sh : Shape s.model q x) {a : ℝ} (ha : a ≠ 0) :
    ∃ F, Sight l d z w p (a • q) x s F ∧ s.H =ᶠ[𝓝 x] F := by
  have sm := h.small t
  have sh' : Shape (pullback s.H (fun _ => eta 4)) q x := by
    filter_upwards [sh,h.tends_H.eventually sm.metric] with y hy eq
    refine ⟨hy.1,hy.2.trans ?_⟩
    rw [Patch.model,pullback,pullback,eq]
  obtain ⟨F,r,e⟩ := sh'.rational
    (h.conf.mono fun _ i => ⟨i.1.of_le (by decide),i.2.1⟩)
  refine ⟨F,⟨sm,r.scale ha,?_,?_⟩, e⟩
  · filter_upwards [h.conf,e.eventuallyEq_nhds] with y i eq
    exact Local.congr ⟨i.1.of_le (by decide),i.2.1⟩ eq
  · filter_upwards [h.read,e] with y r' eq
    rw [← eq]
    exact r'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
