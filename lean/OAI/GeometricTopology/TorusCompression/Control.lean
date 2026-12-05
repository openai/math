module

public import OAI.GeometricTopology.TorusCompression.Refinement
public import OAI.GeometricTopology.TorusCompression.Reduction

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusEmbedding TorusSubdivision _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain Cut
open scoped InvarianceOfDomain.Point TorusSubdivision
set_option autoImplicit false
noncomputable section
variable {ι : Type} [Finite ι] {p : TorusParametrization} {ε δ : ℝ}

abbrev AngularControl (l r δ : ℝ) (q : TorusChart) :=
    ∀ x ∈ solid,∀ s ∈ EmbeddedArc.parameterInterval, x.2 = circleAt s → dist (q.e x) (coreAt (oscillatingProfile l r s)) ≤ δ

def AdmitsAngularControl (u : Cut p ι) := ∀ a b : ℝ, a<b → b<a+1 → ∀ ε>0, ∃ C : DisjointTori ι,
     u.Realizable C ∧ (∀ i, AngularControl a b ε (C.charts i) ∨ AngularControl b (a+1) ε (C.charts i))

def AdmitsSmallTori (u : Cut p ι) := ∀ ε>0, ∃ C : DisjointTori ι,
     u.Realizable C ∧ (∀ i, ∀ x ∈ solid, dist ((C.charts i).e x) (0, x.2) ≤ ε)

def HasPlugs (C : DisjointTori ι) := ∀ i, Nonempty (PlugTemplate C i)

variable {M : Type*} [PseudoMetricSpace M] (f : OpenSolidTorus → M)

/-- N available steps. -/
def OscillationBound (f : OpenSolidTorus → M) (ε : ℝ) : ℕ → Prop
| 0 => ∀ x ∈ solid,∀ y ∈ solid, dist (f x) (f y) ≤ ε
| n+1 => ∃ a, SmallPartition (f ∘ coreAt) ε (n+1+(n+1)) a (a+1)

namespace OscillationBound
variable {n : ℕ} {q : Cut p ι} (h : ContinuousOn f solid) (e : ε < δ)
def OscillationMargin (f : OpenSolidTorus → M) (ε δ t : ℝ) :=
    ∀ x ∈ solid,∀ y ∈ solid,∀ v ∈ solid,∀ w ∈ solid,
  dist x v ≤ t → dist y w ≤ t → dist (f x) (f y) ≤ ε → dist (f v) (f w) ≤ δ
include h e
lemma exists_slack : ∃ t>0, OscillationMargin f ε δ t := by
 obtain ⟨t, v, d⟩ := Metric.uniformContinuousOn_iff.mp (solid_compact.uniformContinuousOn_of_continuous h) ((δ-ε)/2) (by linarith)
 refine ⟨t/2, half_pos v, fun x x' y y' l l' m m' k s w =>?_⟩
 have H := d x x' l l' (lt_of_le_of_lt k (half_lt_self v)) -- implicit?
 have V := d y y' m m' (lt_of_le_of_lt s (half_lt_self v))
 linarith [dist_triangle (f l) (f x) (f y), dist_triangle (f l) (f y) (f m), dist_comm (f l) (f x)]

omit [Finite ι] in
lemma exists_child_bound (u : AdmitsSmallTori q) (p : OscillationBound f ε n) :
    ∃ C, q.Realizable C ∧ ∀ i, OscillationBound (f ∘ (C.charts i).e) δ n := by
 obtain ⟨t, v, d⟩ := exists_slack f h e
 obtain ⟨C, x, a⟩ := u _ v
 refine ⟨C, x, fun i =>?_⟩; have b : MapsTo (C.charts i).e solid solid := image_subset_iff.mp ((C.inside i).trans interior_subset)
 cases n with
 | zero=> exact fun x x' y y'=> le_trans (p _ (b x') _ (b y')) e.le -- p defeq?
 | succ n =>
   obtain ⟨x, k⟩ := p; refine ⟨x, SmallPartition.monotone_reparam strictMono_id k (fun x y _ _ _ m z u w i' => ?_)⟩
   have l (x) : dist (coreAt x) ((C.charts i).e (coreAt x)) ≤ t := by rw [dist_comm]; exact a i _ (sky_solid _)
   exact d _ (sky_solid z) _ (sky_solid w) _ (b (sky_solid _)) _ (b (sky_solid _)) (l _) (l _) (m _ u _ i')

omit h e in
theorem child_bound {c : TorusChart} {v l r : ℝ} (p : l<r)
    (m : SmallPartition (f ∘ coreAt) ε (n+1) l r) (c' : c.solidImage ⊆ interior solid)
    (u : OscillationMargin f ε δ v) (w : AngularControl l r v c) : OscillationBound (f ∘ c.e) δ n := by
 have b : MapsTo c.e solid solid := image_subset_iff.mp (c'.trans interior_subset)
 have D x (i : x ∈ solid) s (t : s ∈ EmbeddedArc.parameterInterval) (v' : x.2 = circleAt s) := w x i s t v'
 have H {A B : ℝ} (g : SmallOscillation (f ∘ coreAt) ε A B) x y (x' : x ∈ solid) (y' : y ∈ solid) s t (i : s ∈ EmbeddedArc.parameterInterval) (j : t ∈ EmbeddedArc.parameterInterval)
    (k : x.2 = circleAt s) (L : y.2 = circleAt t) (w : oscillatingProfile l r s ∈ Icc A B) (m : oscillatingProfile l r t ∈ Icc A B) : dist (f (c.e x)) (f (c.e y)) ≤ δ :=
   u _ (sky_solid _) _ (sky_solid _) _ (b x') _ (b y') (by rw [dist_comm]; exact D _ x' _ i k) (by rw [dist_comm]; exact D _ y' _ j L) (g _ w _ m)
 cases n with
 | zero =>
   intro x x' y y'; obtain ⟨s, v, w⟩ := exists_parameter x.2; obtain ⟨t, u, w'⟩ := exists_parameter y.2
   exact H m.smallOscillation_of_one _ _ x' y' _ _ v u w.symm w'.symm (mem_radius_interval p v) (mem_radius_interval p u)
 | succ n => exact SmallPartition.mirror_fold p m (fun x => congrArg (f ∘ c.e) (periodic_coreAt x)) (fun l r v x p y a u m => H v _ _ (sky_solid _) (sky_solid _)
    _ _ p a rfl rfl u m)
omit [Finite ι] in

omit [Finite ι] in
lemma realize_with_bound (q' : AdmitsAngularControl q) (p : OscillationBound f ε (n+1)) :
    ∃ C, q.Realizable C ∧ ∀ i, OscillationBound (f ∘ (C.charts i).e) δ n := by
 obtain ⟨x, k⟩ := p; obtain ⟨t, b, e⟩ := exists_slack f h e
 obtain ⟨y, A, B⟩ := k.split
 obtain ⟨C, v, m⟩ := q' _ _ A.lt B.lt _ b
 exact ⟨C, v, fun i => (m i).elim (child_bound f A.lt A (C.inside i) e) (child_bound f B.lt B (C.inside i) e)⟩
end OscillationBound

end
end GeometricTopology.TorusCompression

end

end OAI
