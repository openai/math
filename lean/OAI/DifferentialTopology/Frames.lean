module

public import OAI.DifferentialTopology.Thickenings
public import OAI.DifferentialTopology.LinearGroupComponents

namespace OAI

@[expose] public section

/-! Algebra of pointwise frames. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

lemma _root_.OAI.DifferentialTopology.clm_comp
    {E F G : Type} [NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    [NormedAddCommGroup G][NormedSpace ℝ G]
    {S:Type*}{m:Filter S}{p:S→F→L[ℝ] G}{q:S→E→L[ℝ] F}
    {a:F→L[ℝ] G}{b:E→L[ℝ] F}(t:Tendsto p m (𝓝 a))(u:Tendsto q m (𝓝 b)):
    Tendsto (fun s=>p s ∘L q s) m (𝓝 (a ∘L b)):=
 (show ContinuousAt (fun r:(F→L[ℝ] G)× (E→L[ℝ] F)=>r.1 ∘L r.2) (a,b) by fun_prop).tendsto.comp
    (t.prodMk_nhds u)

variable {X Y Z E F H : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

variable {x:X}{y:Y}{L:Ambient X→L[ℝ] E}{A:E→L[ℝ] Ambient X}

/-- A basis modelled on E, recording forward and backward maps. -/
structure TangentFrame (x:X)(A:E→L[ℝ] Ambient X)(L:Ambient X→L[ℝ] E) : Prop where
 leftInverse : ∀ v, L (A v) = v
 tangentProjection_eq : ∀ v, A (L v) = tangentProjection x v

namespace TangentFrame
variable (a : TangentFrame x A L)
include a
omit [FiniteDimensional ℝ E]

lemma before (v:Ambient X): L
    (tangentProjection x v)=L v:=by rw[←a.tangentProjection_eq,a.leftInverse]
lemma after (v : E) : tangentProjection x (A v) = A v := by rw[←a.tangentProjection_eq, a.leftInverse]

lemma same : localDim x = finrank ℝ E := by
 have e:E≃ₗ[ℝ] tangentSpace x :=
   .ofBijective (A.codRestrict _ (fun _ => tangentSpace_eq.mpr (a.after _))).toLinearMap
    ⟨fun _ _ e => LeftInverse.injective a.leftInverse (congrArg Subtype.val e),
      fun w => ⟨L w.val, Subtype.ext ((a.tangentProjection_eq w.val).trans (tangentSpace_eq.mp w.prop))⟩⟩
 exact e.finrank_eq.symm

variable {B:F→L[ℝ] Ambient X}{M:Ambient X→L[ℝ] F}
omit [FiniteDimensional ℝ F] in
lemma leads (b:TangentFrame x B M): A ∘L L ∘L B=B:=
 ContinuousLinearMap.ext fun _ => (a.tangentProjection_eq _).trans (b.after _)

omit [FiniteDimensional ℝ F] in
lemma transverse_inv (b : TangentFrame x B M) (v : F) : M
    (A (L (B v))) = v := by rw[a.tangentProjection_eq, b.after, b.leftInverse]

lemma link (b:TangentFrame x B M) : (L ∘L B).IsInvertible:=
 make_iso ⟨LeftInverse.injective (f := fun v => L (B v)) (g := fun u => M (A u)) (a.transverse_inv b),
   RightInverse.surjective (g := fun u => M (A u)) (b.transverse_inv a)⟩

lemma link_inv (b:TangentFrame x B M) : (L ∘L B).inverse=M ∘L A:=
 ContinuousLinearMap.ext fun v => (a.link b).injective <|
   ((a.link b).self_apply_inverse v).trans (b.transverse_inv a _).symm

omit [FiniteDimensional ℝ F]
lemma sep {B:F→L[ℝ] Ambient Y}{M:Ambient Y→L[ℝ] F}
   (b : TangentFrame y B M) :
    TangentFrame (x, y) (A.prodMap B) (L.prodMap M) :=
 ⟨fun _ => Prod.ext (a.leftInverse _) (b.leftInverse _),
   fun _ => by rw[tangentProjection_mk]; exact Prod.ext (a.tangentProjection_eq _) (b.tangentProjection_eq _)⟩

lemma rebase {P:F→L[ℝ] E}(p:P.IsInvertible) :
    TangentFrame x (A ∘L P) (P.inverse ∘L L):=
 ⟨fun v => by
    show P.inverse (L (A (P v))) = v
    rw[a.leftInverse, p.inverse_apply_self],
   fun v => by show A (P (P.inverse (L v))) = _; rw[p.self_apply_inverse, a.tangentProjection_eq]⟩

lemma forward {f : X → Y} (m : LocalDiffeoAt f x) :
    TangentFrame (f x) (differential f x ∘L A) (L ∘L inverseDifferential f x):=by
 obtain ⟨g, d⟩ := m.inverseGerms
 rw[d.inverseDifferential_eq]
 exact ⟨fun v => by show L (differential g _ (differential f _ (A v))) = _; rw[d.differential_comp_eq, a.before, a.leftInverse],
  fun v => by
    show differential f x (A (L (differential g _ v))) = tangentProjection (f x) v
    rw[a.tangentProjection_eq, m.smoothAt.differential_project,←d.inverseDifferential_eq, m.inv_right]⟩
end TangentFrame

lemma tangentFrame_id (x:E): TangentFrame x (1:E→L[ℝ] E) 1:=
 ⟨fun _ => rfl, fun _ => (tangentProjection_apply_vector ..).symm⟩

lemma LocalDiffeoAt.emb {x : E} {f : E → X} (m : LocalDiffeoAt f x) : TangentFrame (f x)
    (differential f x) (inverseDifferential f x) :=
 (tangentFrame_id x).forward m
lemma LocalDiffeoAt.coordinate {f : X → E} (m : LocalDiffeoAt f x) : TangentFrame x
    (inverseDifferential f x) (differential f x) :=
 ⟨fun _ => (m.inv_right _).trans (tangentProjection_apply_vector ..), m.inv_left⟩

/-- Orientation modelled on E. -/
structure Orientation (X E : Type) [TopologicalSpace X] [SmoothRetract X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
 frameSign : X→(E→L[ℝ] Ambient X)→ℤˣ
 transformationRule : ∀{x A L}, TangentFrame x A L→∀{p:E→L[ℝ] E}, p.IsInvertible→
           frameSign x (A ∘L p)=frameSign x A * detSign p
 localFrame : ∀x,∃A:X→(E→L[ℝ] Ambient X),∃L:X→(Ambient X→L[ℝ] E),
        ContinuousAt A x ∧ ContinuousAt L x ∧
        ∀ᶠu in 𝓝 x, TangentFrame u (A u) (L u) ∧ frameSign u (A u)=frameSign x (A x)

namespace Orientation
variable (b : Orientation X E)
include b
lemma exists_frame (x:X) : ∃A:E→L[ℝ] Ambient X,∃L,TangentFrame x A L:=
 let ⟨_, _, _, _, r⟩ := b.localFrame x; ⟨_, _, r.self_of_nhds.1⟩

lemma height : HasDimension X (finrank ℝ E) :=
 fun x => let ⟨_, _, r⟩ := b.exists_frame x; r.same

lemma change_frame (a : TangentFrame x A L)
    {B:E→L[ℝ] Ambient X}{M:Ambient X→L[ℝ] E}(r:TangentFrame x B M):
    b.frameSign x B=b.frameSign x A * detSign (L ∘L B):=
 (congrArg (b.frameSign x) (a.leads r)).symm.trans (b.transformationRule a (a.link r))

lemma orientation {S : Type*} {m : Filter S}
    {a:S→E→L[ℝ] Ambient X}{l:S→Ambient X→L[ℝ] E}{f:S→X}
    (o : TangentFrame x A L) (e : Tendsto f m (𝓝 x)) (c : Tendsto a m (𝓝 A))
    (r:∀ᶠs in m,TangentFrame (f s) (a s) (l s)):
    ∀ᶠs in m,b.frameSign (f s) (a s)=b.frameSign x A:=by
 obtain ⟨P, Q, _, d, i⟩ := b.localFrame x
 have z := i.self_of_nhds.1
 have u:Tendsto (fun s=>Q (f s) ∘L a s) m (𝓝 (Q x ∘L A)):= clm_comp (d.tendsto.comp e) c
 filter_upwards[r, e.eventually i, u.eventually (detSign_near (z.link o))] with s g w q
 rw[b.change_frame w.1 g, w.2, b.change_frame z o, q]
end Orientation

def Orientation.std (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Orientation E E where
 frameSign _ A := detSign A
 transformationRule := by
   intro x A L a p i
   exact detSign_comp ((tangentFrame_id x).link a) i
 localFrame x := ⟨fun _ => 1, fun _ => 1, continuousAt_const, continuousAt_const,
           Filter.Eventually.of_forall (fun _ => ⟨tangentFrame_id _, rfl⟩)⟩

def Orientation.sign (b : Orientation X E) (r : ℤˣ) : Orientation X E where
 frameSign x A := r*b.frameSign x A
 transformationRule := fun a _ u => by rw[b.transformationRule a u, mul_assoc]
 localFrame x := let ⟨_, _, t, u, w⟩ := b.localFrame x
         ⟨_, _, t, u, w.mono fun _ v => ⟨v.1, congrArg (fun z => r*z) v.2⟩⟩

def Orientation.rebase (b:Orientation X E) {D:F→L[ℝ] E}(d:D.IsInvertible): Orientation X F where
 frameSign x A:= b.frameSign x (A ∘L D.inverse)
 transformationRule := by
    intro x A L a p i
    have h := b.transformationRule (a.rebase d.inverse) (d.comp (i.comp d.inverse))
    have v:detSign (D ∘L p ∘L D.inverse)=detSign p:=by
        rw[detSign_comm d]
        congr 1; ext; simp [d.inverse_apply_self]
    rw[v] at h
    rwa[show (A ∘L p) ∘L D.inverse=(A ∘L D.inverse) ∘L D ∘L p ∘L D.inverse by
       ext
       simp [d.inverse_apply_self]]
 localFrame x := by
    obtain ⟨P, L, r, s, t⟩ := b.localFrame x
    have e(u:X):(P u ∘L D) ∘L D.inverse=P u:=by ext; simp [d.self_apply_inverse]
    exact ⟨_, _, r.clm_comp continuousAt_const, continuousAt_const.clm_comp s,
       t.mono fun u a => ⟨a.1.rebase d, by rw[e, e]; exact a.2⟩⟩

section
variable {x : X} {f : X → Y} {g : Y → Z}
def orientationSign (b : Orientation X E) (c : Orientation Y E) (f : X → Y) (x : X) : ℤˣ :=
 let A := (b.exists_frame x).choose
 b.frameSign x A * c.frameSign (f x) (differential f x ∘L A)

variable (b : Orientation X E) (c : Orientation Y E) (d : Orientation Z E)
omit [FiniteDimensional ℝ E] in
lemma TangentFrame.glue {B:E→L[ℝ]Ambient X}{M:Ambient X→L[ℝ] E}
    {A:E→L[ℝ]Ambient X}{L:Ambient X→L[ℝ] E}
    (a : TangentFrame x A L) (_ : TangentFrame x B M) (p : LocalDiffeoAt f x) :
   (M ∘L inverseDifferential f x) ∘L differential f x ∘L A=M ∘L A:=
 ContinuousLinearMap.ext fun v => show M (inverseDifferential f x (differential f x (A v))) = M (A v) from by
    rw[p.inv_left, a.after]

lemma orientationSign_eq {A:E→L[ℝ]Ambient X}{L:Ambient X→L[ℝ] E} (m:LocalDiffeoAt f x)
    (a:TangentFrame x A L):
   orientationSign b c f x=b.frameSign x A * c.frameSign (f x) (differential f x ∘L A):=by
 have r := (b.exists_frame x).choose_spec.choose_spec
 rw[b.change_frame r a, c.change_frame (r.forward m) (a.forward m), a.glue r m, mul_mul_mul_comm,
    Int.units_mul_self, mul_one]; rfl

lemma orientationSign_join (a : LocalDiffeoAt f x) (r : LocalDiffeoAt g (f x)) :
    orientationSign b d (g ∘ f) x = orientationSign b c f x*orientationSign c d g (f x) := by
 obtain ⟨A, L, t⟩ := b.exists_frame x
 rw[orientationSign_eq _ _ (a.join r) t, orientationSign_eq _ _ a t, orientationSign_eq _ _ r (t.forward a),
    differential_comp a.smoothAt r.smoothAt, comp_apply,
    mul_assoc (b.frameSign ..),←mul_assoc (c.frameSign ..), Int.units_mul_self, one_mul]
 rfl

@[simp] lemma orientationSign_id (x : X) : orientationSign b b id x = 1 := by
 obtain ⟨A, L, t⟩ := b.exists_frame x
 rw[orientationSign_eq _ _ (LocalDiffeoAt.id _) t,show differential id x ∘L A=A from ContinuousLinearMap.ext t.after]
 exact Int.units_mul_self _

lemma orientationSign_flat {f : E → E} {x : E} (m : LocalDiffeoAt f x) :
    orientationSign (.std E) (.std E) f x = detSign (differential f x) := by
 rw[orientationSign_eq _ _ m (tangentFrame_id x)]
 show detSign 1 * _ = _
 rw[detSign_one, one_mul]; rfl

lemma orientationSign_read {f : E → Y} {x : E} (m : LocalDiffeoAt f x) : orientationSign
    (.std E) c f x = c.frameSign (f x) (differential f x) := by
 rw[orientationSign_eq _ _ m (tangentFrame_id x)]
 show detSign 1 * _ = _
 rw[detSign_one, one_mul]; rfl

lemma orientationSign_congrNear {g:X→Y}(e:f =ᶠ[𝓝 x] g):
    orientationSign b c f x = orientationSign b c g x := by unfold orientationSign; rw[e.eq_of_nhds, differential_congrNear e]

lemma orientationSign_tendsto {S : Type*} {m : Filter S}
    {u : S → X} {j : S → X → Y}
    (a : LocalDiffeoAt f x)
    (t:∀ᶠs in m, LocalDiffeoAt (j s) (u s))
    (i : Tendsto u m (𝓝 x))
    (e : Tendsto (fun s => j s (u s)) m (𝓝 (f x)))
    (p : Tendsto (fun s => differential (j s) (u s)) m (𝓝 (differential f x))) :
    ∀ᶠs in m, orientationSign b c (j s) (u s)=orientationSign b c f x:=by
 obtain ⟨A, L, r, _, w⟩ := b.localFrame x
 have q := w.self_of_nhds.1
 have v:=c.orientation (l:=fun s=>L (u s) ∘L inverseDifferential (j s) (u s))
         (q.forward a) e (clm_comp p (r.tendsto.comp i))
         ((t.and (i.eventually w)).mono fun _ h => h.2.1.forward h.1)
 filter_upwards[t, i.eventually w, v] with s d y z
 rw[orientationSign_eq _ _ d y.1, orientationSign_eq _ _ a q, y.2]; exact congrArg _ z

lemma LocalDiffeoAt.orientationSign_near
    (a:LocalDiffeoAt f x):∀ᶠy in 𝓝 x,orientationSign b c f y=orientationSign b c f x:=
 orientationSign_tendsto b c (j := fun _ => f) a a.near tendsto_id a.smoothAt.continuousAt a.smoothAt.differential_smooth.continuousAt

lemma orientationSign_constant_on {K : Set X} (k : IsPreconnected K) (a :∀ x ∈ K, LocalDiffeoAt f x)
    {x y : X} (u : x ∈ K) (v : y ∈ K) : orientationSign b c f x = orientationSign b c f y :=
 k.induction₂' (fun x y => orientationSign b c f x = orientationSign b c f y)
    (fun _ m => ((a _ m).orientationSign_near b c).mono (fun _ r => ⟨r.symm, r⟩)
              |>.filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) u v

variable {j : Z×X → Y}

lemma orientationSign_track {p : Z×X} (a : LocalDiffeoAt (track j) p) :
    ∀ᶠq in 𝓝 p,orientationSign b c (fun x=>j (q.1,x)) q.2=orientationSign b c (fun x=>j (p.1,x)) p.2:=
 have t := track_smoothAt.mp a.smoothAt
 orientationSign_tendsto b c (j := fun (q : Z×X) x => j (q.1, x)) a.of_track
     (a.near.mono fun _ r => r.of_track) continuousAt_snd t.continuousAt t.d_right_smoothAt.continuousAt
end

end DifferentialTopology

end

end

end OAI

namespace Filter.Tendsto

export OAI.DifferentialTopology (clm_comp)

end Filter.Tendsto
