import OAI.Geometry.DifferentialTopology.ParametricSard
import OAI.Topology.LocalProperties

/-!
Study transverse coincidences, double points and triple points of maps in a smooth family.
Parametric dimension bounds also control avoidance of countable smooth images.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z S E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {R : E→L[ℝ] Ambient X} {M : Ambient Y→L[ℝ] F} {f : X→Y}
    {n : X→S→L[ℝ] Ambient Y}{b : X→ℝ}{s : S}{x : X}{v : E}

lemma localDim_eventually (x : X) : ∀ᶠy in 𝓝 x, localDim y = localDim x := by
 obtain ⟨p, q, e⟩ := smoothInverseAt_coordinate x
 exact e.eventually.mono fun _ a => a.regularAt.dim_eq.trans (localDim_low _)

lemma SurjectiveDeriv.of_left_slice {g : X×Y→Z} {u : X} {v : Y}
    (a : SmoothAt g (u, v))(h : SurjectiveDeriv (fun t => g (t, v)) u) :
    SurjectiveDeriv g (u, v) := by
 intro w m;obtain ⟨l, d⟩ := h w m
 exact ⟨(l, 0), (d_left a _).symm.trans d⟩

lemma SurjectiveDeriv.radial {g : X→E→L[ℝ]F}
    (a : SmoothAt (fun u : X×E => g u.1 u.2) (x, v))
    (h : SurjectiveDeriv (fun u : X×E => g u.1 u.2) (x, v))
    (k : localDim (x, v) ≤ finrank ℝ F)
    (i : g x v = 0) :
    v = 0 := by
 have e : localDim (x, v) = localDim (g x v) :=
    le_antisymm (k.trans (localDim_low (g x v)).symm.le) (h.localDim_le a)
 have L := (injectiveDeriv_iff_surjectiveDeriv a e).mpr h
 exact congrArg Prod.snd (L (0, v) (tangent_split.mpr ⟨zero_mem _, tangent_low ..⟩)
    ((d_right a _).symm.trans ((d_lin (g x) v v).trans i)))

private lemma local_ae_immersive (R : E→L[ℝ]Ambient X) (v : E)
    (p : RegularPerturbationAt f n b s x)(d : JetPerturbation n)(l : b x ≠ 0)
    (r : localDim (x, v) ≤ finrank ℝ F)
    (e : tangentProj x (R v) ≠ 0)
    (M : Ambient Y→L[ℝ]F)
    (i : ∀w : F, ∃z ∈ Tangent (perturb f n b s x), M z = w) :
    ∃U∈𝓝 (s, x, v), ∀ᶠt in haarAE S, ∀y : X, ∀w : E,
        (t, y, w) ∈ U→ambientDeriv (perturb f n b t) y (R w) = 0→w = 0 := by
   let G(z : S×X×E) := M (ambientDeriv (perturb f n b z.1) z.2.1 (R z.2.2))
   have A : SmoothAt G (s, x, v) := by
      have p1:SmoothAt (fun z:S×X×E=>(z.1,z.2.1)) (s,x,v):=by fun_prop
      have p2:SmoothAt (fun z:S×X×E=>R z.2.2) (s,x,v):=by fun_prop
      exact ((p1.compWith p.smoothAt_perturb_deriv).clm p2).compWith (.lin M _)
   have T : SurjectiveDeriv G (s, x, v) := by
      apply SurjectiveDeriv.of_left_slice A
      intro w _
      obtain ⟨_, H, K⟩ := i w
      obtain ⟨z, q⟩ := p.prescribes_deriv d l _ e H
      use z
      let L := fun t => ambientDeriv (perturb f n b t) x (R v)
      have j : SmoothAt L s := p.smoothAt_perturb_deriv.left.clm (SmoothAt.away ..)
      show ambientDeriv (M ∘ L) s z = w
      rw [d_comp j (SmoothAt.lin M _), d_lin, q]
      exact K
   have U :=
     ((continuousAt_snd (p := (s, x, v))).eventually (localDim_eventually _)).and
       (A.eventually.and (T.eventually A))
   refine ⟨_, U, (parametric_sard G).mono ?_⟩
   rintro t h y w ⟨u, j, k⟩ o
   have l : localDim (y, w) ≤ finrank ℝ F := u.trans_le r
   have Z:G (t,y,w)=0:=by dsimp only [G]; rw[o,map_zero]
   have e := h _ l Z j k
   exact SurjectiveDeriv.radial (g := fun x => M.comp ((ambientDeriv (perturb f n b t) x).comp R))
     j.right e l Z

lemma jetPerturbation_break (f : X→Y) (d : JetPerturbation n) (b : X→ℝ) (R : E→L[ℝ]Ambient X) :
    ∀ᶠs in haarAE S, ∀x : X, ∀v : E,
      (RegularPerturbationAt f n b s x)→b x ≠ 0→
        localDim x + finrank ℝ E ≤ localDim (perturb f n b s x) →
        ambientDeriv (perturb f n b s) x (R v) = 0→tangentProj x (R v) = 0 := by

 let B:={z:S×X×E|RegularPerturbationAt f n b z.1 z.2.1 ∧ b z.2.1≠0 ∧
        localDim (z.2) ≤ localDim (perturb f n b z.1 z.2.1) ∧
        ambientDeriv (perturb f n b z.1) z.2.1 (R z.2.2) = 0 ∧ tangentProj z.2.1 (R z.2.2) ≠ 0}
 have h := haarAE_avoid B (by
   rintro ⟨s, x, v⟩ ⟨p, l, r, _, e⟩
   let M := projectTangent (perturb f n b s x)
   obtain ⟨V, a, c⟩ :=
     local_ae_immersive R v p d l r e M (fun w => ⟨w, w.property,
           Subtype.ext (tangent_eq.mp w.property)⟩)
   refine ⟨B∩V, inter_mem_nhdsWithin _ a, c.mono ?_⟩
   rintro t h ⟨y, w⟩ ⟨⟨_, _, _, o, m⟩, k⟩
   have := h _ _ k o
   apply m
   simp [this])
 exact h.mono fun _ w x v m n l g => by_contra fun e => w (x, v)
    ⟨m, n, by rwa [localDim_split, localDim_low], g, e⟩

def SpansTangent (x : X) (R : E→L[ℝ]Ambient X) : Prop :=
  ∀w ∈ Tangent x, ∃v : E, tangentProj x (R v) = w

lemma spansTangent_eventually {x : X} (a : SpansTangent x R) : ∀ᶠy in 𝓝 x, SpansTangent y R := by
 have : Nonempty X := ⟨x⟩
 let f(u : X×E) : X := retract (embed u.1+R u.2)
 have h (y : X) : SmoothAt f (y, 0) := by
    exact (show SmoothAt (fun u => embed u.1+R u.2) (y, 0) from by fun_prop).compWith
      (by simpa using SmoothAt.retract y)
 have t (y : X) : SurjectiveDeriv (fun w => f (y, w)) 0 ↔ SpansTangent y R := by
    have g(v : E) : ambientDeriv (fun w => f (y, w)) 0 v = tangentProj y (R v) := by
       have b:SmoothAt (retract (X:=X)) (embed y+R 0):=by simpa using SmoothAt.retract y
       have i:SmoothAt (fun (w:E)=>embed y+R w) 0:=by fun_prop
       rw [show (fun w => f (y, w)) = retract ∘ (fun w => embed y+R w) from rfl, d_comp i b]
       simp [ambientDerivProc, d_retract]
    show (∀w ∈ Tangent (f (y, 0)), ∃v, _) ↔ _
    simp only [SpansTangent, g, show f (y, 0) = y by simp[f]]
 have k := (track_surjectiveDeriv (h x)).2 ((t x).2 a)
 filter_upwards[(continuousAt_id.prodMk continuousAt_const).eventually (k.eventually (h x).track)]
     with y c using (t y).mp ((track_surjectiveDeriv (h y)).1 c)

lemma haarAE_immersionAt (f : X→Y) (d : JetPerturbation n) (b : X→ℝ) :
    ∀ᶠs in haarAE S, ∀x, RegularPerturbationAt f n b s x→
       2*localDim x ≤ localDim (perturb f n b s x)→
       b x ≠ 0→ImmersionAt (perturb f n b s) x := by
 apply haarAE_local
 rintro ⟨t, x⟩
 let R : Tangent x→L[ℝ] Ambient X := (Tangent x).subtypeL
 have T : SpansTangent x R := fun v h => ⟨⟨v, h⟩, tangent_eq.mp h⟩
 refine ⟨_, continuousAt_snd.eventually ((spansTangent_eventually T).and (localDim_eventually x)),
     (jetPerturbation_break f d b R).mono ?_⟩
 rintro s A y ⟨T, Z⟩ u i j
 refine ⟨u.smooth_slice, ?_⟩
 intro v h k
 obtain ⟨w, z⟩ := T v h
 rw [←z, u.smooth_slice.deriv_tangentProj] at k
 rw[←z, A _ _ u j _ k]
 change localDim y = localDim x at Z
 rw [two_mul, Z] at i
 rw [Z];exact i

lemma haarAE_track_immersionAt (f : Z×X→Y) {n : Z×X→S→L[ℝ]Ambient Y} (d : JetPerturbation n)
    (b : Z×X→ℝ) :
    ∀ᶠs in haarAE S, ∀m : Z×X, RegularPerturbationAt f n b s m→
       localDim m + localDim m.2 ≤ localDim (perturb f n b s m)→
       b m ≠ 0→ImmersionAt (track (perturb f n b s)) m := by
 apply haarAE_local
 rintro ⟨t, z, x⟩
 let R : Tangent x→L[ℝ] Ambient X := (Tangent x).subtypeL
 let M : Tangent x→L[ℝ] Ambient (Z×X) := (0 : Tangent x→L[ℝ]Ambient Z).prod R
 have T : SpansTangent x R := fun v h => ⟨⟨v, h⟩, tangent_eq.mp h⟩
 refine ⟨_, continuousAt_snd.snd.eventually ((spansTangent_eventually T).and
       (localDim_eventually x)), (jetPerturbation_break f d b M).mono ?_⟩
 rintro s A ⟨z, y⟩ ⟨T, Z⟩ u i j
 refine ImmersionAt.track ?_ u.smooth_slice
 refine ⟨u.smooth_slice.right, ?_⟩
 intro v h k
 obtain ⟨w, c⟩ := T v h
 rw[←c, u.smooth_slice.right.deriv_tangentProj, d_right u.smooth_slice] at k
 have l : localDim (z, y) + finrank ℝ (Tangent x) ≤ localDim (perturb f n b s (z, y)) := by
    rw [Z] at i;exact i
 rw [←c]
 have h := A _ _ u j l k
 rw [tangentProj_split] at h
 exact congrArg Prod.snd h

end

end OAI.Geometry.DifferentialTopology

/-! Transverse coincidences of two maps with the same domain. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z S E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure TransverseCoincidenceAt (f g : X→Y) (x : X) : Prop where
 eq : f x = g x
 smooth_left : SmoothAt f x
 smooth_right : SmoothAt g x
 surjective_sub : ∀w ∈ Tangent (f x), ∃v, ambientDeriv f x v - ambientDeriv g x v = w

variable {f g : X→Y} {x : X} {h : Y→Z}

lemma SmoothAt.deriv_mem_tangent (a : SmoothAt f x) (v : Ambient X) :
    OAI.Geometry.DifferentialTopology.ambientDeriv f x v ∈ Tangent (f x) :=
  tangent_eq.2 (a.tangentProj_deriv v)

lemma TransverseCoincidenceAt.swap (a : TransverseCoincidenceAt f g x) :
    TransverseCoincidenceAt g f x := by
 refine ⟨a.eq.symm, a.smooth_right, a.smooth_left, ?_⟩
 rw [←a.eq]
 intro w l
 obtain ⟨v, e⟩ := a.surjective_sub _ (neg_mem l)
 exact ⟨v, by rw[←neg_sub, e, neg_neg]⟩

lemma TransverseCoincidenceAt.compWith (a : TransverseCoincidenceAt f g x) (b : SmoothAt h (f x))
    (c : SurjectiveDeriv h (f x)) :
    TransverseCoincidenceAt (h∘f) (h∘g) x := by
 have d : SmoothAt h (g x) := a.eq ▸ b
 refine ⟨congrArg h a.eq, a.smooth_left.compWith b, a.smooth_right.compWith d, ?_⟩
 intro w m
 obtain ⟨u, e⟩ := c _ m
 obtain ⟨v, t⟩ := a.surjective_sub _ (tangent_eq.2 (tangentProj_tangentProj _ u))
 exact ⟨v, by rw [d_comp a.smooth_left b, d_comp a.smooth_right d, ←a.eq, ←map_sub, t, b.deriv_tangentProj, e]⟩

lemma TransverseCoincidenceAt.recover (a : TransverseCoincidenceAt (h∘f) (h∘g) x)
    (e : f x = g x)(c : SmoothAt f x)(d : SmoothAt g x)(b : ImmersionAt h (f x)) :
      TransverseCoincidenceAt f g x := by
 refine ⟨e, c, d, ?_⟩
 intro w l
 obtain ⟨v, t⟩ := a.surjective_sub _ (b.smoothAt.deriv_mem_tangent w)
 use v
 rw [d_comp c b.smoothAt, d_comp d (e ▸ b.smoothAt), ←e] at t
 exact sub_eq_zero.1 (b.injectiveDeriv _ (sub_mem (sub_mem (c.deriv_mem_tangent _)
         (e.symm ▸ d.deriv_mem_tangent v)) l)
     (by rw[map_sub,map_sub,t,sub_self]))

lemma transverseCoincidenceAt_euclid {f g : X→E} (a : SmoothAt f x) (b : SmoothAt g x)
    (e : f x = g x) :
    TransverseCoincidenceAt f g x ↔ SurjectiveDeriv (fun u => f u-g u) x := by
 constructor
 · intro d w m
   obtain ⟨v, t⟩ := d.surjective_sub w (tangent_low ..)
   exact ⟨v, by rwa [d_sub a b]⟩
 intro d
 refine ⟨e, a, b, fun w m => ?_⟩
 obtain ⟨v, t⟩ := d w (tangent_low ..)
 exact ⟨v, (d_sub a b _).symm.trans t⟩

lemma TransverseCoincidenceAt.localDim_le (d : TransverseCoincidenceAt f g x) :
    localDim (f x) ≤ localDim x := by
 obtain ⟨p, q, i⟩ := smoothInverseAt_coordinate (f x)
 have b := d.compWith i.smoothAt i.regularAt.surjectiveDeriv
 have t :=
   ((transverseCoincidenceAt_euclid b.smooth_left b.smooth_right b.eq).1 b).localDim_le
     (b.smooth_left.sub b.smooth_right)
 rw[localDim_low] at t;exact t

lemma ae_transverse_slice_in_chart (f g : S×X→Y) (p : Y→E) :
    ∀ᶠs in haarAE S, ∀x : X, DifferentialTopology.RegularAt p (f (s, x))→
       localDim x ≤ localDim (f (s, x))→TransverseCoincidenceAt f g (s, x)→
       TransverseCoincidenceAt (fun u => f (s, u)) (fun u => g (s, u)) x := by
 filter_upwards [parametric_sard (fun t => p (f t)-p (g t))] with s A
 intro x i m a
 have e := a.compWith i.smoothAt i.surjectiveDeriv
 have d : localDim x ≤ finrank ℝ E := by
    rw [i.dim_eq, localDim_low] at m;exact m
 have H : SurjectiveDeriv (fun u => p (f (s, u))-p (g (s, u))) x :=
    A x d (by rw[a.eq, sub_self]) (e.smooth_left.sub e.smooth_right) ((transverseCoincidenceAt_euclid e.smooth_left e.smooth_right e.eq).1 e)
 exact ((transverseCoincidenceAt_euclid e.smooth_left.right e.smooth_right.right e.eq).2 H).recover
   a.eq a.smooth_left.right a.smooth_right.right i.toImmersionAt

lemma ae_transverse_slice (f g : S×X→Y) :
    ∀ᶠs in haarAE S, ∀x : X,
       localDim x ≤ localDim (f (s, x))→TransverseCoincidenceAt f g (s, x)→
       TransverseCoincidenceAt (fun u => f (s, u)) (fun u => g (s, u)) x := by
 let B:={z:S×X|localDim z.2≤localDim (f z) ∧ TransverseCoincidenceAt f g z∧
    ¬TransverseCoincidenceAt (fun u => f (z.1, u)) (fun u => g (z.1, u)) z.2}
 have h := haarAE_avoid B (by
    rintro z ⟨_, a, _⟩
    obtain ⟨p, q, i⟩ := smoothInverseAt_coordinate (f z)
    refine ⟨B∩_, inter_mem_nhdsWithin _ (a.smooth_left.cont.eventually i.regularAt.eventually),
            (ae_transverse_slice_in_chart f g p).mono ?_⟩
    rintro s A x ⟨⟨m, c, n⟩, l⟩
    exact n (A _ l m c))
 exact h.mono fun s A x m c => by_contra fun n => A _ ⟨m, c, n⟩

lemma ae_no_coincidence_of_dim_lt (f g : S×X→Y) :
    ∀ᶠs in haarAE S, ∀x : X,
       localDim x < localDim (f (s, x))→¬TransverseCoincidenceAt f g (s, x) :=
 (ae_transverse_slice f g).mono fun _ A x h n => h.not_ge (A x h.le n).localDim_le

end

end OAI.Geometry.DifferentialTopology

/-! Transverse intersection of two maps. -/

namespace OAI

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

variable {W X Y Z P : Type}
 [TopologicalSpace W] [Geometry.DifferentialTopology.SmoothRetract W] [TopologicalSpace X]
   [Geometry.DifferentialTopology.SmoothRetract X] [TopologicalSpace Y]
   [Geometry.DifferentialTopology.SmoothRetract Y] [TopologicalSpace Z]
   [Geometry.DifferentialTopology.SmoothRetract Z] [TopologicalSpace P]
   [Geometry.DifferentialTopology.SmoothRetract P]

structure Geometry.DifferentialTopology.TransverseAt (f : X→Z) (g : Y→Z) (x : X) (y : Y) :
    Prop where
 eq : f x = g y
 smooth_left : Geometry.DifferentialTopology.SmoothAt f x
 smooth_right : Geometry.DifferentialTopology.SmoothAt g y
 surjective_sub : ∀w ∈ Geometry.DifferentialTopology.Tangent (f x), ∃u v, Geometry.DifferentialTopology.ambientDeriv f x u - Geometry.DifferentialTopology.ambientDeriv g y v = w

variable {f f' : X→Z} {g g' : Y→Z} {x : X} {y : Y}

lemma Geometry.DifferentialTopology.TransverseAt.transverseCoincidenceAt
    (a : Geometry.DifferentialTopology.TransverseAt f g x y) :
    Geometry.DifferentialTopology.TransverseCoincidenceAt (fun u : X×Y => f u.1)
      (fun u : X×Y => g u.2) (x, y) := by
 refine ⟨a.eq, (Geometry.DifferentialTopology.SmoothAt.fst _).compWith a.smooth_left,
     (Geometry.DifferentialTopology.SmoothAt.snd _).compWith a.smooth_right, fun w m => ?_⟩
 obtain ⟨u, v, t⟩ := a.surjective_sub w m
 use (u, v)
 have h := a.smooth_left;have i := a.smooth_right
 simp only [Geometry.DifferentialTopology.ambientDerivProc]
 rw [a.smooth_left.deriv_tangentProj, a.smooth_right.deriv_tangentProj]
 exact t

lemma Geometry.DifferentialTopology.TransverseCoincidenceAt.transverseAt
    (a : Geometry.DifferentialTopology.TransverseCoincidenceAt (fun u : X×Y => f u.1)
      (fun u => g u.2) (x, y)) :
    Geometry.DifferentialTopology.TransverseAt f g x y := by
 have h : Geometry.DifferentialTopology.SmoothAt f x := a.smooth_left.left
 have i : Geometry.DifferentialTopology.SmoothAt g y := a.smooth_right.right
 refine ⟨a.eq, h, i, fun w m => ?_⟩
 obtain ⟨⟨u, v⟩, e⟩ := a.surjective_sub w m
 simp only [Geometry.DifferentialTopology.ambientDerivProc] at e
 exact ⟨_, _, e⟩

lemma Geometry.DifferentialTopology.TransverseAt.swap
    (a : Geometry.DifferentialTopology.TransverseAt f g x y) :
    Geometry.DifferentialTopology.TransverseAt g f y x := by
 refine ⟨a.eq.symm, a.smooth_right, a.smooth_left, ?_⟩
 intro w m
 obtain ⟨u, v, t⟩ := a.surjective_sub _ (neg_mem (a.eq.symm ▸ m))
 exact ⟨v, u, by rw [←neg_sub, t, neg_neg]⟩

lemma Geometry.DifferentialTopology.TransverseAt.localDim_le
    (a : Geometry.DifferentialTopology.TransverseAt f g x y) :
    Geometry.DifferentialTopology.localDim (f x) ≤ Geometry.DifferentialTopology.localDim
      x+Geometry.DifferentialTopology.localDim y := by
  rw [←Geometry.DifferentialTopology.localDim_split (x, y)]; exact a.transverseCoincidenceAt.localDim_le

lemma Geometry.DifferentialTopology.TransverseAt.compWith
    (a : Geometry.DifferentialTopology.TransverseAt f g x y) {p : Z→W}
    (h : Geometry.DifferentialTopology.SmoothAt p (f x))
    (k : Geometry.DifferentialTopology.SurjectiveDeriv p (f x)) :
    Geometry.DifferentialTopology.TransverseAt (p∘f) (p∘g) x y :=
      Geometry.DifferentialTopology.TransverseCoincidenceAt.transverseAt
      (a.transverseCoincidenceAt.compWith h k)

lemma Geometry.DifferentialTopology.TransverseAt.precomp_left {f : W→Z} {h : X→W}
    (a : Geometry.DifferentialTopology.TransverseAt f g (h x) y)
    (c : Geometry.DifferentialTopology.SmoothAt h x)
    (d : Geometry.DifferentialTopology.SurjectiveDeriv h x) :
    Geometry.DifferentialTopology.TransverseAt (f∘h) g x y := by
 refine ⟨a.eq, c.compWith a.smooth_left, a.smooth_right, fun w m => ?_⟩
 obtain ⟨u, v, t⟩ := a.surjective_sub _ m
 obtain ⟨k, r⟩ :=
   d _ (Geometry.DifferentialTopology.tangent_eq.2
       (Geometry.DifferentialTopology.tangentProj_tangentProj (h x) u))
 exact ⟨k,
     v, by rw [Geometry.DifferentialTopology.d_comp c a.smooth_left, r, a.smooth_left.deriv_tangentProj, t]⟩

lemma Geometry.DifferentialTopology.TransverseAt.congr_left_jet
    (a : Geometry.DifferentialTopology.TransverseAt f g x y)
    (b : Geometry.DifferentialTopology.SmoothAt f' x) (h : f' x = f x)
    (i : Geometry.DifferentialTopology.ambientDeriv f' x =
      Geometry.DifferentialTopology.ambientDeriv f x) :
   Geometry.DifferentialTopology.TransverseAt f' g x y := by
 refine ⟨h.trans a.eq, b, a.smooth_right, ?_⟩;rw [h, i];exact a.surjective_sub

lemma Geometry.DifferentialTopology.TransverseAt.congr
    (a : Geometry.DifferentialTopology.TransverseAt f g x y) (u : f'=ᶠ[𝓝 x] f) (v : g'=ᶠ[𝓝 y] g) :
    Geometry.DifferentialTopology.TransverseAt f' g' x y :=
 ((a.congr_left_jet (a.smooth_left.congr u) u.eq_of_nhds
       (Geometry.DifferentialTopology.ambientDeriv_congr u)).swap.congr_left_jet
     (a.smooth_right.congr v) v.eq_of_nhds (Geometry.DifferentialTopology.ambientDeriv_congr
       v)).swap

lemma Geometry.DifferentialTopology.transverseAt_regularAt
    (a : Geometry.DifferentialTopology.TransverseAt f g x y)
    (n : Geometry.DifferentialTopology.localDim x + Geometry.DifferentialTopology.localDim y =
      Geometry.DifferentialTopology.localDim (f x))
    {p : X×Y→Z} (b : Geometry.DifferentialTopology.SmoothAt p (x, y))
    (u : (fun x => p (x, y))=ᶠ[𝓝 x] f)
    (v : (fun y => p (x, y))=ᶠ[𝓝 y] g) :
    Geometry.DifferentialTopology.RegularAt p (x, y) := by
 have e : p (x, y) = f x := u.eq_of_nhds
 have d : Geometry.DifferentialTopology.SurjectiveDeriv p (x, y) := by
    unfold Geometry.DifferentialTopology.SurjectiveDeriv;rw [e];intro w m;obtain ⟨q, r, t⟩ := a.surjective_sub w m
    exact ⟨(q,
          -r), by rw[Geometry.DifferentialTopology.d_sum b, Geometry.DifferentialTopology.ambientDeriv_congr u, Geometry.DifferentialTopology.ambientDeriv_congr v, map_neg, ←sub_eq_add_neg, t]⟩
 exact ⟨⟨b, (Geometry.DifferentialTopology.injectiveDeriv_iff_surjectiveDeriv b (by rw[Geometry.DifferentialTopology.localDim_split, e];exact n)).2 d⟩, d⟩

lemma Geometry.DifferentialTopology.TransverseAt.exists_common_chart
    (a : Geometry.DifferentialTopology.TransverseAt f g x y)
    (n : Geometry.DifferentialTopology.localDim x + Geometry.DifferentialTopology.localDim y ≤
      Geometry.DifferentialTopology.localDim (f x)) :
    ∃p : X×Y→Z, Geometry.DifferentialTopology.RegularAt p (x, y) ∧ (∀t, p (t, y) = f t) ∧
      (∀t, p (x, t) = g t) := by
 have : Nonempty Z := ⟨f x⟩
 let w(q : X×Y) := embed (f q.1)+ embed (g q.2) - embed (f x)
 let p := retract (X := Z)∘w
 have j : Geometry.DifferentialTopology.SmoothAt p (x, y) := by
    have h := a.smooth_left
    have i := a.smooth_right
    exact (show Geometry.DifferentialTopology.SmoothAt w (x, y) from by unfold w;fun_prop).compWith (by simp [w, ←a.eq];exact Geometry.DifferentialTopology.SmoothAt.retract _)
 have u(t):p (t,y)=f t:=by simp[p,w,a.eq]
 have v(t):p (x,t)=g t:=by simp[p,w]
 exact ⟨p, Geometry.DifferentialTopology.transverseAt_regularAt a (le_antisymm n a.localDim_le) j
     (Eventually.of_forall u) (Eventually.of_forall v), u, v⟩

lemma Geometry.DifferentialTopology.TransverseAt.isolated
    (a : Geometry.DifferentialTopology.TransverseAt f g x y)
    (n : Geometry.DifferentialTopology.localDim x+Geometry.DifferentialTopology.localDim y ≤
      Geometry.DifferentialTopology.localDim (f x)) :
   ∀ᶠp : X×Y in 𝓝 (x, y), f p.1 = g p.2→p = (x, y) := by
 obtain ⟨q, i, u, v⟩ := a.exists_common_chart n
 obtain ⟨l, k⟩ := i.toImmersionAt.smoothLeftInverseAt
 filter_upwards [
   (continuousAt_fst.prodMk continuousAt_const).eventually k.left,
   (continuousAt_const.prodMk continuousAt_snd).eventually k.left]
   with p j t h
 have J:l (f p.1)=(p.1,y):=by rw[←u];exact j
 have K:l (g p.2)=(x,p.2):=by rw[←v];exact t
 rw [h, K] at J
 have h := Prod.mk.inj J;exact Prod.ext h.1.symm h.2

lemma Geometry.DifferentialTopology.RegularAt.transverse_axes {p : X×Y→Z}
    (a : Geometry.DifferentialTopology.RegularAt p (x, y)) :
   Geometry.DifferentialTopology.TransverseAt (fun u => p (u, y)) (fun v => p (x, v)) x y := by
 refine ⟨rfl, a.smoothAt.left, a.smoothAt.right, fun w m => ?_⟩
 obtain ⟨⟨u, v⟩, e⟩ := a.surjectiveDeriv w m
 rw [Geometry.DifferentialTopology.d_sum a.smoothAt] at e
 exact ⟨u, -v, by rw[map_neg, sub_neg_eq_add, e]⟩

lemma Geometry.DifferentialTopology.transverseAt_axes {p : X×Y→Z}
    (a : Geometry.DifferentialTopology.RegularAt p (x, y))
    (u : f=ᶠ[𝓝 x] (fun t => p (t, y)))(v : g=ᶠ[𝓝 y] (fun t => p (x, t))) :
    Geometry.DifferentialTopology.TransverseAt f g x y := a.transverse_axes.congr u v

lemma Geometry.DifferentialTopology.TransverseAt.surjective_normal {p : Z→W}
    (a : Geometry.DifferentialTopology.TransverseAt f g x y)
    (b : Geometry.DifferentialTopology.SmoothAt p (f x))(c :
        Geometry.DifferentialTopology.SurjectiveDeriv p (f x))(d : (p∘g)=ᶠ[𝓝 y]
        (fun _ => p (g y))) :
    Geometry.DifferentialTopology.SurjectiveDeriv (p∘f) x := by
 intro w m
 obtain ⟨u, v, t⟩ := (a.compWith b c).surjective_sub _ m
 rw [Geometry.DifferentialTopology.ambientDeriv_congr d, Geometry.DifferentialTopology.d_const,
     sub_zero] at t
 exact ⟨u, t⟩

lemma Geometry.DifferentialTopology.transverseAt_self_finite {K : Set X} (k : IsCompact K)
    (b : ∀x ∈ K, Geometry.DifferentialTopology.ImmersionAt f x)
    (a : ∀x ∈ K, ∀y ∈ K, x ≠ y→f x = f y→Geometry.DifferentialTopology.localDim
        x+Geometry.DifferentialTopology.localDim y ≤ Geometry.DifferentialTopology.localDim (f x) ∧
        Geometry.DifferentialTopology.TransverseAt f f x y) :
    {p∈K×ˢ K|p.1≠p.2∧f p.1=f p.2}.Finite:=by
 refine (OAI.Topology.Compactness.finite_of_locally_isolated (k.prod k)) ?_
 rintro ⟨x, y⟩ ⟨m, n⟩;apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases e : x = y
 · subst y
   obtain ⟨U, v, t⟩ := (b x m).inj
   filter_upwards[continuousAt_fst.preimage_mem_nhds v, continuousAt_snd.preimage_mem_nhds v]
     using fun _ j d w => (w.1 (t j d w.2)).elim
 by_cases h : f x = f y
 · have t := a _ m _ n e h
   exact (t.2.isolated t.1).mono fun _ d w => d w.2
 filter_upwards[(((b x m).smoothAt.cont.comp continuousAt_fst).ne_iff_eventually_ne
    ((b y n).smoothAt.cont.comp continuousAt_snd)).mp h] using fun _ d z => (d z.2).elim

end

end OAI

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {Q X Y Z S : Type}
 [TopologicalSpace Q] [SmoothRetract Q] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]
   [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

lemma transverseCoincidenceAt_big {f g : Q×X→Y} {q : Q} {x : X}
    (a : SmoothAt f (q, x))(b : SmoothAt g (q, x))
    (d : TransverseCoincidenceAt (fun z => f (z, x)) (fun z => g (z, x)) q) :
    TransverseCoincidenceAt f g (q, x) := by
 refine ⟨d.eq, a, b, fun w l => ?_⟩
 obtain ⟨v, m⟩ := d.surjective_sub _ l
 exact ⟨(v, 0), by rwa[←d_left a, ←d_left b]⟩

variable {n : X→S→L[ℝ] Ambient Y} (f : X→Y) (d : JetPerturbation n) (b : X→ℝ)

include d in
lemma haarAE_in (i j : Q→X) :
    ∀ᶠs in haarAE S, ∀z : Q, SmoothAt i z→SmoothAt j z→
        i z ≠ j z→(b (i z) ≠ 0 ∨ b (j z) ≠ 0)→
        RegularPerturbationAt f n b s (i z)→RegularPerturbationAt f n b s (j z)→
        perturb f n b s (i z) = perturb f n b s (j z)→
        localDim z ≤ localDim (perturb f n b s (i z))→
        TransverseCoincidenceAt (perturb f n b s ∘ i) (perturb f n b s ∘ j) z := by
 let g (v : S×Q) := perturb f n b v.1 (i v.2)
 let h (v : S×Q) := perturb f n b v.1 (j v.2)
 filter_upwards[ae_transverse_slice g h] with s A z u v e r c p l m
 apply A z m
 have a : SmoothAt g (s, z) :=
   ((SmoothAt.fst _).mk ((SmoothAt.snd _).compWith u)).compWith c.smoothAt
 have h0 : SmoothAt h (s, z) :=
   ((SmoothAt.fst _).mk ((SmoothAt.snd _).compWith v)).compWith p.smoothAt
 apply transverseCoincidenceAt_big a h0
 change TransverseCoincidenceAt (fun t => perturb f n b t (i z)) (fun t => perturb f n b t (j z)) s
 rcases r with r|r
 · refine ⟨l, c.smoothAt.left, p.smoothAt.left, fun w t => ?_⟩
   obtain ⟨w, q0, q, _⟩ := c.prescribes_value d r t (j z) (j z)
   exact ⟨w, by rw[q0, p.paramDeriv_eq_zero (q e), sub_zero]⟩
 apply TransverseCoincidenceAt.swap
 refine ⟨l.symm, p.smoothAt.left, c.smoothAt.left, fun w t => ?_⟩
 obtain ⟨w, q0, q, _⟩ := p.prescribes_value d r t (i z) (i z)
 exact ⟨w, by rw[q0, c.paramDeriv_eq_zero (q e.symm), sub_zero]⟩

include d in
lemma haarAE_out (i : Q→X) (j : Q→Y) :
    ∀ᶠs in haarAE S, ∀z : Q, SmoothAt i z→SmoothAt j z→
        b (i z) ≠ 0→RegularPerturbationAt f n b s (i z)→
        perturb f n b s (i z) = j z→
        localDim z ≤ localDim (perturb f n b s (i z))→
        TransverseCoincidenceAt (perturb f n b s ∘ i) j z := by
 let g (v : S×Q) := perturb f n b v.1 (i v.2)
 filter_upwards[ae_transverse_slice g (j∘Prod.snd)] with s A z u v r c l m
 apply A z m
 have a : SmoothAt g (s, z) :=
   ((SmoothAt.fst _).mk ((SmoothAt.snd _).compWith u)).compWith c.smoothAt
 apply transverseCoincidenceAt_big a ((SmoothAt.snd _).compWith v)
 change TransverseCoincidenceAt _ (fun _ => j z) _
 refine ⟨l, a.left, SmoothAt.away _ _, fun w t => ?_⟩
 obtain ⟨w, e⟩ := c.surjective_paramDeriv d r _ t
 exact ⟨w, by rw [d_const s (j z), sub_zero];exact e⟩

include d in
lemma haarAE_self :
    ∀ᶠs in haarAE S, ∀x y : X, x ≠ y→(b x ≠ 0 ∨ b y ≠ 0)→
       RegularPerturbationAt f n b s x→RegularPerturbationAt f n b s y→
       perturb f n b s x = perturb f n b s y→
       localDim x + localDim y ≤ localDim (perturb f n b s x)→
       TransverseAt (perturb f n b s) (perturb f n b s) x y := by
 filter_upwards[haarAE_in f d b (Q := X×X) Prod.fst Prod.snd]
   using fun s h x y e v c p l m => TransverseCoincidenceAt.transverseAt
     (h (x, y) (SmoothAt.fst _) (SmoothAt.snd _) e v c p l (by rw[localDim_split];exact m))

include d in
lemma haarAE_transverseAt (g : Z→Y) :
    ∀ᶠs in haarAE S, ∀x, ∀y : Z, b x ≠ 0→RegularPerturbationAt f n b s x→SmoothAt g y→
        perturb f n b s x = g y→localDim x + localDim y ≤ localDim (perturb f n b s x)→TransverseAt
          (perturb f n b s) g x y := by
 filter_upwards[haarAE_out f d b (Q := X×Z) Prod.fst (g∘Prod.snd)]
    using fun s h x y v c p l n => TransverseCoincidenceAt.transverseAt
      (h (x, y) (SmoothAt.fst _) ((SmoothAt.snd _).compWith p) v c l (by rw [localDim_split];exact n))

lemma haarAE_time {n : Q×X→S→L[ℝ]Ambient Y}
    (f : Q×X→Y)(d : JetPerturbation n)(b : Q×X→ℝ) :
    ∀ᶠs in haarAE S, ∀q : Q, ∀x y : X, x ≠ y→
        (b (q, x) ≠ 0 ∨ b (q, y) ≠ 0)→RegularPerturbationAt f n b s (q, x)→RegularPerturbationAt f n
          b s (q, y)→
        localDim (q, x)+localDim y < localDim (perturb f n b s (q, x))→
        perturb f n b s (q, x) ≠ perturb f n b s (q, y) := by
 let j(z : (Q×X)×X) := (z.1.1, z.2)
 filter_upwards[haarAE_in f d b (Q := (Q×X)×X) Prod.fst j] with s A q x y e r c p m l
 rw [←localDim_split ((q, x), y)] at m
 exact m.not_ge (A ((q, x), y) (SmoothAt.fst _) (by unfold j;fun_prop)
     (by simp[j,e]) r c p l m.le).localDim_le

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

variable (f : S×X→W) (g : S×Y→W) (h : S×Z→W)
    (s : S)(x : X)(y : Y)(z : Z)

def SeparatesTriple : Prop := ∀v ∈ Tangent (f (s, x)),
    ∃q,
       ambientDeriv (fun t => f (t, x)) s q = v ∧
       ambientDeriv (fun t => g (t, y)) s q = 0 ∧
       ambientDeriv (fun t => h (t, z)) s q = 0

def firstPair (p : S×X×Y×Z) := (f (p.1, p.2.1), g (p.1, p.2.2.1))

def secondPair (p : S×X×Y×Z) := (g (p.1, p.2.2.1), h (p.1, p.2.2.2))

lemma tangentProj_applied (x : X×Y) (v : Ambient (X×Y)) :
    tangentProj x v = (tangentProj x.1 v.1, tangentProj x.2 v.2) := by
  rw [tangentProj_split];rfl

variable {f g h s x y z}

lemma separatesTriple_transverseCoincidenceAt
    (a : SmoothAt f (s, x))(b : SmoothAt g (s, y))(d : SmoothAt h (s, z))
    (c : TransverseAt (fun u => g (s, u)) (fun v => h (s, v)) y z)
    (n : SeparatesTriple f g h s x y z)
    (e : f (s, x) = g (s, y)) :
    TransverseCoincidenceAt (firstPair f g) (secondPair g h) (s, x, y, z) := by
 refine ⟨Prod.ext e c.eq, by unfold firstPair;fun_prop, by unfold secondPair;fun_prop, ?_⟩
 rintro ⟨v, w⟩ m
 obtain ⟨V, D⟩ := tangent_split.mp m
 obtain ⟨u, t, i⟩ := c.surjective_sub w D
 obtain ⟨q, j, k, l⟩ := n _ (add_mem V (e.symm ▸ c.smooth_left.deriv_mem_tangent u))
 use (q, 0, u, t)
 unfold firstPair secondPair
 simp only [ambientDerivProc]
 simp only [d_sum a, d_sum b, d_sum d, tangentProj_applied, tangentProj_tangentProj]
 rw [tangentProj_applied (x, y, z)]
 simp only [tangentProj_applied (y, z)]
 simp [a.left.deriv_tangentProj, b.left.deriv_tangentProj, b.right.deriv_tangentProj,
     d.left.deriv_tangentProj, d.right.deriv_tangentProj, j, k, l, i]

lemma ae_no_triple_of_dim_lt (f : S×X→W) (g : S×Y→W) (h : S×Z→W) :
    ∀ᶠs in haarAE S, ∀x : X, ∀y : Y, ∀z : Z,
        SmoothAt f (s, x)→SmoothAt g (s, y)→SmoothAt h (s, z)→
        TransverseAt (fun u => g (s, u)) (fun v => h (s, v)) y z→
        SeparatesTriple f g h s x y z→
        localDim x+localDim y+localDim z < 2*localDim (f (s, x))→
        f (s, x) ≠ g (s, y) := by
 filter_upwards[ae_no_coincidence_of_dim_lt (firstPair (Z := Z) f g) (secondPair g h)] with s A x y
   z a b d c n m e
 apply A (x, y, z) _ (separatesTriple_transverseCoincidenceAt a b d c n e)
 change localDim (x, y, z) < localDim (f (s, x), g (s, y))
 simpa only [localDim_split, two_mul, ←e, ←add_assoc] using m

variable {n : X→S→L[ℝ] Ambient W} (f : X→W) (d : JetPerturbation n) (b : X→ℝ)

include d in
lemma haarAE_triples :
    ∀ᶠs in haarAE S, ∀x y z : X,
      RegularPerturbationAt f n b s x→RegularPerturbationAt f n b s y→RegularPerturbationAt f n b s
        z→
      localDim x+localDim y+localDim z < 2*localDim (perturb f n b s x)→
      b x ≠ 0→ x ≠ y→x ≠ z→
      TransverseAt (perturb f n b s) (perturb f n b s) y z→
      perturb f n b s x ≠ perturb f n b s y := by
 let p := perturbFamily f n b
 filter_upwards[ae_no_triple_of_dim_lt p p p] with s A x y z i j k h r u v c
 apply A _ _ _ i.smoothAt j.smoothAt k.smoothAt c _ h
 intro w m
 obtain ⟨q, t, e, l⟩ := i.prescribes_value d r m y z
 exact ⟨q, t, j.paramDeriv_eq_zero (e u), k.paramDeriv_eq_zero (l v)⟩

include d in
lemma haarAE_triple_transverseAt (g : Z→W) :
    ∀ᶠs in haarAE S, ∀x y : X, ∀z : Z,
      RegularPerturbationAt f n b s x→RegularPerturbationAt f n b s y→
      localDim x+localDim y+localDim z < 2*localDim (perturb f n b s x)→
      b x ≠ 0→ x ≠ y→
      TransverseAt (perturb f n b s) g y z→
      perturb f n b s x ≠ perturb f n b s y := by
 let p := perturbFamily f n b
 filter_upwards[ae_no_triple_of_dim_lt p p (g∘Prod.snd)] with s A x y z i j h r u c
 apply A _ _ _ i.smoothAt j.smoothAt ((SmoothAt.snd _).compWith c.smooth_right) c _ h
 intro w m
 obtain ⟨q, t, e, _⟩ := i.prescribes_value d r m y x
 exact ⟨q, t, j.paramDeriv_eq_zero (e u), d_const s (g z) q⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {W X Y Z : Type}
 [TopologicalSpace W] [SmoothRetract W] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]
   [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

/-- Entire map, only used at smooth points. -/
structure TestMap (Y : Type) where
 Dom : Type
 [top : TopologicalSpace Dom]
 [base : SmoothRetract Dom]
 map : Dom→Y

attribute [instance] TestMap.top TestMap.base
omit [TopologicalSpace Y][SmoothRetract Y] in
def testMap (f : X→Y) : TestMap Y where
 Dom := X
 map := f

def SmoothCover (n : ℕ) (K : Set Y) (A : Set (TestMap Y)) : Prop :=
 ∀y ∈ K, ∃a ∈ A, ∃u : a.Dom, SmoothAt a.map u ∧ localDim u ≤ n ∧ a.map u = y

def SmoothDimLE (n : ℕ) (K : Set Y) : Prop := ∃A : Set (TestMap Y), A.Countable ∧ SmoothCover n K A

variable {n m : ℕ} {K L : Set Y}

lemma SmoothCover.mono {A B : Set (TestMap Y)} (a : SmoothCover n K A) (b : A ⊆ B) :
    SmoothCover n K B := by
 intro y m;obtain ⟨q, h, t⟩ := a _ m;exact ⟨q, b h, t⟩

lemma SmoothDimLE.mono (a : SmoothDimLE n K) (h : n ≤ m) : SmoothDimLE m K := by
 obtain ⟨A, b, c⟩ := a;refine ⟨A, b, ?_⟩
 intro y d;obtain ⟨q, i, u, g, r, t⟩ := c _ d;exact ⟨q, i, u, g, r.trans h, t⟩

lemma SmoothDimLE.subset (a : SmoothDimLE n K) (i : L ⊆ K) : SmoothDimLE n L := by
 obtain ⟨A, b, c⟩ := a; exact ⟨A, b, fun y d => c y (i d)⟩

lemma SmoothDimLE.empty : SmoothDimLE n (∅:Set Y) := ⟨∅, countable_empty, fun _ m => m.elim⟩

lemma SmoothDimLE.union (a : SmoothDimLE n K) (b : SmoothDimLE n L) : SmoothDimLE n (K∪L) := by
 obtain ⟨A, d, i⟩ := a;obtain ⟨B, h, j⟩ := b
 exact ⟨_, d.union h, fun y m => m.elim (i.mono subset_union_left y) (j.mono subset_union_right y)⟩

lemma smoothDimLE_source {R : Set X} (f : X→Y) (a : ∀x ∈ R, SmoothAt f x)
    (b : ∀x ∈ R, localDim x ≤ n) :
    SmoothDimLE n (f '' R) :=
 ⟨_, countable_singleton (testMap f), by rintro _ ⟨x, m, rfl⟩;exact ⟨_, rfl, x, a _ m, b _ m, rfl⟩⟩

lemma SmoothDimLE.image (i : SmoothDimLE n K) (f : Y→Z) (a : ∀x ∈ K, SmoothAt f x) :
    SmoothDimLE n (f '' K) := by
 obtain ⟨A, b, d⟩ := i
 refine ⟨_, b.image (fun t => testMap (f ∘ t.map)), ?_⟩
 rintro _ ⟨x, m, rfl⟩
 obtain ⟨q, c, y, s, t, rfl⟩ := d x m
 exact ⟨_, ⟨q, c, rfl⟩, y, s.compWith (a _ m), t, rfl⟩

lemma smoothDimLE_of_countable (a : K.Countable) : SmoothDimLE n K := by
 refine ⟨_, a.image (fun y => testMap (fun _ : Fin 0→ℝ => y)), ?_⟩
 intro y m;refine ⟨_, ⟨y, m, rfl⟩, (0 : Fin 0→ℝ), SmoothAt.away .., ?_, rfl⟩
 show localDim (0 : Fin 0→ℝ) ≤ _
 rw[localDim_low, finrank_zero_iff.2 (by infer_instance)];exact Nat.zero_le _

lemma smoothDimLE_biUnion {α : Type*} {A : Set α} {K : α→Set Y}
    (a : A.Countable)(h : ∀i ∈ A, SmoothDimLE n (K i)) : SmoothDimLE n (⋃i ∈ A, K i) := by
 choose U b c using h
 refine ⟨_, a.biUnion b, ?_⟩
 intro y v
 obtain ⟨i, d, m⟩ := mem_iUnion₂.1 v
 obtain ⟨q, w, t⟩ := c i d y m
 exact ⟨q, mem_iUnion₂.2 ⟨i, d, w⟩, t⟩

lemma smoothDimLE_iUnion {α : Type*}[Countable α] {K : α→Set Y} (h : ∀i, SmoothDimLE n (K i)) :
    SmoothDimLE n (⋃i, K i) := by
 simpa using smoothDimLE_biUnion (K := K) countable_univ (fun i _ => h i)

lemma local_smoothDimLE (a : ∀x ∈ K, ∃s∈𝓝[K] x, SmoothDimLE n s) : SmoothDimLE n K := by
 classical
 choose U h w using fun x =>
    show ∃U, SmoothDimLE n U ∧ (x ∈ K→U∈𝓝[K] x) by
       by_cases m : x ∈ K
       · obtain ⟨s, v, e⟩ := a x m; exact ⟨s, e, fun _ => v⟩
       exact ⟨∅, .empty, by simp[m]⟩
 obtain ⟨T, _, b, d⟩ := countable_cover_nhdsWithin w
 exact (smoothDimLE_biUnion b (fun x _ => h x)).subset d

end

end OAI.Geometry.DifferentialTopology
