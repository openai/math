module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Fare
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates

/-!
# Algebra of the residuals

Equivariance under front agreement and conjugation. Startup silence.
Rigid regularity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake.Perturb

open Analysis.AsymptoticField Ride Set TrigonometricField
open scoped FastPack

variable [Scale]

structure Mild {R : Type} [NormedCommRing R] (x : Kit R) : Prop where
  old : ‖2 * x.Y₀ - 1‖ < 1
  area : ‖2 * x.Y - 1‖ < 1

lemma mild [Challenge] {r : Reference} (hr : r.Good)
    {w x} (hx : Near w r x) : Mild x :=
  ⟨(hx.estimates hr).Y₀.norm.trans_lt (by tfast),
   (hx.estimates hr).Y.norm.trans_lt (by tfast)⟩

abbrev RelRun (R : PhysQ → PhysQ → Prop) := Run.Rel R R
abbrev RelKit (R : PhysQ → PhysQ → Prop) := Kit.Rel R R

variable {f f' : PhysQ} {x x' : Kit PhysQ} {y y' : Run PhysQ}

structure Respects (R : PhysQ → PhysQ → Prop) : Prop where
  two : R 2 2
  add {f f' g g' : PhysQ} : R f f' → R g g' → R (f + g) (f' + g')
  sub {f f' g g' : PhysQ} : R f f' → R g g' → R (f - g) (f' - g')
  mul {f f' g g' : PhysQ} : R f f' → R g g' → R (f * g) (f' * g')
  pd (d) {f f' : PhysQ} : R f f' → R (pd d f) (pd d f')
  speed : R Grid.speed Grid.speed
  damp : R Grid.damp Grid.damp
  pitch : R Grid.pitch Grid.pitch
  inv {f f' : PhysQ} : R f f' → IsUnit f → IsUnit f' → R (Ring.inverse f) (Ring.inverse f')

namespace Respects

variable {R} (q : Respects R)
include q

lemma dt (hf : R f f') : R (dt f) (dt f') := q.pd _ hf
lemma dz (hf : R f f') : R (dz f) (dz f') := q.pd _ hf
lemma da (hf : R f f') : R (PhysQ.da f) (PhysQ.da f') := q.pd _ hf
lemma dq (hf : R f f') : R (PhysQ.dq f) (PhysQ.dq f') := q.pd _ hf

lemma square (hf : R f f') : R (f^2) (f'^2) := by simpa [sq] using q.mul hf hf

structure Result (R : PhysQ → PhysQ → Prop) (x x' : Kit PhysQ) (y y' : Run PhysQ) : Prop where
  u : R (x.u y) (x'.u y')
  v : R (x.v y) (x'.v y')
  w : R (x.w y) (x'.w y')
  m : R (x.m y) (x'.m y')
  rr : R (x.rr y) (x'.rr y')
  residual : RelRun R (x.residual y) (x'.residual y')

lemma result (hx : RelKit R x x') (hy : RelRun R y y')
    (a : Mild x) (b : Mild x') :
    Result R x x' y y' := by
  have Y := q.mul q.two (q.add hx.Y₀ hx.dY)
  have Z := q.add hx.Z₀ hx.dY
  have Y₀ := q.mul q.two hx.Y₀
  have u₀ := q.add q.speed hx.b₀
  have u := q.add u₀ hy.du
  have v := q.add hx.v₀ hy.dv
  have m := q.add hx.m₀ hy.dm
  have w := q.mul q.damp (q.add hy.du (q.mul (q.mul q.speed q.pitch) hy.dv))
  have D₀ {f f' : PhysQ} (hf : R f f') : R (x.D₀ f) (x'.D₀ f') :=
    q.add (q.add (q.dt hf) (q.mul u₀ (q.dz hf))) (q.mul hx.v₀ (q.da hf))
  have D {f f' : PhysQ} (hf : R f f') : R (x.D y f) (x'.D y' f') :=
    q.add (q.add (q.add (q.dt hf) (q.mul u (q.dz hf))) (q.mul v (q.da hf)))
      (q.mul w (q.dq hf))
  have i₀ := q.inv Y₀ (near_unit a.old) (near_unit b.old)
  have i := q.inv Y (near_unit a.area) (near_unit b.area)
  have H₀ := D₀ hx.Z₀
  have H := D Z
  have rr₀ : R x.rr₀ x'.rr₀ :=
    q.sub (q.sub (q.mul i₀ (D₀ H₀)) (q.square (q.mul i₀ H₀))) (q.square hx.v₀)
  have rr : R (x.rr y) (x'.rr y') :=
    q.sub (q.sub (q.mul i (D H)) (q.square (q.mul i H))) (q.square v)
  refine ⟨u, v, w, m, rr, ?_⟩
  constructor
  · exact q.sub (q.sub (q.add (D u) (q.mul rr (q.dz Z)))
      (q.add (D₀ u₀) (q.mul rr₀ (q.dz hx.Z₀)))) hx.fz
  · exact q.sub (q.sub (q.add (D (q.mul Y v)) (q.mul rr (q.da Z)))
      (q.add (D₀ (q.mul Y₀ hx.v₀)) (q.mul rr₀ (q.da hx.Z₀)))) hx.fa
  · have ct₀ := q.add (q.add (q.dt hx.m₀) (q.dz (q.mul hx.m₀ u₀))) (q.da (q.mul hx.m₀ hx.v₀))
    have ct := q.add (q.add (q.add (q.dt m) (q.dz (q.mul m u)))
      (q.da (q.mul m v))) (q.dq (q.mul m w))
    exact q.sub (q.sub ct ct₀) hx.fm

lemma residual (hx : RelKit R x x') (hy : RelRun R y y')
    (a : Mild x) (b : Mild x') :
    RelRun R (x.residual y) (x'.residual y') :=
  (q.result hx hy a b).residual

end Respects

abbrev Here (S : Set QSite) (f g : PhysQ) :=
  EqOn f g (physQ.dom ∩ S)

lemma here {S : Set QSite} (hs : IsOpen S) : Respects (Here S) where
  two := fun _ _ => rfl
  add hf hg _ hp := congrArg₂ (· + ·) (hf hp) (hg hp)
  sub hf hg _ hp := congrArg₂ (· - ·) (hf hp) (hg hp)
  mul hf hg _ hp := congrArg₂ (· * ·) (hf hp) (hg hp)
  pd d _ _ hf _ hp := by
    have h := hf.eventuallyEq_of_mem ((physQ.isOpen.inter hs).mem_nhds hp)
    exact pd_congr hp.1 hp.1 h _
  speed := fun _ _ => rfl
  pitch := fun _ _ => rfl
  damp := fun _ _ => rfl
  inv hf h h' _ hp := by
    rw [inverse_apply h, inverse_apply h', hf hp]

lemma front_respects : Respects Agrees :=
  here stable_front.column

lemma agree_residual (hy : RelRun Agrees y y') (hx : Mild x) :
    RelRun Agrees (x.residual y) (x.residual y') :=
  front_respects.residual (by constructor <;> exact eqOn_refl ..) hy hx hx

lemma conj : Respects Conj where
  two := star_ofNat _
  add hf hg := (star_add ..).trans (congrArg₂ (· + ·) hf hg)
  sub hf hg := (star_sub ..).trans (congrArg₂ (· - ·) hf hg)
  mul hf hg := (star_mul' ..).trans (congrArg₂ (· * ·) hf hg)
  pd d _ _ hf := (pd_star ..).symm.trans (congrArg _ hf)
  speed := speed_real
  damp := damp_real
  pitch := pitch_real
  inv hf _ _ := by unfold Conj at *; rw [← Ring.inverse_star, hf]

lemma silent_residual [Challenge] {w r} (hx : Near w r x) (h : Mild x)
    (hy : y.All Silent) : (x.residual y).All Silent := by
  let S : Set QSite := Frame.t ⁻¹' {t | Early t}
  have here := here (S := S) (isOpen_early.preimage Frame.t.continuous)
  have z {f : PhysQ} (hf : Silent f) : Here S f 0 :=
    fun _ hp => hf _ hp.1 hp.2
  have k : RelKit (Here S) x x.clear :=
    ⟨eqOn_refl .., eqOn_refl .., eqOn_refl .., eqOn_refl .., eqOn_refl ..,
      z hx.dY, z hx.fz, z hx.fa, z hx.fm⟩
  have l : RelRun (Here S) y 0 := ⟨z hy.du, z hy.dv, z hy.dm⟩
  have g := here.residual k l h ⟨h.old, by rw [Kit.clear_Y]; exact h.old⟩
  rw [x.idle.1] at g
  exact ⟨fun _ hp he => g.du ⟨hp, he⟩, fun _ hp he => g.dv ⟨hp, he⟩,
    fun _ hp he => g.dm ⟨hp, he⟩⟩

section Rig

variable {R : Type} [NormedCommRing R] [NormedAlgebra 𝓡 R] [IsUltrametricDist R]
  [Grid R] [RigGrid R] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {X : E → Kit R} {Y : E → Run R} {s : Set E}
  (hx : RigOn X s) (hy : RigOn Y s) (h : ∀ t ∈ s, Mild (X t))
include hx hy h

open Kit in
theorem rig_residual [CompleteSpace R] : RigOn (fun t => (X t).residual (Y t)) s := by
  have u := rig_u hx hy
  have v := rig_v hx hy
  have z := rig_Z hx
  have m := rig_m hx hy
  have u₀ := rig_u₀ hx
  have v₀ := hx.fst.snd.fst
  have z₀ := hx.snd.fst.snd.fst
  have m₀ := hx.fst.snd.snd
  have a := ((RigOn.const 2).mul (rig_Y hx)).mul v
  have a₀ := ((RigOn.const 2).mul hx.snd.fst.fst).mul v₀
  have r := rig_rr hx hy fun t ht => (h t ht).area
  have r₀ := rig_rr₀ hx fun t ht => (h t ht).old
  have p := (rig_D hx hy u).add (r.mul (RigGrid.dz.comp_image z))
  have q := (rig_D hx hy a).add (r.mul (RigGrid.da.comp_image z))
  have c := (((RigGrid.dt.comp_image m).add (RigGrid.dz.comp_image (m.mul u))).add
    (RigGrid.da.comp_image (m.mul v))).add (RigGrid.dq.comp_image (m.mul (rig_w hx hy)))
  have p₀ := (rig_D₀ hx u₀).add (r₀.mul (RigGrid.dz.comp_image z₀))
  have q₀ := (rig_D₀ hx a₀).add (r₀.mul (RigGrid.da.comp_image z₀))
  have c₀ := ((RigGrid.dt.comp_image m₀).add (RigGrid.dz.comp_image (m₀.mul u₀))).add
    (RigGrid.da.comp_image (m₀.mul v₀))
  have f := hx.snd.snd
  exact ((p.sub p₀).sub f.fst).prodMk
    (((q.sub q₀).sub f.snd.fst).prodMk ((c.sub c₀).sub f.snd.snd))

end Rig

lemma cont (x : Kit PhysQ) (y : Run PhysQ) : x.cont y = x.D y (x.m y) + x.m y * x.divergence y :=
  Motion.cont_expand_fld ..

end HarmonicTransfer.Wake.Perturb

end

end OAI.MathematicalPhysics.NavierStokes
