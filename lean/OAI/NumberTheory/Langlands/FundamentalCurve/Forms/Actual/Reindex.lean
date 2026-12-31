module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Reversal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.FramedReady.Adapt
import OAI.NumberTheory.Langlands.AG.QC.Sec.SecLinear

/-!
# Relabeling through an isomorphism of elliptic curves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG ED

variable [Curve] [OriginData] [CurveLaw] {k : Type} [Field k]

/-- The canonical points data with a specified scalar embedding. -/
abbrev canonicalAt (β : Algebra K0 k) : Points k :=
  letI := β
  instPoints k

theorem canonicalAt_height (β : Algebra K0 k) :
    @Points.HeightAPI k _ (canonicalAt β) := by
  let := β
  exact canonicalHeight k

theorem canonicalAt_access (β : Algebra K0 k) :
    @Points.AccessAPI k _ (canonicalAt β) := by
  let := β
  exact canonicalAccess k

/-- A target model receiving points of an elliptic scheme. -/
structure Receiver (Q : Points k) where
  Y : Space k
  [groups (R) : AddCommGroup (Y R)]
  L : QC.Line Y
  turn {R} : Y R → Y R
  of {R} : Y R →+ Q.obj R
  frac {R} (p : Q.obj R) : ∃ (q : ℚ) (x : Y R), p = q • of x
  nat {R S} (f : R ⟶ S) (x : Y R) : Q.map f (of x) = of (Y.map f x)
  rot {R} (x : Y R) : Q.i (of x) = of (turn x)
  co {R} (x : Y R) (b : Module.Basis (Option (Fin 1)) k L.sheaf.Sec) (d : L.Frame x) :
    Q.coord Q.theta (𝟙 R) (of x) (vec d b)

attribute [instance] Receiver.groups

def Receiver.reverse {Q : Points k} (r : Receiver Q) : Receiver Q.reverse where
  Y := r.Y
  L := r.L
  turn x := -r.turn x
  of := r.of
  frac := r.frac
  nat := r.nat
  rot x := by
    rw [map_neg, ← r.rot]
    rfl
  co := r.co

def canonicalReceiver (β : Algebra K0 k) : Receiver (canonicalAt β) :=
  letI := β
  { Y := Ek k
    L := L2 k
    turn := rot.app
    of := RPt.of
    frac := RPt.frac
    nat := RPt.map_of
    rot := RPt.i_of
    co := fun x b d => theta_coord_id_iff.mpr ⟨x, rfl, b, d, rfl⟩ }

section
open Function
open QC

omit [Curve] [OriginData] [CurveLaw] in
private lemma isoPull {X Y : Space k} (e : X ≅ Y) (M : QC Y) :
    Bijective (Sec.pullL e.hom M) := by
  have step {X Y : Space k} (d : X ≅ Y) (L : QC Y) :
      Bijective ((Sec.pullL d.inv _) ∘ (Sec.pullL d.hom L)) := by
    change Bijective (Sec.pullL (d.inv ≫ d.hom) L)
    rw [d.inv_hom_id]
    exact bijective_id
  refine ⟨(step e M).1.of_comp, fun s => ?_⟩
  obtain ⟨t, ht⟩ := (step e M).surjective (Sec.pullL e.inv _ s)
  exact ⟨t, (step e.symm _).1.of_comp ht⟩
end

omit [Curve] [OriginData] [CurveLaw] in
lemma change_vec {X Y : Space k} {L : QC.Line X} {M : QC.Line Y}
    (e : X ≅ Y) (d : L.sheaf ≅ (M.pull e.hom).sheaf)
    {ι : Type} (b : Module.Basis ι k L.sheaf.Sec) {R} {x : X.obj R} (f : L.Frame x) :
    ∃ (c : Module.Basis ι k M.sheaf.Sec) (g : M.Frame (e.hom.app x)), vec g c = vec f b := by
  let p : M.sheaf.Sec ≃ₗ[k] L.sheaf.Sec :=
    (LinearEquiv.ofBijective _ (isoPull e M.sheaf)).trans (QC.Sec.equivOfIso d.symm)
  let c := b.map p.symm
  let g : (M.pull e.hom).Frame x := f.transport d
  refine ⟨c, ⟨g.coeffL⟩, funext fun i => ?_⟩
  change (f.transport (L' := M.pull e.hom) d).coeff ((c i).eval _) = _
  erw [QC.Line.Frame.coeff_transport]
  change f.coeff ((p (c i)).eval x) = _
  rw [show p (c i) = b i by simp [c]]
  rfl

variable [Algebra K0 k] [LineData] [Division] [Realize] [FramedLaw] [Division.Laws]

theorem toReceiver (Q : Points k) (r : Receiver Q) (e : Ek k ≅ r.Y)
    (add : ∀ {R} (x y : Ek k R), e.hom.app (x+y) = e.hom.app x + e.hom.app y)
    (turn : ∀ {R} (x : Ek k R), e.hom.app (rot.app x) = r.turn (e.hom.app x))
    (line : Nonempty ((L2 k).sheaf ≅ (r.L.pull e.hom).sheaf)) :
    Q.FramedReady := by
  have h : (canonicalAt (k := k) inferInstance).FramedReady :=
    ⟨frames, canonicalPull k, canonicalSurj k⟩
  let f (R : CommAlgCat.{0} k) : RPt R →ₗ[ℚ] Q.obj R :=
    Rational.lift (r.of.comp (AddMonoidHom.mk' (fun x => e.hom.app x) add))
  have hf {R} (x : Ek k R) : f R (RPt.of x) = r.of (e.hom.app x) :=
    Rational.lift_of (r.of.comp (AddMonoidHom.mk' _ add)) x
  refine Points.FramedReady.relabel Q (P := instPoints k) h f ?_ ?_ ?_ ?_
  · intro R p
    obtain ⟨q, y, rfl⟩ := r.frac p
    refine ⟨q • RPt.of (e.inv.app y), ?_⟩
    rw [map_smul, hf]
    rw [Space.hom_inv_app]
  · intro R S g p
    change f S (RPt.map g p) = _
    obtain ⟨q,x,rfl⟩ := RPt.frac p
    rw [map_smul, map_smul, map_smul, map_smul, RPt.map_of, hf, hf, r.nat,
      e.hom.naturality]
  · intro R p u h
    obtain ⟨x, rfl, b, d, rfl⟩ := theta_coord_id_iff.mp h
    obtain ⟨c, g, hc⟩ := change_vec (M := r.L) e line.some b d
    rw [hf, ← hc]
    exact r.co ..
  · intro R p
    change f R (RPt.i p) = _
    obtain ⟨q,x,rfl⟩ := RPt.frac p
    rw [map_smul, map_smul, map_smul, map_smul, RPt.i_of, hf, hf, r.rot, turn]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
