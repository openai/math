module

public import OAI.NumberTheory.Langlands.AG.CArt.Salt
public import OAI.NumberTheory.Langlands.AG.MeshSupport

/-!
# Construction of the push
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

variable {P : WPerf s.cut s.cutGD.steps}

open IsLocalRing

lemma resident_supp (p : P.Supp (s.trace u)) : Supp (resident P.cd) u := by
  intro n A _ a h
  let x := a.val
  refine ⟨fun _ _ => (sail_qi P.cd x n).injective ?_⟩
  rcases subsingleton_or_nontrivial (Q s x) with i|i
  · have : Subsingleton ((P.obj (pt s x)).H n) := by
      exact ⟨fun r t => by
        rw [←one_smul (Q s x) r, ←one_smul (Q s x) t, Subsingleton.elim (1 : Q s x) 0]
        simp⟩
    exact this.allEq ..
  · let := IsLocalRing.of_surjective' (ring (q s x)) (cut s x).sur
    let := IsLocalHom.of_surjective (ring (q s x)) (cut s x).sur
    have v : point (pt s x) (closedPoint _) ∉ s.trace u := by
      have e : primeMap (q s x) (closedPoint _) = closedPoint _ :=
        comap_closedPoint (ring (q s x))
      change ptMap s.inc _ ∉ u
      rw [ptMap_point]
      change point (X.map (q s x) x) _ ∉ u
      rw [point_map, e]
      exact h
    have l := (P.zero_local p _ v).acyclic n
    exact (l _).trans (l _).symm

lemma resident_ready (sharp : s.Sharp) (p : P.Supp (s.trace u)) :
    Ready (resident P.cd) u where
  cart := resident_cart P.cart_cd
  supp := resident_supp p
  res _ x := (resident_solid s P (still G x.val) (sharp _ x.property) (sharp _ x.property)).res

variable {R : WPerf X G.steps}

variable [MeshAPI k]

lemma model_of_resolution (h : G.CanNet) (sharp : s.Sharp)
    {f : R.cd ⟶ resident P.cd} (i : NetQI f) : WPerf.CModel s P R := by
  let e := f.pull (iMap s) ≫ land P.cd
  refine ⟨⟨e.app, e.nat⟩, ?_⟩
  intro A B φ x y w sur ker t
  have v := lift_resolution h i (resident_cart P.cart_cd) s.SharpAt
    (fun _ _ _ _ a b => sharp_flat b a)
    (fun _ _ _ x b => resident_solid s P (G.step rfl) (sharp _ x.property) b)
    t
  let a := G.step w
  have z : (ashore P.cd a).comp (f.app x) ≈ₘ (e.app y).comp (R.map a) :=
    ((Cmp.intro (land_comp P.cd a)).symm.pre _).trans
      (((Cmp.intro (f.nat a)).symm.post2 (landAt P.cd y)).symm)
  exact z.qi ((ashore_qi P.cd a sur ker P.cart_cd).comp v)

lemma model (h : G.CanNet) (sharp : s.Sharp) (p : P.Supp (s.trace u)) :
    ∃ R, WPerf.Supp R u ∧ WPerf.CModel s P R := by
  obtain ⟨R, r, f, i⟩ := (resident_ready sharp p).resolve h
  exact ⟨R, r, model_of_resolution h sharp i⟩

lemma wt_model (h : G.CanNet) (sharp : s.Sharp) (r : R.Supp u)
    (m : WPerf.CModel s P R) :
    wt u (resident P.cd) = WK.of R r := by
  obtain ⟨f, i⟩ := m
  let e : R.cd.pull (iMap s) ⟶ P.cd := ⟨f.app, f.nat⟩
  apply wt_resolution h r (f := board e)
  intro A x
  exact (board_qi e x.val).mpr
    (i _ _ _ rfl (cut s _).sur (cut s _).ker (sharp _ x.property))

lemma spec (h : G.CanNet) (sharp : s.Sharp) : WK.CSpec s u (WK.cPush s u) := by
  have hex : ∃ f, WK.CSpec s u f := by
    refine ⟨WK.lift (fun P _ => wt u (resident P.cd)) (fun _ _ _ p q r t =>
      wt_triangle h (resident_ready sharp p) (resident_ready sharp q)
        (resident_ready sharp r) (resident_triangle (WPerf.triangle_iff_cd.mp t))), ?_⟩
    intro P R p r m
    rw [WK.lift_of]
    exact wt_model h sharp r m
  rw [WK.cPush, dite_eq_left hex]
  exact hex.choose_spec

lemma push_of (h : G.CanNet) (sharp : s.Sharp) (p : P.Supp (s.trace u)) :
    WK.cPush s u (WK.of P p) = wt u (resident P.cd) := by
  obtain ⟨R, r, m⟩ := model h sharp p
  exact (spec h sharp p r m).trans (wt_model h sharp r m).symm

end CArt
end OAI.NumberTheory.Langlands.AG
