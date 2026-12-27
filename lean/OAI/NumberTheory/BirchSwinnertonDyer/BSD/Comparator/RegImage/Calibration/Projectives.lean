module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration.CoLeaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Hyper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Sphere.Sphere
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSSCompare

/-!
# Hyperplane choices for the reader

Representatives of the rational Betti classes of the motivic hyperplanes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration

open CategoryTheory Common Plate Sing BSDSpec.RegImage RdAux
open P6.PathMark Character.Space

/-- Projective space. Parameter indexes number of homogeneous coordinates. -/
abbrev Proj (d : ℕ) : QP ℚ := Character.Space d

/-! ## Evaluation on the explicit sphere -/

/-- Compatibility of run with evaluation on smooth cycles. -/
lemma eval_cycle {X : QP ℚ} {n : ℤ} (x : Sprite X n)
    (z : SmCh (stage X).stage) (hz : (SmCh _).Cycle z) :
    bEval (stage X) ℚ (run x)
      ((Ch (stage X)).cl (forgetCh _ z) ((forgetCh _).cycle hz)) =
    (show SmRaw (stage X).stage ℚ from x.val) z := by
  apply bEval_smQ x.val x.cycle (run x) _ z hz
  rw [← DG.Hom.H_cl]
  exact ((Sm.bridge_iff (.of (stage X)) x.cl (run x)).mp rfl).symm


open Sphere in
private lemma sphere_aux (x : Sprite (Proj 2) 2)
    (h : bEval (stage (Proj 2)) ℚ (run x) orientation = 1) :
    SphereOne models j (spaceQP (Proj 2)) (space_nice _) (ps ℚ _) x.val := by
  let X := Proj 2
  let p (b) : Sing.Box 2 → (stage X) := panel b ∘ Box.toReal
  let S := Sm.shape j (X.bc aΩ)
  have hp (b) : S.good (p b) := SmoothCube.mk (smooth_panel b)
  have vp (b) : (Reader.geo (spaceQP X)).SmoothCube j (p b) :=
    (Sm.plots j (X.bc aΩ) 2 _).mpr (hp b)
  refine ⟨p true, p false, vp true, vp false,
    (fun t => panel_left _), (fun t => panel_right _), ?_⟩
  have on (b) : look S 2 x.val (p b) =
      (show S.raw ℚ from x.val) (sCube (smooth_panel b)) :=
    look_good S _ ⟨_,hp b⟩
  change look S 2 x.val (p true) - look S 2 x.val (p false) = 1
  rw [on, on, ← map_sub]
  exact (eval_cycle x globe globe_cycle).symm.trans h

def page (d : ℕ) : Sprite (Proj d) 2 :=
  choose _ _ ⟨_,(pure_hyper d).eval_deg⟩

lemma run_page (d : ℕ) : run (page d) = (hyper d).eval :=
  run_choose ⟨_,(pure_hyper d).eval_deg⟩

lemma compat (d : ℕ) :
    run (lift (last d) (page (d+1))) = run (page d) := by
  rw [run_lift,run_page,run_page,← step_hyper d,M.eval_comp,M.pull_of]

lemma sphere :
    SphereOne models j (spaceQP (Proj 2)) (space_nice _) (ps ℚ _) (page 2).val := by
  apply sphere_aux
  rw [run_page]
  apply Sphere.bEval_one
  exact hyper_shut

@[instance_reducible]
def projs : Projectives models j where
  cup := readerCup j ℚ
  P d := spaceQP (Proj d)
  nice d := space_nice (Proj d)
  ps _ := ps ℚ _
  step d := spaceHom (last d).hom
  step_coords _ a x v h := QP.psLast_coords a (x := x) (v := v) h
  h d := (page d).val
  cocycle d := ⟨(page d).deg,(page d).cycle⟩
  compatible d := (boundary_iff ..).mpr (compat d)
  sphere := sphere

/-! ## Powers -/

def high (d : ℕ) : (k : ℕ) → Sprite (Proj d) (2*k)
  | 0 => cnst _ 1
  | k+1 => mul (page d) (high d k) (by omega)

lemma high_val (d k) : (high d k).val = projs.hp d k := by
  induction k with
  | zero => rw [high, Projectives.hp, Reader.Cup.pow]; rfl
  | succ k ih =>
    rw [high,Projectives.hp,Reader.Cup.pow]
    exact congrArg (projs.cup.mul _ (projs.h d)) ih

lemma run_high (d k) : run (high d k) = (slice d k).eval := by
  rw [eval_slice]
  induction k with
  | zero => rw [high,seq]; exact run_cnst _ _
  | succ k ih => rw [high,run_mul,run_page,ih,seq]; rfl


/-! ## Reading a restriction

Suppose a vertex carries a map to projective space. We compare the
representative of a class on the whole diagram, restricted to
that vertex, to the explicit representative for a scalar multiple
of a hyperplane power.
-/

variable {D E : Dia (QP ℚ)} {X : QP ℚ} {k d : ℕ} {n : ℤ}

abbrev ent (x : QPage D n) (i : D.I) : (obj (D.X i)).A :=
  (RdAux.over D).get T x.val i

abbrev on {Y : QP ℚ} (f : X ⟶ Y) (z : (obj Y).A) : (obj X).A :=
  (models.rat j).pullQ (space_nice X) (space_nice Y) (spaceHom f.hom) z

lemma on_id (z : (obj X).A) : on (𝟙 X) z = z :=
  T.pull_id (X.bc aΩ) z

lemma ent_pull {m r} (f : D.Hom E r) (x : QPage E n) (h : n + r = m) (i : D.I) :
    ent (pull f x h) i = (f.mat i).run (fun b => on b.2 (ent x b.1)) :=
  (f.bc aΩ).get_eval T x.val i

def rep (u : D.BQ.slice n) : ∀ i, (obj (D.X i)).A :=
  ent (choose D n u)

abbrev heading (g : X ⟶ Proj d) (q : ℚ) (k : ℕ) : (obj X).A :=
  projs.cup.mul _ (projs.cup.cnst _ q) (on g (projs.hp d k))

lemma restrict_iff (u : D.BQ.slice (2*k)) (i : D.I) (g : D.X i ⟶ Proj d) (q : ℚ)
    (w : Dia.of (D.X i) ⟶ᵈ D) (hw : w.mat () = .single ⟨i,𝟙 _⟩) :
    (obj (D.X i)).Boundary (2*k) (rep u i - heading g q k) ↔
      w.BQ u = q • g.BQ (slice d k).eval := by
  let x := choose D _ u
  let y := pull w x (add_zero _)
  let z := mul (cnst _ q) (lift g (high d k)) (zero_add _)
  have e : y.val = rep u i := by
    change ent (pull w x (add_zero _)) () = _
    rw [ent_pull,hw,Word.run_single]
    exact on_id _
  have t : z.val = heading g q k := by
    unfold heading
    rw [← high_val]
    rfl
  rw [← e, ← t, boundary_iff y z]
  unfold y z x
  rw [run_pull,run_mul,run_choose,run_cnst,run_lift,run_high]
  exact eq_iff_eq_cancel_left.mpr (bCup_bCnst_left ..)

/-! ## Reading a class from the source -/

abbrev input {Y : QP ℚ} (g : X ⟶ Y) (b : X ⟶ Proj d)
    (e : (obj Y).A) (k : ℕ) : (obj X).A :=
  projs.cup.mul _ (on g e) (on b (projs.hp d k))

lemma source_boundary {r} (L : Layout D) (u : D.BQ.slice n) (i : D.I)
    (g : D.X i ⟶ X) (b : D.X i ⟶ Proj d) (x : Sprite X 1)
    (w : D.Hom (.of (D.X i)) r)
    (hw : w.mat i = .single ⟨(),𝟙 _⟩) (hw' : ∀ l, l ≠ i → w.mat l = 0)
    (h : 1 + 2*k + r = n)
    (v : ∀ l, (obj (D.X l)).A)
    (hv : v i = input g b x.val k) (hv' : ∀ l, l ≠ i → v l = 0)
    (e : u.val = w.BQ ((D.X i).bqCup (g.BQ (run x)) (b.BQ (slice d k).eval))) :
    (models.rat j).Boundary L.diagram.geo n (rep u - v) := by
  let y := mul (lift g x) (lift b (high d k)) rfl
  let z := pull w y h
  have he : ent z = v := by
    funext l
    rw [ent_pull]
    by_cases p : l = i
    · subst l
      rw [hw,Word.run_single,hv]
      refine (on_id _).trans ?_
      unfold input
      rw [← high_val]
      rfl
    · rw [hw' l p,Word.run_zero,hv' l p]
  rw [← he]
  apply ((L.bc aΩ).value_eq (choose D n u) z).mpr
  change run (choose D n u) = run (pull w (mul _ _ _) h)
  rw [run_choose,run_pull,run_mul,run_lift,run_lift,run_high]
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration
