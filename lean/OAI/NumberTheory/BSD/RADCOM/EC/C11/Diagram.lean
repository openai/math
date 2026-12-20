module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.StackFamily
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.StageRelative

/-!
# Diagram identity and incidence theorem

`Link.diagram` is the identity on families. At every parameter, restriction after
positive boundary equals negative boundary of measured data, provided these are given by
reading positive sections at samples and applying the constant coefficient matrix.

`Label.equation` transports this to matrices representing family maps on bundles,
using `input` and `output` presentations for stacks. With exactness, we obtain the
realization at any good label. Applying with simultaneous configuration gives the service.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable {u v : BVec}

def Parallel.div (P : Parallel u) : RelDiv (Fin P.k) M surf :=
  ⟨P.Z,P.z,P.mem,P.g,P.universal⟩

namespace Scene

def aug (E : Finset Γ) : RelDiv E (pt KB) M :=
  ⟨divL E, divS E, divS_mem E, fun x => tor x, divUniversal E⟩

variable (P : Parallel u) (Q : Parallel v) (E : Finset Γ)

lemma site_tor (x : Sample P E) :
    tor (X := pt KB) x.2.val ≫ P.g x.1 = tors (site P x) :=
  tor_path ..

abbrev branch (L : Line (surf.prod Y)) (j : Fin Q.k) :=
  L.restrictFam (Q.div.g j)

abbrev measured (L : Line (surf.prod Y)) :=
  LinFam.pi fun j => (aug E).sections (branch Q L j)

section

variable [Curve.ThetaPositive]

def project (L : Line (surf.prod Y)) :
    (measured Q E L).Hom (Q.div.targets L) :=
  LinFam.piMap fun j => (aug E).boundary (branch Q L j)

namespace Link

variable {P Q E} (l : Link P Q E)
variable {F : Type} [CommRing F]

def mat (Y : Space KB) : Matrix (Sample Q E) (Sample P E) Y.Fn :=
  l.coeff.map (algebraMap KB _)

omit [Curve.ThetaPositive] in
lemma mat_mul (q : FiberPt Y F) (a : Matrix (Sample P E) Unit (pt F).Fn)
    (j : Fin Q.k) (x : E) :
    let c := ((aug E).g x).comap (l.c j)
    let b := ((l.mat Y).map q.ev * a) ⟨j,x⟩ ()
    (c = 0 ∧ b = 0) ∨
      ∃ y, site P y = site Q ⟨j,x⟩ ∧ b = (show (pt F).Fn from (pt KB).extend q.φ c) * a y () := by
  dsimp only
  simp only [mat, Matrix.mul_apply, Matrix.map_apply]
  have h := ((isTwist_divL E).sub (P.width.pull_path (Q.a j) v)).comap_tor
    (X := pt KB) (l.mem j) x
  rw [show (aug E).g x = tor x from rfl, h]
  rcases l.row j x with ⟨hz,hc⟩|⟨y,e,hy,hc⟩
  · left; simp [hz, hc]
  · right
    refine ⟨y,e,?_⟩
    rw [Finset.sum_eq_single y, hy]
    · rfl
    · intro z _ hz; simp [hc z hz]
    · simp

lemma diagram (L : Line (surf.prod Y)) (q : FiberPt Y F)
    (s : P.div.sections L q) (t : measured Q E L q)
    (a : Matrix (Sample P E) Unit (pt F).Fn)
    (ha : ∀ i (x : E), a ⟨i,x⟩ () = ((tor (X := pt KB) x).base q.φ).comap (s i).val)
    (ht : ∀ j x, (t j x).val = ((l.mat Y).map q.ev * a) ⟨j,x⟩ ()) :
    (Q.div.restrict L).app q ((P.div.boundary L).app q s) =
      (project Q E L).app q t := by
  refine funext fun j =>
    (P.div.boundary_natural L (aug E) (Q.div.g j) (l.mem j) (l.mul j) q s (t j) ?_ : _)
  intro x
  rw [ht]
  rcases l.mat_mul q a j x with h|⟨⟨i,y⟩,e,h⟩
  · exact .inl h
  · refine .inr ⟨i,tor y,?_,?_⟩
    · exact (site_tor P E ⟨i,y⟩).trans
        ((congrArg tors e).trans (site_tor Q E ⟨j,x⟩).symm)
    · rw [ha] at h
      exact h

end Link

end

namespace Label

variable {P Q E} [Fintype I] {s : Stage I} (t : Label s)
variable (p : Pos P E t.B) (n : Neg Q E t.B)

include p in
lemma testsP : (s.positive P E).Tests t.T (P.div.comp t.line) :=
  ⟨t.symm, t.positive_valid p, t.positive_line P E⟩

include n in
lemma testsN :
    (s.negative Q E).Tests t.T (fun j => (aug E).plus (branch Q t.line j)) :=
  ⟨t.symm, t.negative_valid n, t.negative_line Q E⟩

include n in
lemma cardN :
    Fintype.card ((s.negative Q E).src t.T) +
      Fintype.card ((s.negative Q E).target t.B v) =
    Fintype.card (s.negative Q E).ambient := by
  simp only [Stack.src,Stack.ambient,Stack.target,Stack.block,Fintype.card_sigma,
    Fintype.card_fin,Fintype.card_coe,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [negative_deg]
  change _ = E.card
  have := n.large
  have := n.val_neg
  omega

def input [PathFacts] :
    ((s.positive P E).Src t.T).fam.Iso (P.div.sections t.line) :=
  (t.testsP p).isoS

def output [DecidableEq Γ] :
    (s.negative Q E).Ambient.fam.Iso (measured Q E t.line) :=
  (t.testsN n).isoA

variable [Curve.ThetaPositive]

include n in
lemma project_surj [CubeLaw] [UnaryRR] {F : Type} [Field F] (q : FiberPt (mp I) F) :
    Function.Surjective ((project Q E t.line).app q) := by
  refine LinFam.piMap_surj (fun j => (aug E).boundary (branch Q t.line j)) q
    (fun j => (aug E).boundary_surj _ _ ?_)
  simpa only [(t.testsN n).eq] using (t.testsN n).valid.vanish t.symm j q

include n in
lemma target_bundle [Cohigher] [CubeLaw] [UnaryRR] :
    ∃ N : Bundle (mp I) ((s.negative Q E).target t.B v),
      Nonempty (N.fam.Iso (Q.div.targets t.line)) := by
  choose N e using t.negative_bundle n
  exact ⟨Bundle.sigma N, ⟨(Bundle.sigmaFam N).trans (LinFam.piIso (fun j => (e j).some))⟩⟩

open Bundle

variable {H : Bundle (mp I) (middle t.B)} {N : Bundle (mp I) ((s.negative Q E).target t.B v)}
variable (e : H.fam.Iso (t.line.cohomFam 1)) (d : N.fam.Iso (Q.div.targets t.line))

include n in
lemma restrict_mono [Curve.RR] : Mat.SplitMono (rep e d (Q.div.restrict t.line)) :=
  rep_mono _ _ _ fun q => Q.div.restrict_inj _ _ (t.negative_vanish n q)

variable [PathFacts]

lemma boundary_epi [Curve.RR] : Mat.SplitEpi (rep (t.input p) e (P.div.boundary t.line)) :=
  rep_epi _ _ _ fun q => P.div.boundary_surj _ _
    (by rw [RelDiv.fiber_plus]; exact t.positive_vanish p q)

variable [DecidableEq Γ]

lemma project_zero :
    rep (t.output n) d (project Q E t.line) * (s.negative Q E).rows t.T = 0 := by
  have h := t.testsN n
  refine famMap_ext (Bundle.mul_mem (rep_mem ..) h.rows_mem) (Submodule.zero_mem _)
    fun q z => (d.app q).injective ?_
  rw [famMap_zero, map_zero, famMap_mul (rep_mem ..) h.rows_mem, rep_app]
  apply funext
  intro j
  let a := (famMap h.rows_mem).app q z
  refine ((aug E).boundary_zero (branch Q t.line j) q
    ((t.output n).app q a j) (h.isoS.app q z j) (fun x => ?_) : _)
  exact (h.isoA_val q a j x).trans (h.rows_val q z j x)

lemma ses [CubeLaw] [UnaryRR] :
    Mat.Split ((s.negative Q E).rows t.T) (rep (t.output n) d (project Q E t.line)) :=
  Mat.split_iff.mpr ⟨t.project_zero n d, (t.negative_valid n).rows_mono t.symm,
    rep_epi _ _ _ (t.project_surj n), fun _ => (t.cardN n).symm⟩

lemma equation (l : Link P Q E)
    (r : Matrix (s.negative Q E).ambient (s.positive P E).ambient (mp I).Fn)
    (hr : r ∈ (s.positive P E).Ambient.hom (s.negative Q E).Ambient)
    (hr' : r = l.mat (mp I)) :
    rep e d (Q.div.restrict t.line) * rep (t.input p) e (P.div.boundary t.line) =
      rep (t.output n) d (project Q E t.line) * r * (s.positive P E).rows t.T := by
  rw [Matrix.mul_assoc]
  have ha := (t.testsP p).rows_mem
  have hb := Bundle.mul_mem hr ha
  refine famMap_ext (Bundle.mul_mem (rep_mem ..) (rep_mem ..))
    (Bundle.mul_mem (rep_mem ..) hb) fun q z => (d.app q).injective ?_
  rw [famMap_mul (rep_mem ..) (rep_mem ..), rep_app, rep_app,
    famMap_mul (rep_mem ..) hb, famMap_mul hr ha, rep_app]
  let a := (famMap ha).app q z
  let b := (famMap hr).app q a
  refine l.diagram t.line q ((t.input p).app q z) ((t.output n).app q b) a.val
    ((t.testsP p).rows_val q z) (fun j x => ?_)
  subst r
  exact (t.testsN n).isoA_val q b j x

variable [CubeLaw] [UnaryRR] [Cohigher] [Curve.RR]

theorem realize {p' q' : Bool → BVec} (C : Config p' q')
    (hc : C.Good t.B) (hd : t.B.det < 0) :
    Nonempty (Realization (s.incidence C) t.B t.T) := by
  obtain ⟨U,shear,⟨e⟩⟩ := t.middle_bundle hd
  choose N hN using fun j => t.target_bundle (hc.neg j)
  let d j := (hN j).some
  exact ⟨{
    valid_pos := fun i => t.positive_valid (hc.pos i)
    valid_neg := fun j => t.negative_valid (hc.neg j)
    U := U
    shear := shear
    Q := N
    f := fun i => rep (t.input (hc.pos i)) e ((C.pos i).div.boundary t.line)
    g := fun j => rep e (d j) ((C.neg j).div.restrict t.line)
    π := fun j => rep (t.output (hc.neg j)) (d j) (project _ _ t.line)
    f_mem := fun _ => rep_mem ..
    g_mem := fun _ => rep_mem ..
    π_mem := fun _ => rep_mem ..
    epi := fun i => t.boundary_epi (hc.pos i) e
    mono := fun j => t.restrict_mono (hc.neg j) e (d j)
    ses := fun j => t.ses (hc.neg j) (d j)
    eqn := fun i j => t.equation (hc.pos i) (hc.neg j) e (d j) (C.link i j)
      _ ((s.incidence C).coeff_mem i j) rfl
  }⟩

end Label
end Scene

open Scene in
theorem provide_incidenceFacts
    [Curve.ThetaPositive] [Cohigher] [Curve.RR] [UnaryRR] [CubeLaw]
    [PathFacts] [CodeFacts] : IncidenceFacts where
  exists_incidence {I} _ _ A p q hp hq D hD S hS h0 good := by
    let s : Stage I := ⟨A,D,hD⟩
    let t (T : S) : Label s := ⟨T, (good _ T.property).1⟩
    have : Finite S := hS
    have : Nonempty S := ⟨⟨0,h0⟩⟩
    obtain ⟨C,hC⟩ := exists_config (fun T => (t T).B) hp hq
      (fun T => (t T).B_symm) (fun i T => (good _ T.property).2.2.1 i)
      (fun j T => (good _ T.property).2.2.2 j)
    exact ⟨s.incidence C, fun T hT =>
      (t ⟨T,hT⟩).realize C (hC _) (good _ hT).2.1⟩

end OAI.NumberTheory.BSD.RADCOM.C11EC
