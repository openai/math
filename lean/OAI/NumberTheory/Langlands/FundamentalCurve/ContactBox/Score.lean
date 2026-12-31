module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactEdgeFinal
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactEdgeTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Supplement
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Factory
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Canon

/-!
# Ordinary price model on straight Lie levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Tower.Level LocalLaw Build _root_.MeasureTheory TimeGroup

namespace Shoot

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L) [HaveLocalLaws]

abbrev GroupD := ↥(stab L.K m.χ)

-- Write real-valued tests on D as tests for the street.
def outlet :
    letI := m.χ.localSetup; Outlet m.site m.GroupD := by
  letI := m.χ.localSetup
  refine ⟨ContinuousMonoidHom.id _, isProperMap_id, Function.surjective_id, fun _ => rfl, rfl, ?_, ?_⟩
  · intro f hf _ F e
    change (∫ z, F z ∂(beta _).map Subtype.val) = ∫ d, f d ∂(beta _)
    rw [integral_map measurable_subtype_coe.aemeasurable F.continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall e)
  · intro f hf _ _ F e _
    change (∫ z, F z ∂(L.contact m.χ)) = ∫ d, f d ∂(onSubgroup _ _)
    have hp := m.χ.good_contact.preserving_subtype (D := stab L.K m.χ)
    conv => lhs; rw [← hp.map_eq]
    rw [integral_map measurable_subtype_coe.aemeasurable F.continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall e)

variable [IsCompactLie L.K] (E : Engine m.site) (P : Pool L.K)

/-- Use the test operators from a pool. -/
def family :
    letI := m.χ.localSetup; Family m.GroupD := by
  letI := m.χ.localSetup
  exact ⟨(E.factory P).boxes m.outlet, (E.factory P).goodBoxFamily m.outlet (E.sound P),
    inferInstanceAs ((beta _).IsInvInvariant),
    m.χ.localResult.central,
    fun h => (m.χ.localResult.finiteHyp h).range_time,
    fun h => (m.χ.localResult.finiteHyp h).volume⟩

/-- Ordinary price model from the engine: canonical calls and full experiment
hypotheses. In particular glue. At primes (or at infinity when the level
contains the Artin level for Qi), in particular state group models for this law
with adaptive (resp. orbit) theorems, using `m.χ.localResult` and
`Read.prime` (resp. `Read.arch`). -/
theorem models (h : FromCanon) :
    letI := m.χ.localSetup
    ∃ X, Realizes (m.family E P) X := by
  let := m.χ.localSetup
  exact h _

end Shoot

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K] [HasRoll] {S : Site K}
  {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  (O : Outlet S D) (E : Engine S)
  {I : Type} [Fintype I]

/-- A choice of an operator realizing a label. -/
structure Casting {ι : Type} (U : UFrame ι) (V : ι → Tray K I) where
  label : Label D I
  r : Ray K
  renders : O.Renders label.f r.val
  away : label.i = label.j → r.val.Away
  sig : Signal U V label.i label.j r

variable {ι : Type} {U : UFrame ι} [U.CI] {V : ι → Tray K I}

def castBy (c : Catalog U V) (p : Label D I) : Casting O U V :=
  ⟨p,(O.write p.f).ray,by simpa using (O.write_spec p.test).1,
    by simpa using Lab.valid O p,c p.i p.j (O.write p.f).ray⟩

namespace Casting
variable {O}

def op (a : Casting O U V) := E.test a.sig

def send {κ : Type} {U' : UFrame κ} {V' : κ → Tray K I} (p : Supplement U V U' V')
    (a : Casting O U V) : Casting O U' V' :=
  ⟨a.label,a.r,a.renders,a.away,p.up a.sig⟩

private lemma kernel (c : Catalog U V) (a : Casting O U V) :
    (a.op E).kerMark = ((E.catalogLab c).edge O a.label).kerMark :=
  (Engine.Play.test _ _ _ a.sig a.away).kernel c |>.trans
    ((E.catalogLab c).edge_value O a.renders a.away).symm

end Casting
namespace Engine

open Street

variable {O}

def screening (l : List (Casting O U V)) := (l.map (Casting.op E)).prod

omit [T2Space K] in
private lemma screening_comm (a : Casting O U V) (l : List (Casting O U V)) :
    Commute (E.screening l) (a.op E) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons _ _ ih => exact (E.tests_commute ..).mul_left ih

private lemma same_kernel (c : Catalog U V)
    {l k : List (Casting O U V)} (e : l.map Casting.label = k.map Casting.label) :
    (E.screening l).kerMark = (E.screening k).kerMark := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons => cases e
  | cons a l ih =>
    cases k with
    | nil => cases e
    | cons b k =>
      obtain ⟨eq,r⟩ := List.cons.inj e
      have t : (a.op E).kerMark = (b.op E).kerMark := by rw [a.kernel E c,b.kernel E c,eq]
      exact le_antisymm
        (Action.ker_mul t.le (ih r).le (E.screening_comm ..) (E.screening_comm ..))
        (Action.ker_mul t.ge (ih r).ge (E.screening_comm ..) (E.screening_comm ..))

/-- Window integrand for an arbitrary casting. -/
def showing (w : Shape I) (z : Vec I) (l : List (Casting O U V)) (h t : ℝ) :=
  let lev (r) := ((E.street U V).b w).cube.cut {x | -r ≤ ∑ i, z i * x i}
  gap (((E.screening l).act w).img (lev (t+h))) (lev t)

variable (w : Shape I) (z : Vec I)

omit [T2Space K] in
private lemma showing_send {κ : Type} {U' : UFrame κ} [U'.CI] {V' : κ → Tray K I}
    (p : Supplement U V U' V') (l : List (Casting O U V)) (h t : ℝ) :
    E.showing w z l h t = E.showing w z (l.map (Casting.send p)) h t := by
  obtain ⟨F⟩ := p.cinema E w
  have im (x) : F.h (((E.screening l).act w).img x) =
      ((E.screening (l.map (Casting.send p))).act w).img (F.h x) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change F.h (((E.test a.sig).act w).img (((E.screening l).act w).img x)) = _
      rw [F.img,ih]; rfl
  have up (r : ℝ) : UpperEvent {x : I → ℝ | -r ≤ ∑ i, z i * x i} :=
    ⟨measurableSet_le measurable_const (by fun_prop),fun _ _ e hz =>
      le_trans hz (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (z.pos i).le)⟩
  simp only [showing,gap]
  rw [← F.rank,← F.rank (_ ⊓ _),map_inf,im,F.cube (up _),F.cube (up _)]

private lemma showing_catalog {κ : Type} {U' : UFrame κ} [U'.CI] {V' : κ → Tray K I}
    (c : Catalog U' V') (l : List (Casting O U V)) (h t : ℝ) :
    E.showing w z l h t =
      E.showing w z ((l.map Casting.label).map (castBy O c)) h t := by
  let R := U.prod U'
  let T (n : ι × κ) := (V n.1).sum (V' n.2)
  let a : Supplement U V R T := ⟨U.prodFst U',fun _ => Tray.left ..⟩
  let b : Supplement U' V' R T := ⟨U.prodSnd U',fun _ => Tray.right ..⟩
  let d : Catalog R T := fun i j r => b.up (c i j r)
  rw [E.showing_send w z a,E.showing_send w z b]
  simp only [showing]
  rw [RMap.gap_img,RMap.gap_img,Action.pre_eq _ ⟨_,rfl⟩]
  apply E.same_kernel d
  simp only [List.map_map]; rfl

variable (O)

/-- Every realization in this engine gives exactly the same window
integrand as the one defined by the pool's boxes. -/
theorem showing_boxes (P : Pool K) (l : List (Casting O U V)) (h t : ℝ) :
    let B := ((E.factory P).boxes O).box w w.pos
    E.showing w z l h t =
      gap ((B.tests (l.map Casting.label)).img (B.level z (t+h))) (B.level z t) := by
  rw [E.showing_catalog w z ((P.base 0).catalog I)]
  simp only [showing,screening,Action.prod_act,List.map_map,Box.tests]
  rfl

end Engine

namespace Shoot

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L) [HaveLocalLaws]
  [IsCompactLie L.K] (E : Engine m.site)

/-- Ordinary-price finite-box window reading on any choice of operators. -/
theorem window_any (P : Pool L.K) {V : ι → Tray L.K I} :
    letI := m.χ.localSetup
    ∀ (l : List (Casting m.outlet U V)) (w z : Vec I) (h t : ℝ),
      E.showing ⟨w,w.pos⟩ z l h t =
        window (m.family E P) w z (l.map Casting.label) h t := by
  let := m.χ.localSetup
  exact fun _ _ _ _ _ => E.showing_boxes _ _ _ P _ _ _

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
