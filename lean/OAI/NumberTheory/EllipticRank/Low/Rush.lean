module
public import OAI.NumberTheory.EllipticRank.Low.FilmPi
public import OAI.NumberTheory.EllipticRank.Low.Fast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

def Rush (q : Compiler h.B) (d : h.J → ℝˢ)
    {I : NSA.Obj.{3}} {A : I → r.sig.Wire} (U : ∀ i, Film h (A i)) : Prop :=
  ∀ ⦃K : NSA.Obj.{3}⦄ (u : K → I), IsInternal u →
    ∀ j : K → h.J, IsInternal j →
      q.Fast (fun k => d (j k)) (fun k => (U (u k)).frame (j k))

namespace Rush

variable {q : Compiler h.B} {d e : h.J → ℝˢ}
variable {I : NSA.Obj.{3}}

section
variable {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}

theorem pull (hU : Rush q d U) {K : NSA.Obj.{3}} (u : K → I) (hu : IsInternal u) :
    Rush q d (fun k => U (u k)) :=
  fun _ _ hv => hU _ (hu.comp hv)

theorem relax (hU : Rush q d U) (le : ∀ j, d j ≤ e j) : Rush q e U :=
  fun _ u hu j hj => (hU u hu j hj).relax (fun _ => le _)

theorem legal (hU : Rush q d U) (hA : Legal A) : Legal U := by
  suffices Legal (fun i j => (U i).still j) from
    legal_fun fun K u hu => this.map hu
  legal_intro K u hu j hj
  exact plot_iff_legal.mpr ((hU u hu.internal j hj.internal).legal (by legal))

end

variable {P : Probe} (g : I → P)

section
variable (A B : P → r.sig.Wire) {U : ∀ i, Film h (A (g i))}

theorem product {V : ∀ i, Film h (B (g i))}
    (hU : Rush q d U) (hV : Rush q d V)
    (hg : IsInternal g) (hA : Legal A := by legal) (hB : Legal B := by legal) :
    Rush q (fun j => d j + 4) (fun i => (U i).prod (V i)) := by
  intro K u hu j hj
  simp only [Film.frame_prod]
  dsimp only [core_prod]
  exact (hU u hu j hj).product (fun k => g (u k))
    (fun p => core (A p)) (fun p => core (B p)) (hV u hu j hj) (hg.comp hu)

theorem inf {V : ∀ i, Film h (A (g i))}
    (hU : Rush q d U) (hV : Rush q d V)
    (hg : IsInternal g) (hA : Legal A := by legal) :
    Rush q (fun j => d j + 12) (fun i => U i ⊓ V i) :=
  fun _ u hu j hj => (hU u hu j hj).inf _ (fun p => core (A p)) (hV u hu j hj) (hg.comp hu)

theorem io (f : ∀ p, r.sig.Arr (A p) (B p))
    (hU : Rush q d U) (low : Rush q d (fun p => (⊥ : Film h (B p))))
    (hg : IsInternal g) (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hf : Legal f := by legal) :
    Rush q (fun j => d j + 12) (fun i => (U i).image (f (g i))) ∧
    Rush q (fun j => d j + 12) (fun i => (U i).ker (f (g i))) := by
  constructor
  · intro K u hu j hj
    simp only [Film.frame_image]
    have n := (hU u hu j hj).image _ (fun p => core (A p)) (fun p => core (B p))
      (fun p => up (f p)) (hg.comp hu)
    exact (n.sup _ (fun p => core (B p))
      ((low _ (hg.comp hu) j hj).relax (by intro; linarith))
      (hg.comp hu)).relax (by intro; linarith)
  · intro K u hu j hj
    simp only [Film.frame_ker]
    exact (hU u hu j hj).whereIn _ (fun p => core (A p)) (fun p => core (B p))
      (fun p => up (f p)) (low _ (hg.comp hu) j hj) (hg.comp hu)

end

theorem montage (A : P → r.sig.Wire) {U : ∀ i, Film h (A (g i))}
    (hU : Rush q d U) (hg : IsInternal g)
    (D : ℝˢ) (pos : 0 ≤ D) (le : ∀ j, d j ≤ D) (hA : Legal A := by legal) :
    q.Fast (fun _ => D + 4) (fun i => (U i).montage.zone) := by
  simp only [Film.montage_zone]
  exact q.fast_pi g (fun p (_ : h.J) => core (A p)) _ (fun _ => pos)
    (fun u hu j hj => (hU u hu j hj.internal).relax (fun _ => le _)) hg

theorem pi {D : P → NSA.Obj.{0}} [∀ p, r.L.Small (D p)] (A : ∀ p, D p → r.sig.Wire)
    (U : ∀ i k, Film h (A (g i) k))
    (hU : ∀ {K : NSA.Obj.{3}} (u : K → I), IsInternal u →
      ∀ k : ∀ x, D (g (u x)), Boxed k → Rush q d (fun x => U (u x) (k x)))
    (leg : ∀ i, Legal (U i))
    (pos : ∀ j, 0 ≤ d j)
    (hg : IsInternal g) (hD : Legal D := by legal) (hA : Legal A := by legal) :
    Rush q (fun j => d j + 4) (fun i => Film.pi (U i)) := by
  intro K u hu j hj
  have a (i) : Legal (A (g i)) := by legal
  simp only [Film.frame_pi (a _) (leg _)]
  dsimp only [core_pi]

  refine q.fast_pi _ (fun p k => core (A p k)) _ (fun _ => pos _) ?_ (hg.comp hu)
  intro M v hv k hk
  exact hU _ (hu.comp hv) k hk (fun _ => _) (by is_internal) _ (hj.comp hv)

theorem split {A : I → r.sig.Wire} {U : ∀ i, Film h (A i)}
    (p p' : IPred I) (cp : ∀ i, i ∈ p' ↔ i ∉ p)
    (l : Rush q d (fun x : ISub p => U (ival x)))
    (rgt : Rush q d (fun x : ISub p' => U (ival x))) :
    Rush q d U := by
  intro K u hu j hj
  obtain ⟨u,rfl⟩ := hu
  have half (p : IPred I) (l : Rush q d (fun x : ISub p => U (ival x))) :
      q.Fast (fun x : ISub (icomp p u) => d (j (ival x)))
        (fun x => (U (u (ival x))).frame (j (ival x))) := by
    obtain ⟨v,hv⟩ : ∃ v : ISub (icomp p u) ⟶ᵢ ISub p,
        ∀ x, ival (v x) = u (ival x) := by
      standardize; exact ⟨fun x => ⟨u x.val,x.property⟩,fun _ => rfl⟩
    let Goal (i : ISub (icomp p u) → I) := q.Fast (fun x => d (j (ival x)))
      (fun x => (U (i x)).frame (j (ival x)))
    change Goal _
    rw [← funext hv]
    exact l _ (isInternal_arr v) _ (hj.comp (by is_internal))
  exact q.split (icomp p u) (icomp p' u)
    (by standardize with cp; exact fun _ => cp _) (half _ l) (half _ rgt)

end Rush
