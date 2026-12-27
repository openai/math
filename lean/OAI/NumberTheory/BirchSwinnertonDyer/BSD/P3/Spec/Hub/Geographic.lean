module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Recipes

/-!
Verifying the Laurent recipe on the geographic atlas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact


open BSDSpec Raw Common

variable {C : P4.Context} {I J : Finset ℝ} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]
    (D : Sheet C) (live : ↑I ⊆ C.model.axes)

abbrev pointerG (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :
    Pointer (ContinuousMonoidHom.id (GalS K S)) :=
  ⟨ContinuousMap.id _, rfl, fun _ _ => rfl⟩

abbrev pointerL (A : Atlas K S) (w : Place K) : Pointer (A.ref.loc w) :=
  ⟨(A.anyDial w).ptr, (A.anyDial w).one, (A.anyDial w).mul⟩

abbrev path (A : Atlas K S) (N : FRep (GalS K S)) (w : Place K) :=
  (A.locRoute N w).trans (A.toAnyRoute N w)

theorem expansion_path (A : Atlas K S) (J) (M : Coeff (GalS K S)) (w : SPlace K S) :
    (diagram D A J).expand M w = (path A (rep M) w.val).complexMapC .f D J :=
  ((A.locRoute (rep M) w.val).trans_complexMapC _ _ _ _).symm

variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
local notation "A" => geographic i h r
local notation "N" => nation i h r


abbrev pointers : Pointers N where
  point w := (pointerL A w.val).ptr
  continuous w := (pointerL A w.val).ptr.continuous
  one w := (pointerL A w.val).one
  shift w := (pointerL A w.val).mul

set_option maxHeartbeats 500000 in
def recipe (hj : J ⊆ I) :
    Recipe (spell S D live) (warp D) J (pointers i h r) (diagram D A J) where
  mer := read D live (m := .glob) (fun _ _ g => g) (A).glob (pointerG K S) hj
    (fun _ _ _ => global_iff i h r)
  laur w := read D live (m := .laur ((N).down w))
    ((A).ref.loc_injective w.val) ((A).laur w.val) (pointerL A w.val) hj
    (fun _ _ _ => local_iff i h r)
  expand M w a := by
    let p := path A (rep M) w.val
    refine ⟨_, say (m := .glob) (n := .laur ((N).down w))
      p a a.val.root_mem (fun _ _ _ => local_iff i h r), ?_, ?_⟩
    · intro x g hg
      have t := p.turn_tags a.val.root_mem a.val.root_mem ((local_iff i h r).mp hg)
      have e : p.ab = 𝟙 ((A).M (rep M)).A := rfl
      rw [e, Category.id_comp] at t
      exact congrArg (fun u => u.hom) t
    · intro k s ha
      erw [expansion_path D A J M w]
      exact along D live (m := .glob) (n := .laur ((N).down w)) p (Mode.toLaur ((N).down w)) a k s ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
