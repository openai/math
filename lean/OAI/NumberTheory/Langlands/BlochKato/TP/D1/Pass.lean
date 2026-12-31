module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Double
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# At fixed transfer, slot maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio DC

variable {D : Type} [AddCommGroup D] [PartialOrder D]
 {F G L : ∀ i, Fabric (src i).R D} {J K N : Set D} {a b c d e : D} {j : ℤ}

section
variable {X Y Z U : ∀ i, DC (src i).R}
  {f : ∀ i, X i ⟶d Y i} {g : ∀ i, Y i ⟶d Z i}

def twiceH (f : ∀ i, X i ⟶d Y i) (j : ℤ) :=
  twice T (fun i => (f i).H j)

lemma twiceH_tri {k : ∀ i, X i ⟶d Z i} (h : ∀ i, (g i).comp (f i) = k i) (x) :
    twiceH T g j (twiceH T f j x) = twiceH T k j x :=
  twice_tri T (fun i _ => by rw [← h, Hom.comp_H]; rfl) _

lemma twiceH_sq {v : ∀ i, X i ⟶d U i} {w : ∀ i, U i ⟶d Z i}
    (h : ∀ i, (g i).comp (f i) = (w i).comp (v i)) (x) :
    twiceH T g j (twiceH T f j x) = twiceH T w j (twiceH T v j x) :=
  twice_sq T (fun i _ => by rw [← LinearMap.comp_apply, ← Hom.comp_H, h, Hom.comp_H]; rfl) _

end

abbrev Case (F : ∀ i, Fabric (src i).R D) (J d j) :=
  Double T (fun i => ((F i).slot J d).H j)

def pass (h : ∀ i, (F i).To J d K e) (j) :
    Case T F J d j →ₗ[T.target.R] Case T F K e j :=
  twiceH T (fun i => (h i).map) j

lemma pass_trans (h : ∀ i, (F i).To J c K d)
    (k : ∀ i, (F i).To K d N e) (x) :
    pass T k j (pass T h j x) = pass T (fun i => (h i).trans (k i)) j x := by
  apply twiceH_tri
  intro i; ext; exact (h i).map_trans (k i) _

lemma pass_self (h : ∀ i, (F i).To J d J d) (x) :
    pass T h j x = x := by
  apply twice_id
  intro i y
  beta_reduce
  rw [show (h i).map = DC.id _ by ext; exact (h i).map_self _, id_H]
  rfl

variable (F) in
abbrev inlay (le : J ⊆ K) (d j) :=
  pass T (fun i => (F i).to_res le d) j

abbrev overlap (h : ∀ i, (F i).Covers J K) (d j) :=
  pass T (fun i => (h i).to d) j

variable [IsOrderedAddMonoid D]

variable (F) in
abbrev grow (J) (le : d ≤ e) (j) :=
  pass T (fun i => (F i).to_up J le) j

section
variable {r s' : D}

def run (f : ∀ i, (F i).Op (G i) K r) (le : d + r ≤ e) (j) :
    Case T F K d j →ₗ[T.target.R] Case T G K e j :=
  twiceH T (fun i => (f i).map le) j

variable (f : ∀ i, (F i).Op (G i) K r)

lemma run_pre (h : c ≤ d) (k : d + r ≤ e) (x) :
    run T f k j (grow T F K h j x) =
      run T f ((add_le_add_left h _).trans k) j x :=
  twiceH_tri T (fun i => (f i).pre h k) _

lemma run_post (h : c + r ≤ d) (k : d ≤ e) (x) :
    grow T G K k j (run T f h j x) = run T f (h.trans k) j x :=
  twiceH_tri T (fun i => (f i).post h k) _

lemma overlap_run (h : ∀ i, (G i).Covers K N) (k : ∀ i, (F i).Covers K N)
    (le : d + r ≤ e) (x) :
    overlap T h e j (run T f le j x) =
      run T (fun i => (f i).restrict (h i)) le j (overlap T k d j x) :=
  twiceH_sq T (fun i => ((f i).restrict_map (h i) (k i) le).symm) _

lemma inlay_run (sub : K ⊆ N) (le : d + r ≤ e) (x) :
    inlay T G sub e j (run T f le j x) =
      run T (fun i => (f i).cut sub) le j (inlay T F sub d j x) :=
  overlap_run T f (fun i => (G i).covers_subset sub) (fun i => (F i).covers_subset sub) le _

lemma run_comp (g : ∀ i, (G i).Op (L i) K s')
    (h : c + r ≤ d) (k : d + s' ≤ e) (x) :
    run T g k j (run T f h j x) =
      run T (fun i => (g i).comp (f i))
        ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) j x :=
  twiceH_tri T (fun i => ((g i).comp_map (f i) h k).symm) _

lemma run_pay (p : r ≤ s') (le : d + s' ≤ e) :
    run T (fun i => (f i).pay p) le j =
      run T f ((add_le_add_right p _).trans le) j := rfl

end

lemma grow_grow (h : c ≤ d) (k : d ≤ e) (x) :
    grow T F J k j (grow T F J h j x) = grow T F J (h.trans k) j x := by
  rw [pass_trans]

lemma inlay_grow (sub : J ⊆ K) (h : d ≤ e) (x) :
    inlay T F sub e j (grow T F J h j x) =
      grow T F K h j (inlay T F sub d j x) := by
  rw [pass_trans, pass_trans]

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
