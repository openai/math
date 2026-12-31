module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed

/-! Functoriality in constant coefficients. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory

variable (S : Site) (X : Spc) (i : ℕ) {M N P : Ab}

abbrev Hc (M : Ab) := (Sh.const S X M).H i

def echo : (M →+ N) →+ Hc S X i M →+ Hc S X i N :=
  (Sh.Hom.Hmap i).comp (Sh.constHom S X)

lemma echo_id (x : Hc S X i M) : echo S X i (.id _) x = x :=
  DFunLike.congr_fun (Sh.id_H _) _

lemma echo_echo (g : N →+ P) (f : M →+ N) (x) :
    echo S X i g (echo S X i f x) = echo S X i (g.comp f) x :=
  (DFunLike.congr_fun (Sh.Hom.comp_H (Sh.constHom S X g) (Sh.constHom S X f) i) _).symm

def start : M →+ Hc S X 0 M :=
  (Sh.const S X M).enter.comp
    (.mk' (fun x => ⟨fun _ => x, Sh.const_mem S (𝟙 X) x⟩) (fun _ _ => rfl))

lemma echo_start (f : M →+ N) (x) :
    echo S X 0 f (start S X x) = start S X (f x) :=
  Sh.Hom.H_enter ..

variable {X} {Y : Spc}

def haul (f : Y ⟶ X) : Hc S X i M →+ Hc S Y i M :=
  (Sh.const S X M).pullH f i

lemma haul_id (x : Hc S X i M) : haul S i (𝟙 X) x = x :=
  Sh.pullH_id ..

lemma haul_haul {Z : Spc} (f : Y ⟶ X) (g : Z ⟶ Y) (x : Hc S X i M) :
    haul S i g (haul S i f x) = haul S i (g ≫ f) x :=
  (Sh.const S X M).pullH_pullH f g i x

lemma haul_echo (f : Y ⟶ X) (g : M →+ N) (x) :
    haul S i f (echo S X i g x) = echo S Y i g (haul S i f x) :=
  (Sh.constHom S X g).pullH f i x

variable (X) {i} {j k : ℕ}

def chord (m : M →+ N →+ P) (e : i+j=k) :
    Hc S X i M →+ Hc S X j N →+ Hc S X k P :=
  (Sh.constPair S X m).cup e

lemma echo_chord {M' N' P' : Ab}
    (m : M →+ N →+ P) (m' : M' →+ N' →+ P')
    (a : M →+ M') (b : N →+ N') (c : P →+ P')
    (h : ∀ x y, c (m x y) = m' (a x) (b y))
    (e : i+j=k) (x y) :
    echo S X k c (chord S X m e x y) =
      chord S X m' e (echo S X i a x) (echo S X j b y) := by
  have s : (Sh.constPair S X m).Comm (Sh.constPair S X m')
      (Sh.constHom S X a) (Sh.constHom S X b) (Sh.constHom S X c) := fun _ => h
  exact s.cup ..

/-- Every class involves only finitely many coefficients. -/
def LeanEcho : Prop :=
  ∀ (i : ℕ) (M : Ab) (x : Hc S X i M), ∃ s : Finset M,
    ∀ (N : Ab) (f g : M →+ N), (∀ a ∈ s, f a = g a) → echo S X i f x = echo S X i g x

variable {S X}

/-- Finite support and detection for direct sums. -/
lemma LeanEcho.split (lean : LeanEcho S X)
    {I : Type} (u : I → (M →+ N)) (v : I → (N →+ M))
    (small : ∀ x : M, ∃ t : Finset I,
      (∀ i, i ∉ t → u i x = 0) ∧ ∑ i ∈ t, v i (u i x) = x)
    (x : Hc S X i M) :
    (Function.support (fun j => echo S X i (u j) x)).Finite ∧
      ((∀ j, echo S X i (u j) x = 0) → x = 0) := by
  classical
  obtain ⟨s,hs⟩ := lean i M x
  choose t fin split using small
  let U := s.biUnion t
  have sub a (ha : a ∈ s) : t a ⊆ U :=
    fun _ h => Finset.mem_biUnion.mpr ⟨_,ha,h⟩
  constructor
  · refine U.finite_toSet.subset fun j hj => ?_
    by_contra h
    exact hj ((hs N (u j) 0 fun a ha => fin a j (fun h' => h (sub a ha h'))).trans (by simp))
  · intro z
    have e := hs M (∑ j ∈ U, (v j).comp (u j)) (.id _) (fun a ha => by
      rw [AddMonoidHom.finsetSum_apply, ← Finset.sum_subset (sub a ha) (fun j _ hj => by
        rw [AddMonoidHom.comp_apply, fin a j hj, map_zero])]
      exact split a)
    rw [echo_id, map_sum, AddMonoidHom.finsetSum_apply] at e
    exact e.symm.trans (Finset.sum_eq_zero fun j _ => by rw [← echo_echo, z, map_zero])

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
