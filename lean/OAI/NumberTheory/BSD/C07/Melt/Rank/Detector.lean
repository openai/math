module

public import OAI.NumberTheory.BSD.Cat.Joint
public import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C07.Rank

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C D : Stage}
variable {A X Y Z W : C.Obj}
variable {ι κ : Type*}

/-- `p` behaves like a family of direct-sum projections with injections `q`.
The sum may well contain more summands! -/
structure Ports (p : ι → A ⟶ₒ X) (q : ι → X ⟶ₒ A) : Prop where
  diag (i : ι) : p i ∘ₒ q i = X.id
  off {i j : ι} : i ≠ j → p i ∘ₒ q j = 0

variable {p : ι → A ⟶ₒ X} {q : ι → X ⟶ₒ A}

namespace Ports

lemma map (h : Ports p q) (F : AddFun C D) :
    Ports (fun i => F.map (p i)) (fun i => F.map (q i)) where
  diag i := by rw [← F.map_comp, h.diag, F.map_id]
  off hij := by rw [← F.map_comp, h.off hij, F.map_zero]

lemma pre (h : Ports p q) (e : Y ≅ₒ A) :
    Ports (fun i => p i ∘ₒ e.hom) (fun i => e.symm.hom ∘ₒ q i) := by
  constructor
  · intro i
    rw [Hom.assoc, ← Hom.assoc e.hom]
    simpa using h.diag i
  · intro i j hij
    rw [Hom.assoc, ← Hom.assoc e.hom]
    simpa using h.off hij

lemma post (h : Ports p q) (e : X ≅ₒ Y) :
    Ports (fun i => e.hom ∘ₒ p i) (fun i => q i ∘ₒ e.symm.hom) where
  diag i := by rw [Hom.assoc, ← Hom.assoc (p _), h.diag, Hom.id_comp]; simp
  off hij := by rw [Hom.assoc, ← Hom.assoc (p _), h.off hij, Hom.zero_comp, Hom.comp_zero]

lemma comp {a : κ → X ⟶ₒ Y} {b : κ → Y ⟶ₒ X} (h' : Ports a b) (h : Ports p q) :
    Ports (fun ij : ι × κ => a ij.2 ∘ₒ p ij.1) (fun ij => q ij.1 ∘ₒ b ij.2) where
  diag ij := by rw [Hom.assoc, ← Hom.assoc (p _), h.diag, Hom.id_comp, h'.diag]
  off := by
    rintro ⟨i, j⟩ ⟨k, l⟩ n
    change (a j ∘ₒ p i) ∘ₒ q k ∘ₒ b l = _
    rw [Hom.assoc, ← Hom.assoc (p _)]
    by_cases e : i = k
    · subst k
      rw [h.diag, Hom.id_comp, h'.off]
      rintro rfl
      exact n rfl
    rw [h.off e, Hom.zero_comp, Hom.comp_zero]

end Ports

variable [Fintype ι]

def row (r : ι → X ⟶ₒ Y) (p : ι → A ⟶ₒ X) : A ⟶ₒ Y :=
  ∑ i, r i ∘ₒ p i

lemma post_row (g : Y ⟶ₒ Z) (r : ι → X ⟶ₒ Y) (p : ι → A ⟶ₒ X) :
    g ∘ₒ row r p = row (fun i => g ∘ₒ r i) p := Hom.comp_sum ..

lemma pre_row (r : ι → X ⟶ₒ Y) (p : ι → A ⟶ₒ X) (f : W ⟶ₒ A) :
    row r p ∘ₒ f = row r (fun i => p i ∘ₒ f) := Hom.sum_comp ..

variable {r : ι → X ⟶ₒ Y}

lemma row_q (h : Ports p q) (i : ι) :
    row r p ∘ₒ q i = r i := by
  rw [pre_row, row, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, Hom.comp_id]
  · intro j _ n
    rw [h.off n, Hom.comp_zero]

lemma surj (h : Ports p q) (hr : JointEpi r) :
    Function.Surjective (row r p) :=
  Hom.range_eq_top.mp <| hr _ fun i => by
    rw [← row_q (r := r) h i, Hom.range, Hom.comp_map]
    exact Hom.map_le_range ..

lemma carry {U : A.Cut} {V : X.Cut} {T : Y.Cut}
    (hp : ∀ i, (p i).map U ≤ V) (hr : ∀ i, (r i).map V ≤ T) :
    (row r p).map U ≤ T :=
  Hom.sum_map_le fun i _ => by rw [Hom.comp_map]; exact ((r i).map_mono (hp i)).trans (hr i)

lemma carry_eq {U : A.Cut} {V : X.Cut} {T : Y.Cut} (h : Ports p q)
    (hp : ∀ i, (p i).map U ≤ V) (hq : ∀ i, (q i).map V ≤ U)
    (s : ι → V.sub ⟶ₒ T.sub) (hs : JointEpi s)
    (comm : ∀ i, r i ∘ₒ V.incl = T.incl ∘ₒ s i) :
    (row r p).map U = T := by
  refine le_antisymm (carry hp ?_) ?_
  · intro i
    rw [← Cut.range_incl V, Hom.range, ← Hom.comp_map, comm, Hom.comp_map]
    exact (Hom.map_le_range ..).trans_eq (Cut.range_incl T)
  · rw [← Cut.range_incl T, Hom.range, T.incl.gc]
    refine (hs _ fun i => ?_).ge
    rw [← T.incl.gc, Hom.range, ← Hom.comp_map, ← comm, Hom.comp_map,
      Hom.map_top, Cut.range_incl, ← row_q (r := r) h i, Hom.comp_map]
    exact (row r p).map_mono (hq i)

lemma kill_test {f : A ⟶ₒ Y} {t : κ → Y ⟶ₒ Z} (col : JointMono t) {U : A.Cut}
    (g : ∀ k, U ≤ (t k ∘ₒ f).ker) : U ≤ f.ker :=
  (f.gc _ _).mp <| (col (f.map U) fun k => (f.gc U (t k).ker).mpr (g k)).le

lemma one [C.Full] {U : A.Cut} {V : X.Cut} {T : Y.Cut}
    (h : Ports p q) (hr : JointEpi r)
    (hp : ∀ i, (p i).map U ≤ V) (hq : ∀ i, (q i).map V ≤ U)
    (s : ι → V.sub ⟶ₒ T.sub) (hs : JointEpi s)
    (comm : ∀ i, r i ∘ₒ V.incl = T.incl ∘ₒ s i)
    {t : κ → Y ⟶ₒ Z} (col : JointMono t)
    (d : κ → A ⟶ₒ Z) (test : ∀ k, t k ∘ₒ row r p = d k) :
    A.vol - len ((⨅ k, (d k).ker) ⊔ U) = Y.vol - len T := by
  have kernel : (⨅ k, (d k).ker) = (row r p).ker := by
    simp_rw [← test]
    refine le_antisymm (kill_test col <| iInf_le _) (le_iInf fun k => ?_)
    exact (row r p).ker_le_comap (t k).ker
  have cover := carry_eq h hp hq s hs comm
  have g := ((row r p).gap_map ⊤ T).symm
  rw [Hom.map_top, Hom.range_eq_top.mpr (surj h hr)] at g
  simp only [gap, top_inf_eq] at g
  rw [kernel, ← (row r p).comap_map U, cover]
  exact g

lemma lower {U : A.Cut} {T : Y.Cut}
    (h : Ports p q) (hr : JointEpi r)
    (le : (row r p).map U ≤ T) :
    Y.vol - len T ≤ A.vol - len U := by
  calc
    Y.vol - len T = A.vol - len ((row r p).comap T) := by
      have g := (row r p).gap_map ⊤ T
      rw [Hom.map_top, Hom.range_eq_top.mpr (surj h hr)] at g
      simp only [gap, top_inf_eq] at g
      exact g
    _ ≤ _ := sub_le_sub_left (len_mono (((row r p).gc _ _).mp le)) _

end OAI.NumberTheory.BSD.C07.Rank
