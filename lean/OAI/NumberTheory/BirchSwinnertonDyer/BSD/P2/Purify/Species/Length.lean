module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Graph.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
Rank gives a faithful graded length on the graph category.

We also identify the lattice of subobjects with the interval of definable
cuts, so later length calculations on lattice expressions can be done on
arrays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

variable {M : Type*} [AddCommGroup M] [Language M]
variable {X Y Z W : Obj M}

open Graph

def readCut (S : Subobject X) : Cut M X.shape := ran S.arrow

lemma readCut_le (S : Subobject X) : readCut S ≤ X.num := ran_le _
lemma le_readCut (S : Subobject X) : X.den ≤ readCut S := le_ran _

lemma ran_le_ran {f : X ⟶ Z} {g : Y ⟶ Z} [Mono f] [Mono g] :
    f.ran ≤ g.ran ↔ Subobject.mk f ≤ Subobject.mk g := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := g.lift_mono f h
    exact Subobject.mk_le_mk_of_comm k hk
  · intro h
    rw [← Subobject.ofMkLEMk_comp h]
    exact ran_comp_le ..

lemma readCut_le_readCut {S T : Subobject X} : readCut S ≤ readCut T ↔ S ≤ T := by
  simp [readCut, ran_le_ran]

lemma readCut_injective : Function.Injective (readCut (X := X)) :=
  fun _ _ e => le_antisymm (readCut_le_readCut.mp e.le) (readCut_le_readCut.mp e.ge)

lemma readCut_mk (f : X ⟶ Y) [Mono f] : readCut (Subobject.mk f) = f.ran := by
  simp [readCut, le_antisymm_iff, ran_le_ran]

variable (X) in
def writeCut (A : Cut M X.shape) (l : X.den ≤ A) (u : A ≤ X.num) : Subobject X :=
  Subobject.mk (incl X A l u)

variable (X) in
lemma read_write (A : Cut M X.shape) (l : X.den ≤ A) (u : A ≤ X.num) :
    readCut (writeCut X A l u) = A := by
  rw [writeCut, readCut_mk, ran_incl]

lemma readCut_range (A : Cut M X.shape) (l : X.den ≤ A) (u : A ≤ X.num) :
    ∃ S : Subobject X, readCut S = A := ⟨_, read_write X A l u⟩

lemma readCut_mono : Monotone (readCut (X := X)) := fun _ _ => readCut_le_readCut.mpr

@[simp] lemma readCut_inf (S T : Subobject X) :
    readCut (S ⊓ T) = readCut S ⊓ readCut T := by
  apply le_antisymm (le_inf (readCut_mono inf_le_left) (readCut_mono inf_le_right))
  obtain ⟨U, h⟩ := readCut_range _ (le_inf (le_readCut S) (le_readCut T))
    (inf_le_of_left_le (readCut_le _))
  rw [← h, readCut_le_readCut, le_inf_iff, ← readCut_le_readCut, ← readCut_le_readCut, h]
  exact ⟨inf_le_left, inf_le_right⟩

@[simp] lemma readCut_sup (S T : Subobject X) :
    readCut (S ⊔ T) = readCut S ⊔ readCut T := by
  refine le_antisymm ?_ (sup_le (readCut_mono le_sup_left) (readCut_mono le_sup_right))
  obtain ⟨U, h⟩ := readCut_range _ (le_sup_of_le_left (le_readCut S))
    (sup_le (readCut_le S) (readCut_le T))
  rw [← h, readCut_le_readCut, sup_le_iff, ← readCut_le_readCut, ← readCut_le_readCut, h]
  exact ⟨le_sup_left, le_sup_right⟩

@[simp] lemma readCut_top : readCut (⊤ : Subobject X) = X.num := by
  apply le_antisymm (readCut_le _)
  rw [← read_write X _ X.le le_rfl]
  exact readCut_mono le_top

@[simp] lemma readCut_bot : readCut (⊥ : Subobject X) = X.den := by
  refine le_antisymm ?_ (le_readCut _)
  rw [← read_write X _ le_rfl X.le]
  exact readCut_mono bot_le

namespace Graph

variable (f : X ⟶ Y)

lemma ran_epi_comp [Epi f] (g : Y ⟶ Z) :
    ran (f ≫ g) = ran g := by
  apply le_antisymm (ran_comp_le ..)
  rintro z ⟨y, h⟩
  obtain ⟨x,hx⟩ := f.ran_epi.ge (g.src h)
  exact ⟨x,y,hx,h⟩

lemma read_image : readCut (imageSubobject f) = f.ran := by
  rw [imageSubobject, readCut_mk, ← ran_epi_comp (factorThruImage f), image.fac]

lemma read_kernel : readCut (kernelSubobject f) = f.ker := by
  rw [kernelSubobject, readCut_mk]
  apply le_antisymm ((comp_zero_iff _ _).mp (kernel.condition f))
  let k := incl _ _ f.le_ker f.ker_le
  have e : k.ran = f.ker := ran_incl ..
  have hk := (comp_zero_iff _ _).mpr e.le
  rw [← e, ← kernel.lift_ι f k hk]
  exact ran_comp_le ..

lemma exact_iff {S : ShortComplex (Obj M)} : S.Exact ↔ ran S.f = ker S.g := by
  rw [S.exact_iff_image_eq_kernel, ← readCut_injective.eq_iff, read_image, read_kernel]

variable [Rank M]

lemma rk_balance : X.num.rk + Y.den.rk = f.ran.rk + f.ker.rk := by
  have hd : f.code.dom = X.num := Cut.ext fun _ =>
    ⟨by rintro ⟨_, h⟩; exact f.src h, f.total⟩
  have hm : f.code.mul = Y.den := Cut.ext fun _ =>
    ⟨fun h => f.null h X.den.zero, f.sat⟩
  rw [← hd, ← hm]
  exact f.code.balance

lemma rk_mono [Mono f] :
    X.num.rk - X.den.rk = f.ran.rk - Y.den.rk := by
  rw [← f.ker_mono]
  exact sub_eq_sub_iff_add_eq_add.mpr f.rk_balance

lemma rk_epi [Epi f] :
    Y.num.rk - Y.den.rk = X.num.rk - f.ker.rk := by
  rw [← f.ran_epi]
  exact sub_eq_sub_iff_add_eq_add.mpr f.rk_balance.symm

def length : Len (Obj M) Grades where
  toFun X := X.num.rk - X.den.rk
  zero' h := by rw [isZero_iff.mp h, sub_self]
  nonneg' X := sub_nonneg.mpr (Cut.rk_mono X.le)
  iso' e := by rw [rk_mono e.hom, ran_epi e.hom]
  exact' {S} h := by
    have := h.mono_f
    have := h.epi_g
    rw [rk_mono S.f, rk_epi S.g, exact_iff.mp h.exact, add_comm, sub_add_sub_cancel]

lemma faithful : (length (M := M)).Faithful :=
  fun X h => isZero_iff.mpr (Cut.eq_of_rk X.le (sub_eq_zero.mp h).symm).symm

end Graph

lemma length_obj [Rank M] (X : Obj M) : Graph.length X = X.num.rk - X.den.rk := rfl

lemma size_readCut [Rank M] (S : Subobject X) :
    Graph.length.size S = (readCut S).rk - X.den.rk :=
  rk_mono S.arrow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
