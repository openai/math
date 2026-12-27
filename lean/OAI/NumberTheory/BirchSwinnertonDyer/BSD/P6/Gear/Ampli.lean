module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

namespace Gear

variable {I : Type*}

/-- Moderate splitting. -/
structure Ampli (b : PBase W I) (p : I → End W) where
  n : I → ℕ
  size : Moderate b.u (fun i => n i)
  f : ∀ i, Fin (n i) → End W
  g : ∀ i, Fin (n i) → End W
  wf : Weight (fun i : Σ i, Fin (n i) => b.u i.1) (fun _ => 0) (fun i => f i.1 i.2)
  wg : Weight (fun i : Σ i, Fin (n i) => b.u i.1) (fun _ => 0) (fun i => g i.1 i.2)
  sf (i j) : f i j ∈ b.S i
  sg (i j) : g i j ∈ b.S i
  left (i j) : p i * f i j = f i j
  right (i j) : g i j * p i = g i j
  total (i) : ∑ j, g i j * f i j = 1

namespace Ampli

variable {b : PBase W I} {p : I → End W}
variable (A : Ampli b p) {x y : I → RList}

abbrev slots (x : I → RList) (i : I) := RList.sigma (fun _ : Fin (A.n i) => x i)

lemma format {x} (hx : PFormat b.u x) : PFormat b.u (A.slots x) := by
  have hm := (A.size.comp (Prod.fst (β := ℕ))).mono
    (u := fun e => |b.u e.1| + ell e.2) (by growth_bound)
  refine (hm.mul hx).congr ?_
  intro e
  rw [← Fintype.card_congr (RList.cutSigma _ _)]
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_mul]

def go (F : PMatrix (End W) y x) : PMatrix (End W) (A.slots y) x :=
  PMatrix.of fun i r c => A.f i r.1 * F i r.2 c

def back (F : PMatrix (End W) y x) : PMatrix (End W) y (A.slots x) :=
  PMatrix.of fun i r c => F i r c.2 * A.g i c.1


lemma commute (F : PMatrix (End W) y x) : A.go (A.back F) = A.back (A.go F) :=
  PMatrix.ext fun _ _ _ => (mul_assoc ..).symm

variable {F : PMatrix (End W) y x}

lemma vertical_go (h : F.Vertical b) : (A.go F).Vertical b where
  depth i r c hd := by rw [go, PMatrix.of_apply, h.depth _ _ _ hd, mul_zero]
  supported _ _ _ := mul_mem (A.sf ..) (h.supported ..)
  weight :=
    let hlf := (A.wf.reindex (fun e : PCoord (A.slots y) x => ⟨e.i,e.row.1⟩)).mono (PCoord.poly_i _)
    let hrt := h.weight.reindex (fun e : PCoord (A.slots y) x => ⟨e.i,e.row.2,e.col⟩)
    (hlf.mul hrt).of_le (fun _ => (zero_add _).le)

lemma vertical_back (h : F.Vertical b) : (A.back F).Vertical b where
  depth i r c hd := by rw [back, PMatrix.of_apply, h.depth _ _ _ hd, zero_mul]
  supported _ _ _ := mul_mem (h.supported ..) (A.sg ..)
  weight :=
    let hlf := h.weight.reindex (fun e : PCoord y (A.slots x) => ⟨e.i,e.row,e.col.2⟩)
    let hrt := (A.wg.reindex (fun e : PCoord y (A.slots x) => ⟨e.i,e.col.1⟩)).mono (PCoord.poly_i _)
    (hlf.mul hrt).of_le (fun _ => (zero_add _).le)


variable {z : I → RList} {G : PMatrix (End W) z y}

lemma sum_row (F : PMatrix (End W) y x) (hg : G.Vertical b) (i r c) :
    (G * F) i r c = ∑ k : (y i).cut ((z i).d r), G i r k.val * F i k.val c := by
  let inc : (y i).cut ((z i).d r) → y i := fun k => k.val
  have hi : Function.Injective inc := Subtype.val_injective
  rw [PMatrix.mul_apply, ← hi.tsum_eq, tsum_fintype]
  intro k hk
  refine ⟨⟨k,le_of_eq ?_⟩, rfl⟩
  by_contra hd
  exact hk (by beta_reduce; rw [hg.depth _ _ _ (Ne.symm hd), zero_mul])

lemma go_mul (F : PMatrix (End W) y x) (hg : G.Vertical b) :
    A.go G * F = A.go (G * F) := by
  apply PMatrix.ext; intro i r c
  rw [sum_row _ (vertical_go A hg), go, go, PMatrix.of_apply, sum_row _ hg, Finset.mul_sum]
  simp only [PMatrix.of_apply, mul_assoc]
  rfl


lemma mul_back (F : PMatrix (End W) y x) (hg : G.Vertical b) :
    G * A.back F = A.back (G * F) := by
  apply PMatrix.ext; intro i r c
  rw [sum_row _ hg, back, back, PMatrix.of_apply, sum_row _ hg, Finset.sum_mul]
  simp only [PMatrix.of_apply, mul_assoc]

lemma bridge (F : PMatrix (End W) y x) (hg : G.Vertical b) :
    A.back G * A.go F = G * F := by
  apply PMatrix.ext; intro i r c
  rw [sum_row _ (vertical_back A hg), sum_row _ hg,
    ← (RList.cutSigma (fun _ : Fin (A.n i) => y i) _).sum_comp, Fintype.sum_sigma]
  change ∑ j : Fin (A.n i), ∑ k : (y i).cut ((z i).d r),
    G i r k.val * A.g i j * (A.f i j * F i k.val c) = _
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc (A.g _ _) (A.f _ _), ← Finset.sum_mul,
    total, one_mul]


variable (X : PCat b)

@[instance_reducible]
def amp : PCat b where
  l := A.slots X.l
  format := A.format X.format
  e := A.go (A.back X.e)
  depth := (vertical_go A (vertical_back A X.vertical)).depth
  supported := (vertical_go A (vertical_back A X.vertical)).supported
  weight := (vertical_go A (vertical_back A X.vertical)).weight
  idem := by
    rw [go_mul _ _ (vertical_back A X.vertical), bridge _ _ X.vertical,
      mul_back _ _ X.vertical, X.idem]

lemma nailed_left (i) (r c) : p i * (A.amp X).e i r c = (A.amp X).e i r c := by
  change _ * (A.f _ _ * _) = _
  rw [← mul_assoc, left]
  rfl

lemma nailed_right (i) (r c) : (A.amp X).e i r c * p i = (A.amp X).e i r c := by
  change (A.f _ _ * (_ * A.g _ _)) * _ = _
  rw [mul_assoc, mul_assoc, right]
  rfl

variable [CostLinear ℝ C]

def hom : X ⟶ A.amp X :=
  PCat.ofVertical (A.go X.e) (A.vertical_go X.vertical)
    (by rw [go_mul _ _ X.vertical, X.idem])
    (by
      change A.go (A.back X.e) * A.go X.e = _
      rw [go_mul _ _ (vertical_back A X.vertical), bridge _ _ X.vertical, X.idem])

def inv : A.amp X ⟶ X :=
  PCat.ofVertical (A.back X.e) (A.vertical_back X.vertical)
    (by
      change A.back X.e * A.go (A.back X.e) = _
      rw [bridge _ _ X.vertical, mul_back _ _ X.vertical, X.idem])
    (by rw [mul_back _ _ X.vertical, X.idem])


def iso : X ≅ A.amp X where
  hom := A.hom X
  inv := A.inv X
  hom_inv_id := by
    apply PCat.Hom.ext
    rw [PCat.mat_comp, hom, inv, PCat.ofVertical_mat, PCat.ofVertical_mat, ← PMatrix.const_mul]
    erw [bridge _ _ X.vertical, X.idem]
    rfl
  inv_hom_id := by
    apply PCat.Hom.ext
    rw [PCat.mat_comp, hom, inv, PCat.ofVertical_mat, PCat.ofVertical_mat, ← PMatrix.const_mul]
    erw [go_mul _ _ X.vertical, mul_back _ _ X.vertical, X.idem]
    rfl

lemma forward_hom : Forward (A.iso X).hom := (A.vertical_go X.vertical).decay

lemma forward_inv : Forward (A.iso X).inv := (A.vertical_back X.vertical).decay

lemma static_hom : (A.iso X).hom.Static := rfl

lemma static_inv : (A.iso X).inv.Static := rfl

end Ampli
end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
