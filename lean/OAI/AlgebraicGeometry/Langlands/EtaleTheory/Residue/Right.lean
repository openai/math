module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Frame
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit

/-! # Generators in a product -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory GAlg Function Sh

variable {S : Site} {m : ℕ} {X Y Z T : Spc}

namespace Residue

variable (m) (f : Z ⟶ X) (g : Z ⟶ Y) (p : S.Pt X)

abbrev view (n) := ((dp S m f).coh S n).pt p

def edge (n) : alg S m Z n →+ view m f p n :=
  AddMonoidHom.mk' (fun z => ((residue S Z m).edge f n z).1 p)
    (fun z w => congrArg (fun x => x.1 p) (map_add ((residue S Z m).edge f n) z w))

def right (n) : alg S m Y n →+ view m f p n :=
  (edge m f p n).comp (pull S m g n).toAddMonoidHom

lemma right_bijective (x : X ⟶ T) (y : Y ⟶ T) (e : g ≫ y = f ≫ x)
    (hp : (p.map x).Split) (n)
    (h : ((residue S Y m).base y x g f e n).Bijective) :
    Bijective (right m f g p n) := by
  let A := residue S Y m
  have t : Bijective (fun z => (A.edge y n z).1 (p.map x)) :=
    ((A.preImage y n).split_η _ hp).comp (A.toPre_bijective y n)
  have w : ((A.base y x g f e n).pt p) ∘ _ = ⇑(right m f g p n) :=
    funext fun z => congrArg (fun x => x.1 p) (A.base_edge y x g f e n z)
  rw [← w]
  exact (h p).comp t

variable {m} {ι : Type 1} {d : ι → ℕ}

def compStalk [Finite ι] (z : cocycles S m Z d) (n) :
    (((res S m X).slot d).coh S n).pt p →+ view m f p n :=
  ((comparison f z).coh S n).pt p

variable (v : ∀ i, alg S m Y (d i)) (z : cocycles S m Z d)
  (hz : ∀ i, classes z i = pull S m g _ (v i))
include hz

lemma right_seedSum [Finite ι] (n) (hr : Bijective (right m f g p n))
    [Fintype (Fiber d n)] (c) :
    compStalk f p z n (seedSum p c) =
      right m f g p n (∑ i, c i • atFiber (alg S m Y) v i) := by
  let e := AddEquiv.ofBijective _ hr
  apply e.symm.injective
  rw [show ⇑(right m f g p n) = ⇑e from rfl,e.symm_apply_apply]
  refine (comparison_seedSum f z p e.symm.toAddMonoidHom c).trans ?_
  have w (i : Fiber d n) :
      edge m f p n (atFiber (alg S m Z) (classes z) i) =
        e (atFiber (alg S m Y) v i) := by
    rcases i with ⟨i,rfl⟩
    exact congrArg (edge m f p _) (hz i)
  refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
  exact (congrArg e.symm (w i)).trans (e.symm_apply_apply _)

abbrev cut (z : cocycles S m Z d) (U : Finset ι) :
    cocycles S m Z (part d U) :=
  fun i => z i

lemma right_inj (hv : Frame (alg S m Y) d v)
    (n) (hr : Bijective (right m f g p n)) (U) :
    Injective (compStalk f p (cut z U) n) := by
  let := Fintype.ofFinite (Fiber (part d U) n)
  have h := seedSum_bijective (d := part d U) (n:=n) (m:=m) p
  intro a b e
  obtain ⟨c,rfl⟩ := h.2 a
  obtain ⟨c',rfl⟩ := h.2 b
  have w := right_seedSum (d := part d U) f g p (fun i => v i) (cut z U) (fun i => hz i) n hr
  rw [w,w] at e
  exact congrArg _ (hv.lin_inj (Subtype.val : U → ι) Subtype.val_injective n (hr.1 e))

lemma right_joint (hv : Frame (alg S m Y) d v)
    (n) (hr : Bijective (right m f g p n)) (t) :
    ∃ U x, compStalk f p (cut z U) n x = t := by
  obtain ⟨x,rfl⟩ := hr.2 t
  obtain ⟨U,h⟩ := hv.lin_surj x
  let := Fintype.ofFinite (Fiber (part d U) n)
  obtain ⟨c,rfl⟩ := h (Subtype.val : U → ι) (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  exact ⟨U,_,right_seedSum (d := part d U) f g p (fun i => v i) (cut z U) (fun i => hz i) n hr c⟩

lemma comparison_cut (U) (n) (x : ∀ s : Slot (part d U) n, alg S m X s.j) :
    (comparison f (cut z U)).atX.H n (∑ s, (res S m X).Ob.putH s (x s)) =
      toPre S m f n (expand (pull S m f) (part d U) (fun i => pull S m g _ (v i)) n x) := by
  rw [comparison_sum]
  have e : classes (cut z U) = fun i : U => pull S m g _ (v i) := funext fun i => hz i
  rw [e]
  rfl

lemma kunneth_of_global (hv : Frame (alg S m Y) d v)
    (hi : ∀ n U, Injective ((comparison f (cut z U)).atX.H n))
    (hs : ∀ n t, ∃ U x, (comparison f (cut z U)).atX.H n x = t) :
    GMod.Kunneth (cross (pull S m f) (pull S m g)) := by
  apply hv.kunneth_parts
  · intro U n x y e
    apply ((res S m X).Ob.putH_bijective (part d U) n).1
    apply hi
    rw [comparison_cut f g v z hz,comparison_cut f g v z hz,e]
  · intro n t
    obtain ⟨U,x,e⟩ := hs n (toPre S m f n t)
    obtain ⟨a,rfl⟩ := ((res S m X).Ob.putH_bijective (part d U) n).2 x
    exact ⟨U,a,(toPre_bijective S m f n).1 ((comparison_cut f g v z hz U n a).symm.trans e)⟩

end Residue

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
