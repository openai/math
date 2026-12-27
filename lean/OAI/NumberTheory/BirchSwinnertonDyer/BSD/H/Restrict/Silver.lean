module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Brass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Universal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Duo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Bouquet.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Exists

/-!
# Realizing the ambient body

From the universal model obtain an arithmetic realization of
the raw (secondary) body on any count-one register. At zoom one
this is the component realization, assembling the relevant
extras: matrix data, slope compatibility, cloning and bit
deck. We compute reduction gaps over a sector as a weighted sum
over all places above it at the current field.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
open P2 P2.H H2 SharedCat

variable {F : Level}

lemma split_sum {A : Arith.{0}} {d : Pole → Depth A}
    (hd : Mat.Data d F)
    {ι : Type} (p : ι → Pole) (hp : ∀ i, Mat.Effective F (p i))
    (s : Finset ι) :
    Mat.Effective F (∑ i ∈ s, p i) ∧
      d (∑ i ∈ s, p i) = ∑ i ∈ s, d (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨.zero, hd.zero⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(hp i).add ih.1, by rw [hd.add (hp i) ih.1, ih.2]⟩

variable {G : Rig}
section
open Bundles Opposite
variable {S : HSystem (places F) G}
    {A : Arith.{0}}
    (r : Realization S.toSystem S.h A)
    {X : G} (hw : wt X = 1)

include hw in
lemma rank :
    RoomLink (fun x : (Inds (S.gen.pt X))ᵒᵈ => r.Matches x.ofDual.val) where
  bot := r.matches_one X
  inf hx hy := hx.sup hy
  sup hx hy := hx.inf hy
  size_eq hx := by rw [hx.size_cut,size_dual]; simp [hw]

include r hw
lemma silver (qa : Qualities A)
    (cl : ∃ desk : Clone.Desk (Gauss.TensorCat.of A.G),
      desk.Covers (A.η.obj (r.F.obj (op X))) (fun U => ∃ y, r.Matches y U))
    {d : Pole → Depth A} (hd : Mat.Data d F)
    (place : ∀ (v : FPlace F) ⦃t : ℝ⦄, 0 ≤ t →
      d (t • (P2.Cell.place F (.finite v)).pole) = r.place v t) :
    Body.Acceptable (F := F) (S.ambient X) := by
  refine Body.Glass.acceptable {
    A := A
    depth := d
    qualities := qa
    field := hd
    T := r.F.obj (op X)
    cast := fun x => r.Matches x.val
    rank := rank r hw
    clone := by
      obtain ⟨desk,h⟩ := cl
      refine ⟨desk, h.sub ?_⟩
      rintro _ ⟨y,hy⟩
      exact ⟨_,hy⟩
    empty := r.matches_zero X
    rational := fun h => h.rational
    sells := ?_
    gap := ?_
  }
  · intro y c h
    rw [mul_one] at h
    change S.h y.val ≤ ↑c at h
    obtain ⟨U,hu⟩ := r.exists_matches y.isInd (h.trans_lt (WithTop.coe_lt_top _)).ne
    exact ⟨U,hu,by simpa [hw] using hu.price h⟩
  · intro k a b K U V hk ha hb s hs t ht
    have expand :
        d (t • s.pole) = ∑ v ∈ s.district F, r.place v t := by
      rw [hs.expand,Finset.smul_sum, (split_sum hd _ (fun _ => (Mat.Effective.place ..).smul ht) _).2]
      exact Finset.sum_congr rfl fun _ _ => place _ ht
    rw [expand, Depth.miss_sum (fun _ _ _ _ h => r.coprm h t t),
      Body.miss, mul_one, div_one]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine (r.dirDist_spec_sup ha hb hk v ht).trans ?_
    rw [hw,one_mul]
    rfl

end

public theorem acceptable_ambient
    {σ : Count.Scale} {U : Anchored (places F) G σ}
    (Q : Bouquet U)
    {o : Ornament (places F)}
    (warm : Approx.Warm o.theory)
    (onSys : o.On U.toHSystem)
    (mark : Sync.Markable Set.univ U.toSystem U.h)
    (dyadic : ∀ X, HasDyadic (Q.set none X))
    (X : H2.Label σ) :
    Body.Acceptable (F := F) (U.ambient (U.F.obj X)) := by
  obtain ⟨A,r,frame,desk,cl⟩ := Bundles.exists_realization U.toHSystem warm onSys.2
  obtain ⟨D⟩ := Q.nonempty_bitDeck dyadic r.toHorizontal
  obtain ⟨d,field,place⟩ := Mat.from_marks r mark
  have qa : Qualities A := ⟨frame, ⟨D⟩, D.exists_neutral⟩
  exact silver r (by simp [wt]) qa ⟨desk,cl _⟩ field place

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
