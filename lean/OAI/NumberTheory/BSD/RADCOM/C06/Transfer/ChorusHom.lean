module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Chorus
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Box

/-!
# Maps of systems and binary sums

For convenience we require cut transport everywhere (even at invalid
arguments). We will only apply to our own maps, made from identities and
coproduct operations.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed

open Sheet Arr

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {q r s : PacketRF W P E}
  {f g : HMat ℕ → (W.R P).Arr}

structure Arrow (q r : PacketRF W P E) (f : HMat ℕ → (W.R P).Arr) : Prop where
  on (A) : f A :ₒ q.X A ⟶ r.X A
  wall {p A} : Allowed p → Width A →
    f (A + p.wt) ⊚ q.d p A = r.d p A ⊚ f A
  cut (A B w v t b) :
    ((W.gv P (.slot B w)).arr (f A)).map (q.cut A B w v t b) ≤ r.cut A B w v t b

namespace Arrow

theorem id (h : WallTyped q) : Arrow q q (fun A => (q.X A).id) where
  on _ := ⟨rfl,rfl⟩
  wall hp hA := by rw [id_comp (h hp hA).tgt, comp_id (h hp hA).src]
  cut _ _ _ _ _ _ := by rw [Map.arr_idT, Ob.map_id]; exact inf_le_left

theorem thenDo (hf : Arrow q r f) (hg : Arrow r s g) :
    Arrow q s (fun A => g A ⊚ f A) where
  on A := (hg.on A).comp (hf.on A)
  wall hp hA := by rw [comp_assoc, hf.wall hp hA, ← comp_assoc, hg.wall hp hA, comp_assoc]
  cut A B w v t b := by
    rw [Map.arr_compT _ ((hf.on A).tgt.trans (hg.on A).src.symm), map_comp]
    exact (map_mono _ (hf.cut A B w v t b)).trans (hg.cut A B w v t b)

theorem preRen (hf : Arrow q r f) {i : ℕ → ℕ} (hi : Function.Injective i) :
    Arrow (q.preRen i) (r.preRen i) (fun A => f (A.ren i)) where
  on _ := hf.on _
  wall hp hA := by
    have e := hf.wall (hp.ren hi) (hA.ren i)
    rw [Wall.wt_ren, ← HMat.ren_add] at e
    exact e
  cut _ _ _ _ _ _ := hf.cut ..

theorem inl (hq : WallTyped q) (hr : WallTyped r) :
    Arrow q (q.plus r) (fun A => (q.X A).inl (r.X A)) where
  on _ := ⟨rfl,rfl⟩
  wall hp hA := by
    have e := plus_inl (hq hp hA).src (hr hp hA).src
    rw [(hq hp hA).tgt, (hr hp hA).tgt] at e
    exact e.symm
  cut _ _ _ _ _ _ := by rw [Map.arr_inlT]; exact le_sup_left

theorem inr (hq : WallTyped q) (hr : WallTyped r) :
    Arrow r (q.plus r) (fun A => (q.X A).inr (r.X A)) where
  on _ := ⟨rfl,rfl⟩
  wall hp hA := by
    have e := plus_inr (hq hp hA).src (hr hp hA).src
    rw [(hq hp hA).tgt, (hr hp hA).tgt] at e
    exact e.symm
  cut _ _ _ _ _ _ := by rw [Map.arr_inrT]; exact le_sup_right

theorem copair (hf : Arrow q s f) (hg : Arrow r s g)
    (hq : WallTyped q) (hr : WallTyped r) :
    Arrow (q.plus r) s (fun A => (f A).copair (g A)) where
  on A := (hf.on A).copair (hg.on A)
  wall := by
    intro p A hp hA
    change (f _).copair (g _) ⊚ (q.d p A ⊞ r.d p A) = _
    rw [comp_copair _ ((hf.on A).tgt.trans (hg.on A).tgt.symm),
      copair_plus ((hq hp hA).tgt.trans (hf.on _).src.symm)
        ((hr hp hA).tgt.trans (hg.on _).src.symm),
      hf.wall hp hA, hg.wall hp hA]
  cut A B w v t b := by
    let F := W.gv P (.slot B w)
    have x := F.arr_on (hf.on A)
    have y := F.arr_on (hg.on A)
    rw [Map.arr_copairT _ ((hf.on A).tgt.trans (hg.on A).tgt.symm)]
    exact (map_copair_box x.src y.src (x.tgt.trans y.tgt.symm)
      (q.cut A B w v t b) (r.cut A B w v t b)).trans_le
      (sup_le (hf.cut ..) (hg.cut ..))

end Arrow
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
