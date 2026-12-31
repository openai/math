module

public import OAI.NumberTheory.Langlands.AG.Dormant.Unspool
public import OAI.NumberTheory.Langlands.AG.Dormant.Euler
import OAI.NumberTheory.Langlands.AG.Dormant.Effect

/-!
# Generation transfer

If a subspace eventually absorbs all admissible interval classes,
it will absorb any weak K class that eventually unravels. In particular,
with full forge, every class gets absorbed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant

variable {k : Type} [Field k]

abbrev Arrow.kPull {X Y : Room k} (u : Arrow Y X) := WK.pullG u.gd u.cap

variable {C : Clock k} {i j l : C.I}

lemma k_follow (u : Tick i j) (v : Tick j l) (x) :
    (u.follow v).kPull x = v.kPull (u.kPull x) := WK.pullG_trans ..

lemma k_refl (x) : (Tick.refl i).kPull x = x := WK.pullG_refl ..

lemma Tick.bill (u : Tick i j) (P) :
    u.kPull (bill _ P) = Dormant.bill _ (u.gen P) := WK.pullG_of ..

structure Dawn (C : Clock k) where
  light : ∀ i : C.I, Submodule ℚ i.room.K
  rises {i j : C.I} (u : Tick i j) {x} : x ∈ light i → u.kPull x ∈ light j

namespace Dawn
variable (D : Dawn C)

def reaches (i : C.I) (x : i.room.K) := Next i (fun j u => u.kPull x ∈ D.light j)

def early (i : C.I) : Submodule ℚ i.room.K where
  carrier := {x | ∀ j (u : Tick i j), D.reaches j (u.kPull x)}
  zero_mem' _ u := .now (by simp)
  smul_mem' q _ h j u :=
    (h j u).map fun l v e => by rw [map_smul,map_smul]; exact (D.light l).smul_mem _ e
  add_mem' {x y} h g j u := by
    obtain ⟨l,v,e⟩ := h j u
    obtain ⟨m,w,f⟩ := g _ (u.follow v)
    refine ⟨_,v.follow w,?_⟩
    dsimp only
    rw [k_follow,map_add,map_add,map_add,← k_follow _ _ y]
    exact (D.light _).add_mem (D.rises _ e) f

lemma soon {x} (h : x ∈ D.early i) : D.reaches i x := k_refl x ▸ h _ (.refl i)

structure Breaks : Prop where
  line (i : C.I) (h : i.room.Full) {L} (a : Seen i.atAge L) :
    WK.enlarge h (WK.LE L) ∈ D.early i
  slice (i : C.I) {s} (c : Cut i.atAge s) {L} (a : Seen i.atAge L) :
    WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s c.sub) ∈ D.early i

variable {D} [CladAPI k] [EulerAPI k]

lemma Breaks.flag (w : D.Breaks) {R : EQC i.room.gd → i.room.K}
    (t : Total i.room R) (r : Reads i.room R)
    {M x} (f : Flag i.atAge M x) : R M ∈ D.early i := by
  induction f with
  | band b =>
    cases b with
    | van h => rw [t.van h]; exact (D.early i).zero_mem
    | @line L h a e =>
      obtain ⟨P,g,d⟩ := EulerAPI.line i.room h L
      rw [← t.iso (i.room.tailor.line h _) e.symm, ← g.total t,r g.dress,d]
      exact w.line i h a
    | slice c a m =>
      obtain ⟨_,p,q⟩ := c.thin
      obtain ⟨P,g,d⟩ := EulerAPI.slice i.room _ _ c.sub p q m
      rw [← g.total t,r g.dress,d]
      exact w.slice i c a
  | pair e l v u b =>
    rw [t.ses l.clad (Flag.pair e l v).clad v.clad e]
    exact (D.early i).add_mem u b

lemma Breaks.woven (w : D.Breaks) {P}
    (p : Woven i.atAge P) : bill i.room P ∈ D.early i := by
  obtain ⟨R,t,r⟩ := EulerAPI.record i.room
  rw [← r p.dress,euler]
  refine finsum_induction (· ∈ D.early i) (D.early i).zero_mem
    (fun _ _ => (D.early i).add_mem) fun n => ?_
  obtain ⟨_,f⟩ := p n
  exact (D.early i).smul_mem _ (w.flag t r f)

lemma Breaks.bright (w : D.Breaks) (P : i.room.Gen)
    (p : ∀ j (u : Tick i j), Next j (fun l v => Woven l.atAge (v.gen (u.gen P)))) :
    bill i.room P ∈ D.early i := by
  intro j u
  obtain ⟨l,v,g⟩ := p j u
  obtain ⟨_,a,b⟩ := D.soon (w.woven g)
  exact ⟨_,v.follow a, by dsimp only; rw [k_follow,u.bill,v.bill]; exact b⟩


lemma Breaks.all [DressAPI k] [Forge C] (w : D.Breaks)
    (x : i.room.K) : D.reaches i x := by
  apply D.soon
  induction x using WK.inductionOn with
  | of P h => exact w.bright ⟨P,h⟩ fun _ _ => Forge.weave _
  | zero => exact (D.early i).zero_mem
  | add _ _ h g => exact (D.early i).add_mem h g
  | smul _ _ h => exact (D.early i).smul_mem _ h

end Dawn
end OAI.NumberTheory.Langlands.AG.Dormant
