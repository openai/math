module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Bind

/-!
# Commutative square between ultrapower functors

A square sends `F.UPLink` to `G.UPLink`, compatibly with arrows.
Allows reindexing the ultrafilter via φ. In intended usage
the horizontal maps S, T are total.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

structure Square (φ : κ → ι)
    (F : (UP U C).Map D) (G : (UP V C').Map D')
    (S : ∀ i, (C (φ i)).Map (C' i)) (T : D.Map D') where
  tendsto : Filter.Tendsto φ V U
  bind (l : F.UPLink) : G.Bind (fun i => (S i).ob (l.src (φ i))) (T.ob l.tgt)
  natural {l m : F.UPLink} {f g} : l.Arr m f g →
    (bind l).link.Arr (bind m).link (fun i => (S i).arr (f (φ i))) (T.arr g)

namespace Square
variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}
variable (q : Square φ F G S T)

def send (l : F.UPLink) : G.UPLink := (q.bind l).link

@[simp] lemma src_send (l : F.UPLink) :
    (q.send l).src = fun i => (S i).ob (l.src (φ i)) := rfl
@[simp] lemma tgt_send (l : F.UPLink) :
    (q.send l).tgt = T.ob l.tgt := rfl

lemma arr {l m : F.UPLink} {f g} (h : l.Arr m f g) :
    (q.send l).Arr (q.send m) (fun i => (S i).arr (f (φ i))) (T.arr g) :=
  q.natural h

lemma ext {q q' : Square φ F G S T} (e : ∀ l, q.send l = q'.send l) : q = q' := by
  have h : q.bind = q'.bind := funext fun _ => Map.Bind.ext (e _)
  rcases q; rcases q'; cases h; rfl

end Square
end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
