module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif
public import OAI.NumberTheory.Langlands.Cloud.Sim.EmbSim

/-!
# Fraction property yields universality for voices
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif

open scoped Ac

variable {D B : Cloud} {σ : SpoolData D.N} {S : Store}
variable {M : Motif σ S}
variable (v : M.Voice D (TFun.id D.N))

namespace Voice

open CategoryTheory.Langlands

def Complete : Prop := Shoes.Clears
  (fun {X Y} (f : D.W.Mat X Y) => ∃ w : M.Word X Y, v.play w = f)

theorem playMap {X Y} (f : Mor X Y) : v.play (M.map f) = D.W.wire.map f :=
  v.map _

theorem playWr {X Y} (f : M.Word X Y) (Z) :
    v.play (M.wr f Z) = D.R.active.wr (v.play f) Z := by
  rw [v.wr]
  change D.W.wire.map (aid _) ≫ₐ _ ≫ₐ D.W.wire.map (aid _) = _
  rw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  rfl

variable {v} {F : TFun D.N B.N}
variable (h : v.Complete) (w : M.Voice B F)

def Complete.sim (h : v.Complete) (w : M.Voice B F) : D.Sim B F where
  Val {X Y} f g := ∃ t : M.Word X Y, v.play t = f ∧ w.play t = g
  one X := ⟨M.map (aid X), by rw [playMap,AF.map_aid], by rw [map,AF.map_aid,AF.map_aid]⟩
  seq := by
    rintro _ _ _ _ _ _ _ ⟨t,rfl,rfl⟩ ⟨u,rfl,rfl⟩
    exact ⟨_,v.seq t u,w.seq t u⟩
  add := by
    rintro _ _ _ _ _ _ ⟨t,rfl,rfl⟩ ⟨u,rfl,rfl⟩
    exact ⟨_,v.add t u,w.add t u⟩
  neg := by
    rintro X _ _ _ ⟨t,rfl,rfl⟩
    refine ⟨M.seq (M.map (-aid X)) t, ?_, ?_⟩ <;>
      rw [seq,map,AF.map_neg,AF.map_aid,AF.map_neg,AF.map_aid,Mor.neg_seq,Mor.aid_seq]
  scale := by
    rintro _ _ _ _ ⟨t,rfl,rfl⟩ d
    simpa only [mul_one] using (w.cost t d).trans (v.cost t d).symm
  clears f := by
    obtain ⟨_,e,⟨t,rfl⟩,u,k⟩ := h f
    exact ⟨_,_,_,e,⟨t,rfl,rfl⟩,u,k,rfl⟩
  wire f := ⟨_,v.playMap f,w.map f⟩
  wr := by
    rintro _ _ _ _ ⟨t,rfl,rfl⟩ Z
    refine ⟨_,⟨_,v.playWr t Z,rfl⟩,?_⟩
    rw [wr, ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

/-- Embedding from a complete voice into any voice. -/
@[instance_reducible]
def Complete.toEmb (h : v.Complete) (w : M.Voice B F) : D.Emb B :=
  (h.sim w).emb

theorem Complete.mat {X Y} (t : M.Word X Y) :
    (h.toEmb w).mat (v.play t) = w.play t :=
  (h.sim w).mat ⟨t,rfl,rfl⟩

theorem Complete.move {m a b} (hv : v.Move m a) (hw : w.Move m b) :
    (h.toEmb w).Move a b := by
  apply (h.sim w).move
  rintro _ _ _ _ ⟨t,rfl,rfl⟩
  exact ⟨_,hv t,hw t⟩

theorem Complete.square {G : TFun D.N B.N} (z : M.Voice B G)
    (a : ∀ X, B.W.Mat (F X) (G X))
    (sq : ∀ {X Y} (t : M.Word X Y), w.play t ≫ₐ a Y = a X ≫ₐ z.play t)
    {X Y} (f : D.W.Mat X Y) :
    (h.toEmb w).mat f ≫ₐ a Y = a X ≫ₐ (h.toEmb z).mat f := by
  refine Shoes.square h (h.sim w).toSim.shoes (h.sim z).toSim.shoes a ?_ f
  rintro U V _ ⟨t,rfl⟩
  change (h.toEmb w).mat _ ≫ₐ _ = _ ≫ₐ (h.toEmb z).mat _
  rw [h.mat, h.mat, sq]

end Voice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Motif
