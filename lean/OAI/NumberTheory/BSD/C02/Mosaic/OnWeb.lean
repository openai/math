module

public import OAI.NumberTheory.BSD.C02.Mosaic.Projection
public import OAI.NumberTheory.BSD.C02.Mosaic.Wire
public import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Measures and tensor from rows on a web

In both instantiations (generic cuts and local capped points), the
rows are scores on the corresponding register. The volume is the
score length scaled to total units. The row tensor product is the web
product with slot fusion in the local case and its rectangular variant
in the generic case.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open HeckeWeil.AR Atom Shape Wire
variable {F : Frame} [Copies F]

abbrev reg (I : Slots) (a : Atom F) := arr I a.reg

namespace Wire
/-- The two operations. -/
inductive Style | score | rectangle

variable {W : Web F} [Lat W] {A B : F} {I J : Slots}

def mult : Style → W (arr I A) → W (arr J B) → W (arr (I.prod J) (A ▣ B))
  | .score => ten
  | .rectangle => rect

def neutral : Style → W (arr (.of Unit) F.unit)
  | .score => 0
  | .rectangle => anchor 1

end Wire

namespace Tiles

structure OnWeb (T : Tiles F) [T.Mixing] (W : Web F) [Lat W] [Blocks W]
    (style : Style) where
  score {a I} : T.row a I → W (reg I a)
  inj {a I} : Function.Injective (@score a I)
  cap {a I} (p : T.row a I) : Capped (score p)
  inf {a I} (p q : T.row a I) : score (p ⊓ q) = score p ⊓ score q
  sup {a I} (p q : T.row a I) : score (p ⊔ q) = score p ⊔ score q
  perm {a} {I J : Slots} (e : I ≃ J) (p : T.row a I) :
    score ((T.row a).perm e p) = perm e _ ▷ᵍ score p
  block {a} {K I : Slots} (p : K → T.row a I) :
    score ((T.row a).block p) = Win.block K I (fun k => score (p k))
  ctrl {a b} {I : Slots} (u : I → Move a b) (p : T.row a I) :
    score (T.ctrl u p) = F.ctrl I (fun i => (u i).g) ▷ᵍ score p
  mix {a} {I : Slots} (g : I.GLQ) (p : T.row a I) :
    score (Mixing.mix g p) = mix I g (score p)
  op {a b I J} : T.row a I → T.row b J → T.row (a.mul b) (I.prod J)
  score_op {a b I J} (p : T.row a I) (q : T.row b J) :
    score (op p q) = mult style (score p) (score q)
  one : T.row (Atom.unit F) (.of Unit)
  score_one : score one = neutral style
  upper {a I} : style = .rectangle → ∀ p : T.row a I, score p ≤ anchor 1

namespace OnWeb
variable {T : Tiles F} [T.Mixing] {W : Web F} [Lat W] [Blocks W]
    {style : Style} (S : T.OnWeb W style)
    {a b c : Atom F} {I J K : Slots}

theorem le_iff (p q : T.row a I) : S.score p ≤ S.score q ↔ p ≤ q := by
  rw [← inf_eq_left, ← S.inf,S.inj.eq_iff,inf_eq_left]

def weight (p : T.row a I) := (array I a).mass * len (S.score p)

omit [Copies F] in
theorem mass_prod (K I : Slots) (a : Atom F) :
    (array (K.prod I) a).mass = (array I a).mass * Fintype.card K := by
  rw [mass_array,mass_array]
  erw [Fintype.card_prod]
  rw [Nat.cast_mul,mul_assoc,mul_comm (a:=(_ : ℝ))]

theorem weight_block (p : K → T.row a I) :
    S.weight ((T.row a).block p) = ∑ k, S.weight (p k) := by
  simp only [weight,S.block,mass_prod,Win.block,len_act,len_stack,mul_assoc]
  rw [← Finset.card_univ, Finset.card_mul_expect, Finset.mul_sum]

def measure : T.Measure ℝ where
  rowVal a :=
    { val := fun _ => S.weight
      perm := fun e p => by
        unfold weight
        rw [S.perm,len_act,mass_array,mass_array,Fintype.card_congr e]
      block := S.weight_block }
  ctrl u p := by
    change S.weight _ = _
    rw [weight,S.ctrl,len_act]
    change _ = S.weight p
    rw [weight,mass_array,mass_array,(u Classical.ofNonempty).wt]

@[implicit_reducible]
def volume : T.Volume where
  vol := S.measure
  mono := by
    intro a I p q h
    exact mul_lt_mul_of_pos_left (lt_of_not_ge (fun k =>
      h.ne (S.inj ((S.cap p).tight.eq_of_len (S.cap q).tight ((S.le_iff ..).mpr h.le) k))))
      (mass_pos _)
  valuation p q := by
    change S.weight _ + S.weight _ = S.weight _ + S.weight _
    simp only [weight,S.inf,S.sup, ← mul_add,len_val]

theorem mixVol : letI := S.volume; T.MixVol := by
  let := S.volume
  constructor
  · intro _ _ g p
    change S.weight _ = S.weight _
    rw [weight,weight,S.mix,len_mix]

theorem reindex {e : Inc (array I a) (array J b)} (he : e.Onto)
    (d : I ≃ J) (hd : ∀ i, e.idx i = d i) (p : T.row a I) :
    S.score (T.reindex he p) = index d (fun i => (e.mv i).g) ▷ᵍ S.score p := by
  rw [Tiles.reindex,S.perm,S.ctrl,index,Web.act_seq]
  rw [show (Equiv.ofBijective e.idx ⟨e.idx.injective,he⟩ : I ≃ J) = d from Equiv.ext hd]

theorem op_perm (p : T.row a I) (q : T.row b J) (e : I ≃ K) :
    S.op ((T.row a).perm e p) q =
    (T.row (a.mul b)).perm (e.prodCongr (Equiv.refl _)) (S.op p q) := by
  apply S.inj
  rw [S.score_op,S.perm,S.perm,S.score_op]
  cases style
  · exact ten_perm ..
  · exact rect_perm ..

theorem op_block (p : K → T.row a I) (q : T.row b J) :
    S.op ((T.row a).block p) q =
    (T.row (a.mul b)).perm (Equiv.prodAssoc _ _ _).symm
      ((T.row (a.mul b)).block (fun k => S.op (p k) q)) := by
  apply S.inj
  simp only [S.perm,S.block,S.score_op]
  cases style
  · exact ten_block ..
  · exact rect_block ..

theorem op_ctrl (p : T.row a I) (q : T.row b J) (u : I → Move a c) :
    S.op (T.ctrl u p) q = T.ctrl (I:=I.prod J) (fun i => (u i.1).par (.refl b)) (S.op p q) := by
  apply S.inj
  rw [S.ctrl,S.score_op,S.ctrl,S.score_op]
  cases style
  · exact ten_ctrl ..
  · exact rect_ctrl ..

theorem op_braid (p : T.row a I) (q : T.row b J) :
    T.reindex (.braid (array I a) (array J b)) (S.op p q) = S.op q p := by
  apply S.inj
  rw [S.reindex _ (Equiv.prodComm _ _) (fun _ => rfl),S.score_op,S.score_op]
  cases style
  · exact ten_swap (S.score p) (S.score q)
  · exact rect_swap (S.score p) (S.score q)

theorem op_assoc (p : T.row a I) (q : T.row b J) (r : T.row c K) :
    T.reindex (.assoc (array I a) (array J b) (array K c)) (S.op (S.op p q) r)
      = S.op p (S.op q r) := by
  apply S.inj
  rw [S.reindex _ (Equiv.prodAssoc _ _ _) (fun _ => rfl),
    S.score_op,S.score_op,S.score_op,S.score_op]
  cases style
  · exact ten_assoc (S.score p) (S.score q) (S.score r)
  · exact rect_assoc (S.score p) (S.score q) (S.score r)

theorem op_unit (p : T.row a I) :
    T.reindex (.rightUnit (array I a)) (S.op p S.one) = p := by
  apply S.inj
  rw [S.reindex _ (Equiv.prodPUnit _) (fun _ => rfl),S.score_op,S.score_one]
  cases style
  · exact ten_unit _
  · exact rect_unit _ (S.upper rfl p)

@[implicit_reducible]
def tensor : T.Tensor where
  op := S.op
  star := S.one
  perm := S.op_perm
  block := S.op_block
  ctrl := S.op_ctrl
  braid := S.op_braid
  assoc := S.op_assoc
  unit := S.op_unit

theorem op_mix [Windows W] (g : I.GLQ) (p : T.row a I) (q : T.row b J) :
    S.op (Mixing.mix g p) q = Mixing.mix (Win.outer I J g) (S.op p q) := by
  apply S.inj
  rw [S.mix,S.score_op,S.mix,S.score_op]
  cases style
  · exact ten_mix ..
  · exact rect_mix ..

theorem mixTensor [Windows W] : letI := S.tensor; T.MixTensor := by
  let := S.tensor
  exact ⟨fun _ _ _ => (S.op_mix ..).symm⟩

end Tiles.OnWeb
end BSD.C02.Mosaic
