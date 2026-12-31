module

public import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.NumberTheory.Langlands.RankHomLimit
public import OAI.NumberTheory.Langlands.BlochKato.Square.Book

/-!
# Constant external cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {S : Space}
variable {I J : Ivl S} {x y a e : Cut S}

abbrev chip (S : Space) : Ivl S := Cut.unit.ivl

def tint (I : Ivl S) (e : Cut S) := (chip S).cyl I e

theorem tint_has (he : (chip S).Has e) (I : Ivl S) : I.Has (tint I e) :=
  by simpa [tint,chip] using he.cyl I

theorem tint_spec (he : (chip S).Has e) (I : Ivl S) :
    tint I e = I.hi.tensor e ⊔ I.lo := by
  rw [tint,Ivl.cyl_eq' he,sup_comm]; simp [chip]

theorem tint_corect (he : (chip S).Has e) (hx : I.Has x) :
    I.corect (chip S) x e = x ⊔ tint I e := by rw [Ivl.corect_eq hx he,Ivl.cyl_unit hx];rfl

@[simp] theorem tint_smul (g : Sym) (I : Ivl S) (e : Cut S) :
    g • tint I e = tint (g • I) (g • e) := by simp [tint,chip]; rfl


theorem chip_bare : (chip S).Bare := Cut.bare_unit

theorem chip_apart {α : Type} [MulAction Sym α] {z : α} (d : Apart e z) : Apart (chip S,e) z :=
  (d.supported_right.unitK.ivlI.prod d.symm).symm

theorem image_tint (he : (chip S).Has e) (ha : a.Hom I J) (h : a.ran = J.hi)
    (di : Apart e I) (dj : Apart e J) (da : Apart e a) :
    a.image (tint I e) = tint J e := by
  have m := chip_apart di
  have u := ha.image_rect I.has_hi he chip_bare m (chip_apart dj) (chip_apart da) m.hiK
  rw [ha.rel.image_hi,h,Ivl.rect_hi_left,Ivl.rect_hi_left,ha.rel.wk_unit] at u
  exact u

theorem mix_tint (he : (chip S).Has e) (hx : I.Has x) (hy : J.Has y) (b : I.Bare)
    (di : Apart e (I,x)) (dj : Apart e (J,y)) (d : Apart (I,x) (J,y)) :
    I.corect J (x ⊔ tint I e) y = I.corect J x y ⊔ tint (I ⊗ᵥ J) e := by
  rw [Ivl.corect_comm,Ivl.corect_comm I J,Ivl.tensor_comm]
  have h := Ivl.corect_assoc hy hx he b chip_bare d.symm (chip_apart dj).symm (chip_apart di).symm
  rw [tint_corect he (hy.corect hx),tint_corect he hx,Ivl.tensor_unit] at h
  exact h.symm

theorem inf_tint (he : (chip S).Has e) (hx : I.Has x) (hy : I.Has y) (d : Apart e (I,x,y)) :
    x ⊓ (y ⊔ tint I e) ≤ (x ⊓ y) ⊔ tint I e := by
  have h := Ivl.cyl_inf_corect hx hy he chip_bare (chip_apart d)
  rw [Ivl.cyl_unit hx,Ivl.cyl_unit (hx.inf hy),tint_corect he hy] at h
  rw [h,tint, ← Ivl.rect_hi_left]
  exact sup_le_sup_left (Ivl.rect_mono _ _ hx.2 le_rfl) _

abbrev Pigment (S : Space) := (S.pred Mat.one)ᵒᵈ

def pebble (u : Pigment S) : Cut S := Cut.place (.single 0) (OrderDual.ofDual u)

def token (u : Pigment S) : Cut S := user.act (pebble u)

theorem pebble_has (u : Pigment S) : (chip S).Has (pebble u) :=
  ⟨bot_le,Cut.place_le_place.mpr le_top⟩

@[simp] theorem pebble_smul (g : Sym) (u : Pigment S) : pebble (g • u) = g • pebble u := by
  simp [pebble]

theorem pigment_supported (u : Pigment S) : Supported u := by
  refine (pebble u).supported.imp ?_
  rintro s ⟨l,i⟩
  refine ⟨l,fun g j => ?_⟩
  have h := i g j
  rw [← pebble_smul] at h
  exact Cut.place_inj.mp h

theorem token_has (u : Pigment S) : (chip S).Has (token u) := by
  obtain ⟨g,h,-⟩ := user.exists_act_eq_pair (pebble u).supported (pebble u).supported
  rw [token,h, ← pebble_smul]
  apply pebble_has

@[simp] theorem token_gap (u v : Pigment S) : (token v).gap (token u) = gap u v := by
  obtain ⟨g,h,k⟩ := user.exists_act_eq_pair (pebble u).supported (pebble v).supported
  rw [token,token,k,h,Cut.gap_smul,pebble,pebble,Cut.gap_def,
    ← Cut.place_inf,Cut.rk_place,Cut.rk_place]
  exact (gap_toDual (OrderDual.ofDual u) (OrderDual.ofDual v)).symm


theorem token_support {s : Set Wire} {u : Pigment S} (l : Local s) (i : Supports s u) :
    Supports (user '' s) (token u) :=
  user.supports_act l (fun g h => by rw [← pebble_smul,i g h])

@[simp] theorem token_pkt (g : Sym) (u : Pigment S) :
    pkt.mapSym g • token u = token u := by
  obtain ⟨s,l,i⟩ := pigment_supported u
  refine token_support l i _ ?_
  rintro _ ⟨w,-,rfl⟩
  apply pkt_perm_user

theorem token_smul (g : Sym) (u : Pigment S) : token (g • u) = user.mapSym g • token u := by
  rw [token,pebble_smul,user.act_smul _ (pebble u).supported]
  rfl

theorem token_apart {α : Type} [MulAction Sym α] {z : α} (u : Pigment S)
    (i : Inside z) : Apart (token u) z :=
  (i.apart_user (pebble u).supported).symm

@[simp] theorem token_bot : token (⊥ : Pigment S) = (chip S).hi := by
  obtain ⟨g,h,-⟩ := user.exists_act_eq_pair (pebble (⊥ : Pigment S)).supported (Cut.unit (S:=S)).supported
  rw [token,h]
  exact Cut.smul_unit g

@[simp] theorem token_top : token (⊤ : Pigment S) = (chip S).lo := by
  obtain ⟨g,h,-⟩ := user.exists_act_eq_pair (pebble (⊤ : Pigment S)).supported (Cut.unit (S:=S)).supported
  rw [token,h]
  simp [pebble,chip]

theorem chip_cost (u : Pigment S) : (chip S).rk - (chip S).size (token u) = rk u := by
  have h := token_gap u ⊥
  rw [token_bot,Cut.gap_of_ge (token_has u).2] at h
  have z : rk (⊥ : Pigment S) = 0 := by
    rw [show (⊥ : Pigment S) = OrderDual.toDual ⊤ from rfl,rk_toDual,Ranked.dualOffset_eq,S.rk_bot,zero_add,sub_self]
  simpa [Ivl.rk,Ivl.size,gap,z] using h

@[simp] theorem tint_bot (I : Ivl S) : tint I (token ⊥) = I.hi := by rw [token_bot,tint,Ivl.cyl_hi,Ivl.unit_tensor]

@[simp] theorem tint_top (I : Ivl S) : tint I (token ⊤) = I.lo := by rw [token_top,tint,Ivl.cyl_lo,Ivl.unit_tensor]

theorem tint_cost (u : Pigment S) (hx : I.Has x) (d : Apart (token u) (I,x)) :
    I.rk - I.size (x ⊔ tint I (token u)) = rk u * (I.rk - I.size x) := by
  have h := Ivl.size_corect hx (token_has u) chip_bare (chip_apart d)
  rwa [tint_corect (token_has u) hx,Ivl.tensor_unit,chip_cost,mul_comm] at h


set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [Bench A]

variable (A) in
def wash (u : Pigment S) : Fronds A := fun _ => {
  eval := fun {P} _ _ => tint (P.box A) (token u)
  has := fun _ _ => tint_has (token_has _) _
  pkt_eq := fun _ _ g => by rw [tint_smul,token_pkt,Post.smul_box _ bs]
  twin := fun i _ j _ _ h k => image_tint (token_has u) h.hom h.epic.ran
    (token_apart _ i.box) (token_apart _ j.box) (token_apart _ k)
}

@[simp] theorem ev_wash (u : Pigment S) (i : Inside P) :
    ev (wash A u) i = tint (P.box A) (token u) := rfl

theorem wash_gap (u v : Pigment S) (w) : gap (wash A u w) (wash A v w) = gap u v * vol w := by
  obtain ⟨P,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  rw [← gap_ev _ _ i,ev_wash,ev_wash,tint,tint]
  have d := token_apart v (i.box (A:=A))
  rw [Ivl.gap_cyl' (token_has _) (token_has _) chip_bare (chip_apart d).symm.fst d.symm
    (token_apart _ i.box).symm,token_gap,P.rk_box bs]

theorem wash_smul (g : Sym) (u : Pigment S) : wash A (g • u) = g • wash A u := by
  refine fronds_ext fun {P} i => ?_
  rw [ev_smul,ev_wash,ev_wash,token_smul,tint_smul,i.box.user_fixed]

theorem token_ev_apart {u : Pigment S} {x : Fronds A} (d : Apart x u) (i : Inside P) :
    Apart (token u) (ev x i) := by
  obtain ⟨s,l,p⟩ := i
  obtain ⟨t,r,lt,lr,a,b,d⟩ := d
  exact ⟨_,_,lr.image _, (l.image _).union (lt.image _),
    token_support lr b, ev_support l lt p a _,
    Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr (by
      rintro _ ⟨v,-,rfl⟩ ⟨w,-,h⟩; exact pkt_user _ _ h),
      Set.disjoint_image_of_injective user.injective d.symm⟩⟩


theorem wash_cost (x : Fronds A) (u : Pigment S) (d : Apart x u) (w) :
    rk ((x ⊓ wash A u) w) = rk u * rk (x w) := by
  obtain ⟨P,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  have m (z : Fronds A) : rk (z P.w) = (P.box A).rk - (P.box A).size (ev z i) := by
    rw [Leaf.rk_eq _ i rfl]
    simp [Ivl.rk,Ivl.size,ev]
  rw [m,m,ev_inf,ev_wash]
  exact tint_cost u (ev_has ..) ((token_apart _ i.box).prod (token_ev_apart d i))


@[simp] theorem wash_bot : wash A ⊥ = ⊥ := fronds_ext fun _ => by rw [ev_wash,tint_bot,ev_bot]

@[simp] theorem wash_top : wash A ⊤ = ⊤ := fronds_ext fun _ => by rw [ev_wash,tint_top,ev_top]

theorem wash_mono : Monotone (wash A) := fun _ _ h _ =>
  gap_eq_zero.mp (by rw [wash_gap,gap_eq_zero.mpr h,zero_mul])

private theorem wash_inf (u v : Pigment S) (w) :
    wash A (u ⊓ v) w = wash A u w ⊓ wash A v w := by
  have l := wash_mono (A:=A) (inf_le_left (a:=u) (b:=v)) w
  have h := wash_gap (A:=A) u (u ⊓ v) w
  rw [gap,inf_of_le_right l,show gap u (u ⊓ v) = gap u v by rw [gap, ← inf_assoc,inf_idem];rfl,
    ← wash_gap (A:=A),gap,sub_right_inj] at h
  exact eq_of_le_of_rk_ge (le_inf l (wash_mono inf_le_right w)) h.ge

private theorem wash_sup (u v : Pigment S) (w) :
    wash A (u ⊔ v) w = wash A u w ⊔ wash A v w := by
  have l := wash_mono (A:=A) (le_sup_right (a:=u) (b:=v)) w
  have h := wash_gap (A:=A) (u ⊔ v) v w
  rw [gap_eq,sup_of_le_left l,show gap (u ⊔ v) v = gap u v by rw [gap_eq,gap_eq u,sup_assoc,sup_idem],
    ← wash_gap (A:=A),gap_eq,sub_left_inj] at h
  exact (eq_of_le_of_rk_ge (sup_le (wash_mono le_sup_left w) l) h.le).symm

variable (A)

private def washLeaf (w) : RankHom (Pigment S) (Leaf A w) where
  toFun u := wash A u w
  map_bot' := congrFun wash_bot w
  map_top' := congrFun wash_top w
  map_inf' u v := wash_inf u v w
  map_sup' u v := wash_sup u v w
  scale := vol w
  scale_nonneg := vol_nonneg _
  rk_apply' u := by
    have h := wash_gap (A:=A) u ⊥ w
    rw [wash_bot,Pi.bot_apply,gap,gap,inf_bot_eq,inf_bot_eq,CutOK.rk_bot,CutOK.rk_bot,
      sub_zero,sub_zero,mul_comm] at h
    exact h

def washHom : CompleteLatticeHom (Pigment S) (Fronds A) where
  toFun := wash A
  map_sSup' s := funext fun w => by
    rw [sSup_image,sSup_eq_iSup]
    simp only [iSup_apply]
    change washLeaf A w _ = _
    simp_rw [(washLeaf A w).map_iSup]
    rfl
  map_sInf' s := funext fun w => by
    rw [sInf_image,sInf_eq_iInf]
    simp only [iInf_apply]
    change washLeaf A w _ = _
    simp_rw [(washLeaf A w).map_iInf]
    rfl

theorem wash_inj : Function.Injective (wash A) := by
  let w : Width := fun _ => 1
  have h : 0 < vol w := by simp [vol,w]
  exact fun _ _ e => (washLeaf A w).injective h (congrFun e w)

end OAI.NumberTheory.Langlands.BlochKato.Square
