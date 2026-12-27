module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.MeromorphicMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES

/-!
# Construction of the positive port

The exposure sequence uses plus signs in both entries. We use the
binary-SES packaging (independent of choice of direct sum).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.SharedCat.BinarySES
variable {C : Type*} [Category* C] [Abelian C]
    {A B X Y : C}
    {f : X ⟶ A} {g : X ⟶ B} {u : A ⟶ Y} {v : B ⟶ Y}
    (h : BinarySES f g u v)

include h

lemma port_balance : f ≫ u + g ≫ v = 0 :=
  ((BinSum.std A B).lift_desc ..).symm.trans (h _).zero

lemma port_ext {Z} {a b : Y ⟶ Z} (l : u ≫ a = u ≫ b) (r : v ≫ a = v ≫ b) : a = b := by
  let p := BinSum.std A B
  have := (h p).epi
  rw [← cancel_epi (p.desc u v),p.desc_comp,p.desc_comp,l,r]

lemma port_desc {Z} (a : A ⟶ Z) (b : B ⟶ Z) (e : f ≫ a + g ≫ b = 0) :
    ∃ m, u ≫ m = a ∧ v ≫ m = b := by
  let p := BinSum.std A B
  refine ⟨(h p).desc (p.desc a b) (by rw [p.lift_desc,e]),?_,?_⟩
  · rw [← p.inl_desc_assoc u v,(h p).g_desc,p.inl_desc]
  · rw [← p.inr_desc_assoc u v,(h p).g_desc,p.inr_desc]


variable {A' B' X' Y' : C} {f' : X' ⟶ A'} {g' : X' ⟶ B'} {u' : A' ⟶ Y'} {v' : B' ⟶ Y'}
  (h' : BinarySES f' g' u' v') (x : X ⟶ X') (a : A ⟶ A') (b : B ⟶ B')

include h'

lemma port_map (l : f ≫ a = x ≫ f') (r : g ≫ b = x ≫ g') :
    ∃ m, u ≫ m = a ≫ u' ∧ v ≫ m = b ≫ v' := by
  apply h.port_desc
  rw [← assoc,l,assoc,← assoc g,r,assoc, ← Preadditive.comp_add,h'.port_balance,comp_zero]

lemma port_iso [IsIso x] [IsIso a] [IsIso b]
    (l : f ≫ a = x ≫ f') (r : g ≫ b = x ≫ g')
    {m : Y ⟶ Y'} (w : u ≫ m = a ≫ u') (t : v ≫ m = b ≫ v') :
    IsIso m := by
  obtain ⟨n,s,p⟩ := h'.port_map h (inv x) (inv a) (inv b)
    (by rw [← cancel_epi x,← assoc,← l];simp)
    (by rw [← cancel_epi x,← assoc,← r];simp)
  refine ⟨n,h.port_ext ?_ ?_,h'.port_ext ?_ ?_⟩
  · rw [← assoc,w,assoc,s];simp
  · rw [← assoc,t,assoc,p];simp
  · rw [← assoc,s,assoc,w];simp
  · rw [← assoc,p,assoc,t];simp

end BSD.SharedCat.BinarySES


namespace BSD.P4.Rect
open SharedCat Category
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} [fl : Flooring p] {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}

namespace Valid
variable (x)

def lr := BinSum.std x.L.diagram x.R
def pon := x.lr.lift x.GL x.GR

instance : Mono x.pon := by
  have : Mono x.GL := NatTrans.mono_of_mono_app _
  exact mono_of_mono_fac (x.lr.lift_fst x.GL x.GR)

def vImpl := cokernel x.pon

def lImpl : x.L.diagram ⟶ x.vImpl := x.lr.inl ≫ cokernel.π x.pon
def rImpl : x.R ⟶ x.vImpl := x.lr.inr ≫ cokernel.π x.pon

lemma vImpl_ses : BinarySES x.GL x.GR x.lImpl x.rImpl := by
  apply BinarySES.of x.lr
  erw [lImpl,rImpl,x.lr.desc_inl_inr]
  exact IsSES.cokernel x.pon

end Valid

namespace Between
variable (f : Between x y)

lemma exists_vImpl :
    ∃ m : x.vImpl ⋙ f.t.pip ⟶ y.vImpl,
      Functor.whiskerRight x.lImpl f.t.pip ≫ m = f.LMap ≫ y.lImpl ∧
      Functor.whiskerRight x.rImpl f.t.pip ≫ m = f.RMap ≫ y.rImpl := by
  have h : BinarySES
      (Functor.whiskerRight x.GL f.t.pip) (Functor.whiskerRight x.GR f.t.pip)
      (Functor.whiskerRight x.lImpl f.t.pip) (Functor.whiskerRight x.rImpl f.t.pip) :=
    .of_app fun i ↦ (x.vImpl_ses.map ((evaluation _ _).obj i)).map f.t.pip
  exact h.port_map y.vImpl_ses f.GMap f.LMap f.RMap
    (by ext i : 2; exact (f.GMap_GL i).symm)
    (by ext i : 2; exact (f.GMap_GR i).symm)

def vImpl : x.vImpl ⋙ f.t.pip ⟶ y.vImpl := f.exists_vImpl.choose

end Between
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
