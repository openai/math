module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Ultralimit of amplifiers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable {N : Ac.{0}} [Tensor N] {I : Type} {U : UFrame I}
  {P Q : I → WireSys N} {D E : WireSys N}
  (u : WireSys.UL U P D) (v : WireSys.UL U Q E)

def opUL : WireSys.UL U (fun i => (P i).op) D.op where
  cls {X} := @u.cls X.unop
  surj := u.surj
  tendsto_len {X} p := (u.tendsto_mass X.unop).sub (u.tendsto_rk p)
  cls_top := u.cls_bot
  cls_bot := u.cls_top
  cls_sup := u.cls_inf
  cls_inf := u.cls_sup
  cls_map f := u.cls_pre f.unop
  cls_pre f := u.cls_map f.unop
  cls_cyl Y := u.cls_cyl Y.unop

def frontUL (L : N) (hp : ∀ i, (P i).mass L = 1) (hd : D.mass L = 1) :
    WireSys.UL U (fun i => (P i).spectate L (hp i)) (D.spectate L hd) where
  cls {X} := @u.cls (L ⊗ₒ X)
  surj := u.surj
  tendsto_len := u.tendsto_len
  cls_top := u.cls_top
  cls_bot := u.cls_bot
  cls_sup := u.cls_sup
  cls_inf := u.cls_inf
  cls_map f := u.cls_map ((tLeft L).map f)
  cls_pre f := u.cls_pre ((tLeft L).map f)
  cls_cyl Y X p := by
    change u.cls (fun i => (P i).map (tAssoc L X Y).hom ((P i).ten.cyl Y (p i))) = _
    rw [u.cls_map, u.cls_cyl]
    rfl

variable {S : Store.{0}} {B : ChartBook S} {M : PackOn B N}
  (A : ∀ i, (P i).Amplifier M (Q i))
variable {X : N}

include u A in
theorem relay_small : M.Small D.mass :=
  fun c => tendsto_nhds_unique (u.tendsto_mass (M.bat c))
    (tendsto_const_nhds.congr fun i => ((A i).small c).symm)

def relayHide (c : B.Chart) : (D.spectate (M.bat c) (relay_small u A c)).Emb E :=
  (frontUL u _ (fun i => (A i).small c) _).mapEmb v (fun i => (A i).hide c)

theorem relayHide_cls (c : B.Chart) (p : ∀ i, (P i).pred (M.bat c ⊗ₒ X)) :
    relayHide u v A c (u.cls p) = v.cls (fun i => (A i).hide c (p i)) :=
  (frontUL u _ (fun i => (A i).small c) (relay_small u A c)).mapEmb_cls v
    (fun i => (A i).hide c) p

def relay : D.Amplifier M E where
  small := relay_small u A
  base := u.mapEmb v (fun i => (A i).base)
  hide := relayHide u v A
  hide_install {a b c} h _ p := by
    obtain ⟨p, rfl⟩ := u.surj p
    rw [PackOn.install, ← u.cls_lcyl, ← u.cls_map, relayHide_cls, relayHide_cls]
    exact congrArg _ (funext fun i => (A i).hide_install h (p i))
  hide_lcyl c _ p := by
    obtain ⟨p, rfl⟩ := u.surj p
    rw [← u.cls_lcyl, relayHide_cls, u.mapEmb_cls]
    exact congrArg _ (funext fun i => (A i).hide_lcyl c (p i))

theorem relay_base (p : ∀ i, (P i).pred X) :
    (relay u v A).base (u.cls p) = v.cls (fun i => (A i).base (p i)) :=
  u.mapEmb_cls v _ _

theorem relay_close (c : B.Chart) (p : ∀ i, (P i).pred (M.bat c ⊗ₒ X)) :
    (relay u v A).close c (u.cls p) = v.cls (fun i => (A i).close c (p i)) :=
  relayHide_cls u v A c p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
