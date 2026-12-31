module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout

/-! Base change of the incidence/cylinder operations. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Pack

open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF K C}
variable {D : Ac.{0}} [Abel D] [Measured D] {E : AF K D}
variable {J : Type} {q : Porthole E} {p : Porthole F} (s : Pack J q p)

theorem iso {X Y} (e : IsoA X Y) (a : J → Sb (E X)) :
    (F.map e.hom).push (s.sp a) =
      s.sp (fun j => (E.map e.hom).push (a j)) := by
  apply le_antisymm (s.sends _ (fun _ => le_rfl))
  have h (j : J) : (E.map e.inv).push ((E.map e.hom).push (a j)) ≤ a j := by
    rw [← Mor.seq_push,← E.map_seq,e.hom_inv,E.map_aid,Mor.aid_push]
  have g := (F.map e.hom).push_mono (s.sends _ h)
  rwa [← Mor.seq_push,← F.map_seq,e.inv_hom,F.map_aid,Mor.aid_push] at g

variable {L : Ac.{0}} [Tensor L] (G : TFun L K)

def pull : Pack J (q.pull G) (p.pull G) where
  sp a := s.sp a
  sends f := s.sends (G.map f)
  cyl Y a := by
    simp only [Porthole.pull_cyl]
    rw [s.cyl,s.iso]

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Pack

namespace OAI.NumberTheory.Langlands.Porthole
variable {K L N : Ac.{0}} [Tensor K] [Tensor L] [Tensor N]
variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF N C}

open scoped Ac

theorem pull_pull_cyl (p : Porthole F) (G : TFun L N) (H : TFun K L)
    {X : K} (Y : K) (a : Sb (F (G (H X)))) :
    (p.pull (H.seq G)).cyl Y a = ((p.pull G).pull H).cyl Y a := by
  simp only [pull_cyl]
  change (F.map ((G.mul (H X) (H Y)).hom ≫ₐ G.map (H.mul X Y).hom)).push (p.cyl _ a) = _
  rw [F.map_seq,Mor.seq_push]; rfl

end OAI.NumberTheory.Langlands.Porthole

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Pack

variable {K L N N' : Ac.{0}} [Tensor K] [Tensor L] [Tensor N] [Tensor N']
variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF N C} {p : Porthole F}
variable {D : Ac.{0}} [Abel D] [Measured D] {E : AF N' D} {q : Porthole E}
variable {J : Type} {G : TFun L N} {G' : TFun L N'}

def below (s : Pack J (q.pull G') (p.pull G)) (H : TFun K L) :
    Pack J (q.pull (H.seq G')) (p.pull (H.seq G)) where
  sp a := s.sp a
  sends f := s.sends _
  cyl Y a := by
    simp only [Porthole.pull_pull_cyl]
    exact (s.pull H).cyl Y a

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Pack
