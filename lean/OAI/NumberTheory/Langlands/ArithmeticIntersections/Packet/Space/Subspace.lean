module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.NomTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.NomMetric

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-- Closed equivariant predicate subsystem. -/
structure Subspace (S : Space) extends RawPP.Closed S.toRawPP where
  closed (a) : IsClosed {p : S.pred a | mem p}
  smul (g : Sym) {a} {p : S.pred a} : mem p → mem (g • p)

namespace Subspace

variable {S : Space} (A : S.Subspace)

def mobile : MobilePP ℝ where
  toRankPP := A.rankPP
  len_one := by exact S.len_one
  rename g := A.lift ((S.rename g).comp A.incl) fun p => A.smul g p.property
  rename_one p := by exact A.incl_injective (S.rename_one (A.incl p))
  rename_mul g h _ p := by exact A.incl_injective (S.rename_mul g h (A.incl p))
  len_rename g _ p := by exact S.len_rename g (A.incl p)

def embMobile : A.mobile.NomEmb S where
  toHom := A.incl
  len_app _ := rfl
  app_smul _ _ _ := rfl

theorem complete : A.mobile.Complete := by
  constructor
  intro a
  apply A.embMobile.isometry.isUniformInducing.completeSpace
  have e : Set.range (A.embMobile.app (X := a)) = {p | A.mem p} :=
    Set.ext fun _ => ⟨fun ⟨q, h⟩ => h ▸ q.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [e]
  exact (A.closed a).isComplete


def space : Space where
  toMobilePP := A.mobile
  exists_local := by exact A.embMobile.hasLocal S.exists_local
  len_rect := by exact A.embMobile.hasRectLen S.len_rect
  complete := A.complete

def emb : A.space.NomEmb S := A.embMobile

variable {a : Mat}

theorem emb_mem (p : A.space.pred a) : A.mem (A.emb p) := p.property

def ofMem (p : S.pred a) (hp : A.mem p) : A.space.pred a := ⟨p,hp⟩

@[simp] theorem emb_ofMem (p : S.pred a) (hp : A.mem p) : A.emb (A.ofMem p hp) = p := rfl

theorem exists_emb (p : S.pred a) : (∃ q, A.emb q = p) ↔ A.mem p :=
  ⟨fun ⟨_, h⟩ => h ▸ A.emb_mem _, fun hp => ⟨_, A.emb_ofMem p hp⟩⟩

end Subspace
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
