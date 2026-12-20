module

public import OAI.NumberTheory.EllipticRank.Inv.API.Spine

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Ctx.Reindex

variable {c d e f : Ctx α}

/-- The symbol with its slot attached. -/
def cell (c : Ctx α) (i : c.I) (x : c.Ω) : Sigma α := ⟨_,c.sym i x⟩

theorem cast_iff {s t : W} (h : s = t) (x : α s) (y : α t) :
    cast (congrArg α h) x = y ↔ (⟨s,x⟩ : Sigma α) = ⟨t,y⟩ := by
  subst t; simp

theorem cell_eq (r : Reindex c d) (i : c.I) (x : c.Ω) :
    cell c i x = cell d (r.a i) (r.b x) :=
  (cast_iff (r.ha i) _ _).mp (r.hb i x)

/-- Build reindexing; use sigma equality instead of casts. -/
def ofCell (a : c.I ≃ d.I) (b : c.Ω ≃ d.Ω)
    (ha : ∀ i, c.slot i = d.slot (a i))
    (hb : ∀ i x, cell c i x = cell d (a i) (b x)) :
    Reindex c d :=
  ⟨a,b,ha,fun i x => (cast_iff (ha i) _ _).mpr (hb i x)⟩

def refl (c : Ctx α) : Reindex c c :=
  ⟨.refl _,.refl _,fun _ => rfl,fun _ _ => rfl⟩

def trans (r : Reindex c d) (s : Reindex d e) : Reindex c e :=
  ofCell (r.a.trans s.a) (r.b.trans s.b)
    (fun i => (r.ha i).trans (s.ha _))
    (fun i x => (r.cell_eq i x).trans (s.cell_eq ..))

def symm (r : Reindex c d) : Reindex d c :=
  ofCell r.a.symm r.b.symm
    (fun i => by rw [r.ha,r.a.apply_symm_apply])
    (fun i x => by rw [r.cell_eq,r.a.apply_symm_apply,r.b.apply_symm_apply])

def prod (r : Reindex c d) (s : Reindex e f) : Reindex (c.prod e) (d.prod f) :=
  ofCell (Equiv.sumCongr r.a s.a) (Equiv.prodCongr r.b s.b)
    (by rintro (i|j); exact r.ha i; exact s.ha j)
    (by rintro (i|j) x; exact r.cell_eq i x.1; exact s.cell_eq j x.2)

def pi [Fintype ι] {c d : ι → Ctx α} (r : ∀ j, Reindex (c j) (d j)) :
    Reindex (Ctx.pi c) (Ctx.pi d) :=
  ofCell (Equiv.sigmaCongrRight fun j => (r j).a) (Equiv.piCongrRight fun j => (r j).b)
    (fun i => (r i.1).ha i.2)
    (fun i x => (r i.1).cell_eq i.2 (x i.1))

def map (ρ : Rename α β) (r : Reindex c d) :
    Reindex (ρ.ctx c) (ρ.ctx d) :=
  ofCell r.a r.b
    (fun i => congrArg ρ.slot (r.ha i))
    (fun i x => congrArg
      (fun z : Sigma α => (⟨_,ρ.alphabet z.1 z.2⟩ : Sigma β))
      (r.cell_eq i x))

theorem bag (r : Reindex c d) : c.toSlotList.bag = d.toSlotList.bag :=
  (SlotList.bag_eq_iff ..).mpr ⟨r.a,r.ha⟩

end Ctx.Reindex
end OAI.NumberTheory.EllipticRank.Gems
