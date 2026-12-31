module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.AF.Covers
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Two quotient maps and their collision object

Helpers for P2 braid.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Mor

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C} {f : Mor X Y} {g : Mor X Z}

/-- Collision of two kernels: quotient by the sum. -/
@[expose] def clash (f : Mor X Y) (g : Mor X Z) := (f.ker ⊔ g.ker).quot

/-- When f epic, also the quotient of Y by f(ker g). -/
def Epic.clash_q (hf : f.Epic) (g : Mor X Z) :
    IsoA (f.clash g) (f.push g.ker).quot :=
  (f.ker ⊔ g.ker).proj_epic.iso (hf.seq (f.push g.ker).proj_epic) (by
    rw [Sb.ker_proj, ker_seq, Sb.ker_proj, pull_push, sup_comm])

private theorem pair_epic (f : Mor X Y) (hg : g.Epic) :
    (bip.inl ≫ₐ (bip.lift f g).range.proj).Epic := by
  intro a
  obtain ⟨p,rfl⟩ := (bip.lift f g).range.proj_epic a
  obtain ⟨x,hx⟩ := hg (bip.snd.act p)
  let q := p - bip.lift f g x
  have hq : bip.snd.act q = 0 := by simp [q, hx]
  refine ⟨bip.fst.act q, ?_⟩
  have h := bip.pair_eta q
  rw [hq, bip.pair, map_zero, add_zero] at h
  rw [seq_apply,h]
  dsimp only [q]
  rw [map_sub,sub_eq_self,Sb.proj_eq_zero]
  exact ⟨x,rfl⟩

private theorem pair_ker (f : Mor X Y) (g : Mor X Z) :
    (bip.inl ≫ₐ (bip.lift f g).range.proj).ker = f.push g.ker := by
  apply Sb.ext
  intro y
  rw [mem_ker, seq_apply, Sb.proj_eq_zero, mem_range, mem_push]
  have he : bip.pair y (0 : El Z) = bip.inl.act y := by simp [bip.pair]
  rw [← he]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,?_,?_⟩
    · simpa using congrArg (fun p => bip.snd.act p) h
    · simpa using congrArg (fun p => bip.fst.act p) h
  · rintro ⟨x,h,rfl⟩
    exact ⟨x, by simp [mem_ker.mp h]⟩

/-- When g epic, coker of pair computed in Y. -/
def Epic.pair_q (hg : g.Epic) (f : Mor X Y) :
    IsoA (bip.lift f g).range.quot (f.push g.ker).quot :=
  (pair_epic f hg).iso (f.push g.ker).proj_epic (by rw [Sb.ker_proj, pair_ker])

/-- When both epic, collision equals coker of pair. -/
def Epic.clash_pair (hf : f.Epic) (hg : g.Epic) :
    IsoA (f.clash g) (bip.lift f g).range.quot :=
  (hf.clash_q g).trans (hg.pair_q f).symm

end OAI.NumberTheory.Langlands.Mor

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {X Y Z : C} {x y z : D} {F : AF C D}

def RightExact.collisionIso (hF : F.RightExact) {i : Mor (F X) x} (hi : i.Epic)
    {P Q : Sb X} {p q : Sb x} (hp : i.pull p = F.sub P) (hq : i.pull q = F.sub Q) :
    IsoA (F (P ⊔ Q).quot) (p ⊔ q).quot :=
  (hF.quotComp_isIso (P ⊔ Q)).iso.symm.trans <|
    (F.sub (P ⊔ Q)).proj_epic.iso (hi.seq (p ⊔ q).proj_epic) (by
      rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, hi.pull_sup, hp, hq, hF.sub_sup])

variable {f : Mor X Y} {g : Mor X Z} {i : Mor (F X) x} {j : Mor (F Y) y}
    {k : Mor (F Z) z} {u : Mor x y} {v : Mor x z}

theorem Covers.pull_ker (h : F.Covers i j f u) (hF : F.LeftExact) :
    i.pull u.ker = F.sub f.ker := by
  rw [← Mor.ker_seq, ← h.eq, h.tgt.monic.ker_seq, hF.sub_ker]

def Covers.clash (h : F.Covers i j f u) (h' : F.Covers i k g v) (hF : F.Exact) :
    IsoA (F (f.clash g)) (u.clash v) :=
  hF.rightExact.collisionIso h.src.epic (h.pull_ker hF.leftExact) (h'.pull_ker hF.leftExact)

end OAI.NumberTheory.Langlands.AF
