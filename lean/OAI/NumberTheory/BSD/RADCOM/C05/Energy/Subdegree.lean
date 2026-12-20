module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow

/-!
# Restriction to a smaller domain
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L V W : Type*}

/-- Restricting the regular-cut domain, with exact degree equality
on the smaller domain. -/
structure Subdegree (d e : Deg L V) : Prop where
  reg {x : L} : d.Reg x → e.Reg x
  eq {x : L} : d.Reg x → d.deg x = e.deg x

variable {d e : Deg L V}

lemma Same.subdegree (h : d.Same e) : d.Subdegree e :=
  ⟨fun {_} => (h.iff _).mp, h.eq⟩

lemma subdegree_restrict (d : Deg L V) (p) : (d.restrict p).Subdegree d :=
  ⟨fun {_} hx => hx.1, fun _ => rfl⟩

namespace Subdegree

lemma trans {d' : Deg L V} (h : d.Subdegree e) (g : e.Subdegree d') :
    d.Subdegree d' :=
  ⟨fun {_} hx => g.reg (h.reg hx), fun {_} hx => (h.eq hx).trans (g.eq (h.reg hx))⟩

lemma antisymm (h : d.Subdegree e) (g : e.Subdegree d) : d.Same e :=
  ⟨fun _ => ⟨h.reg, g.reg⟩, h.eq⟩

lemma map (h : d.Subdegree e) (f : V → W) :
    (d.map f).Subdegree (e.map f) :=
  ⟨h.reg, fun {_} hx => congrArg f (h.eq hx)⟩

lemma plus [Add V] (h : d.Subdegree e) (f : L → V) :
    (d.plus f).Subdegree (e.plus f) :=
  ⟨h.reg, fun {_} hx => congrArg (· + _) (h.eq hx)⟩

variable [RankLat L]

lemma charge [Add V] [SMul ℝ V] (h : d.Subdegree e) (x : F L) (a : V) :
    (d.charge x a).Subdegree (e.charge x a) :=
  h.plus _

lemma charges [AddCommMonoid V] [SMul ℝ V] {ι : Type*} [Fintype ι]
    (h : d.Subdegree e) (x : ι → F L) (a : ι → V) :
    (d.charges x a).Subdegree (e.charges x a) :=
  h.plus _

lemma chainReg (h : d.Subdegree e) {c : FChain L} (r : d.ChainReg c) : e.ChainReg c :=
  ⟨fun i => h.reg (r.lo i), fun i => h.reg (r.hi i)⟩

lemma grade [AddCommGroup V] [Module ℝ V] (h : d.Subdegree e)
    {c : FChain L} (r : d.ChainReg c) :
    (d.grade c).Subdegree (e.grade c) where
  reg hx i := h.reg (hx i)
  eq hx := by
    rw [deg_grade, deg_grade]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) (h.eq (hx i)) (h.eq (r.lo i))

lemma finReg (h : d.Subdegree e) {x} (hx : d.FinReg x) : e.FinReg x :=
  ⟨hx.simple, fun t => h.reg (hx.mem t)⟩

variable {x : F L}

lemma adm [NormedAddCommGroup V] (h : d.Subdegree e) (ht : d.Reg ⊤)
    (hx : d.Adm x) : e.Adm x :=
  hx.transfer (fun _ => h.reg) (fun _ => h.eq) (h.eq ht)

lemma fd [NormedAddCommGroup V] [NormedSpace ℝ V] (h : d.Subdegree e)
    (ht : d.Reg ⊤) (hx : d.Adm x) : d.fd x = e.fd x :=
  hx.fd_congr (fun _ => h.eq) (h.eq ht)

lemma fd_fin [NormedAddCommGroup V] [NormedSpace ℝ V] (h : d.Subdegree e)
    (hx : d.FinReg x) : d.fd x = e.fd x :=
  hx.fd_congr (fun _ => h.eq)

variable {d e : Deg L ℝ}

lemma energy_le (h : d.Subdegree e) : d.energy ≤ e.energy :=
  energy_mono (fun _ => h.finReg) (fun _ hx => (h.fd_fin hx).le)

lemma small (h : d.Subdegree e) (he : e.Small) : d.Small :=
  ne_top_of_le_ne_top he h.energy_le

lemma obj (h : d.Subdegree e) (ht : d.Reg ⊤) (hx : d.Adm x) :
    d.obj x = e.obj x :=
  congrArg (· - _) (h.fd ht hx)

lemma energy_eq_of_opt (h : d.Subdegree e) (hd : d.EBase)
    (hx : d.Adm x) (ho : e.IsOpt x) : d.energy = e.energy := by
  refine le_antisymm h.energy_le ?_
  rw [ho.eq, ← h.obj hd.top hx]
  exact hd.obj_le_energy hx

lemma isOpt (h : d.Subdegree e) (hd : d.EBase)
    (hx : d.Adm x) (ho : e.IsOpt x) : d.IsOpt x :=
  ⟨hx, by rw [h.energy_eq_of_opt hd hx ho, h.obj hd.top hx, ho.eq]⟩

lemma of_isOpt (h : d.Subdegree e) (ht : d.Reg ⊤) (he : d.energy = e.energy)
    (ho : d.IsOpt x) : e.IsOpt x :=
  ⟨h.adm ht ho.adm, by rw [← he, ho.eq, h.obj ht ho.adm]⟩

lemma opt (h : d.Subdegree e) (hd : d.EBase) (he : e.EFin)
    (heq : d.energy = e.energy) : d.opt = e.opt := by
  have hfin : d.EFin := ⟨hd, h.small he.small⟩
  apply hfin.opt_eq_of_support
  · rw [he.size_opt]
    unfold sigma s
    rw [heq]
  · intro y hy
    rw [h.fd_fin hy]
    exact he.support (he.adm (h.finReg hy))

end Subdegree
end OAI.NumberTheory.BSD.RADCOM.Deg
