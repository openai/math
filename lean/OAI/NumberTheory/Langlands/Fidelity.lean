module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour
import OAI.NumberTheory.Langlands.BatchStorage

/-!
# Tour license

The support-freeness needed for lens issuance can be tested at any pair of
disjoint banks: transfer of support-free cuts to both suffices. Here it is
convenient to use all banks. `License` records this variation on `Permit`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open scoped Ac

open Filter
namespace Spine.Wind

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (h : s.Wind v t w) (U : UFrame I)

def Fidelity : Prop :=
  ∀ d, (∀ᶠ i in U.f, (y i).B.S.Bank (d i)) → h.Guards U ⊥ d

variable {h U}

theorem Loyal.fidelity (g : h.Loyal U) : h.Fidelity U := by
  intro d _ X p hp
  obtain ⟨q, hq, hs⟩ := g X p hp
  refine ⟨q, hq, ?_⟩
  filter_upwards [hs] with _ hi
  exact hi.mono bot_le

end Spine.Wind

namespace Tour

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) (U : UFrame I)

structure License : Prop where
  valid : g.wind.Valid U
  fidelity : g.wind.Fidelity U
  seeds : g.wind.Seeds U
  works : g.reel.Works U
  reads {a b} : g.Admits U a b → g.wind.Reads a b
  signs {a b} : g.Admits U a b → g.wind.Signs a b

variable {g U}

theorem Permit.license (p : g.Permit U) : g.License U :=
  ⟨p.valid, p.loyal.fidelity, p.seeds, p.works, p.reads, p.signs⟩

end Tour
end OAI.NumberTheory.Langlands.LatticeModifications.Costume

namespace OAI.NumberTheory.Langlands
open Filter

lemma Porthole.shuntTag {A C : Ac.{0}} [Tensor A] [Abel C] [Measured C]
    {F : AF A C} (p : Porthole F) {S : Store} (c : p.ten.Controller S)
    {X} (x y : Sb (F X)) {r t b : S.Region}
    (hx : c.Supports r x) (hy : c.Supports t y) (d : Disjoint r t) (hb : S.Bank b) :
    ∃ z, c.Supports b z ∧ dist (p.tag x) (p.tag z) = dist (p.tag x) (p.tag y) := by
  obtain ⟨q,hq,hs⟩ := (c.storage X).exists_tiny x
  have hs' := hs.inf hx
  obtain ⟨m,a,-,h⟩ := hb.fresh (hq.mono (inf_le_left (b := r)))
  let E : p.sys.Emb p.sys :=
    { toHom := c.run m
      app_cyl := c.compat m
      rk_app := fun _ => congrArg (· / p.W) (c.sb_run _ _) }
  have i : E (p.tag x) = p.tag x := (hs' a).trans (c.one x)
  have le : t ≤ (q ⊓ r)ᶜ := (d.symm.mono_right inf_le_right).le_compl_right
  exact ⟨_, (hy.move m).mono ((S.act_mono m le).trans h),
    ((congrArg (dist · _) i.symm).trans (E.dist_app (p.tag x) (p.tag y)))⟩

namespace LatticeModifications.Costume.Spine.Wind
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (h : s.Wind v t w) (U : UFrame I)

variable {h U}

lemma Valid.fidelity (hv : h.Valid U) {r t}
    (ga : h.Guards U ⊥ r) (gb : h.Guards U ⊥ t)
    (d : ∀ᶠ i in U.f, Disjoint (r i) (t i)) : h.Fidelity U := by
  intro b hb X p hp
  obtain ⟨x,hx,hxr⟩ := ga X p hp
  obtain ⟨z,hz,hzt⟩ := gb X p hp
  have a : ∀ᶠ i in U.f, ∃ y', ((y i).a.ctrl (w i)).Supports (b i) y' ∧
      dist ((h.sees i).tag (x i)) ((h.sees i).tag y') =
      dist ((h.sees i).tag (x i)) ((h.sees i).tag (z i)) := by
    filter_upwards [hxr,hzt,d,hb] with i e f g u
    exact ((y i).a.port (w i)).shuntTag _ _ _ e f g u
  obtain ⟨q,hq⟩ := eventually_iff_exists_mem.mp a
  choose! y' hy using hq.2
  refine ⟨y', hv.close hx ((hv.same hx hz).congr' ?_), ?_⟩
  · exact Filter.mem_of_superset hq.1 (fun _ hi => (hy _ hi).2.symm)
  · exact Filter.mem_of_superset hq.1 (fun _ hi => (hy _ hi).1)

end LatticeModifications.Costume.Spine.Wind
end OAI.NumberTheory.Langlands
