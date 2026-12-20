module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Trace
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Pays
public import OAI.NumberTheory.BSD.C12.Diag.Laws
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mask

/-!
# Certification

Concrete certificate matching a mask to a diagram. The (joint) sleeves
for each rotation are realized via Rows in the inner transport. Their
inclusions give inner generic maps, with two properties:
* in outer limit give the identity on the common fiber;
* present the diagrams' poses via one fixed bridge from mask ambient to
  pose ambient.

Show this is enough both to draw the expected forms and to transfer lifts
to diagram witnesses.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid.Setup

variable {G : PhaseGroup} {B D : Deck G} {z : B.Ext D}
variable {I : Type} {s : D.Screen I} {f : Facet}
variable (p : Setup z s.tr)
variable {a : I → B.A.N.Obj} {d : I → D.A.N.Obj} {y : s.B.G.Obj}
variable (K : Mask B a)
variable (g : ∀ i, z.F.Link (B.A.nb (a i)) (D.A.nb (d i)))
variable (h : s.tr.G.Link (fun i => D.A.nG.obj (d i)) y)
variable (r : s.Rep f y)
variable (α : ∀ i, D.A.nb (d i) ⟶ᵦ r.amb i)

/-- Certificate data at a single rotation, for the already rotated mask K. -/
structure Badge (w : f.Zs I G) where
  S : (_ : I) × ℕ → B.A.Bundle
  j : ∀ t, (S t).fiber ⟶ₒ B.A.nG.obj (a t.1)
  sleeve (t) : (K t.1 t.2).Sleeve (S t) (j t)
  l (i) : p.Q.G.Link (fun n => (S ⟨i,n⟩).fiber) (r.val i (w i)).fiber
  row : p.f.Row S (fun i => r.val i (w i)) l
  u (i) : (r.val i (w i)).fiber ⟶ₒ D.A.nG.obj (d i)
  inn (i) : (l i).relHom (p.row (g i).fiber) (fun n => j ⟨i,n⟩) (u i)
  out : (r.link w).fiber.relHom h u y.id
  bridge (i) :
    (r.pose i (w i)).π.fiber.comp ((α i).fiber.comp (u i)) = (r.pose i (w i)).ι.fiber

def Cert : Prop :=
  ∃ α, ∀ w : f.Zs I G, Nonempty (p.Badge (K.tr w.vv) g h r α w)

def Draw (F : s.B.Form y) : Prop :=
  Mid.Draw p.R (fun t => K t.1 t.2) (p.joint (fun i => (g i).fiber) h) F

namespace Badge
variable {p K g h r α} {w : f.Zs I G}
variable (b : p.Badge K g h r α w)

theorem joint_relHom :
    (b.row.link (r.link w)).fiber.relHom (p.joint (fun i => (g i).fiber) h) b.j y.id := by
  rw [b.row.link_fiber]
  exact p.f.G.relHom b.inn b.out

include b in
theorem draw : p.Draw K g h (r.form w) :=
  Mid.Draw.of_link b.sleeve (b.row.link (r.link w)) b.joint_relHom

variable (V : ∀ t : (_ : I) × ℕ, (B.A.nG.obj (a t.1)).Cut)
variable (X : ∀ i, (D.A.nG.obj (d i)).Cut)
variable (hle : ∀ t, V t ≤ (K t.1 t.2).cut)
variable (tr : ∀ i, (p.row (g i).fiber).relCut (fun n => V ⟨i,n⟩) (X i))
include hle tr

theorem part (i : I) :
    (b.l i).relCut (fun n => (b.j ⟨i,n⟩).comap (V ⟨i,n⟩))
      ((r.pose i (w i)).part ((α i).fiber.map (X i))) := by
  let Y := (b.l i).cut fun n => (b.j ⟨i,n⟩).comap (V ⟨i,n⟩)
  have m := (b.inn i).map ((b.l i).rel_cut fun n => (b.j ⟨i,n⟩).comap (V ⟨i,n⟩))
  have e : (b.u i).map Y = X i :=
    m.congr_eq (tr i) (fun n => (b.sleeve _).map_comap (hle _))
  change Y = (r.pose i (w i)).ι.fiber.comap ((r.pose i (w i)).π.fiber.map _)
  rw [← e, ← Hom.comp_map (α i).fiber, ← Hom.comp_map, b.bridge]
  exact (Hom.comap_map_of_injective (r.pose i (w i)).fiber.injective Y).symm

variable {U : y.Cut}
variable (rel : (p.joint (fun i => (g i).fiber) h).relCut V U)

include b rel

theorem relCut :
    (r.link w).fiber.relCut (fun i => (r.pose i (w i)).part ((α i).fiber.map (X i))) U := by
  apply (b.row.relCut_iff (U := fun t => (b.j t).comap (V t))
    (r.link w) (.of_forall (b.part V X hle tr))).mp
  exact (b.joint_relHom.comap rel).eq.trans (Hom.id_comap _)

set_option backward.isDefEq.respectTransparency false in
theorem recover
    (hg : ∀ t : (_ : I) × ℕ, (B.A.nb (a t.1)).Good (V t))
    (hU : (r.bundle w).Good U)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in (plusJ s.u).toFilter,
      (r.bundle w).price U - ε ≤ (K t.1 t.2).d (V t)) :
    (∀ᶠ i in s.u.toFilter,
      (r.val i (w i)).Good ((r.pose i (w i)).part ((α i).fiber.map (X i)))) ∧
    Tendsto (fun i => (r.val i (w i)).price ((r.pose i (w i)).part ((α i).fiber.map (X i))))
      s.u (𝓝 ((r.bundle w).price U)) :=
  (b.row.recover_outer_eventually (U := fun t => (b.j t).comap (V t))
    (r.link w) (.of_forall (b.part V X hle tr))
    (Mid.recover b.sleeve (b.row.link (r.link w)) b.joint_relHom hg hle rel hU hp)).2.2

end Badge

private def parts (X : ∀ i, f.Param G → (D.A.nG.obj (d i)).Cut) : r.Cuts :=
  fun i w => (r.pose i w).part ((α i).fiber.map (X i w))

variable {p K g h r}
variable [s.Rules f] {U : y.Cut} {b : I → ℝ}

set_option backward.isDefEq.respectTransparency false in
private theorem witness_of_parts (hv : r.Valid b)
    (X : ∀ i, f.Param G → (D.A.nG.obj (d i)).Cut)
    (hX : D.Sync s.rate f (fun i => D.A.nb (d i)) X)
    (hr : ∀ w, (r.link w).fiber.relCut (fun i => parts r α X i (w i)) U)
    (hU : (r.bundle 1).Good U)
    (hg : ∀ᶠ i in s.u.toFilter, (r.val i 1).Good (parts r α X i 1))
    (ht : Tendsto (fun i => (r.val i 1).price (parts r α X i 1)) s.u
      (𝓝 ((r.bundle 1).price U))) :
    r.Witness U := by
  classical
  let β (i) := if (r.val i 1).Good (parts r α X i 1) then α i else 0
  have eq : ∀ᶠ i in s.u.toFilter, ∀ w, parts r β X i w = parts r α X i w :=
    hg.mono fun i hi w => by unfold parts; unfold β; rw [ite_eq_left hi]
  have hr' : ∀ w, (r.link w).fiber.relCut (fun i => parts r β X i (w i)) U := by
    intro w
    refine Eq.trans ?_ (hr w).eq
    exact (s.tr.limit.rankCompat (r.link w).fiber).lim_congr (eq.mono fun i hi => hi (w i))
  refine ⟨parts r β X, hv.witnesses_of_one ((hX.map r.sync.base β).part r.sync) hr'
    ⟨?_, hr' 1, hU, ht.congr' (eq.mono fun i hi => congrArg (r.val i 1).price (hi 1).symm)⟩⟩
  intro i
  change (r.val i 1).Good (parts r β X i 1)
  simp only [parts, β]
  split
  · exact ‹_›
  · rw [AC.Bundle.Hom.zero_fiber, Hom.zero_map]
    change (r.val i 1).Good ((r.pose i 1).ι.fiber.comap ((r.pose i 1).π.fiber.map ⊥))
    rw [Hom.map_bot]
    rw [show (r.pose i 1).ι.fiber.comap ⊥ = ⊥ from
      Hom.ker_eq_bot.mpr (r.pose i 1).fiber.injective]
    exact (r.val i 1).good_bot

theorem Cert.witness (hrate : s.rate = BareRate.base s.u)
    (hc : p.Cert K g h r) (hv : r.Valid b) (hk : K.Good)
    {c : ∀ i, (a i).Cut} (hU : (r.bundle 1).Good U)
    (hr : h.relCut (fun i => (g i).fiber.cut (B.A.nG.cut (c i))) U)
    (L : K.Up s.u f c ((r.bundle 1).price U)) :
    r.Witness U := by
  obtain ⟨α, hα⟩ := hc
  let V (w : f.Zs I G) (t : (_ : I) × ℕ) :=
    B.tr (B.A.nb (a t.1)) (L.cut t.1 t.2) (w.vv t.1)
  let X i w := p.trace g L.cut i (f.label w)
  have le (w) (t) : V w t ≤ (K.tr w.vv t.1 t.2).cut := L.tr_le hk ..
  have tr (w) (i) : (p.row (g i).fiber).relCut (fun n => V w ⟨i,n⟩) (X i (w i)) := rfl
  have rel (w) : (p.joint (fun i => (g i).fiber) h).relCut (V w) U :=
    p.rotate_relCut g h _ _ L.code L.close hr w.vv
  have k := (hα 1).some.recover (V 1) _ (le 1) (tr 1) (rel 1)
    (fun t => ((L.code t.1 t.2).tr _).good) hU (fun ε hε => by
      simpa only [V, Facet.Zs.vv_one, hk.tr_one, Facet.Zs.one_apply, B.tr_one (L.code ..)]
        using L.lower ε hε)
  exact witness_of_parts α hv X
    (p.sync_trace g h _ _ L.code L.close hrate f L.ver L.hor)
    (fun w => (hα w).some.relCut (V w) _ (le w) (tr w) (rel w)) hU k.1 k.2

omit [s.Rules f] in
theorem Cert.draw (hc : p.Cert K g h r) (w : f.Zs I G) :
    p.Draw (K.tr w.vv) g h (r.form w) := by
  obtain ⟨_, hα⟩ := hc
  exact (hα w).some.draw

end OAI.NumberTheory.BSD.C10.Mid.Setup
