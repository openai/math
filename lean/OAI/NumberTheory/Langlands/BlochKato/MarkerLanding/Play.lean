module

public import OAI.NumberTheory.Langlands.MarkerLaws
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Register gates inserted into hub
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerLanding

open Mark ArithmeticIntersections Packet Port

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
  (m : MarkerLanding r M)
  {A B : Lab finiteKit}

@[expose] def play (p : Place A) (f : A.Gate A) : IsoA M.hub.inB M.hub.inB :=
  (m.land p).insertIso (M.m.bundleT.iso (r.bGate f))

private theorem play_through (p : Place A) (q : Place B) (k : BPort (r.bundle A) (r.bundle B))
    (hk : (k.map M.m.bundleT).trans (m.land q) = m.land p)
    (f : A.Gate A) (g : B.Gate B) (hf : k.insertIso (r.bGate f) = r.bGate g) :
    m.play p f = m.play q g := by
  rw [play, play, ← hk, insertIso_trans, insertIso_map, hf]

theorem play_relabel (p : Place A) (f : A.Gate A) (u : A.Gate B) :
    m.play p f = m.play (p.relabel u) (u.symm.trans (f.trans u)) := by
  apply m.play_through _ _ _ (m.land_relabel p u)
  rw [insertIso_ofIso, r.bGate_trans, r.bGate_trans, r.bGate_symm]

theorem play_times (p : Place A) (f : A.Gate A) (q : Place B) (d) :
    m.play p f = m.play (p.times q d) (f.prod (.refl B)) := by
  apply m.play_through _ _ _ (m.land_left p q d)
  rw [Regs.bLeft, insertIso_trans, insertIso_ofIso, insertIso_inl, ← r.bGate_refl B,
    ← r.bGate_prod, ← IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.refl_trans]

theorem play_refl (p : Place A) : m.play p (.refl A) = .refl _ := by
  rw [play, r.bGate_refl]
  have h : M.m.bundleT.iso (IsoA.refl (r.bundle A).inB) = .refl _ :=
    IsoA.ext (M.m.bundleT.map_aid _)
  rw [h]
  exact insertIso_id (m.land p)

theorem play_trans (p : Place A) (f g : A.Gate A) :
    m.play p (f.trans g) = (m.play p f).trans (m.play p g) := by
  rw [play, play, play, ← insertIso_seq, r.bGate_trans]
  exact congrArg _ (IsoA.ext (M.m.bundleT.map_seq (r.bGate f).hom (r.bGate g).hom))

private theorem trans_insertIso {C : Ac} [Tensor C] {X Y : C} (p : Port X Y) (u : IsoA X X) :
    p.trans (.ofIso (p.insertIso u)) = (ofIso u).trans p := by
  induction p with | mk Z e =>
  rw [trans_mk_ofIso, trans_ofIso_mk]
  exact congrArg _ (IsoA.ext (hom_insert_mk Z e u.hom))

theorem land_play (p q : Place A) (f : A.Gate A) (h : q.relabel f = p) :
    (m.land p).trans (.ofIso (m.play p f)) = m.land q := by
  subst p
  erw [play, trans_insertIso, ← map_ofIso, m.land_relabel]

theorem play_map {p q : Place A} {u : IsoA M.hub.inB M.hub.inB}
    (h : (m.land p).trans (.ofIso u) = m.land q) (f : A.Gate A) :
    (m.play p f).trans u = u.trans (m.play q f) := by
  rw [play, play, ← h, insertIso_trans, insertIso_ofIso,
    ← IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.refl_trans]


variable {s : Set Wire}

private theorem play_same (p : Place A) (f : A.Gate A) (q : Place B) (g : B.Gate B)
    (hw : p.wires = q.wires) (h : p.gate f.toEquiv = q.gate g.toEquiv) :
    m.play p f = m.play q g := by
  obtain ⟨u,rfl⟩ := p.exists_relabel q hw
  suffices u.symm.trans (f.trans u) = g by rw [m.play_relabel p f u, this]
  apply Lab.Gate.ext
  intro y
  obtain ⟨x,rfl⟩ := (p.relabel u).surj y
  rw [← Lab.Gate.toEquiv_apply g, ← Place.read_gate, ← h]
  simp

private theorem complement (hs : IsReg s) (p : Place A) (hp : p.wires ⊆ s) :
    ∃ (B : Lab finiteKit) (q : Place B) (d : Disjoint p.wires q.wires), q.wires = s \ p.wires ∧ (p.times q d).wires = s := by
  obtain ⟨B,q,hq⟩ := (hs.subset (t := s \ p.wires) Set.sdiff_subset).exists_place
  refine ⟨B,q,by rw [hq]; exact Set.disjoint_sdiff_right, hq, ?_⟩
  rw [Place.wires_times,hq,Set.union_sdiff_self, Set.union_eq_right.mpr hp]

private theorem play_extend (p : Place A) (f : A.Gate A) (hs : IsReg s) (hp : p.wires ⊆ s) :
    ∃ (B : Lab finiteKit) (q : Place B) (g : B.Gate B),
      q.wires = s ∧ p.gate f.toEquiv = q.gate g.toEquiv ∧ m.play p f = m.play q g := by
  obtain ⟨B,q,d,-,hq⟩ := complement hs p hp
  refine ⟨_,_,_, hq, ?_, m.play_times p f q d⟩
  have h := p.moves_gate f.toEquiv
  refine Place.eq_gate _ _ (h.mono (by rwa [hq])) (fun x => Prod.ext (p.read_gate _ x) ?_)
  exact q.eq_iff.mpr ((h.off x).mono (Set.subset_compl_iff_disjoint_right.mpr d.symm))

theorem play_unique (p : Place A) (f : A.Gate A) (q : Place B) (g : B.Gate B)
    (h : p.gate f.toEquiv = q.gate g.toEquiv) :
    m.play p f = m.play q g := by
  have hs := p.isReg.union q.isReg
  obtain ⟨_,_,_,hw,he,hp⟩ := m.play_extend p f hs Set.subset_union_left
  obtain ⟨_,_,_,hw',he',hq⟩ := m.play_extend q g hs Set.subset_union_right
  rw [hp,hq]
  exact m.play_same _ _ _ _ (hw.trans hw'.symm) (he.symm.trans (h.trans he'))

private theorem exists_unify (c : Circuit) :
    ∃ u, ∀ {A : Lab finiteKit} (p : Place A) (f : A.Gate A), p.gate f.toEquiv = c → u = m.play p f :=
  let ⟨_,p,f,hf⟩ := c.exists_gateLab
  ⟨m.play p f, fun q g hg => m.play_unique p f q g (hf.trans hg.symm)⟩

private def unify (c : Circuit) : IsoA M.hub.inB M.hub.inB :=
  (m.exists_unify c).choose

private theorem unify_gate (p : Place A) (f : A.Gate A) :
    m.unify (p.gate f.toEquiv) = m.play p f :=
  (m.exists_unify _).choose_spec p f rfl

private theorem land_unify_same (p q : Place A) (hw : p.wires = q.wires)
    {c : Circuit} (hc : Moves p.wires c) (h : ∀ x, q (c x) = p x) :
    (m.land p).trans (.ofIso (m.unify c)) = m.land q := by
  obtain ⟨f,hf⟩ := q.exists_relabel p hw.symm
  have e : c = p.gate f.toEquiv := by
    refine p.eq_gate _ hc (fun x => ?_)
    conv_lhs => rw [← hf, Place.relabel_apply, h]
    rfl
  rw [e,m.unify_gate,m.land_play p q f hf]

private theorem land_unify {p q : Place A} {c} (h : p.Sends q c) :
    (m.land p).trans (.ofIso (m.unify c)) = m.land q := by
  obtain ⟨s,hs,hc,hp,hq⟩ : ∃ s, IsReg s ∧ Moves s c ∧ p.wires ⊆ s ∧ q.wires ⊆ s :=
    let ⟨_,ht,hc⟩ := c.exists_reg
    ⟨_, ht.union (p.isReg.union q.isReg), hc.mono Set.subset_union_left,
      Set.subset_union_left.trans Set.subset_union_right,
      Set.subset_union_right.trans Set.subset_union_right⟩
  obtain ⟨B,p',d,hp',hw⟩ := complement hs p hp
  obtain ⟨C,q',d',hq',hw'⟩ := complement hs q hq
  obtain ⟨e,he⟩ := h.exists_complement hc p' q' hp' hq'
  rw [← m.land_left p p' d, ← m.land_left q (q'.trans e.symm) d', trans_assoc]
  congr 1
  refine m.land_unify_same _ _ (hw.trans hw'.symm) (by rwa [hw]) ?_
  intro x
  exact Prod.ext (h.read x) ((congrArg _ (he x)).trans (e.symm_apply_apply _))

theorem exists_gate : ∃ g : MarkerGate r M, g.toMarkerLanding = m := by
  refine ⟨{
    toMarkerLanding := m
    gate := m.unify
    gate_place := m.unify_gate
    gate_one := ?_
    gate_mul := ?_
    gate_conj := ?_
    gate_sends := m.land_unify
  }, rfl⟩
  · obtain ⟨A,p,-⟩ := IsReg.empty.exists_place
    have e : p.gate (Lab.Gate.refl A).toEquiv = 1 := map_one p.gate
    rw [← e,m.unify_gate,m.play_refl]
  · intro c d
    obtain ⟨s,hs,hc⟩ := c.exists_reg
    obtain ⟨t,ht,hd⟩ := d.exists_reg
    obtain ⟨A,p,hp⟩ := (hs.union ht).exists_place
    obtain ⟨f,rfl⟩ := p.exists_gateLab (hc.mono (by rw [hp]; exact Set.subset_union_left))
    obtain ⟨g,rfl⟩ := p.exists_gateLab (hd.mono (by rw [hp]; exact Set.subset_union_right))
    have e : p.gate (g.trans f).toEquiv = _ := map_mul p.gate f.toEquiv g.toEquiv
    rw [← e,m.unify_gate,m.unify_gate,m.unify_gate,m.play_trans]
  · intro g u h c d e
    have : d = g • c := Circuit.ext (fun x => by rw [Circuit.smul_apply, e, smul_inv_smul])
    obtain ⟨A,p,f,rfl⟩ := c.exists_gateLab
    rw [this, Place.smul_gate, m.unify_gate,m.unify_gate]
    exact m.play_map (m.land_smul p h) f

end OAI.NumberTheory.Langlands.BlochKato.MarkerLanding
