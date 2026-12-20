module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Cert

/-!
# Producing certificates

Blank and both pure cases.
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

theorem cert_blank (f) {X : s.B.Bundle} (l : s.tr.Link (fun i => D.A.nb (d i)) X) :
    p.Cert (Mask.blank B a) g l.fiber (s.plain f l (fun _ => D.A.nb_neutral _)) := by
  refine ⟨fun i => (D.A.nb (d i)).id, fun w => ?_⟩
  rw [Mask.tr_blank]
  exact ⟨{
    S t := B.A.nb (a t.1)
    j t := (B.A.nG.obj (a t.1)).id
    sleeve _ := .blank _
    l i := p.row (g i).fiber
    row := p.f.row_of_outer (X := fun t => B.A.nb (a t.1)) (fun i => p.rowB (g i)) l.ui
    u i := (D.A.nG.obj (d i)).id
    inn i := (p.row (g i).fiber).rel_id
    out := l.fiber.rel_id
    bridge _ := rfl }⟩

variable {K}

theorem cert_hor [AC.Transport.Flatten.RowAPI]
    (lt : K.Light s.u) (hp : K.Pure .hor) :
    ∃ (r : s.Rep .hor y), ∃ b, p.Cert K g h r ∧ r.Valid b := by
  choose S j hz using fun t : (_ : I) × ℕ => Mold.Sleeve.exists_of_good (lt.good t.1 t.2)
  choose l hl using fun i => exists_generic (S := fun n => S ⟨i,n⟩)
    (p.row (g i).fiber) (hp.hor rfl i) (fun n => hz ⟨i,n⟩)
  obtain ⟨F, row⟩ := p.f.exists_row
    (ui (p.joint (fun i => (g i).fiber) h) lt.full lt.mom hz) l
    (fun i => ⟨(D.A.nb (d i)).form⟩)
  let v := s.tr.C.root (s.tr.adm_ui row.ui_outer)
  let r : s.Rep .hor y := {
    amb i := D.A.nb (d i)
    val i _ := (F i).bundle
    base i _ := (D.A.nb (d i)).raw
    pose i _ := .full (D.A.nb (d i))
    out _ := (s.tr.image row.ui_outer v h).raw
    link _ := s.tr.imageLink row.ui_outer v h
    sync := (syncBase h s.rate .hor).full }
  refine ⟨r, 0, ⟨fun i => (D.A.nb (d i)).id, fun w => ?_⟩, r.valid_hor 0⟩
  rw [w.vv_hor, lt.good.tr_one]
  exact ⟨{
    S := S
    j := j
    sleeve := hz
    l := l
    row := row
    u i := (D.A.nG.obj (d i)).id
    inn := hl
    out := h.rel_id
    bridge _ := rfl }⟩

open Cell

private theorem exists_out (lt : K.Light s.u) (hp : K.Pure .ver) :
    ∃ (X : s.B.RawForm y), ∃ l : s.tr.Link
      (fun i => S (good (lt.good i 0) (g i))) X.bundle,
      l.fiber.relHom h (fun i => incl (good (lt.good i 0) (g i))) y.id := by
  have sw := fun i => sleeve (good (lt.good i 0) (g i))
  have full := (lt.full_ver hp).congr fun i => (defect (g i) (K i 0)).symm
  obtain ⟨b, hb⟩ := exists_generic h full sw
  have m : Tendsto (fun i => (K i 0).mom) s.u (𝓝 0) := by
    refine (tendsto_uSum_iff ?_).mp lt.mom
    exact .of_forall fun i => tendsto_const_nhds.congr fun n =>
      congrArg Mold.mom (hp.ver rfl i n).symm
  have u := ui h full (m.congr fun i => (mom (lt.good i 0) (g i)).symm) sw
  let v := s.tr.C.root (s.tr.adm_ui u)
  exact ⟨(s.tr.image u v b).raw, s.tr.imageLink u v b, hb⟩

theorem cert_ver (hr : s.rate = BareRate.base s.u)
    (lt : K.Light s.u) (hp : K.Pure .ver) :
    ∃ (r : s.Rep .ver y), ∃ b, p.Cert K g h r ∧ r.Valid b := by
  choose X l hl using fun w => exists_out g h (lt.tr w) (hp.tr lt.good w)
  have k := fun i w => (lt.good i 0).tr w
  have m := fun i w => good (k i w) (g i)
  let r : s.Rep .ver y := {
    amb i := D.A.nb (d i)
    val i w := S (m i w)
    base i w := (base (m i w)).raw
    pose i w := pose (m i w)
    out := X
    link := l
    sync := sync g h hr (fun i => lt.good i 0) (lt.full_ver hp) }
  have hv : r.Valid (fun i => (K i 0).shift) := by
    refine ⟨fun _ i w => ?_⟩
    rw [mul_comm]
    exact form (m i w)
  refine ⟨r, _, ⟨fun i => (D.A.nb (d i)).id, fun w => ?_⟩, hv⟩
  let q i := p.rowB (Cell.link (k i (w i)) (g i))
  exact ⟨{
    S t := S (k t.1 (w t.1))
    j t := incl (k t.1 (w t.1))
    sleeve t := by rw [Mask.tr_apply, hp.ver rfl t.1 t.2]; exact sleeve (k t.1 (w t.1))
    l i := (q i).fiber
    row := p.f.row_of_outer (X := fun t => S (k t.1 (w t.1))) q (l w).ui
    u i := incl (m i (w i))
    inn i := p.row_relHom (link_incl (k i (w i)) (g i))
    out := hl w
    bridge _ := rfl }⟩

theorem exists_cert [AC.Transport.Flatten.RowAPI] (hr : s.rate = BareRate.base s.u)
    (lt : K.Light s.u) (hp : K.Pure f) :
    ∃ (r : s.Rep f y), ∃ b, p.Cert K g h r ∧ r.Valid b := by
  cases f with
  | hor => exact p.cert_hor g h lt hp
  | ver => exact p.cert_ver g h hr lt hp

end OAI.NumberTheory.BSD.C10.Mid.Setup
