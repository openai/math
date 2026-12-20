module
public import OAI.NumberTheory.EllipticRank.Shuttle.Relay
public import OAI.NumberTheory.EllipticRank.Desk.Roost

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod Knobs.pi FQ.Zoom.high FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  Performance.padWire Performance.rawWire
set_option backward.isDefEq.respectTransparency false

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}

/-- Middle solo used as intermediate. -/
abbrev S := z.piece.plates .mid .solo
abbrev W := z.M.Width

theorem drop_trace (a : (z.showing .mid).U) :
    z.chute.drop (a := (z.showing .mid).pairWire) (z.traceMask .high a) = z.traceMask .mid a :=
  z.chute.drop_ingot ((z.showing .mid).fine_note _)

theorem drop_pins (a : (z.showing .mid).U) :
    z.chute.drop (a := @Knobs.prod (z.input .mid).knobs (z.rawWire .mid) (z.rawWire .mid)) (z.pins .high a) =
      z.pins .mid a := by
  unfold Playhouse.pins; rw [ ←z.drop_trace, ←z.chute.drop_image]
  rfl

theorem drop_pin (a : (z.showing .mid).U) :
    z.chute.drop (a := z.rawWire .mid) (z.pin .high a) = z.pin .mid a := by
  unfold Playhouse.pin; rw [ ←z.drop_pins, ←z.chute.drop_image]
  rfl

/-- Drop section from high solo to middle solo. -/
def solo (wx : z.W x) : Shuttle z.chute (z.H.V x) (z.S.V x) where
  toCable := Cable.plain z.chute (z.rawWire .mid)
  num := by
    change (Cable.plain z.chute (z.rawWire .mid)).zip (z.H.v x) = z.S.v x
    rw [Cable.zip_plain,z.signed.solo .mid wx,z.signed.solo .high wx]
    exact z.drop_pin _
  den := Cable.zip_bot _

local instance localH : (z.H.V x).Lucid := ⟨rfl⟩
local instance localS : (z.S.V x).Lucid := ⟨rfl⟩
local instance localM : (z.M.V x).Lucid := ⟨rfl⟩

/-- Likewise on powers. Sections at chorus agree with powers of solo by `Signed`. -/
def choir (wx : z.W x) : Shuttle z.chute ((z.H.V x).pow Chorus) (z.M.V x) where
  toCable := ((z.solo wx).pow Chorus).toCable
  num := ((z.solo wx).pow Chorus).num.trans (by
    rw [Obj.pi_num]
    exact (z.signed.chorus .mid wx).symm)
  den := by
    let := Obj.Lucid.pow (z.H.V x) Chorus
    rw [Obj.Lucid.den, Cable.zip_bot]

/-- Thus relate high-solo to middle-chorus sections by a relay. -/
def link (wx : z.W x) : Relay z.chute Chorus (z.H.V x) (z.M.V x) :=
  Relay.lift (z.choir wx)

/-- Forget the product spelling's redundant id action. -/
theorem send_anchor (wx : z.W x) (wy : z.W y) (R : (z.H.V x ×ₕ z.H.V y).Sub) :
    (((z.solo wx).prod (z.solo wy)).send R).zone =
    z.chute.drop (a := @Knobs.prod (z.input .mid).knobs (z.rawWire .mid) (z.rawWire .mid)) R.zone := by
  rw [Shuttle.zone,Cable.zip]
  congr 1
  change R.zone.image (Knobs.Arr.prod (Knobs.id z.H.w) (Knobs.id z.H.w)) = R.zone
  ext; simp [hx_mem,act_prod]

theorem ear_desc (wx : z.W x) (i : Chorus) :
    Descends (z.M.V x) (z.S.V x) (z.ear .mid i) := by
  constructor
  · change (z.M.v x).image _ ≤ (z.S.V x).num
    rw [z.signed.chorus .mid wx,Zone.image_le_iff]
    intro p hp
    have : z.M.G.Small Chorus := inferInstance
    rw [Zone.mem_pi] at hp
    exact hp i
  · rw [Obj.Lucid.den,Zone.image_bot]

/-- Read a chorus section coordinate at solo. -/
def listen (wx : z.W x) (i : Chorus) := (z.ear_desc wx i).hom

theorem listen_raw (wx : z.W x) (i : Chorus) (u : (z.M.V x).El ⊤) :
    ((z.listen wx i) u).raw = u.raw.eval i :=
  Obj.El.raw_hom _ _

theorem listen_run (wx : z.W x) (i : Chorus) :
    (z.choir wx).run (z.solo wx) (Hom.eval (fun _ => z.H.V x) i) = z.listen wx i := by
  apply Shuttle.Knot.run
  exact ⟨Spell.eval _ i, Spell.ofDesc (z.ear_desc wx i), (z.solo wx).eval_square i⟩

/-- Criterion for transferring section maps. Transfer solo-solo, then check coordinatewise.
See uses for signed graphs and struts below. -/
theorem heard (wx : z.W x) (wy : z.W y)
    {f : z.H.V x ⟶ₕ z.H.V y} {g : z.S.V x ⟶ₕ z.S.V y} {b : z.M.V x ⟶ₕ z.M.V y}
    (fg : (z.solo wx).run (z.solo wy) f = g)
    (ears : ∀ i, (z.listen wy i).comp b = g.comp (z.listen wx i)) :
    (z.link wx).Runs (z.link wy) f b := by
  have : z.M.G.Small Chorus := inferInstance
  unfold Relay.Runs link; rw [Relay.lift_run]
  apply Hom.ext; intro u
  apply Obj.El.raw_inj.mp
  refine Pin.pi_ext fun i => ?_
  rw [←z.listen_raw wy, ←z.listen_raw wy, ←Hom.comp_apply,←Hom.comp_apply,ears,
    ←fg,←z.listen_run wy, ←z.listen_run wx,
    ←Shuttle.run_comp,←Shuttle.run_comp]
  rw [show (Hom.eval (fun _ => z.H.V y) i).comp (f.pow Chorus) =
    f.comp (Hom.eval _ i) from Hom.ext fun _ => by simp]

theorem link_pin (wx : z.W x) (wy : z.W y)
    {f : z.H.V x ⟶ₕ z.H.V y} {g : z.S.V x ⟶ₕ z.S.V y} {b : z.M.V x ⟶ₕ z.M.V y}
    (a : (z.showing .mid).U)
    (hf : f.graph.zone = z.pins .high a)
    (hg : g.graph.zone = z.pins .mid a)
    (ears : ∀ i, b.graph.zone.image ((z.ear .mid i).prod (z.ear .mid i)) ≤ g.graph.zone) :
    (z.link wx).Runs (z.link wy) f b := by
  apply z.heard (g := g)
  · apply Hom.graph_injective
    apply Obj.Sub.zone_injective
    rw [←Shuttle.send_graph,z.send_anchor,hf,hg]
    exact z.drop_pins _
  · intro i; apply Hom.ext; intro u
    rw [Hom.comp_apply,Hom.comp_apply,eq_comm,←Hom.pair_mem_graph,←Obj.El.raw_sub_mem]
    apply ears i
    apply Zone.mem_image.mpr
    refine ⟨(u.pair (b u)).raw, by rw [Obj.El.raw_sub_mem]; simp, ?_⟩
    simp [act_prod,listen]

theorem link_ev (hs : z.M.Extra s) (wx : z.W x) :
    (z.link wx).Runs (z.link (z.lit.matinee hs)) (z.H.ev s x) (z.M.ev s x) := by
  have p := z.signed.ev .high (s := s) (Or.inr hs) wx
  have q := z.signed.ev .mid (Or.inr hs) wx
  exact z.link_pin (g := z.S.ev s x) _ _ (z.t.card s x 1) p.solo q.solo q.ear

theorem link_br (hs : z.M.Live s) {A} (ha : z.M.CheapB A) :
    (z.link hs.mu).Runs (z.link hs.mu) (z.H.br s A) (z.M.br s A) := by
  have p := z.signed.br .high (s := s) hs ha
  have q := z.signed.br .mid hs ha
  exact z.link_pin (g := z.S.br s A) _ _ (z.t.card s s.mu A) p.solo q.solo q.ear

theorem link_strut (wx : z.W x) (wy : z.W y)
    (A : z.M.intGrid)
    (hf : Descends (z.H.V x) (z.H.V y) (z.strut .high A))
    (hg : Descends (z.S.V x) (z.S.V y) (z.strut .mid A))
    (hb : Descends (z.M.V x) (z.M.V y) (z.bank .mid .big A)) :
    (z.link wx).Runs (z.link wy) hf.hom hb.hom := by
  apply z.heard (g := hg.hom)
  · apply Shuttle.Knot.run
    refine ⟨Spell.ofDesc hf,Spell.ofDesc hg,fun u => ?_⟩
    change z.H.C.act (Knobs.id _) (z.H.C.act (z.strut .high A) u) =
      z.H.C.act (z.strut .high A) (z.H.C.act (Knobs.id _) u)
    simp
  · intro i
    apply Hom.ext; intro u
    apply Obj.El.raw_inj.mp
    rw [Hom.comp_apply, Hom.comp_apply, z.listen_raw, Obj.El.raw_hom, Obj.El.raw_hom, z.listen_raw]
    exact Pin.eval_act_block (C := z.M.C) (W := fun _ : Chorus => z.S.w)
      (Z := fun _ => z.S.w) (f := fun _ => z.strut .mid A) (x := u.raw) (i := i)

theorem passM {A} (h : z.H.Pass x y A) : z.M.Pass x y A :=
  ⟨h.left,h.right,h.ok,by
    change x + z.H.ht A ≤ₐ[z.M.sharp.v] y
    have e : z.M.sharp ≤ z.H.sharp := by trop
    trop [h.covers]⟩

theorem link_vx {A} (p : z.H.Pass x y A) :
    (z.link p.left).Runs (z.link p.right) (z.H.vx x y A) (z.M.vx x y A) := by
  obtain ⟨hf,ef⟩ := z.H.vx_desc p
  obtain ⟨hg,_⟩ := z.S.vx_desc (z.passM p)
  obtain ⟨hb,eb⟩ := z.M.vx_desc (z.passM p)
  rw [ef,eb]
  exact z.link_strut _ _ (z.M.table A) hf hg hb

theorem one : z.W 1 := by unfold W; trop

/-- Unit tape relay. -/
abbrev line := z.link z.one
/-- Relay at integer `ports` width. -/
abbrev box := z.link z.lit.stage

theorem link_ad (i : z.M.paddles) :
    z.line.Runs z.box (z.upper.ad i) (z.lit.ad i) :=
  z.link_strut _ _ (z.M.paddle i) (z.upper.paddle_desc i)
    ((z.marquee .mid .solo).paddle_desc i) (z.lit.paddle_desc i)

end Roost
end OAI.NumberTheory.EllipticRank.Desk
