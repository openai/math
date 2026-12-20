module

public import OAI.NumberTheory.EllipticRank.Geo.Recipe
public import OAI.NumberTheory.EllipticRank.Geo.Overpass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

theorem Resident.apart {b : Batch p} {s : Board p} {x z : Slot p}
    (hx : Resident b s x) (hz : Resident b s z) (ht : x.tape = z.tape)
    (hp : x.ph = z.ph) (ne : x ≠ z) :
    (p.stock.place x).box.Apart (p.stock.place z).box := by
  rw [hx.1.booth, hz.1.booth]
  have nn : x.node ≠ z.node := fun e => ne (by
    calc
      _ = _ := hx.1
      _ = stageSlot b z.node := by rw [e]
      _ = _ := Eq.symm hz.1)
  have ss := hx.2.trans hz.2.symm
  unfold Slot.tape Slot.ph at *
  generalize x.node = u, z.node = v at *
  obtain ⟨sx,⟨tx,_⟩,px,gx⟩ := u
  obtain ⟨sz,⟨tz,_⟩,pz,gz⟩ := v
  change sx = sz at ss
  change tx = tz at ht
  change px = pz at hp
  subst sz tz pz
  apply Shape.booth_apart
  intro e; change gx = gz at e; subst gz; exact nn rfl

namespace Recipe

variable {r t : Recipe p} {f g f' g' : Step p} {x m z : Slot p} {y w : Flash p}

/-- Two-step raw connection condition including tape link. -/
structure Cross (f g : Step p) (x : Slot p) (y w : Flash p) (z : Slot p) : Prop where
  yv : y.Valid f
  wv : w.Valid g
  same : w.1 = y.1
  src : Resident y.1 f.s x
  dst : Resident w.1 g.t z
  link : f.a.Link g.a x.tape z.tape

/-- Two raw steps reduce to endpoint condition and intermediates
with prescribed tape. -/
theorem paths (touch : f.t = g.s) (co : f.a.Compat g.a) :
    Path f x y m ∧ Path g m w z ↔
      Cross f g x y w z ∧ Resident y.1 f.t m ∧ m.tape = f.a.mix x.tape z.tape := by
  constructor
  · rintro ⟨a,b⟩
    have pair := co.bridge.mp ⟨a.wipe,b.wipe⟩
    exact ⟨⟨a.valid,b.valid,b.src.1.unique a.dst.1,a.src,b.dst,pair.1⟩,a.dst,pair.2⟩
  · rintro ⟨c,hm,eq⟩
    have pair := co.bridge.mpr ⟨c.link,eq⟩
    exact ⟨⟨c.yv,c.src,hm,pair.1⟩,c.wv,by rw [c.same,←touch]; exact hm,c.dst,pair.2⟩

theorem Path.first (a : Path f x y m) (b : Path g m w z) (co : f.a.Compat g.a) (r : Recipe p) :
    r.table f m x (.inr y) = turn (r.jump f x y z) x.ph m.ph := by
  rw [a.table,jump,co.read b.wipe]; rfl

theorem Path.second (a : Path f x y m) (b : Path g m w z) (co : f.a.Compat g.a) (t : Recipe p) :
    t.table g z m (.inr w) = turn (t.jump g x w z) m.ph z.ph := by
  rw [b.table,jump,←co.symm.read a.wipe]; rfl

/-- Predicted coefficient from endpoints and labels. -/
def tally (r t : Recipe p) (f g : Step p) (x : Slot p) (y w : Flash p) (z : Slot p) :=
  if Cross f g x y w z then turn (glue (r.jump f x y z) (t.jump g x w z)) x.ph z.ph else 0

/-- For this vote: intermediate tape and phase forced for nonzero contributions,
with all intermediate tiles available in the nonzero-tally case. -/
theorem vote (d : Diamond f g f' g') :
    Vote p.e p.stock (t.table g') (r.table f) z x (.inr w) (.inr y)
      (tally r t f g' x y w z) := by
  have co : f.a.Compat g'.a := Step.same_a d.gid ▸ d.compat
  constructor
  · intro m hg hf
    have a := path hf
    have b := path hg
    have cross := ((paths d.west co).mp ⟨a,b⟩).1
    rw [a.first b co] at hf ⊢
    rw [a.second b co,turn_glue hf,tally,ite_eq_left cross]
  · intro m n ne hg hf hg' hf'
    have e := (paths d.west co).mp ⟨path hf,path hg⟩
    have e' := (paths d.west co).mp ⟨path hf',path hg'⟩
    rw [(path hf).first (path hg) co] at hf
    rw [(path hf').first (path hg') co] at hf'
    exact e.2.1.apart e'.2.1 (e.2.2.trans e'.2.2.symm) (turn_single hf hf') ne
  · intro hc h hh v q s ax ay aw az one
    rw [tally] at hc
    split at hc
    case isFalse => exact (hc rfl).elim
    rename_i c
    obtain ⟨k,hf,hg⟩ := turn_both hc
    have on : On f.t (f.a.mix x.tape z.tape) :=
      d.on_mix (c.src.2 ▸ x.node.on) (c.dst.2 ▸ z.node.on)
    obtain ⟨m,rm,tm,pm,pass⟩ :=
      overpass (FW.Compat.ne co) d.west c.same c.yv c.wv c.src c.dst _ on k hh ax ay aw az one
    obtain ⟨a,b⟩ := (paths d.west co).mpr ⟨c,rm,tm⟩
    refine ⟨m,?_,?_,pass⟩
    · rw [a.second b co,show m.ph = k from pm]; exact hg
    · rw [a.first b co,show m.ph = k from pm]; exact hf

theorem Cross.flip (c : Cross f g' x y w z) (d : Diamond f g f' g') :
    Cross g f' x w y z := by
  refine ⟨Eq.trans c.wv d.gid, Eq.trans c.yv d.fid.symm, c.same.symm, ?_, ?_, ?_⟩
  · rw [←d.src,c.same]; exact c.src
  · rw [←d.dst,←c.same]; exact c.dst
  · rw [Step.same_a d.fid, ←d.compat.link, ←Step.same_a d.gid]; exact c.link

theorem tally_flip (d : Diamond f g f' g') :
    tally r t f g' x y w z = tally t r g f' x w y z := by
  unfold tally
  rw [show Cross f g' x y w z ↔ Cross g f' x w y z from
    ⟨fun c => c.flip d,fun c => c.flip d.flip⟩]
  rw [glue_comm]
  simp only [jump,Step.same_a d.fid,Step.same_a d.gid]

private theorem void {u v : Label p}
    (h : ∀ m, t.table g z m v ≠ 0 → r.table f m x u ≠ 0 → False) :
    Vote p.e p.stock (t.table g) (r.table f) z x v u 0 where
  agrees m a b := (h m a b).elim
  apart m _ _ a b := (h m a b).elim
  cover ne := (ne rfl).elim

/-- Square criterion (same instructions on opposite edges). -/
theorem square (r t : Recipe p) (d : Diamond f g f' g') :
    Square p.e p.stock (t.table g') (r.table f) (r.table f') (t.table g) := by
  rintro z x (w|w) (y|y)
  · exact ⟨0, void (by simp), void (by simp)⟩
  · exact ⟨0, void (by simp), void (by simp)⟩
  · exact ⟨0, void (by simp), void (by simp)⟩
  exact ⟨_, vote d, by rw [tally_flip d]; exact vote d.flip⟩

end Recipe
end OAI.NumberTheory.EllipticRank.Geo
