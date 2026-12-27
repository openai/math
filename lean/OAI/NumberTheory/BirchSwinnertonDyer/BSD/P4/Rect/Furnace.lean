module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Pellet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bungee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surface

/-!
# Projection from a primary slot

`marker`: split surjection to K at standard twist in the hot gauge.
`nozzle`: from arbitrary cutoff and pole.

These give the low-level API `Vent`. Construction uses a winning lap
for step packets and the simultaneous projection for plate packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open Log


section
variable {R : Type} [Ring R] {X Y Z : Raw R} {S : Subring R}

theorem IsoOver.onto {f : X ⟶ Y} (h : IsoOver f S) : Onto S f :=
  ⟨h.over, h.hinv, h.hinv_hom, h.over_hinv⟩

theorem Half.onto {f : X ⟶ Y} {g : Y ⟶ Z} (h : Half S f g) : Onto S g :=
  let ⟨i,_,e,_,k,_⟩ := h.split
  ⟨h.over,i,e,k⟩


end

namespace Backdrop
variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {p : Packet} (hp : Here C p.face)
variable {a b : Caps} {c d : ℝ}


def preheat (p : Packet) (a) : D.warm Y p ⟶ D.uq Y p p.slab.hi a :=
  (payQ C).map ((D.hot Y p).res _)


section
include hp

theorem iso_preheat (g : 0 ≤ a) :
    IsoOver (D.preheat Y p a) (C.inBlockQ (D.foot p.face)) := by
  obtain ⟨W,i,w,_,_,h⟩ := D.exists_anchor Y.height hp
  rw [Context.inBlockQ, ← w]
  exact h.isoOver_raise g
    (h.hot _ ((W.deck_zero i D).mp (h.deck 0)) Y)
    (h.cuff _ (h.deck a) Y _)


@[reassoc] theorem preheat_zero (g : 0 ≤ a) :
    D.preheat Y p 0 ≫ D.hoist Y p p.slab.hi 0 a = D.preheat Y p a := by
  have v := D.valid_cuff Y hp p.slab.hi
  have r : (D.hot Y p).cell.Refines (D.cuff Y p p.slab.hi 0).cell := by
    rw [cuff,D.pocket_zero]
    exact .refl _
  exact ((payQ C).map_comp ..).symm.trans
    (congrArg (payQ C).map ((D.hot_valid Y hp).res_comp (v 0) (v a) r (D.cuff_refines Y p _ g)))
end


def temper (c a) : D.uq Y p c a ⟶ D.warm Y p :=
  D.route Y hp 0 c a ≫ (D.iso_preheat Y hp le_rfl).hinv


theorem temper_over (c a) : (D.temper Y hp c a).over (C.inBlockQ (D.foot p.face)) :=
  (D.route_over Y hp 0 c a).comp (IsoOver.over_hinv _)

theorem iso_temper (e : p.slab.hi ≤ c) (a) :
    IsoOver (D.temper Y hp c a) (C.inBlockQ (D.foot p.face)) :=
  (D.iso_route Y hp 0 e a).comp (D.iso_preheat Y hp le_rfl).reverse

@[reassoc] theorem hoist_temper (c) (g : a ≤ b) :
    D.hoist Y p c a b ≫ D.temper Y hp c b = D.temper Y hp c a :=
  D.hoist_route_assoc Y hp c g _ _

@[reassoc] theorem ratchet_temper (g : c ≤ d) (a) :
    D.ratchet Y hp a g ≫ D.temper Y hp d a = D.temper Y hp c a :=
  D.ratchet_route_assoc Y hp g a _ _


@[reassoc] theorem preheat_temper (g : 0 ≤ a) :
    D.preheat Y p a ≫ D.temper Y hp p.slab.hi a = 𝟙 _ := by
  rw [← D.preheat_zero Y hp g, Category.assoc, D.hoist_temper Y hp _ g,
    temper,route_hi, Category.id_comp,IsoOver.hom_hinv]


/-- Projection from full jets. -/
def marker : D.warm Y p ⟶ D.K Y p :=
  match p, hp with
  | .step s I, h => D.preheat Y (.step s I) 0 ≫ (D.lap Y h I).out I.hi 0
  | .cell A, h => D.pellet Y A h


theorem onto_marker : Onto (C.inBlockQ (C.halo (D.foot p.face))) (D.marker Y hp) := by
  cases p with
  | step s I =>
    exact ((D.iso_preheat Y hp le_rfl).onto.comp ((D.lap Y hp I).half le_rfl 0).onto).mono
      (C.inBlockQ_mono (C.subset_halo _))
  | cell A => exact D.onto_pellet Y A hp


open Classical in
def nozzle (p : Packet) (c a) : D.uq Y p c a ⟶ D.K Y p :=
  if h : Here C p.face then D.temper Y h c a ≫ D.marker Y h else 0


theorem nozzle_def (c a) :
    D.nozzle Y p c a = D.temper Y hp c a ≫ D.marker Y hp := by
  rw [nozzle,dite_eq_left hp]


@[reassoc] theorem preheat_nozzle (g : 0 ≤ a) :
    D.preheat Y p a ≫ D.nozzle Y p p.slab.hi a = D.marker Y hp := by
  rw [D.nozzle_def Y hp,D.preheat_temper_assoc Y hp g]


@[reassoc] theorem ratchet_nozzle (g : c ≤ d) (a) :
    D.ratchet Y hp a g ≫ D.nozzle Y p d a = D.nozzle Y p c a := by
  rw [D.nozzle_def Y hp,D.nozzle_def Y hp,ratchet_temper_assoc]

@[reassoc] theorem hoist_nozzle (p c) (g : a ≤ b) :
    D.hoist Y p c a b ≫ D.nozzle Y p c b = D.nozzle Y p c a := by
  by_cases h : Here C p.face
  · rw [D.nozzle_def Y h,D.nozzle_def Y h,D.hoist_temper_assoc Y h c g]
  exact (D.K_out Y p h).eq_of_tgt ..

theorem nozzle_over (p c a) :
    (D.nozzle Y p c a).over (C.inBlockQ (C.halo (D.foot p.face))) := by
  by_cases h : Here C p.face
  · rw [D.nozzle_def Y h]
    exact (show (D.temper Y h c a).over (C.inBlockQ (C.halo (D.foot p.face))) from
      fun i j => C.inBlockQ_mono (C.subset_halo _) (D.temper_over Y h c a i j)).comp
      (D.onto_marker Y h).over
  rw [nozzle,dite_eq_right h]
  intro i j
  exact zero_mem _


variable {s : Scene} (hs : Here C s.face) (I : Slab)

theorem marker_step :
    D.marker Y (p := .step s I) hs = D.preheat Y (.step s I) 0 ≫ (D.lap Y hs I).out I.hi 0 := by
  rfl

theorem nozzle_step (c a) :
    D.nozzle Y (.step s I) c a = (D.lap Y hs I).out c a := by
  rw [D.nozzle_def Y (p := .step s I) hs,temper,marker_step,Category.assoc,
    IsoOver.hinv_hom_assoc]
  exact Winner.route_out ..


theorem nozzle_half (e : I.hi ≤ c) (a) :
    Half (C.inBlockQ (D.foot s.face))
      (D.ratchet Y (p := .step s I) hs a (I.bottom_hi.trans e)) (D.nozzle Y (.step s I) c a) := by
  rw [D.nozzle_step Y hs]
  exact (D.lap Y hs I).half e a


@[reassoc] theorem baton_nozzle (s I c) (ha : (D.wide Y s c).High a) :
    D.baton Y s I c a ≫ D.nozzle Y (.step s I) c a = D.see Y s I c ha := by
  by_cases h : Here C s.face
  · rw [D.nozzle_step Y h, D.lap_see Y h I ha]
  exact (D.K_out Y (.step s I) h).eq_of_tgt ..


end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
