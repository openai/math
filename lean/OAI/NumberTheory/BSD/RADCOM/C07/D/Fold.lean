module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Schedule
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Moving across one unfreeze

Slot folding is an RF isomorphism; compatibility on generic vertical packets,
marker and wall maps, and restriction kernels. All on the DP grids.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

open Sheet Sheet.Arr HMat

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A : HMat ℕ}

abbrev rf (j) (A) := (r.q j).rf A
abbrev x (j) := r.o.x (r.draw j)
abbrev gx (j) := r.o.gx (r.draw j)
abbrev step (j A B w) := r.arena (j+1) (r.grow j A) B w

lemma rf_full (j A) : (r.rf j A).IsRF P := W.isRF _

lemma packet_full (j) : (r.q j).Full (r.y j) 1 r.K := (r.armed j).full

lemma x_neutral (j) : W.Neutral (r.x j) := r.furnished.neutral .singleton

lemma x_bundle (j) : W.Bundle (r.x j) := (r.x_neutral j).bundle

lemma x_pos (j) : 0 < W.r (r.x j) := r.furnished.pos .singleton

lemma packet_le (ha : A.DP (r.y j)) {i : ℕ} (hi : i ∈ r.y j) (B w g b) :
    (r.q j).axes A i B w g b ≤ (r.arena j A B w).gslot.full :=
  (r.packet_full j).le ha.wallPD.valid (.axis hi) ..

lemma packet (ha : A.DP (r.y j)) {i : ℕ} (hi : i ∈ r.y j) :
    (r.rf j A).IsRFPacket P (A.span (r.y j) (QMat.unitRow i)) ((r.q j).axes A i) :=
  (r.packet_full j).packet ha.wallPD.valid ha.pd (.axis hi)

lemma marker_map_on (ha : A.DP (r.y j)) {A' : HMat ℕ} (ha' : A'.DP (r.y j)) (s) :
    (r.marker j).V.map A A' s :ₒ (r.q j).X A ⟶ (r.q j).X A' := by
  rw [show (r.q j).X A = (r.marker j).V.obj A from ((r.armed j).obj ha).symm,
      show (r.q j).X A' = (r.marker j).V.obj A' from ((r.armed j).obj ha').symm]
  exact (r.marker j).V.map_on ..

lemma rise_dp {t : Draw} (ht : t.At (r.y j) A) : (A + t.rise).DP (r.y j) :=
  ht.dp.step ht.y t.dy_pos.le

lemma wake_iso (ha : A.DP (r.y j)) : (r.wake j A).Iso :=
  (r.iso j).wall.iso ha.wallPD.valid

private abbrev factor (j) := r.furnished.toExtern.bundle (r.draw j)

private lemma wake_on (ha : A.DP (r.y j)) :
    r.wake j A :ₒ (r.q j).X A ⟶
      ((r.q (j+1)).X (r.grow j A) ⋆[W.ract P] r.factor j) :=
  (r.iso j).wall.on ha.wallPD.valid

lemma fold_hom (ha : A.DP (r.y j)) :
    ((r.rf (j+1) (r.grow j A)).right (r.x j)).IsHom (r.rf j A) (r.fold j A) := by
  have e : (r.rf (j+1) (r.grow j A)).right (r.x j) = _ :=
    (W.rf_star P ((r.q (j+1)).X (r.grow j A)) (r.factor j)).symm
  rw [e]
  have := r.wake_on ha
  exact (W.rack P).isHom_raw_of_on (f := (r.wake j A).inv) (by wt)

lemma fold_iso (ha : A.DP (r.y j)) (i) : (r.fold j A i).Iso :=
  (W.vertex P i).iso_arrT (r.wake_iso ha).inv

lemma gfold_iso (ha : A.DP (r.y j)) (B w) : (r.gfold j A B w).Iso :=
  W.η.iso_arrT (r.fold_iso ha _)

lemma fold_on (ha : A.DP (r.y j)) (B w) :
    r.fold j A (.slot B w) :ₒ (r.step j A B w).slot * r.x j ⟶ (r.arena j A B w).slot :=
  (r.fold_hom ha).on _

lemma gfold_on (ha : A.DP (r.y j)) (B w) :
    r.gfold j A B w :ₒ (r.step j A B w).gslot * r.gx j ⟶ (r.arena j A B w).gslot := by
  simpa only [W.η.ob_mulT] using! W.η.arr_on (r.fold_on ha B w)

lemma gfold_packet (ha : A.DP (r.y j)) {i : ℕ} (hi : i ∈ r.y j) (B w g b) :
    (r.gfold j A B w).map
      ((r.q (j+1)).axes (r.grow j A) i B w g b * (r.gx j).full) =
        (r.q j).axes A i B w g b := by
  let L := W.gv P (.slot B w)
  have e : (L.arr (r.wake j A)).map ((r.q j).axes A i B w g b) = _ :=
    (r.iso j).cut_eq ha.wallPD.valid (.axis hi) B w g b
  change (L.arr _).map _ = (r.q (j+1)).axes (r.grow j A) i B w g b * (r.gx j).full at e
  change (L.arr (r.wake j A).inv).map _ = _
  have := r.wake_on ha
  rwₒ [← e, ← map_comp, ← L.arr_compT, (r.wake_iso ha).inv_comp,
    L.arr_idT, this.src, Ob.map_id]
  exact inf_eq_left.mpr (r.packet_le ha hi B w g b)

/-- Conjugate square with a fresh spectator from the next epoch. -/
private lemma generic_square (ha : A.DP (r.y j)) {B B' : Box} {w w'}
    {f f' : W.C.Arr}
    (hf : f :ₒ (r.arena j A B w).slot ⟶ (r.arena j A B' w').slot)
    (hf' : f' :ₒ (r.step j A B w).slot ⟶ (r.step j A B' w').slot)
    (eq : r.fold j A (.slot B' w') ⊚ f' * (r.x j).id = f ⊚ r.fold j A (.slot B w)) :
    Conj (r.gfold j A B w) (r.gfold j A B' w')
      (W.η.arr f' * (r.gx j).id) (W.η.arr f) := by
  have u := r.fold_on ha B w
  have v := r.fold_on ha B' w'
  have he := congrArg W.η.arr eq
  rwₒ [W.η.arr_compT, W.η.arr_compT, W.η.arr_mulT, W.η.arr_idT] at he
  refine Conj.of_eq he ?_ ?_ (r.gfold_iso ha ..) (r.gfold_iso ha ..)
  · rw [tgt_mul, Map.tgt_arr, hf'.tgt]
    exact (r.gfold_on ha ..).src.symm
  · rw [Map.src_arr, hf.src]
    exact (r.gfold_on ha ..).tgt

lemma gfold_res (ha : A.DP (r.y j)) (B b w) :
    Conj (r.gfold j A B w) (r.gfold j A b w)
      (W.η.arr ((r.step j A B w).res b) * (r.gx j).id)
      (W.η.arr ((r.arena j A B w).res b)) :=
  r.generic_square ha ((r.rf_full ..).valid.res ..) ((r.rf_full ..).valid.res ..)
    ((r.fold_hom ha).res ..)

lemma gfold_rad (ha : A.DP (r.y j)) (B p u v) :
    Conj (r.gfold j A B u) (r.gfold j A B v)
      (W.η.arr (((r.rf (j+1) (r.grow j A)).slot B).rad p u v) * (r.gx j).id)
      (W.η.arr (((r.rf j A).slot B).rad p u v)) :=
  r.generic_square ha (((r.rf_full ..).valid.slot B).rad ..)
    (((r.rf_full ..).valid.slot B).rad ..) (((r.fold_hom ha).slot B).rad ..)

lemma gfold_clk (ha : A.DP (r.y j)) (B w b) :
    (r.gfold j A B w).map ((r.step j A B w).clk b * (r.gx j).full) =
      (r.arena j A B w).clk b := by
  unfold Arena.clk
  rw [← ker_mul_id]
  exact (r.gfold_res ha ..).ker

/-- The chosen completion agrees on raw widths. We use the simple
observation that for this field of the specification no hypotheses
on the raw pencil are needed: even the fallback has this property. -/
private lemma completion {T' : Tower} {C : Sheet} (F : Pen T' C) :
    F.up.EqOn F F.dom := by
  classical
  by_cases h : ∃ G, Pen.Fills G F
  · unfold Pen.up Pen.fill
    rw [dite_eq_left h]
    exact ⟨fun ha => h.choose_spec.obj ha, fun ha hb hs => h.choose_spec.map ha hb hs⟩
  · unfold Pen.up Pen.fill
    rw [dite_eq_right h]
    exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

variable {A' : HMat ℕ}

lemma marker_map (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j)) {s} (hs : s ∈ T.H (A'-A)) :
    (r.marker j).V.map A A' s = r.m j (A'-A) A s := by
  change ((r.q j).toWallRep.wallPD (r.m j) (r.y j)).map _ _ _ = _
  rw [WallRep.wallPD, (completion _).map ha.wallPD ha'.wallPD hs,
    (r.marked j).laws.markPen_map (WallDom.MarkSlice.wall _) ha.wallPD ha'.wallPD hs,
    zero_add]

/-- Convert vertical naturality square to a generic slow-slot folding identity. -/
private lemma vertical_square (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    {f f' : (W.R P).Arr}
    (hf : f :ₒ (r.q j).X A ⟶ (r.q j).X A')
    (hf' : f' :ₒ (r.q (j+1)).X (r.grow j A) ⟶ (r.q (j+1)).X (r.grow j A'))
    (e : r.wake j A' ⊚ f =
      ((W.ract P).right (r.factor j)).arr f' ⊚ r.wake j A)
    (B w) :
    r.gfold j A' B w ⊚ (W.gv P (.slot B w)).arr f' * (r.gx j).id =
      (W.gv P (.slot B w)).arr f ⊚ r.gfold j A B w := by
  have h := r.wake_on ha
  have h' := r.wake_on ha'
  have hright : ((W.ract P).right (r.factor j)).arr f' :ₒ
      ((r.q (j+1)).X (r.grow j A) ⋆[W.ract P] r.factor j) ⟶
      ((r.q (j+1)).X (r.grow j A') ⋆[W.ract P] r.factor j) :=
    Sheet.Map.arr_on _ hf'
  have c := Conj.of_eq e (by wt) (by wt) (r.wake_iso ha) (r.wake_iso ha')
  have sq := congrArg (W.gv P (.slot B w)).arr c.symm.eq
  rwₒ [Map.arr_compT, Map.arr_compT, Action.right_arr, W.arr_gv_star,
    Ob.widen_id, Map.arr_idT] at sq
  exact sq

abbrev mark (j : ℕ) (A A' : HMat ℕ) (s : T.A) := (r.marker j).V.map A A' s

abbrev gmark (j A A' B w s) := (W.gv P (.slot B w)).arr (r.mark j A A' s)

abbrev gwall (j A B w p) := (W.gv P (.slot B w)).arr ((r.q j).d p A)

lemma gmark_on (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j)) (B w s) :
    r.gmark j A A' B w s :ₒ (r.arena j A B w).gslot ⟶ (r.arena j A' B w).gslot :=
  (W.gv P _).arr_on (r.marker_map_on ha ha' s)

lemma grow_add (j A H) : r.grow j (A+H) = r.grow j A + H := (add_assoc ..).symm

lemma grow_sub (j A A') : r.grow j A' - r.grow j A = A' - A :=
  add_sub_add_left_eq_sub ..

lemma gfold_mark (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    {s} (hs : s ∈ T.H (A'-A)) (B w) :
    r.gfold j A' B w ⊚
      r.gmark (j+1) (r.grow j A) (r.grow j A') B w s * (r.gx j).id =
      r.gmark j A A' B w s ⊚ r.gfold j A B w := by
  have h := r.dp_grow ha
  have h' := r.dp_grow ha'
  refine r.vertical_square ha ha' (r.marker_map_on ha ha' s)
    (r.marker_map_on h h' s) ?_ B w
  rw [r.marker_map ha ha' hs, r.marker_map h h' (s := s) (by rwa [r.grow_sub]), r.grow_sub]
  have e := r.intertwine j ha.wallPD.valid (ha'.wallPD.valid.sub ha.wallPD.valid) hs
  rw [add_sub_cancel] at e
  exact e

variable {p : Wall ℤ}

lemma wall_on (ha : A.DP (r.y j)) (hp : (WallDom.rat (r.y j)).Step p) :
    (r.q j).d p A :ₒ (r.q j).X A ⟶ (r.q j).X (A+p.wt) :=
  (r.packet_full j).wall.laws.on ha.wallPD.valid hp

lemma wall_grow (hp : (WallDom.rat (r.y j)).Step p) :
    (WallDom.rat (r.y (j+1))).Step p :=
  (WallDom.axes_mono _ (r.axes_mono j)).step hp

lemma gwall_on (ha : A.DP (r.y j)) (hp : (WallDom.rat (r.y j)).Step p) (B w) :
    r.gwall j A B w p :ₒ (r.arena j A B w).gslot ⟶ (r.arena j (A+p.wt) B w).gslot :=
  (W.gv P _).arr_on (r.wall_on ha hp)

lemma gfold_wall (ha : A.DP (r.y j)) (ha' : (A+p.wt).DP (r.y j))
    (hp : (WallDom.rat (r.y j)).Step p) (B w) :
    r.gfold j (A+p.wt) B w ⊚ r.gwall (j+1) (r.grow j A) B w p * (r.gx j).id =
      r.gwall j A B w p ⊚ r.gfold j A B w :=
  r.vertical_square ha ha' (r.wall_on ha hp)
    (by rw [r.grow_add]; exact r.wall_on (r.dp_grow ha) (r.wall_grow hp))
    ((r.iso j).wall.comm ha.wallPD.valid hp) B w

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
