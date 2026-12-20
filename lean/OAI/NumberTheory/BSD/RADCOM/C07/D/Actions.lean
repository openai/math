module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Motion
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic

/-!
# Motions for structural arrows

Restriction and radial maps, vertical marker maps, wall maps.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig
open Sheet Arr

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A A' : HMat ℕ} {B B' : Box} {u v : ℝ}

abbrev res (j A B B' u) := (r.rf j A).res B B' u
abbrev rad (j A B p u v) := ((r.rf j A).slot B).rad p u v

abbrev gres (j A B B' u) := W.η.arr (r.res j A B B' u)
abbrev grad (j A B p u v) := W.η.arr (r.rad j A B p u v)

lemma gres_on (j A B B' u) :
    r.gres j A B B' u :ₒ (r.arena j A B u).gslot ⟶ (r.arena j A B' u).gslot :=
  W.η.arr_on ((r.rf_full ..).valid.res ..)

lemma grad_on (j A B p u v) :
    r.grad j A B p u v :ₒ (r.arena j A B u).gslot ⟶ (r.arena j A B v).gslot :=
  W.η.arr_on (((r.rf_full ..).valid.slot B).rad ..)


lemma compatible_uniform {f : Box → W.G.Arr}
    (on : ∀ b, f b :ₒ (r.arena j A b u).gslot ⟶ (r.arena j A' b v).gslot)
    (sq : ∀ b, r.gres j A' B b v ⊚ f B = f b ⊚ r.gres j A B b u) :
    r.Compatible j A A' B B u v (f B) where
  on := on B
  clk b _ := by
    have := on B
    have := on b
    have := r.gres_on j A' B b v
    have := r.gres_on j A B b u
    change (f B).map (r.gres j A B b u).ker ≤ (r.gres j A' B b v).ker
    rwₒ [map_le_iff_le_comap, ← ker_comp, sq b, ker_comp]
    exact ker_le_comap ..

section Vertex

variable {f : (W.R P).Arr}
variable (hf : f :ₒ (r.q j).X A ⟶ (r.q j).X A')
include hf

lemma hom : (r.rf j A).IsHom (r.rf j A') (fun i => (W.vertex P i).arr f) :=
  (W.rack P).isHom_raw_of_on hf

private lemma gres_vertex (B B' u) :
    r.gres j A' B B' u ⊚ (W.gv P (.slot B u)).arr f =
      (W.gv P (.slot B' u)).arr f ⊚ r.gres j A B B' u := by
  have := r.rf_full j A
  have := r.rf_full j A'
  have h := r.hom hf
  have e := congrArg W.η.arr (h.res B B' u)
  rwₒ [Map.arr_compT, Map.arr_compT] at e
  exact e.symm

private lemma grad_vertex (B p u v) :
    r.grad j A' B p u v ⊚ (W.gv P (.slot B u)).arr f =
      (W.gv P (.slot B v)).arr f ⊚ r.grad j A B p u v := by
  have := r.rf_full j A
  have := r.rf_full j A'
  have h := r.hom hf
  have e := congrArg W.η.arr ((h.slot B).rad p u v)
  rwₒ [Map.arr_compT, Map.arr_compT] at e
  exact e.symm

private lemma compatible_vertex (B u) :
    r.Compatible j A A' B B u u ((W.gv P (.slot B u)).arr f) :=
  r.compatible_uniform (f := fun b => (W.gv P (.slot b u)).arr f)
    (fun b => (W.gv P (.slot b u)).arr_on hf) (fun _ => r.gres_vertex hf ..)

end Vertex

variable {t : Draw}

/-! ## Restriction -/

private lemma fresh_res (ht : t.At (r.y j) A) (B B' u) :
    r.Fresh j A A B B' u u (r.gres j A B B' u) t where
  packet z b := (r.packet ht.dp ht.y).map_res B B' u z b
  rise := ⟨_, r.gres_on .., fun _ _ =>
    r.gres_vertex (r.marker_map_on ht.dp (r.rise_dp ht) _) ..⟩

private lemma motion_res (h : B' ≤ B) (u) :
    r.Motion B B' u u (fun j A A' f => A' = A ∧ f = r.gres j A B B' u) where
  le := h
  compatible := by
    rintro j A A' _ _ _ ⟨eqn, rfl⟩
    subst A'
    refine ⟨r.gres_on .., fun b hb => ?_⟩
    have hrf := r.rf_full j A
    change (r.gres ..).map (r.gres j A B b u).ker ≤ (r.gres j A B' b u).ker
    unfold gres res
    rwₒ [map_le_iff_le_comap, ← ker_comp, ← Map.arr_compT, hrf.res_comp h hb]
  advance := by
    rintro j A A' ha _ _ ⟨eqn, rfl⟩
    subst A'
    exact ⟨_, ⟨rfl,rfl⟩, r.fresh_res (r.draw_at ha) .., (r.gfold_res ha ..).eq⟩

variable {r} in
lemma Built.proj_res [Decoder] (hb : r.Built) (ha : A.DP (r.y j))
    (B B' u) {M} (hm : MeasurableSet M) :
    r.proj j A B' u M ⊚ r.gres j A B B' u = r.gres j A B B' u ⊚ r.proj j A B u M := by
  by_cases h : B' ≤ B
  · exact (r.motion_res h u).proj hb ha ha ⟨rfl,rfl⟩ hm
  rw [gres, res, (r.rf_full ..).res_zero h, Map.arr_zeroT,
    comp_zero, zero_comp, (r.proj_on ..).src, (r.proj_on ..).tgt]
  rfl

/-! ## Radius -/

private lemma fresh_rad (ht : t.At (r.y j) A) (B p u v) :
    r.Fresh j A A B B u v (r.grad j A B p u v) t where
  packet z b := (r.packet ht.dp ht.y).map_rad B p u v z b
  rise := ⟨_, r.grad_on .., fun _ _ =>
    r.grad_vertex (r.marker_map_on ht.dp (r.rise_dp ht) _) ..⟩

private lemma motion_rad (B p u v) :
    r.Motion B B u v (fun j A A' f => A' = A ∧ f = r.grad j A B p u v) where
  le := le_rfl
  compatible := by
    rintro j A A' _ _ _ ⟨eqn, rfl⟩
    subst A'
    refine r.compatible_uniform (fun b => r.grad_on j A b p u v) (fun b => ?_)
    have h := r.rf_full j A
    unfold grad rad gres res
    rwₒ [← Map.arr_compT, ← Map.arr_compT, (h.res_hom B b).rad]
  advance := by
    rintro j A A' ha _ _ ⟨eqn, rfl⟩
    subst A'
    exact ⟨_, ⟨rfl,rfl⟩, r.fresh_rad (r.draw_at ha) .., (r.gfold_rad ha ..).eq⟩

variable {r} in
lemma Built.proj_rad [Decoder] (hb : r.Built) (ha : A.DP (r.y j))
    (B p u v) {M} (hm : MeasurableSet M) :
    r.proj j A B v M ⊚ r.grad j A B p u v = r.grad j A B p u v ⊚ r.proj j A B u M :=
  (r.motion_rad B p u v).proj hb ha ha ⟨rfl,rfl⟩ hm

/-! ## Marker map -/

variable {s : T.A}

private lemma rise_valid (ht : t.At (r.y j) A) :
    (WallDom.rat (r.y j)).Valid t.rise := by
  simpa using (r.rise_dp ht).wallPD.valid.sub ht.dp.wallPD.valid

private lemma rise_map (ht : t.At (r.y j) A) (hs : s ∈ T.H t.rise) :
    (r.marker j).V.map A (A+t.rise) s = r.m j t.rise A s := by
  simpa using r.marker_map ht.dp (r.rise_dp ht) (s := s) (by simpa using hs)

lemma gmark_packet (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    (hs : s ∈ T.H (A'-A)) {i} (hi : i ∈ r.y j) (B u z b) :
    (r.gmark j A A' B u s).map ((r.q j).axes A i B u z b) ≤
      (r.q j).axes A' i B u z b :=
  (r.armed j).map_packet ha ha' hs hi B u z b

private lemma fresh_mark (ht : t.At (r.y j) A) (ht' : t.At (r.y j) A')
    (hs : s ∈ T.H (A'-A)) (B u) :
    r.Fresh j A A' B B u u (r.gmark j A A' B u s) t where
  packet := r.gmark_packet ht.dp ht'.dp hs ht.y B u
  rise := by
    have d := r.rise_dp ht
    have d' := r.rise_dp ht'
    refine ⟨_, r.gmark_on d d' B u s, fun a ha => ?_⟩
    have hs' : s ∈ T.H ((A'+t.rise) - (A+t.rise)) := by simpa using hs
    unfold gmark mark
    rw [← Map.arr_compT, ← Map.arr_compT, r.marker_map d d' hs',
      r.rise_map ht ha, r.rise_map ht' ha, r.marker_map ht.dp ht'.dp hs,
      add_sub_add_right_eq_sub, (r.marked j).laws.swap ht.dp.wallPD.valid (r.rise_valid ht)
        (ht'.dp.wallPD.valid.sub ht.dp.wallPD.valid) ha hs, add_sub_cancel] <;> simp

private lemma motion_mark (B u s) :
    r.Motion B B u u (fun j A A' f => s ∈ T.H (A'-A) ∧ f = r.gmark j A A' B u s) where
  le := le_rfl
  compatible := by
    rintro j A A' ha ha' _ ⟨_,rfl⟩
    exact r.compatible_vertex (r.marker_map_on ha ha' s) ..
  advance := by
    rintro j A A' ha ha' _ ⟨hs,rfl⟩
    have hs' : s ∈ T.H (r.grow j A' - r.grow j A) := by rwa [r.grow_sub]
    exact ⟨_, ⟨hs',rfl⟩, r.fresh_mark (r.draw_at ha) (r.draw_at ha') hs' ..,
      r.gfold_mark ha ha' hs B u⟩

variable {r} in
lemma Built.proj_mark [Decoder] (hb : r.Built) (ha : A.DP (r.y j)) (ha' : A'.DP (r.y j))
    (hs : s ∈ T.H (A'-A)) (B u) {M} (hm : MeasurableSet M) :
    r.proj j A' B u M ⊚ r.gmark j A A' B u s =
      r.gmark j A A' B u s ⊚ r.proj j A B u M :=
  (r.motion_mark B u s).proj hb ha ha' ⟨hs,rfl⟩ hm

/-! ## Wall -/

variable {p : Wall ℤ}

private lemma fresh_wall (hp : (WallDom.rat (r.y j)).Step p)
    (ht : t.At (r.y j) A) (ht' : t.At (r.y j) (A+p.wt)) (B u) :
    r.Fresh j A (A+p.wt) B B u u (r.gwall j A B u p) t where
  packet := (r.packet_full j).map_wall ht.dp.wallPD.valid hp (.axis ht.y) B u
  rise := by
    have d := r.rise_dp ht
    have d' := r.rise_dp ht'
    refine ⟨r.gwall j (A+t.rise) B u p,
      by rw [add_right_comm A p.wt]; exact r.gwall_on d hp .., fun a ha => ?_⟩
    have := r.marker_map_on ht.dp d a
    have := r.marker_map_on ht'.dp d' a
    have := r.wall_on ht.dp hp
    have := r.wall_on d hp
    unfold gmark mark gwall
    rwₒ [← Map.arr_compT, ← Map.arr_compT, r.rise_map ht ha, r.rise_map ht' ha,
      (r.marked j).laws.comm ht.dp.wallPD.valid (r.rise_valid ht) ha hp]

private lemma motion_wall (B u p) :
    r.Motion B B u u (fun j A A' f =>
      (WallDom.rat (r.y j)).Step p ∧ A' = A+p.wt ∧ f = r.gwall j A B u p) where
  le := le_rfl
  compatible := by
    rintro j A _ ha _ _ ⟨hp,rfl,rfl⟩
    exact r.compatible_vertex (r.wall_on ha hp) ..
  advance := by
    rintro j A _ ha ha' _ ⟨hp,rfl,rfl⟩
    have hp' := r.wall_grow hp
    refine ⟨_, ⟨hp', r.grow_add .., rfl⟩, ?_, r.gfold_wall ha ha' hp B u⟩
    have d := r.draw_at ha'
    rw [r.grow_add] at d ⊢
    exact r.fresh_wall hp' (r.draw_at ha) d ..

variable {r} in
lemma Built.proj_wall [Decoder] (hb : r.Built) (ha : A.DP (r.y j))
    (hp : (WallDom.rat (r.y j)).Step p) (ha' : (A+p.wt).DP (r.y j))
    (B u) {M} (hm : MeasurableSet M) :
    r.proj j (A+p.wt) B u M ⊚ r.gwall j A B u p =
      r.gwall j A B u p ⊚ r.proj j A B u M :=
  (r.motion_wall B u p).proj hb ha ha' ⟨hp,rfl,rfl⟩ hm

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
