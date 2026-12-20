module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Sample
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton.Gap
public import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Transport

/-!
# The skeleton on the positions in a cloud

Applying the trace theory. Kinds = copy in the cloud, and source color.
Compatibility across a change or inclusion of copies (`View.embeds`).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF.Sample
open Ori Loop
open Equiv (Perm swap)

/-- Kind in copy set c. -/
structure Kind (c : Set ℕ) where
  copy : c
  src : Color

variable {c d : Set ℕ}

instance : Countable (Kind c) :=
  Function.Injective.countable (f := fun k => (k.copy,k.src))
    (by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl)

def Kind.pos (k : Kind c) (n : ℕ) : Pos := ⟨k.copy,k.src,n⟩

instance : Deck (Kind c) where
  shape k := ⟨k.src,.M⟩
  Seats _ := ℕ
  face k n := (k.pos n).face
  shape_face k n := (k.pos n).shape
  fresh k r := by
    have hi : Function.Injective k.pos := fun _ _ e => congrArg Pos.n e
    have fa := (Finset.finite_toSet r).preimage (Pos.a_injective.comp hi).injOn
    have fb := (Finset.finite_toSet r).preimage (Pos.b_injective.comp hi).injOn
    obtain ⟨n,hn⟩ := (fa.union fb).exists_notMem
    refine ⟨n,?_⟩
    simpa [Function.comp_def,Pos.face,Face.supp] using hn

def position (x : Tile (Kind c)) := x.kind.pos x.seat

lemma position_mem (x : Tile (Kind c)) : position x ∈ cloud c :=
  x.kind.copy.2

lemma sw_position {x y : Tile (Kind c)} (h : x.kind = y.kind) :
    Sw (cloud c) (position x) (position y) :=
  ⟨position_mem _,position_mem _,congrArg (fun k => ((k.copy : ℕ), k.src)) h⟩

lemma face_tile (x : Tile (Kind c)) : x.face = (position x).face := rfl

lemma disjoint_tile {x y : Tile (Kind c)} :
    Disjoint x.supp y.supp ↔ position x ≠ position y := Pos.disjoint

def positions (l : List (Tile (Kind c))) : Finset Pos := (l.map position).toFinset

@[simp] lemma positions_nil : positions ([] : List (Tile (Kind c))) = ∅ := rfl

@[simp] lemma positions_cons (x : Tile (Kind c)) (l) :
    positions (x::l) = insert (position x) (positions l) := by simp [positions]

@[simp] lemma positions_append (l k : List (Tile (Kind c))) :
    positions (l++k) = positions l ∪ positions k := by simp [positions]

lemma positions_sub (l : List (Tile (Kind c))) :
    (↑(positions l) : Set Pos) ⊆ cloud c := by
  intro x h
  simp [positions] at h
  obtain ⟨y,_,rfl⟩ := h
  exact position_mem y

lemma foot_eq (l : List (Tile (Kind c))) : foot l = marks (positions l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [positions_cons,← Finset.singleton_union,marks_union,marks_pos,foot_cons,ih]
    rfl

lemma disjoint_positions {l k : List (Tile (Kind c))} (h : Disjoint (foot l) (foot k)) :
    Disjoint (positions l) (positions k) := by
  rw [foot_eq,foot_eq] at h
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp h (a_mem_marks.mpr hx) (a_mem_marks.mpr hy)

/-- Polynomial deck. -/
def page (s : Sample) (c : Set ℕ) : Page (Kind c) := fun l => s.poly (positions l)

variable {s t : Sample}

lemma Bright.skeleton (h : Bright s (cloud c)) : Skeleton (s.page c) where
  shell _ := by rw [foot_eq]; exact s.shell _
  sunny _ := h.sunny (positions_sub _)
  perm _ p := congrArg s.poly (by ext; simp [positions,p.mem_iff])
  split pat _ _ hu hv := by
    rw [foot_eq] at hu hv
    rw [page,positions_append]
    exact h.split (positions_sub _) (positions_sub _)
      (disjoint_positions (pattern_append.mp pat).2.2) hu hv
  diag x a b := by
    simpa [page,face_tile] using h.diag (position_mem x) a b
  change {x y l} hx hy _ e := by
    let f := swap (position x) (position y)
    have fx : f (position x) = position y := Equiv.swap_apply_left ..
    have tail z (hz : z ∈ l) : f (position z) = position z :=
      Equiv.swap_apply_of_ne_of_ne
        (disjoint_tile.mp ((pattern_cons.mp hx).1.mono_right (supp_subset hz))).symm
        (disjoint_tile.mp ((pattern_cons.mp hy).1.mono_right (supp_subset hz))).symm
    have image : (positions l).image f = positions l := by
      rw [Finset.image_congr (f:=f) (g:=id),Finset.image_id]
      intro z hz
      simp [positions] at hz
      obtain ⟨z,hz,rfl⟩ := hz
      exact tail z hz
    refine ⟨axisPerm f, ?_,fun z hz => ?_,fun W => ?_⟩
    · simpa only [fx,face_tile,coe_axisPerm] using (position x).maps f
    · simpa only [tail z hz,face_tile,coe_axisPerm] using (position z).maps f
    have m : Matches s s _ _ f := h.matches_swap (sw_position e)
    simpa only [page,coe_axisPerm,positions_cons,Finset.image_insert,fx,image] using
      m.poly h.toRegular h.toRegular (positions_sub (x::l)) W

lemma Regular.testsPair (h : Regular s (cloud c)) (x y : Tile (Kind c)) :
    TestsPair (s.page c) x y s.v := by
  refine ⟨base (positions [x,y]),fun W hw nn => ?_⟩
  have o : Ok (positions [x,y]) W :=
    Ok.of_nonneg (by simpa only [← foot_eq,foot_cons,foot_nil,Finset.union_empty]) nn
  rw [page,add_comm,h.eval (positions_sub _) o.pdf,add_sub_cancel_right]

/-- Trace on moves in this deck. -/
def tr (s : Sample) (c : Set ℕ) := trace (s.page c)

lemma Bright.isTrace (h : Bright s (cloud c)) : IsTrace (s.tr c) :=
  h.skeleton.traced.toIsTrace

lemma continuous_tr (c : Set ℕ) : Continuous (fun s : Sample => s.tr c) := by
  apply continuous_pi
  intro w
  simp only [tr,trace,readout]
  split
  · exact continuous_const
  exact (continuous_op _ _).neg

section move

variable {σ : Perm ℕ} (m : Set.MapsTo σ c d)

def advance (k : Kind c) : Kind d :=
  ⟨⟨σ k.copy,m k.copy.2⟩,k.src⟩

def arrange (x : Tile (Kind c)) : Tile (Kind d) :=
  ⟨advance m x.kind,x.seat⟩

lemma position_arrange (x : Tile (Kind c)) :
    position (arrange m x) = (position x).recopy σ := rfl

lemma positions_arrange (l : List (Tile (Kind c))) :
    positions (l.map (arrange m)) = (positions l).image (recopyPerm σ) := by
  induction l <;> simp_all [position_arrange]

lemma arrange_pattern {l} (p : Pattern l) : Pattern (l.map (arrange m)) := by
  refine List.pairwise_map.mpr (p.imp fun {x y} d => ?_)
  rw [disjoint_tile,position_arrange,position_arrange]
  exact (Pos.recopy_injective σ.injective).ne (disjoint_tile.mp d)

lemma arrange_maps (l : List (Mark (Kind c))) :
    List.Forall₂ (Move.Maps (axisPerm (recopyPerm σ))) l
      (l.map (Move.map (arrange m))) := by
  induction l with
  | nil => exact .nil
  | cons x _ ih =>
    exact .cons (Move.Maps.of_face (σ:=axisPerm (recopyPerm σ)) (x:=x.edge)
      (x':=arrange m x.edge)
      ((position x.edge).maps (Pos.recopy σ)) rfl x.pin x.pout) ih

lemma View.embeds (v : View s t c d σ)
    (h : Bright s (cloud c)) (k : Bright t (cloud d)) :
    Embeds (Move.map (advance v.maps)) (s.tr c) (t.tr d) where
  src_map _ := rfl
  tgt_map _ := rfl
  rv_map _ := rfl
  trace_map {a w} _ := by
    let l := draw w
    let m := l.map (Move.map (arrange v.maps))
    have b : blue m = w.map (Move.map (advance v.maps)) := by
      have e : blue m = (blue l).map (Move.map (advance v.maps)) := by
        simp only [blue,m,List.map_map]; rfl
      rw [e,(draw_spec w).1]
    have z : tiles m = (tiles l).map (arrange v.maps) := by
      simp only [tiles,m,List.map_map]; rfl
    have p : Pattern (tiles m) := z.symm ▸ arrange_pattern v.maps (draw_spec w).2
    rw [← b,tr,k.skeleton.traced.read p]
    refine rename_read (P:=s.page c) (arrange_maps v.maps l) fun W => ?_
    rw [z,page,positions_arrange]
    exact v.matchesPerm.poly h.toRegular k.toRegular (positions_sub _) _

end move

end OAI.NumberTheory.BSD.RADCOM.SF.Sample
