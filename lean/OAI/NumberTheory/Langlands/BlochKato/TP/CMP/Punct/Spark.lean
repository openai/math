module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Decode
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Lens.Display
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.FaceRow

/-!
# Cup calculation upstairs

A deck-invariant degree-2 cocycle and its cup with winding in
degree 3. The latter class downstairs is the boundary of
the former class upstairs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Finset DC
open scoped Classical

def rowTail (s : Finset ℕ) := s.erase (rowHead s)

theorem rowTail_sub (s) : rowTail s ⊆ s := erase_subset ..

theorem head_mem {s : Finset ℕ} (h : s.Nonempty) : rowHead s ∈ s := by
  simp [rowHead,h,min'_mem]

theorem card_rowTail {s : Finset ℕ} (h : s.Nonempty) : #(rowTail s) = #s - 1 :=
  card_erase_of_mem (head_mem h)

theorem head_le {s : Finset ℕ} {j} (hj : j ∈ s) : rowHead s ≤ j := by
  rw [rowHead,dite_eq_left (show s.Nonempty from ⟨j,hj⟩)]
  exact min'_le s j hj

theorem head_erase {s : Finset ℕ} (h : s.Nonempty) {i} (hi : i ≠ rowHead s) :
    rowHead (s.erase i) = rowHead s :=
  rowHead_eq (mem_erase.mpr ⟨hi.symm,head_mem h⟩) (fun _ m => head_le (mem_of_mem_erase m))

theorem sign_head (s) : Cell.sign s (rowHead s) = 1 := by
  have e : {j ∈ s | j < rowHead s} = ∅ :=
    filter_false_of_mem (fun _ m => not_lt_of_ge (head_le m))
  simp [Cell.sign,e]

namespace Lens

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
  {s t r : Finset ℕ} {u v : Tape C} {D E : ShortFan h}

variable (c : C × ℤ → ℤ)

/-- Scale by the value at the first vertex. -/
def tint (x : L.stage.whole) : L.stage.whole := L.stage.cochain (fun s k =>
  ⟨fun u => c (u (rowHead s)) • L.eval s u (L.stage.get k x),by
    intro u v m
    simp only [Submodule.coe_smul_of_tower]
    rw [L.eval_match m,m _ (head_mem k.ne)]⟩)

theorem trip_tint (u D s x) :
    L.trip u D s (L.tint c x) = c (u (rowHead s)) • L.trip u D s x := by
  unfold trip
  split
  next a =>
    let m := L.arr u a.2.2 a.2.1 a.1.face
    let y := L.eval s u (L.stage.get a.2.1.range x)
    change (m (c (u (rowHead s)) • y)).val D = _ • (m y).val D
    rw [map_zsmul]; rfl
  · simp

theorem tint_diff (hc : ∀ a n, c (a, n+1) = c (a, n) + 1) (x) :
    L.diff.whole.f (L.tint c (L.incl.f x)) = L.incl.f x :=
  L.trip_ext (fun u D _ _ => by
    rw [L.trip_diff,L.trip_tint,L.trip_tint,L.trip_invariant]
    unfold wind; rw [hc,Prod.mk.eta,add_smul,one_smul,add_sub_cancel_left])

theorem tint_p (x d) (h : L.stage.whole.p d x = x) :
    L.stage.whole.p d (L.tint c x) = L.tint c x :=
  L.trip_ext (fun _ _ _ _ => by
    rw [L.trip_p]
    split; rfl
    rw [L.trip_tint,← h,L.trip_p,ite_eq_right ‹_›,smul_zero])

theorem tint_d (k : InPlay J D) (l : Face J s) (a : s ⊆ D.val.face) (u x)
    (dx : L.stage.whole.d x = 0) :
    L.trip u D s (L.stage.whole.d (L.tint c x)) =
      (c (u (rowHead (rowTail s))) - c (u (rowHead s))) • L.trip u D (rowTail s) x := by
  have e : c (u (rowHead s)) • L.trip u D s (L.stage.whole.d x) = 0 := by
    rw [dx,map_zero,smul_zero]
  rw [← sub_zero (L.trip _ _ _ _),← e,L.trip_d k l a,L.trip_d k l a,
    smul_sum,← sum_sub_distrib,sum_eq_single_of_mem _ (head_mem l.ne)]
  · rw [L.trip_tint,sign_head,one_smul,one_smul,sub_smul]; rfl
  · intro i _ hi
    rw [L.trip_tint,head_erase l.ne hi,smul_comm,sub_self]

/-- Input upstairs via virtual block level. -/
structure Spark (W : Ob R) where
  path : W →ₗ[R] Block G J
  beam : W → Block G J
  p (w) : (Block G J).p 2 (path w) = path w
  d (w) : (Block G J).d (path w) = 0
  q (w) : (Block G J).p 3 (beam w) = beam w
  turn : C × ℤ → ℤ
  turn_add (a n) : turn (a, n+1) = turn (a, n) + 1
  cup (w s u D) (k : Face J s) (p : L.probe s u D) (hs : #s = 3) :
    L.e u D (G.read J D s (beam w)) =
      (turn (u (rowHead (rowTail s))) - turn (u (rowHead s))) •
        L.e u D (G.read J D (rowTail s) (path w))

namespace Spark

variable {L} {W : Ob R} (S : L.Spark W)

def lit : W →ₗ[R] L.stage.whole :=
  L.incl.f.comp (L.encode.f.comp S.path)

theorem lit_p (w) : L.stage.whole.p 2 (S.lit w) = S.lit w := by
  simp only [lit,LinearMap.comp_apply]
  rw [Hom.p_f,Hom.p_f,S.p]

theorem lit_d (w) : L.stage.whole.d (S.lit w) = 0 := by
  simp only [lit,LinearMap.comp_apply]
  rw [Hom.d_f,Hom.d_f,S.d,map_zero,map_zero]

def smoke (w) := L.encode.f (S.beam w)

theorem smoke_p (w) : L.fixedStage.whole.p 3 (S.smoke w) = S.smoke w := by
  unfold smoke
  rw [Hom.p_f,S.q]

theorem trip_lit (k : InPlay J D) (p : L.Probe u D) (a : s ⊆ D.val.face) (w) :
    L.trip u D s (S.lit w) = L.e u D (G.read J D s (S.path w)) :=
  L.trip_encode k p a _

theorem connect (w) :
    L.incl.f (S.smoke w) = L.stage.whole.d (L.tint S.turn (S.lit w)) := by
  refine L.trip_ext (fun u D k p => ?_)
  by_cases h : 3 = (#D.val.face : ℤ)
  · rw [L.tint_d _ k k.face le_rfl _ _ (S.lit_d w),S.trip_lit k p (rowTail_sub _),
      smoke,L.trip_encode k p le_rfl]
    exact S.cup w _ _ _ k.face p (by omega)
  have e : L.stage.whole.d (L.tint S.turn (S.lit w)) = L.stage.whole.p 3
      (L.stage.whole.d (L.tint S.turn (S.lit w))) := by
    calc
      _ = L.stage.whole.d (L.stage.whole.p 2 (L.tint S.turn (S.lit w))) := by
        rw [L.tint_p _ _ _ (S.lit_p w)]
      _ = _ := L.stage.whole.dp 2 _
  rw [e,← S.smoke_p w,← L.incl.p_f,L.trip_p,L.trip_p,ite_eq_right h,ite_eq_right h]

theorem smoke_d (w) : L.fixedStage.whole.d (S.smoke w) = 0 := by
  apply L.incl_inj
  rw [← L.incl.d_f,S.connect,map_zero,dd]

def classMap : W →ₗ[R] L.stage.whole.H 2 where
  toFun w := L.stage.whole.cls 2 (S.lit w)
  map_add' x y := by rw [map_add,cls_add _ _ (S.lit_d x) (S.lit_d y)]
  map_smul' c x := by rw [map_smul,cls_smul _ _ _ (S.lit_d x)]; rfl

theorem boundary (w) : L.short.δ 2 3 rfl (S.classMap w) =
    L.fixedStage.whole.cls 3 (S.smoke w) := by
  have e := L.short.δ_cls 2 3 rfl (S.smoke_p w) (L.tint_p _ _ _ (S.lit_p w)) (S.connect w)
  have q : L.diff.whole.f (L.tint S.turn (S.lit w)) = S.lit w :=
    L.tint_diff _ S.turn_add _
  rwa [q] at e

theorem generate {S' : Type} [Ring S'] {r' : ℝ} {N : Germ S' r'}
    [SysAPI] (B : Decoder L N)
    (profile : Easel.Profile W L.stage.whole #J) (many : 4 < #J)
    (inj : Injective S.classMap) (x : (Block N J).H 3) :
    ∃ w, (Block N J).cls 3 (B.down (L.encode.f (S.beam w))) = x := by
  obtain ⟨a,g⟩ := B.represent 3 x
  obtain ⟨b,rfl⟩ := L.boundary_surj 2 3 rfl (profile.van 3 le_rfl (by omega)) a
  obtain ⟨w,rfl⟩ := profile.filled (by omega) S.classMap inj b
  exact ⟨w,g _ (S.smoke_p w) (S.smoke_d w) (S.boundary w).symm⟩

theorem injective {A : Easel R J} (F : L.Display u A)
    (vertex : ∀ i l, Surjective (F.into {i} l))
    (k : Face J s) (edge : #s = 2)
    (detect : ∀ w y, (∀ D p, F.showAt s k D p y = L.e u D (G.read J D s (S.path w))) →
      w = 0) : Injective S.classMap := by
  apply (injective_iff_map_eq_zero S.classMap).mpr
  intro w hw
  obtain ⟨x,hx⟩ := (cls_eq_zero _ (S.lit_p w) (S.lit_d w)).mp hw
  let r := (L.restrictLine u).whole
  let Z := L.line u
  have m : Z.get k.range (r.f (S.lit w)) ∈ (F.into s k).range := by
    rw [← hx,← r.d_f,Z.at_d]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    split
    next l =>
      obtain ⟨j,e⟩ := card_eq_one.mp (show #(s.erase i) = 1 from by
        rw [card_erase_of_mem hi,edge])
      have g : ∀ l', Surjective (F.into (s.erase i) l') := e.symm ▸ vertex j
      obtain ⟨z,hz⟩ := g _ (Z.get l (r.f x))
      rw [← hz]
      exact Submodule.smul_of_tower_mem _ _ ⟨_,(F.pipe.comm (erase_subset i s) _ k z).symm⟩
    next => exact Submodule.zero_mem _
  obtain ⟨y,ey⟩ := m
  rw [(L.restrictLine u).cx_get] at ey
  refine detect w y (fun D p => ?_)
  obtain rfl := L.face p
  rw [← F.read,ey,← S.trip_lit k.sub p le_rfl,L.trip_at k p]
  rfl

end Spark
end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
