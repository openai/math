module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Binocular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Arms

/-!
# Comparing two insertions

* Own axis. Bleaching there when hit always clears insertion if it's
  at largest cutoff; tint it out first.
* On joint markers, bleach also the other axis. This uses a square of
  bleaching the two axes in either order; three corners are shorter.
* Thus compare two insertions on joint markers and hence jointly (the
  short marker test).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 Log SharedCat Short BSD.Bound Lantern
open scoped Kronecker

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α}
    (C : Catalog R M n) (j : Job R M n b I (.ordinary R))

namespace Job

def Peak : Prop := ∀ i, (j.P i).Ceiling j.x (j.c i)

def wick : Span b.u :=
  ⟨_, add_nonneg (j.margin_nonneg j.x)
    (add_nonneg (j.margin_nonneg j.x) (map_nonneg j.hc.mult zero_le_one))⟩

lemma hitBleach (i) : (j.P i).Hit j.x (j.c i) :=
  ⟨j.a,_,by simp [P],le_rfl⟩

lemma ok_bleach {y : I} {d : α → ℝ} (hh : ∀ i, (j.P i).Hit y (d i)) :
    M.OK n b j.B (fun i => (j.P i).bleach y (d i)) :=
  (j.validP.bleach y d).ok fun i =>
    le_trans (Nat.cast_le.mpr (by
      have := (hh i).length_lt
      rw [show (j.P i).length = 1 + (j.O i).length by simp [P]] at this
      omega)) (j.ok.length i)

variable {j}

lemma Peak.pull (h : j.Peak) (q : β → α) : (j.pull q).Peak :=
  fun i => h (q i)

lemma Peak.slate (h : j.Peak) : Slate j.c (j.margin j.x) :=
  j.validP.ctrl.tab_scale _ h

lemma Peak.wick (h : j.Peak) : Slate j.c j.wick.val :=
  h.slate.add (h.slate.add (Slate.mult ..))

end Job

variable {j} [Finite I] [LinearOrder I] {X : j.Disc}

namespace Job

lemma Peak.course (p : j.Peak) : j.Course C :=
  ⟨p.slate,fun q => arms C (j.pull q)⟩

lemma Peak.launch (p : j.Peak) : ∃ X : j.Disc, Snow C X :=
  (p.course C).snow

variable {C}

lemma Snow.sturdy (x : Snow C X) : X.Sturdy j.margin :=
  ⟨x.frame,fun q => let ⟨_,y,k⟩ := x.pull q; ⟨_,k,y.frame⟩⟩

lemma Snow.strong (x : Snow C X) : X.Strong j.margin :=
  ⟨x.frame,fun q => let ⟨_,y,k⟩ := x.pull q; ⟨_,k,y.sturdy⟩⟩

section X
variable {d : α → ℝ}
    (hh : ∀ i, (j.P i).Hit j.x (d i))
    (p : j.Peak)

omit [Finite I] [LinearOrder I] in
private lemma same (p : j.Peak) (hh : ∀ i, (j.P i).Hit j.x (d i)) (i) :
    (j.P i).bleach j.x (d i) = (j.P₀ i).bleach j.x (d i) := by
  simp [P,P₀,WW.bleach_ins,(hh i).le (p i)]

omit [Finite I] [LinearOrder I] in
private lemma pop_bleach (i) (e : ℝ) (l : e ≤ j.c i) (q) (g) :
    (Wash.bleach (j.P₀ i) j.x e).hom.op.mat q g * (j.pop i).hom.op.mat q g =
      (Wash.bleach (j.P i) j.x e).hom.op.mat q g := by
  unfold pop P₀ P
  rw [Wash.bleach_hom_mat, Wash.pop_hom_mat, Wash.bleach_hom_mat,
    WW.bleachMat_mul, WW.bleachMat_mul, WW.bleachMat_base,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    WW.bleachMat_all (w := Wrd.ins ..)]
  · rfl
  · simp [WW.Bleaching,l]

include p in
lemma Snow.own (k : C.Pure) (x : Snow C X)
    (hd : Lin b.u d) {s : Span b.u} (hs : Slate d s.val) :
    X.Bleaches j.x d s (C.urn (j.ok_bleach hh)) := by
  have l i := (hh i).le (p i)
  have t := x.tints (hs.mono l)
  have z := k (j.ok₀.bleach j.x d)
  have w := (k (j.ok_bleach hh)).weaveImpl z
    (fun i => .ofEq (same p hh i))
  refine t.of_tints (w.on (j.safe s)) (j.reads s)
    ((k j.ok₀).bleachesImpl _ hd hs z) ?_
  intro i q g
  change _ = (1 : Matrix (j.P i).ι (j.P i).ι ℤ).castInt _ * _
  rw [Matrix.castInt_one, Matrix.one_mul]
  exact pop_bleach i (d i) (l i) q g

end X

section Y
variable (p : j.Peak) (k : C.Pure) (x : Snow C X)
    {y : I} {d : α → ℝ}
    (hh : ∀ i, (j.P i).Hit y (d i))
    (hd : Lin b.u d) {s : Span b.u} (hs : Slate d s.val)
include p k x hd hs

lemma Snow.paired (ne : j.x ≠ y) :
    X.Tints (C.urn (j.ok_bleach hh)) (Panel.safe_windows ne.symm s j.wick)
      (fun i => Wash.bleach (j.P i) y (d i)) := by
  have tx := k (j.ok_bleach j.hitBleach)
  have ty := k (j.ok_bleach hh)
  have safe := Panel.safe_windows (b := b) ne.symm s j.wick
  have hx : (Panel.beacon j.x j.wick).cuts ⊆ ((Panel.beacon y s).flag j.x j.wick).cuts :=
    fun _ h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
  have hxy := k ((j.ok_bleach j.hitBleach).bleach y d)
  have hyx := k ((j.ok_bleach hh).bleach j.x j.c)
  have l := (x.own j.hitBleach p k j.hc p.wick).enlarge safe hx
  have r := (ty.bleachesImpl _ j.hc p.wick hyx).enlarge safe hx
  have btm := (tx.bleachesImpl _ hd hs hxy).enlarge safe (fun _ h => List.mem_cons.mpr (.inr h))
  have eqv := ((hxy.weaveImpl hyx
    (fun i => .ofEq (WW.bleach_comm ..))).on safe).mono (Set.empty_subset _) btm.active
  refine l.of_tints r btm.active (btm.trans eqv) ?_
  intro i q g
  change ((1 : Matrix (j.P i).ι (j.P i).ι ℤ).castInt _ * _) * _ = _
  rw [Matrix.castInt_one, Matrix.one_mul]
  exact WW.bleachMat_comm (j.P i) _ _ _ _ _ _ _ ne

end Y

/-- Snow on its own axis, in abstract form so the block can be shared. -/
structure Ridge (M : ModelPlan) {B : α → AxBlock ℝ I} {w : α → Wrd I}
    (u : Urn R b B w) (y : I) (c : α → ℝ) : Prop where
  ctrl : WrdCtrl b.u w
  strong : u.Strong (ctrl.tab M.cost)
  lin : Lin b.u c
  slate : Slate c (ctrl.tab M.cost y)
  hit : ∀ i, (w i).Hit y (c i)
  own : ∀ {d} (_ : Lin b.u d) (_ : ∀ i, (w i).Hit y (d i))
    {s : Span b.u} (_ : Slate d s.val), ∃ t, Urn.Pure t M.cost ∧ u.Bleaches y d s t

lemma Snow.ridge (p : j.Peak) (k : C.Pure) (x : Snow C X) :
    Ridge M X j.x j.c :=
  ⟨j.validP.ctrl,x.strong,j.hc,p.slate,j.hitBleach, fun hd hh _ hs =>
    ⟨_,k (j.ok_bleach hh),x.own hh p k hd hs⟩⟩

variable (p : j.Peak) (k : C.Pure) (x : Snow C X)
    {y : I} (ne : j.x ≠ y)
    {v : α → Wrd I} {c : α → ℝ} {Y : Urn R b j.B v}
    (r : Ridge M Y y c) (e : ∀ i, WW.Weave (j.P i) (v i))
include p k x ne r

lemma Snow.link :
    X.Tints Y Panel.safe_nil (fun i => Wash.weave ∅ (e i)) := by
  have eq : j.margin = r.ctrl.tab M.cost :=
    j.ctrl.tab_perm _ _ (fun i => (e i).perm)
  let m := j.margin y
  let s : Span b.u :=
    ⟨m + (m + r.lin.mult 1), add_nonneg (j.margin_nonneg _)
      (add_nonneg (j.margin_nonneg _) (map_nonneg _ zero_le_one))⟩
  have sm : Slate c (j.margin y) := (congrFun eq.symm y) ▸ r.slate
  have hs : Slate c s.val := sm.add (sm.add (Slate.mult ..))
  have hh i := (WW.hit_perm (e i).perm).mpr (r.hit i)
  obtain ⟨_,pure,tint⟩ := r.own r.lin r.hit hs
  have w := (k (j.ok_bleach hh)).weaveImpl pure (fun i => (e i).bleach _ _)
  have h := Panel.safe_windows (b := b) ne.symm s j.wick
  exact Urn.compare_windows ne.symm r.lin j.hc le_rfl le_rfl x.strong
    (eq.symm ▸ r.strong)
    ((x.paired p k hh r.lin hs ne).of_tints
      (tint.enlarge h (fun _ hz => List.mem_cons.mpr (.inr hz)))
      (openOn_empty R j.B _) (w.on h) (fun i _ _ => (e i).uniform.bleachMat _ _ _ _))

include e in
lemma Snow.cross {d : α → ℝ}
    (hh : ∀ i, (j.P i).Hit y (d i)) (hd : Lin b.u d)
    {s : Span b.u} (hs : Slate d s.val) :
    X.Bleaches y d s (C.urn (j.ok_bleach hh)) := by
  obtain ⟨_,pure,tint⟩ := r.own hd (fun i => (WW.hit_perm (e i).perm).mp (hh i)) hs
  have w := (k (j.ok_bleach hh)).weaveImpl pure (fun i => (e i).bleach _ _)
  have h := Panel.safe_beacon (b := b) y s
  exact ((x.link p k ne r e).on h).of_tints (w.on h) tint.active tint
    (fun i _ _ => ((e i).uniform.bleachMat _ _ _ _).symm)

end Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
