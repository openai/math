module

import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig.Stitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Meter
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Enlarge

/-!
# Splitting the width of an inactive axis
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J] [PaletteAPI K]
  {p : Panel K} {M : Roll F J} {spin : F.Spin} (r : Rig p S M spin)
  {x y : ℕ} {e : Seam K} {a b c : Poles K} (ac : a ≤ c) (bc : b ≤ c)
  {A : Set ℕ} {η : ℝ} (hη : 0 < η)

open Function
open scoped Classical

structure Notch (F : Fabric R (HD I K)) (p : Panel K) (a b c o : Poles K) (z : ℕ)
    (α β : HD I K) : Prop where
  ac : a ≤ c
  bc : b ≤ c
  ca (t) : offset I c t = offset I a t + α
  cb (t) : offset I c t = offset I b t + β
  corner (t) : offset I a t - β = offset I o t
  crt : F.CRT α β
  zero : width p.b o z = 0
  side (i) : 0 ≤ width p.b o i

variable [Fabric.ForestTheorem]
  {z : ℕ} {o : Poles K} {α β : HD I K}
  (q : Notch F p a b c o z α β)

include r q

omit [PaletteAPI K] [Fabric.ForestTheorem] in
private lemma upper {T : Finset ℕ} {k} {d : HD I K} (w : Purse p o x d)
    (tr : LoomTree (hRoad I K) T k) (hx : x ∈ T) :
    (F.slot k d).Van 2 := by
  have m := tr.upper r.use.boost r.use.loom.ok (Skirts.unary w.flat)
    {x} hx (Finset.mem_singleton_self _)
  refine m (fun i hi _ => ?_) _ (by simp)
  rw [w.side i (by simpa using hi)]
  simpa [Panel.bed] using hbc_mono (I:=I) (q.side i)

omit [PaletteAPI K] in
lemma leaf_zero (xz : x ≠ z) {d : HD I K} (w : Purse p o x d) :
    (F.slot ∅ d).Van 1 ∧ (F.slot ∅ d).Van 2 :=
  ⟨freeze_zero r.use.loom w xz q.zero _ (by decide),
    r.upper q w (LoomTree.nil x) (by simp)⟩

private lemma edge_zero (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (he : Heavy (burden p o y) e) (n) :
    (F.slot (edge x y e) (nest S (offset I o) x n)).Van 1 ∧
    (F.slot (edge x y e) (nest S (offset I o) x n)).Van 2 := by
  have t := r.tree xy he.card
  refine ⟨?_, r.upper q (purse_nest r.pins _) t (by simp)⟩
  have eq : edge x y e = (insert (arc x y e) ∅ : Set (HD I K)) := by simp [edge,arc]
  rw [eq] at t ⊢
  have reg : F.Reg (insert (arc x y e) ∅) := r.use.loom.reg t.forest
  exact ((reg.monic (by simp)).short _).van_right _
    (r.leaf_zero q xz (purse_nest r.pins _)).1
    (freeze_one_zero r.use.loom r.pins xy he xz yz q.zero _ (by decide))

omit r [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K] [Fintype J] [DecidableEq J] [Fabric.ForestTheorem] in
private lemma split_here {k : Set (HD I K)} (hk : k.Finite) (reg : F.Reg k)
    (van : ∀ n, (F.slot k (nest S (offset I o) x n)).Van 1 ∧
      (F.slot k (nest S (offset I o) x n)).Van 2) :
    Bijective (Stack S F J q.ac q.bc x k) := by
  apply split_port q.crt hk reg (nest_anti ..) _ _ (fun _ => q.ca _) (fun _ => q.cb _)
  · filter_upwards with n
    change (F.slot k (nest S (offset I a) x n - β)).Van _
    rw [nest,q.corner]
    exact (van n).1
  · filter_upwards with n
    change (F.slot k (nest S (offset I a) x n - β)).Van _
    rw [nest,q.corner]
    exact (van n).2

omit q [PaletteAPI K] [Fabric.ForestTheorem] in
private lemma reg_empty : F.Reg ∅ := r.use.loom.reg (LoomTree.nil 0).forest

omit [PaletteAPI K] in
lemma stack_leaf_bijective (xz : x ≠ z) :
    Bijective (Stack S F J q.ac q.bc x ∅) :=
  split_here q Set.finite_empty r.reg_empty
    (fun n => r.leaf_zero q xz (purse_nest r.pins n))

lemma stack_edge_bijective (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (he : Heavy (burden p o y) e) :
    Bijective (Stack S F J q.ac q.bc x (edge x y e)) :=
  split_here q (Set.finite_singleton _) (r.use.loom.reg (r.tree xy he.card).forest)
    (r.edge_zero q xy xz yz he)

lemma split (spare : z ∉ A) :
    Bijective ((r.enlarge (A:=A) q.ac hη).coprod (r.enlarge q.bc hη)) :=
  r.split_volume _ _ _ (burden p o)
    (fun _ hx => r.stack_leaf_bijective q (ne_of_mem_of_not_mem hx spare))
    (fun _ hx _ hy xy _ he => (r.stack_edge_bijective q xy
      (ne_of_mem_of_not_mem hx spare) (ne_of_mem_of_not_mem hy spare) he).1)

omit [PaletteAPI K] in
lemma tall (xz : x ≠ z) {δ : ℝ} (cost : width p.b o x ≤ δ)
    (u v) (h : taller (S:=S) (F:=F) (J:=J) x δ q.ac u + taller x δ q.bc v = 0) :
    u = 0 ∧ v = 0 := by
  have w := purse_glimpse (S:=S) (I:=I)
    (let ⟨a,ha,ne⟩ := r.finite; ⟨a,Finset.mem_erase.mpr ⟨ne,ha⟩⟩)
    ((q.side x).trans cost) cost
  have z0 := r.leaf_zero q xz w
  have inj := (split_slot q.crt Set.finite_empty r.reg_empty
    (offset_mono q.ac (Arc.float S x δ 0)) (offset_mono q.bc _) (q.ca _) (q.cb _)
    (by rw [q.corner]; exact z0.1) (by rw [q.corner]; exact z0.2)).1
  have at_j (j) : (u j,v j) = 0 := inj (by rw [map_zero]; exact congrFun h j)
  exact ⟨funext (fun j => congrArg Prod.fst (at_j j)),
    funext (fun j => congrArg Prod.snd (at_j j))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.REC.Rig

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX RR

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma update_mono (v : Poles K) (z) : Monotone (v.update z) := by
  intro a b h i
  by_cases hi : i = z <;> simp [hi,h]

lemma width_update (b) (v : Poles K) (z p) :
    width b (v.update z p) z = b z + mass p := by
  simp [width]; rfl

lemma other (b) (v : Poles K) (a) {x z} (ne : x ≠ z) :
    width b (v.update z a) x = width b v x := by simp [width,ne]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J] {p : Panel K} {M : Roll F J} {spin : F.Spin}

namespace Rig

variable (r : Rig p S M spin)
  {v : Poles K} (w : Warm p.b v) {z : ℕ} {a b c : Pole K} (q : Split (p.b z) a b c)

include r w q

lemma notch : Notch F p (v.update z a) (v.update z b) (v.update z c)
    (v.update z (a - (c-b))) z (mark z (HP.const I (c-a))) (mark z (HP.const I (c-b))) := by
  have zero : width p.b (v.update z (a - (c-b))) z = 0 := by
    rw [width_update,map_sub]
    have t := q.zero
    rw [map_sub _ c a] at t
    linarith
  refine ⟨update_mono _ _ q.le₁, update_mono _ _ q.le₂,
    offset_diff _ _ _ _, offset_diff _ _ _ _, ?_, r.use.loom.covered _ ?_, zero, ?_⟩
  · intro t
    rw [offset_diff v z (a - (c-b)) a, sub_sub_cancel, add_sub_cancel_right]
  · rw [hpc_inf, show _ = _ from q.apart, map_zero]
  · intro i
    rcases eq_or_ne i z with rfl|ne
    · rw [zero]
    · rw [other _ _ _ ne]; exact (w i).le

end Rig

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
