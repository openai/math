module

public import OAI.NumberTheory.Langlands.EntropySplit
public import OAI.NumberTheory.Langlands.EN.Canvas
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Plugging in factors and projecting to them

Tools for working with many meter blocks in SR. A fork is product
coordinates on a label, the two components often representing an active
part and a spectator. In a replica the nearest-split projection is
compatible with splitting off further spectator factors; this lets us
fix factors one by one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open EN Lab

variable {k : LabelKit}

/-- Product coordinates. -/
structure Tack (a b c : Lab k) where
  gate : Gate c (a.prod b)

namespace Tack

variable {a b c : Lab k} (j : Tack a b c)

abbrev l (i : c) : a := (j.gate i).1
abbrev r (i : c) : b := (j.gate i).2

abbrev prod (a b : Lab k) : Tack a b (a.prod b) := ⟨.refl _⟩

/-- Swap factors. -/
abbrev swap : Tack b a c := ⟨j.gate.trans (.swap ..)⟩

/-- Prepend a spectator, treated as part of left factor. -/
abbrev tack (y : Lab k) : Tack (y.prod a) b (y.prod c) :=
  ⟨((Gate.refl y).prod j.gate).trans (.symm (.assoc ..))⟩

variable {ab ac bc t : Lab k} {G : Geo k}

/-- Associativity diagram. -/
structure Assoc (s : Tack a b ab) (u : Tack ab c t)
    (v : Tack b c bc) (w : Tack a bc t) : Prop where
  one i : s.l (u.l i) = w.l i
  two i : s.r (u.l i) = v.l (w.r i)
  three i : u.r i = v.r (w.r i)


/-- Interchange spectators. -/
structure Square (s : Tack a b ab) (u : Tack ab c t)
    (v : Tack a c ac) (w : Tack ac b t) : Prop where
  one i : s.l (u.l i) = v.l (w.l i)
  two i : s.r (u.l i) = w.r i
  three i : u.r i = v.r (w.l i)

lemma Square.symm {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack a c ac} {w : Tack ac b t}
    (h : Square s u v w) : Square v w s u :=
  ⟨fun i => (h.one i).symm, fun i => (h.three i).symm, fun i => (h.two i).symm⟩

lemma Assoc.tack {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack b c bc} {w : Tack a bc t} (h : Assoc s u v w) (y) :
    Assoc (s.tack y) (u.tack y) v (w.tack y) :=
  ⟨fun i => Prod.ext rfl (h.one i.2), fun i => h.two i.2, fun i => h.three i.2⟩

lemma Square.tack {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack a c ac} {w : Tack ac b t} (h : Square s u v w) (y) :
    Square (s.tack y) (u.tack y) (v.tack y) (w.tack y) :=
  ⟨fun i => Prod.ext rfl (h.one i.2), fun i => h.two i.2, fun i => h.three i.2⟩

lemma tack_assoc (y) :
    Assoc (prod y _) (j.tack y) j (prod y _) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def merge (x : State G a) (y : State G b) : State G c :=
  push j.gate.symm (x ⊗ₑ y)

def project (x : State G c) : State G a × State G b :=
  split (push j.gate x)

/-- Split and replace right factor by m. -/
def lock (m : State G b) (x : State G c) : State G c :=
  j.merge (j.project x).1 m

variable (x : State G a) (y : State G b)

lemma tile_merge {I : Type*} (f : I → c) :
    tile f (j.merge x y) = tile (fun i => j.l (f i)) x * tile (fun i => j.r (f i)) y := by
  rw [merge, tile_push, tile_tens]; rfl

@[simp] lemma merge_zero : j.merge (G := G) 0 0 = 0 := by simp [merge]

@[simp] lemma merge_prod : (prod _ _).merge x y = x ⊗ₑ y := G.act_refl _

@[simp] lemma push_merge : push j.gate (j.merge x y) = x ⊗ₑ y := by simp [merge]

@[simp] lemma project_merge : j.project (j.merge x y) = (x,y) := by simp [project]

@[simp] lemma merge_swap : j.swap.merge y x = j.merge x y := by
  rw [← tile_id_eq, tile_merge, tile_merge, mul_comm]
  rfl

lemma dist_merge_sq (x' : State G a) (y' : State G b) :
    dist (j.merge x y) (j.merge x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [merge, merge, dist_push]; exact G.dist_prod ..


lemma Assoc.merge {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack b c bc} {w : Tack a bc t} (h : Assoc s u v w)
    (x : State G a) (y : State G b) (z : State G c) :
    u.merge (s.merge x y) z = w.merge x (v.merge y z) := by
  rw [← tile_id_eq]
  simp only [tile_merge, id_eq, h.one, h.two, h.three, mul_assoc]

lemma Square.merge {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack a c ac} {w : Tack ac b t} (h : Square s u v w)
    (x : State G a) (y : State G b) (z : State G c) :
    u.merge (s.merge x y) z = w.merge (v.merge x z) y := by
  rw [← tile_id_eq]
  simp only [tile_merge, id_eq, h.one, h.two, h.three]
  exact mul_right_comm ..

variable (P : State G c)

lemma obtuse :
    dist (j.merge x y) (j.merge (j.project P).1 (j.project P).2) ^ 2 +
      dist P (j.merge (j.project P).1 (j.project P).2) ^ 2 ≤ dist (j.merge x y) P ^ 2 := by
  rw [← dist_push j.gate (j.merge x y) P, ← dist_push j.gate P, ← dist_push j.gate (j.merge x y)]
  simp only [push_merge]
  have := splitProj_obtuse (push j.gate P) (isSplit_tens x y)
  rw [add_comm, dist_comm (x ⊗ₑ y), dist_comm (x ⊗ₑ y)]
  exact this

lemma lock_penalty :
    dist (j.merge x y) (j.lock y P)^2 + dist P (j.lock y P)^2/2 ≤
      dist (j.merge x y) P^2 := by
  have ho := j.obtuse x y P
  rw [dist_merge_sq] at ho
  let t := j.merge (j.project P).1 (j.project P).2
  have h := dist_triangle P t (j.lock y P)
  have hs : dist t (j.lock y P)^2 = dist y (j.project P).2^2 := by
    rw [dist_comm y, lock, dist_merge_sq, dist_self]; ring
  rw [show dist (j.merge x y) (j.lock y P)^2 = dist x (j.project P).1^2 from by
    rw [lock, dist_merge_sq, dist_self]; ring]
  have hx := sq_nonneg (dist P t - dist t (j.lock y P))
  have hy := pow_le_pow_left₀ dist_nonneg h 2
  linarith

lemma dist_left_le (P' : State G c) :
    dist (j.project P).1 (j.project P').1 ≤ dist P P' :=
  (dist_split_fst_le ..).trans (dist_push ..).le

lemma dist_right_le (P' : State G c) :
    dist (j.project P).2 (j.project P').2 ≤ dist P P' :=
  (dist_split_snd_le ..).trans (dist_push ..).le


section
variable [Split G] {s : Tack a b ab} {u : Tack ab c t}
    {v : Tack a c ac} {w : Tack ac b t}

lemma Square.project (h : Square s u v w) (z : State G ab) (P : State G c) :
    w.project (u.merge z P) = (v.merge (s.project z).1 P, (s.project z).2) := by
  have hg :
      push w.gate (u.merge z P) =
      push (v.gate.symm.prod (Gate.prodUnit b))
        (push (Gate.shuffle a b c k.unit)
          (push s.gate z ⊗ₑ (P ⊗ₑ 0))) := by
    apply tile_injective w.gate.surjective
    simp only [tile_push, w.gate.symm_apply_apply, tile_merge, tile_tens]
    change _ = tile (fun i => s.gate.symm (v.l (w.l i), w.r i)) z *
      (tile (fun i => v.r (w.l i)) P * 1)
    have h' (i) : s.gate.symm (v.l (w.l i), w.r i) = u.l i := by
      rw [← h.one, ← h.two]
      exact s.gate.symm_apply_apply _
    simp only [h', ← h.three, mul_one]
  rw [Tack.project, hg, split_push_prod, Split.grouped, split_tens]
  exact Prod.ext rfl (G.act_unit _)


lemma Square.lock (h : Square s u v w) (z : State G ab) (P : State G c) (y : State G b) :
    w.lock y (u.merge z P) = u.merge (s.lock y z) P := by
  rw [Tack.lock, h.project, Tack.lock]
  exact (h.merge ..).symm

end


lemma dist_merge_left (y : State G b) (x x' : State G a) :
    dist (j.merge x y) (j.merge x' y) = dist x x' := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_merge_sq, dist_self]
  ring

lemma dist_merge_right (x : State G a) (y y' : State G b) :
    dist (j.merge x y) (j.merge x y') = dist y y' := by
  simpa only [merge_swap] using j.swap.dist_merge_left x y y'

end Tack
end OAI.NumberTheory.Langlands.BlochKato.SR

