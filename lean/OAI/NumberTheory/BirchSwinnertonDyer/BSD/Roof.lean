module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Slim

/-!
# Packing rectangular paths in layers

Consider paths involving only projections whose sources fit
together as a roof. We control depth here, the maximum number of
steps on one axis. The other relevant size is horizontal: such a
path using linearly many axes will satisfy our cost estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Box
open P5

variable {I J P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable {C : Type*} [Category* C] [Preadditive C]
variable (V : Box I r ⥤ C) [Binary V]
variable {D E F G : Box I r} {u : Route I P}

structure Roof (D : Box I r) (s : Set I) (n : ℕ) (u : Route I P) : Prop where
  off : ∀ i, i ∉ s → u i = []
  nodes : ∀ i, ∀ q ∈ u i, q.top = D i
  depth : ∀ i, (u i).length ≤ n

def Packed (D : Box I r) (s : Set I) (n : ℕ) (f : V.obj E ⟶ V.obj F) : Prop :=
  ∃ u, Roof D s n u ∧ ∃ h : u.Valid E F, f = h.eval V

namespace Packed
variable {s : Set I} {n m : ℕ}

lemma inc (e : E ≤ F) :
    Packed V D s 0 (inc V e) :=
  ⟨base,⟨by simp, by simp, by simp⟩,valid_base.mpr e,(Valid.eval_base ..).symm⟩

lemma proj {i : I} (h : Split i E F G) (hi : i ∈ s) (eq : E i = D i) :
    Packed V D s 1 (h.proj V) := by
  refine ⟨_,⟨fun j k => step_of_ne (by rintro rfl; contradiction) _,?_,?_⟩,
    h.valid_node,(h.eval_node V).symm⟩
  · intro j
    by_cases hj : j = i
    · simp [hj]; exact eq
    simp [hj]
  · intro j
    by_cases hj : j = i <;> simp [hj]

variable {V} {f : V.obj E ⟶ V.obj F} {g : V.obj F ⟶ V.obj G}

lemma mono (h : Packed V D s n f) {t} (l : s ⊆ t) (k : n ≤ m) :
    Packed V D t m f :=
  let ⟨_,a,b⟩ := h
  ⟨_,⟨fun i hi => a.off i (mt (@l i) hi), a.nodes, fun i => (a.depth i).trans k⟩,b⟩

lemma comp (a : Packed V D s n f) (b : Packed V D s m g) :
    Packed V D s (n+m) (f ≫ g) := by
  obtain ⟨_,a,u,rfl⟩ := a
  obtain ⟨_,b,v,rfl⟩ := b
  refine ⟨_,⟨fun i h => by simp [a.off i h, b.off i h], ?_,fun i => ?_⟩,
    u.append v,Valid.eval_eval ..⟩
  · exact fun i q h => (List.mem_append.mp h).elim (a.nodes i q) (b.nodes i q)
  · simpa using add_le_add (a.depth i) (b.depth i)

end Packed

section Assemble

variable (k : J ↪ I) (a : J → Route I P) (h : ∀ j, (a j).Valid E E)
variable (off : ∀ j i, i ≠ k j → a j i = [])
include off

private lemma glue (l : List J) (nd : l.Nodup) :
    ∃ u : Route I P, (∀ j ∈ l, u (k j) = a j (k j)) ∧
      (∀ i, (∀ j ∈ l, i ≠ k j) → u i = []) ∧
      ∃ v : u.Valid E E,
        List.prod (α := End (V.obj E)) (l.map fun j => (h j).eval V) = v.eval V := by
  induction l with
  | nil =>
    exact ⟨base, by simp, by simp, valid_base.mpr le_rfl, by simp [Valid.eval_base,End.one_def]⟩
  | cons j l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨u,b,c,v,e⟩ := ih d
    refine ⟨_,?_,?_,v.append (h j),?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | m
      · rw [append_apply,c (k i) (fun _ x y => n (k.injective y ▸ x))]
        rfl
      rw [append_apply,b i m,off j (k i) (fun z => n (k.injective z ▸ m)),List.append_nil]
    · intro i f
      rw [append_apply,c _ (fun j m => f j (List.mem_cons_of_mem _ m)),off _ _ (f _ (by simp))]
      rfl
    · erw [List.map_cons,List.prod_cons,e]
      exact v.eval_eval ..

variable [Fintype J]

lemma merge :
    ∃ u : Route I P, (∀ j, u (k j) = a j (k j)) ∧
      (∀ i ∉ Set.range k, u i = []) ∧
      ∃ v : u.Valid E E,
        (nprod (M := End _) Finset.univ (fun j => (h j).eval V) : End _) = v.eval V := by
  obtain ⟨u,b,c,v⟩ := glue V k a h off Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨u,fun j => b j (by simp),fun i n => c i (fun j _ e => n ⟨j,e.symm⟩),v⟩

end Assemble

lemma Packed.prod [Fintype J] (k : J ↪ I) {n : ℕ} {f : J → End (V.obj E)}
    (p : ∀ j, Packed V D {k j} n (f j)) :
    Packed V D (Set.range k) n (nprod Finset.univ f) := by
  choose a b h e using p
  obtain ⟨u,c,d,v,w⟩ := merge V k a h (fun j => (b j).off)
  have l : f = fun j => (h j).eval V := funext e
  refine ⟨u,⟨d,?_,?_⟩, v, by rw [l]; exact w⟩
  · intro i
    by_cases m : i ∈ Set.range k
    · obtain ⟨j,rfl⟩ := m
      rw [c]
      exact (b j).nodes _
    simp [d i m]
  · intro i
    by_cases m : i ∈ Set.range k
    · obtain ⟨j,rfl⟩ := m
      rw [c]
      exact (b j).depth _
    simp [d i m]

namespace Roof
variable {s : Set I} {n : ℕ}

lemma through (p : P) (l : List (Node P)) (h : ∀ q ∈ l, q.top = p) :
    Through l p p := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    obtain rfl := h q (by simp)
    exact ⟨le_rfl, (ih (fun x m => h x (by simp [m]))).mono q.split.left le_rfl⟩

lemma valid (h : Roof D s n u) : u.Valid D D :=
  fun i => through _ _ (h.nodes i)

/-- Fill to the roof before rather than after a packed route. -/
lemma spread (h : Roof D s n u) (v : u.Valid E F)
    (e : E ≤ D) (f : F ≤ D) :
    v.eval V ≫ inc V f = inc V e ≫ h.valid.eval V := by
  rw [Valid.eval_inc, Valid.inc_eval]

lemma zero (h : Roof D s 0 u) : h.valid.eval V = 𝟙 _ := by
  have e : u = base := ext fun i => by simpa using h.depth i
  subst u
  rw [Valid.eval_base,inc_id]

def rest (u : Route I P) : Route I P :=
  u.zip u (fun _ l _ => l.tail) (fun _ => rfl)

lemma next (h : Roof D s (n+1) u) : Roof D s n (rest u) where
  off i k := by simp [rest,h.off i k]
  nodes i q m := h.nodes i q (List.mem_of_mem_tail m)
  depth i := by simpa [rest,Nat.sub_le_iff_le_add] using h.depth i

lemma front (h : Roof D s n u) (i : I) :
    ∃ (a : Route I P) (v : a.Valid D D),
      Fired V i (v.eval V) ∧ a i ++ rest u i = u i ∧
      ∀ j ≠ i, a j = [] := by
  cases e : u i with
  | nil =>
    refine ⟨base, valid_base.mpr le_rfl, ?_, by simp [rest,e], fun _ _ => rfl⟩
    rw [Valid.eval_base,inc_id]
    exact .skip ..
  | cons q _ =>
    have t := h.nodes i q (by simp [e])
    have w : Split i D (D.update i q.left) (D.update i q.right) := by
      simpa [t] using q.split.update D i
    have p : w.node = q := by
      cases q; simp [Split.node,t.symm]
    refine ⟨_, w.valid_node.mono le_rfl w.left, ?_, by simp [rest,p,e],fun j k => step_of_ne k _⟩
    rw [← Valid.eval_inc V w.valid_node w.left,w.eval_node V]
    exact w.fired V

lemma split [Fintype J] (k : J ↪ I) (h : Roof D (Set.range k) (n+1) u) :
    ∃ f : J → End (V.obj D), (∀ j, Fired V (k j) (f j)) ∧
      h.valid.eval V = nprod Finset.univ f ≫ h.next.valid.eval V := by
  choose a v p l r using fun j => h.front V (k j)
  obtain ⟨b,b₁,b₂,w,e⟩ := merge V k a v r
  refine ⟨_,p,?_⟩
  erw [e,Valid.eval_eval]
  symm
  refine Valid.eval_congr _ _ _ (ext fun i => ?_)
  rw [append_apply]
  by_cases m : i ∈ Set.range k
  · obtain ⟨j,rfl⟩ := m
    rw [b₁,l]
  simp [b₂ i m,h.off i m,h.next.off i m]

end Roof
end BSD.P2.Box

namespace BSD.P5
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Box Probe

lemma price_lat {P : Probe} [P.Saturated] {X Y : Lat P} (f : X ⟶ Y) (s b) :
    price f s b ↔ 0 ≤ b ∧ ocost f.arch s ≤ ENNReal.ofReal b :=
  price_iff_ocost

variable {R : Realization}

lemma inc_price {D E : R.Rect} (e : D ≤ E) :
    price (inc R.VDiagram e) 0 0 :=
  (price_lat ..).mpr ⟨le_rfl,(R.VDiagram_ocost _).le.trans bot_le⟩

lemma price_comp_inc {D E : R.Rect} (e : D ≤ E) {X}
    (f : X ⟶ R.VDiagram.obj D) (s b) :
    price (f ≫ inc R.VDiagram e) s b ↔ price f s b := by
  rw [price_lat,price_lat,Lat.comp_arch,Ban.ocost_preimage,Ban.ocost_preimage,
    Ban.comp_hom,RAb.Part.preimage_comp]
  rw [show ∀ t, ((R.VDiagram.obj E).arch.ball t).preimage (inc R.VDiagram e).arch.hom =
      (R.VDiagram.obj D).arch.ball t from
    Stone.Privacy.archMap_ball (R.field_mono e) (R.q_le_field D)]

variable {I : Type*} {t : I → ℝ} {D E F : I → R.Rect}

lemma affordable_tag_inc {r : Rate} {a : I → ℝ} (e : ∀ i, D i ≤ E i) :
    Affordable r t (fun i => tag (a i) (inc R.VDiagram (e i))) := by
  refine .of_price (.const _ _ 0) fun i => ?_
  rw [price_tag,mul_zero]
  exact ⟨le_rfl,inc_price _⟩

variable [R.World] {J : I → Type} [∀ i, Fintype (J i)] {n : ℕ}

lemma subQ_roof (k : ∀ i, J i ↪ ℝ)
    (sz : Lin t (fun i => Fintype.card (J i)))
    {u : I → Route ℝ Pole}
    (h : ∀ i, Roof (D i) (Set.range (k i)) n (u i)) :
    SubQ t (fun i => tag (D i).volume ((h i).valid.eval R.VDiagram)) := by
  induction n generalizing u with
  | zero => exact (Affordable.id _).congr (fun i => ((h i).zero R.VDiagram).symm)
  | succ n ih =>
    choose f hf e using fun i => (h i).split R.VDiagram (k i)
    exact ((subQ_layer sz k hf).comp (ih (fun i => (h i).next))).congr (fun i => (e i).symm)

/-- A bounded-depth packed route, normalized to the roof. -/
lemma subQ_packed (k : ∀ i, J i ↪ ℝ)
    (sz : Lin t (fun i => Fintype.card (J i)))
    {f : ∀ i, R.V (E i) ⟶ R.V (F i)}
    (l : ∀ i, E i ≤ D i) (r : ∀ i, F i ≤ D i)
    (p : ∀ i, Packed R.VDiagram (D i) (Set.range (k i)) n (f i)) :
    SubQ t (fun i => tag (D i).volume (f i)) := by
  choose u h v e using p
  have a := (affordable_tag_inc l).comp (subQ_roof k sz h)
  intro M
  obtain ⟨s,g,b⟩ := a M
  refine ⟨s,g,fun i => ?_⟩
  erw [price_tag,e i,← price_comp_inc (r i),(h i).spread _ _ (l i) (r i)]
  exact price_tag.mp (b i)

lemma subQ_packed' {s : I → Set ℝ} (fin : ∀ i, (s i).Finite)
    (sz : Lin t (fun i => (s i).ncard))
    (vol : ExpLin t (fun i => (D i).volume))
    {f : ∀ i, R.V (E i) ⟶ R.V (F i)}
    (l : ∀ i, E i ≤ D i) (r : ∀ i, F i ≤ D i)
    (p : ∀ i, Packed R.VDiagram (D i) (s i) n (f i)) :
    SubQ t f := by
  let := fun i => (fin i).fintype
  refine Affordable.untag (subQ_packed (n:=n)
    (fun i => Function.Embedding.subtype (· ∈ s i)) ?_ l r (fun i => ?_)) vol
  · simpa using sz
  · simpa using p i

end BSD.P5

namespace BSD.P2.Box.Slim

open P5 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World] {I : Type} {t : I → ℝ} {D E : I → R.Rect}

lemma col_subQ (h : Slim t D) (k : ∀ i, (D i).Index) :
    SubQ t (fun i => c R.VDiagram (D i) (k i)) :=
  subQ_packed' (n:=1) (fun _ => finite_live _) h.size h.capacity
    (fun _ => le_sup_left) (fun _ => le_sup_right)
    fun i => ⟨cpath _ (k i),
      ⟨fun _ j => Classical.byContradiction fun ne => j (cpath_live _ _ ne),
       fun _ _ m => (col_node _ _ _ _ m).1,
       fun _ => col_length ..⟩,
      valid_c _ _,rfl⟩

lemma row_subQ (h : Slim t D) (k : ∀ i, (D i).Index) :
    SubQ t (fun i => d R.VDiagram (D i) (k i)) :=
  subQ_packed' (n:=1) (fun _ => finite_live _) h.size h.capacity
    (fun _ => le_sup_right) (fun _ => le_sup_left)
    fun i => ⟨dpath _ (k i),
      ⟨fun _ j => Classical.byContradiction fun ne => j (dpath_live _ _ ne),
       fun _ _ m => (row_node _ _ _ _ m).1,
       fun _ => row_length ..⟩,
      valid_d _ _,rfl⟩

lemma return_subQ (h : Slim t D) (g : Slim t E) (e : ∀ i, D i ≤ E i)
    (r : ∀ i, Return (D i) (E i)) :
    SubQ t (fun i => (r i).valid.eval R.VDiagram) :=
  subQ_packed' (n:=1) (fun i => ((D i).finite_live.union (E i).finite_live))
    ((h.size.add g.size).of_le' fun i => by
      rw [Nat.abs_cast]; exact_mod_cast Set.ncard_union_le _ _)
    g.volume (fun _ => le_rfl) e fun i =>
      ⟨_,⟨fun _ j => Classical.byContradiction fun ne => j ((r i).live_subset ne),
        fun _ _ m => ((r i).node _ _ m).1,(r i).size⟩,(r i).valid,rfl⟩

end BSD.P2.Box.Slim

end OAI.NumberTheory.BirchSwinnertonDyer
