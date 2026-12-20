module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Map

/-!
# Blocks and graphs

Cut calculus in a biproduct. Regularity of images/preimages via the graph.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} (P : Carpet S) {A B C : S.Obj}

section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}

lemma block_swap (x y) : P.block i j x y = P.block j i y x :=
  sup_comm ..

lemma block_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    P.block i j x y ≤ P.block i j x' y' :=
  sup_le_sup (P.monotone_map i hx) (P.monotone_map j hy)

@[simp] lemma block_bot_right (x) : P.block i j x ⊥ = P.map i x := by simp [block]
@[simp] lemma block_bot_left (y) : P.block i j ⊥ y = P.map j y := by simp [block]

lemma block_sup (x x' y y') :
    P.block i j (x ⊔ x') (y ⊔ y') = P.block i j x y ⊔ P.block i j x' y' := by
  simp only [block, P.map_sup]
  exact sup_sup_sup_comm ..

variable (d : S.Double i j p q)
include d

lemma map_block_fst (x y) : P.map p (P.block i j x y) = x := by
  rw [block, P.map_sup, ← P.map_comp, ← P.map_comp, d.pi, d.pj]
  simp

lemma map_block_snd (x y) : P.map q (P.block i j x y) = y := by
  rw [P.block_swap, P.map_block_fst d.swap]

lemma le_block (z x y) :
    z ≤ P.block i j x y ↔ P.map p z ≤ x ∧ P.map q z ≤ y := by
  constructor
  · intro h
    exact ⟨(P.monotone_map p h).trans_eq (P.map_block_fst d x y),
      (P.monotone_map q h).trans_eq (P.map_block_snd d x y)⟩
  · rintro ⟨h₁, h₂⟩
    apply le_trans _ (P.block_mono h₁ h₂)
    simpa only [block, d.sum, P.map_id, P.map_comp] using
      P.map_add (S.comp i p) (S.comp j q) z

lemma block_le_block (x x' y y') :
    P.block i j x y ≤ P.block i j x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [P.le_block d, P.map_block_fst d, P.map_block_snd d]

lemma block_top : P.block i j ⊤ ⊤ = ⊤ :=
  top_unique ((P.le_block d ..).mpr ⟨le_top, le_top⟩)

lemma block_inf (x x' y y') :
    P.block i j (x ⊓ x') (y ⊓ y') = P.block i j x y ⊓ P.block i j x' y' :=
  eq_of_forall_le_iff fun z => by
    simp only [P.le_block d, le_inf_iff]
    exact and_and_and_comm

lemma block_top_right (x) : P.block i j x ⊤ = P.comap p x :=
  eq_of_forall_le_iff fun z => by rw [P.le_block d, P.gc]; simp

lemma block_top_left (y) : P.block i j ⊤ y = P.comap q y := by
  rw [P.block_swap, P.block_top_right d.swap]

lemma map_left_top : P.map i ⊤ = P.comap q ⊥ := by
  simpa only [block_bot_right] using P.block_top_left d ⊥

lemma map_right_top : P.map j ⊤ = P.comap p ⊥ :=
  P.map_left_top d.swap

lemma len_block (x y) : len (P.block i j x y) = len x + len y := by
  have h := len_val (P.block i j x ⊥) (P.block i j ⊥ y)
  rw [← P.block_inf d, ← P.block_sup, inf_bot_eq, bot_inf_eq, sup_bot_eq, bot_sup_eq,
    block_bot_right, block_bot_right, block_bot_left, P.map_bot, len_bot_eq, zero_add,
    P.len_map_cancel d.pi, P.len_map_cancel d.qj] at h
  exact h

omit d in
lemma axis_inf (z) :
    P.map i ⊤ ⊓ z = P.block i j (P.comap i z) ⊥ := by
  rw [block_bot_right, P.map_comap]

lemma axis_sup (z) :
    P.map i ⊤ ⊔ z = P.block i j ⊤ (P.map q z) := by
  rw [P.block_top_left d, P.comap_map, P.map_left_top d]

lemma comap_left_block (x y) : P.comap i (P.block i j x y) = x :=
  eq_of_forall_le_iff fun z => by
    rw [← P.gc, ← P.block_bot_right (j := j), P.block_le_block d]
    simp

lemma comap_right_block (x y) : P.comap j (P.block i j x y) = y := by
  rw [P.block_swap, P.comap_left_block d.swap]

lemma separate (hs : P.Split i j) {z : P.Cut C} (hz : P.Reg z) :
    P.Reg (P.comap i z) ∧ P.Reg (P.map q z) ∧
      P.deg z ≤ P.deg (P.comap i z) + P.deg (P.map q z) := by
  have ha : P.Reg (P.map i ⊤) := by
    rw [← P.block_bot_right (j := j), hs.reg]
    exact ⟨P.reg_top _, P.reg_bot _⟩
  have hu := P.reg_inf ha hz
  rw [P.axis_inf (j := j), hs.reg] at hu
  have hv := P.reg_sup ha hz
  rw [P.axis_sup d, hs.reg] at hv
  refine ⟨hu.1, hv.2, ?_⟩
  have h := P.supermod ha hz
  rw [P.axis_inf (j := j), P.axis_sup d, ← P.block_bot_right (j := j),
    hs.deg hv.1 hu.2, hs.deg hu.1 hu.2, hs.deg hv.1 hv.2] at h
  linarith only [h]

end

lemma Split.swap {P : Carpet S} {i : S.Hom A C} {j : S.Hom B C} (hs : P.Split i j) :
    P.Split j i where
  reg _ _ := by rw [P.block_swap, hs.reg, and_comm]
  deg hx hy := by rw [P.block_swap, hs.deg hy hx, add_comm]

lemma len_plus (x : P.Cut A) (y : P.Cut B) :
    len (P.plus x y) = len x + len y :=
  P.len_block (S.double A B) x y

lemma rk_plus (A B) : P.rk (S.plus A B) = P.rk A + P.rk B := by
  rw [rk, ← P.block_top (S.double A B), P.len_block (S.double ..)]

lemma total_block {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}
    (d : S.Double i j p q) (hs : P.Split i j) : P.total C = P.total A + P.total B := by
  rw [total, ← P.block_top d, hs.deg (P.reg_top _) (P.reg_top _)]

section
variable (f : S.Hom A B)

lemma len_graph : len (P.graph f) = P.rk A :=
  P.len_map_cancel (S.fst_pair (S.id A) f) ⊤

lemma map_fst_graph : P.map (S.fst A B) (P.graph f) = ⊤ := by
  rw [graph, ← P.map_comp, S.fst_pair, P.map_id]
lemma map_snd_graph : P.map (S.snd A B) (P.graph f) = P.map f ⊤ := by
  rw [graph, ← P.map_comp, S.snd_pair]

lemma graph_snd (x) :
    P.map (S.snd A B) (P.graph f ⊓ P.comap (S.fst A B) x) = P.map f x := by
  rw [graph, ← P.map_comap, ← P.comap_comp, S.fst_pair, P.comap_id, ← P.map_comp, S.snd_pair]

lemma graph_fst (y) :
    P.map (S.fst A B) (P.graph f ⊓ P.comap (S.snd A B) y) = P.comap f y := by
  rw [graph, ← P.map_comap, ← P.comap_comp, S.snd_pair, ← P.map_comp, S.fst_pair, P.map_id]

/-- Express image via lattice ops, preimage and graph. -/
lemma image_via_graph (x) :
    P.comap (S.inr A B) (P.comap (S.snd A B) ⊥ ⊔
      (P.graph f ⊓ P.comap (S.fst A B) x)) = P.map f x := by
  rw [← P.comap_map, ← P.comap_comp, S.snd_inr, P.comap_id, graph_snd]

lemma reg_map (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) {x : P.Cut A} (hx : P.Reg x) :
    P.Reg (P.map f x) := by
  have h : P.Reg (P.comap (S.fst A B) x) := by
    rw [← P.block_top_right (S.double A B), hs.reg]
    exact ⟨hx, P.reg_top _⟩
  rw [← graph_snd]
  exact (P.separate (S.double A B) hs (P.reg_inf hf h)).2.1

lemma reg_comap (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) {y : P.Cut B} (hy : P.Reg y) :
    P.Reg (P.comap f y) := by
  have h : P.Reg (P.comap (S.snd A B) y) := by
    rw [← P.block_top_left (S.double A B), hs.reg]
    exact ⟨P.reg_top _, hy⟩
  rw [← graph_fst]
  exact (P.separate (S.double A B).swap hs.swap (P.reg_inf hf h)).2.1

end


section
variable {i : S.Hom A C} {j : S.Hom B C} {p : S.Hom C A} {q : S.Hom C B}

/-- Projection bound for a cut whose projection on second summand preserves rank. -/
lemma proj_bound (d : S.Double i j p q) (hs : P.Split i j)
    {z : P.Cut C} (hz : P.Reg z) (h : len (P.map q z) = len z) :
    P.deg z ≤ P.deg (P.map q z) := by
  rw [P.len_map, sub_eq_self] at h
  rw [← P.map_left_top d, inf_comm, ← P.map_comap, P.len_map_cancel d.pi, len_eq_zero] at h
  have h' := (P.separate d hs hz).2.2
  rwa [h, P.deg_bot, zero_add] at h'

private lemma via_relation (d : S.Double i j p q) (hs : P.Split i j)
    {r : P.Cut C} (hr : P.Reg r) (hd : P.total A ≤ P.deg r)
    (hp : P.map p r = ⊤) (hq : len (P.map q r) = len r)
    {x} (hx : P.Reg x) :
    P.deg x ≤ P.deg (P.map q (r ⊓ P.comap p x)) := by
  have hu : P.Reg (P.comap p x) := by
    rw [← P.block_top_right d, hs.reg]
    exact ⟨hx, P.reg_top _⟩
  have join : r ⊔ P.comap p x = ⊤ := by
    rw [sup_comm, ← P.comap_sup_map, hp, sup_top_eq, P.comap_top]
  have h := P.supermod hr hu
  rw [join] at h
  have h₁ : P.deg (P.comap p x) = P.deg x + P.total B := by
    rw [← P.block_top_right d]
    exact hs.deg hx (P.reg_top _)
  change _ ≤ _ + P.total C at h
  rw [h₁, P.total_block d hs] at h
  refine le_trans (by linarith only [hd, h]) (P.proj_bound d hs (P.reg_inf hr hu) ?_)
  rw [P.len_map, sub_eq_self, len_eq_zero] at hq ⊢
  exact bot_unique ((inf_le_inf inf_le_left le_rfl).trans hq.le)

end

lemma deg_graph_le {f : S.Hom A B} (hs : P.Split (S.inl A B) (S.inr A B))
    (hf : P.Reg (P.graph f)) : P.deg (P.graph f) ≤ P.total A := by
  rw [total, ← P.map_fst_graph f]
  exact P.proj_bound (S.double A B).swap hs.swap hf (by rw [map_fst_graph, len_graph])

/-- An integral iso between symbols of the same total degree preserves all degrees.
Uses split only for that pair. -/
lemma Integral.move {P : Carpet S} {f : S.Hom A B} (hf : P.Integral f)
    (hs : P.Split (S.inl A B) (S.inr A B))
    (h : S.IsIso f) (ht : P.total A = P.total B) : P.Move f 0 := by
  apply Move.of_deg
  · intro x
    refine ⟨fun hx => ?_, P.reg_map f hs hf.reg⟩
    rw [← P.comap_map_cancel h.inv_comp x]
    exact P.reg_comap f hs hf.reg hx
  intro x hx
  apply le_antisymm
  · have hi := P.via_relation (S.double A B).swap hs.swap hf.reg (ht.ge.trans hf.le)
      ((P.map_snd_graph f).trans (P.map_top h)) (by rw [map_fst_graph, len_graph])
      (P.reg_map f hs hf.reg hx)
    rwa [graph_fst, P.comap_map_cancel h.inv_comp] at hi
  · rw [← graph_snd]
    exact P.via_relation (S.double A B) hs hf.reg hf.le (P.map_fst_graph f)
      (by rw [map_snd_graph, P.len_map_iso h, len_graph]) hx

/-- Weak pullback axiom for Barr realization. -/
theorem weakPB : P.toSeed.WeakPB := by
  intro A B C f g x y hfg
  let w := S.comp f (S.fst A B) - S.comp g (S.snd A B)
  let z := P.block (S.inl A B) (S.inr A B) x y
  let v := P.map (S.inr A B) y
  refine ⟨_, S.fst A B, S.snd A B, z ⊓ P.comap w ⊥, ?_, ?_, ?_⟩
  · have wl : S.comp w (S.inl A B) = f := by simp [w, S.sub_comp, S.comp_assoc]
    have wr : S.comp w (S.inr A B) = -g := by simp [w, S.sub_comp, S.comp_assoc]
    have hw : z ≤ P.comap w ⊥ ⊔ v := by
      rw [← P.comap_map, ← P.gc]
      unfold v z block
      rw [P.map_sup, ← P.map_comp, ← P.map_comp, wl, wr, P.map_neg, sup_eq_right.mpr hfg]
    have hw' : z ⊓ P.comap w ⊥ ⊔ v = z := by
      rw [inf_sup_assoc_of_le _ (show v ≤ z from le_sup_right), inf_of_le_left hw]
    have hv : P.map (S.fst A B) v = ⊥ := by
      unfold v
      rw [← P.map_comp, S.fst_inr, P.map_zero]
    rw [← sup_bot_eq (P.map _ (_ ⊓ _)), ← hv, ← P.map_sup, hw']
    exact P.map_block_fst (S.double A B) x y
  · exact (P.monotone_map _ inf_le_left).trans_eq (P.map_block_snd (S.double A B) x y)
  · exact bot_unique ((P.gc ..).mpr inf_le_right)

end OAI.NumberTheory.BSD.RADCOM.Carpet
