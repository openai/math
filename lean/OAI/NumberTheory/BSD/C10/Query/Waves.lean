module
public import OAI.NumberTheory.BSD.C10.Query.Matrix
public import OAI.NumberTheory.BSD.C10.Query.Scale
public import OAI.NumberTheory.BSD.C10.Sec.Raw

set_option autoImplicit false
open scoped Quaternion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

variable {A B C : Type}

theorem QAtom.wave_dilate {r : ℝ} (hr : 0 < r) (a : QAtom) (i : Ind) :
    (a.dilate r).wave i = (a.wave i).shift (2 * Real.log r) := by
  simp only [wave, dilate, windowWave, WaveSum.shift_single, add_assoc]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log hr, smul_comm r]

namespace Shot.At

variable (q : At A)

/-- Actual waves (one to each clone of the corresponding anchor). -/
def waves (i : Ind) (j : A) : WaveSum := (q.atom j).wave i

theorem waves_apply (i j) : q.waves i j = (q.atom j).wave i := rfl

@[simp]
theorem waves_emb (i j) : q.waves i (q.emb j) = (q.s.atom j).wave i := by
  simp [waves]

theorem waves_of_notMem (i) {j} (h : j ∉ Set.range q.emb) : q.waves i j = 0 := by
  rw [waves, q.atom_of_notMem h, QAtom.wave_zero]

theorem waves_push (f : A ↪ B) (i j) : (q.push f).waves i (f j) = q.waves i j := by
  simp [waves, atom_push]

theorem waves_push_of_notMem (f : A ↪ B) (i) {j} (h : j ∉ Set.range f) :
    (q.push f).waves i j = 0 := by
  simp [waves, atom_push_of_notMem f q h]

theorem waves_dilate {r : ℝ} (hr : 0 < r) (i j) :
    (q.dilate r).waves i j = (q.waves i j).shift (2 * Real.log r) := by
  by_cases h : j ∈ Set.range q.emb
  · obtain ⟨k,rfl⟩ := h
    rw [q.waves_emb, ← (q.s.atom k).wave_dilate hr]
    exact (q.dilate r).waves_emb i k
  rw [q.waves_of_notMem _ h, WaveSum.zero_shift]
  exact (q.dilate r).waves_of_notMem i h

end Shot.At

section
variable [Fintype A] [Fintype B] [Fintype C] (i : Ind)

/-- Total comass on an anchor set. -/
def waveCost (u : A → WaveSum) : ℝ := spanN i * ∑ j, (u j).comass

@[simp]
theorem waveCost_zero : waveCost i (0 : A → WaveSum) = 0 := by simp [waveCost]

theorem waveCost_tr (u : A → WaveSum) {G : PhaseGroup} (z : Z G) :
    waveCost i (fun j => (u j).tr z) = z.freq * waveCost i u := by
  simp only [waveCost, WaveSum.comass_tr, ← Finset.mul_sum]
  rw [mul_left_comm]

theorem waveCost_of_injective {u : A → WaveSum} {v : B → WaveSum}
    (f : A → B) (hf : Function.Injective f)
    (hm : ∀ j, v (f j) = u j) (hz : ∀ j ∉ Set.range f, v j = 0) :
    waveCost i u = waveCost i v :=
  congrArg (fun x : ℝ => spanN i * x)
    (Fintype.sum_of_injective f hf _ _ (fun j h => by rw [hz j h, WaveSum.comass_zero])
      (fun j => by rw [hm]))

theorem Partition.waveCost_split {f : A ↪ C} {g : B ↪ C} (h : Partition f g) (u : C → WaveSum) :
    waveCost i u = waveCost i (u ∘ f) + waveCost i (u ∘ g) := by
  unfold waveCost
  rw [← h.equiv.sum_comp, Fintype.sum_sum_type, mul_add]
  rfl

theorem Shot.At.waveCost_push (q : Shot.At A) (f : A ↪ B) :
    waveCost i ((q.push f).waves i) = waveCost i (q.waves i) :=
  (waveCost_of_injective i f f.injective (q.waves_push f i)
    (fun _ => q.waves_push_of_notMem f i)).symm

end

namespace Config

/-- Incoming waves from a shot, indexed on all nodes. -/
def incoming (c : Cfg) (n : ℕ) (u : c.A → WaveSum) : c.NodeAll n → WaveSum :=
  viaElim 0 (fun j => u j.1)

variable (c : Cfg) (n : ℕ) (u : c.A → WaveSum)

@[simp]
theorem incoming_node (x) : c.incoming n u (c.viaNode x) = 0 :=
  viaElim_node _ _ _

@[simp]
theorem incoming_anc (y) : c.incoming n u (c.viaAnc y) = u y.1 := rfl

theorem Hom.incoming_nodeAll {c d : Cfg} (f : c.Hom d)
    (n : ℕ) (u : d.A → WaveSum) (z) :
    d.incoming n u (f.nodeAll z) = c.incoming n (u ∘ f.anc) z := by
  cases z using viaRec <;> simp

theorem sum_incoming (g : WaveSum → ℝ) (hg : g 0 = 0) :
    ∑ z, g (c.incoming n u z) = n * ∑ j, g (u j) := by
  rw [← (c.viaPartition n).equiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  simp [hg]

theorem sum_incoming_comass (i : Ind) :
    ∑ z, (c.incoming (spanN i) u z).comass = waveCost i u :=
  c.sum_incoming _ _ _ WaveSum.comass_zero

end Config

namespace Shot

def node (s : Shot) (d : ℝ) (n : ℕ) : (s.pack d).Node n :=
  .inl (s.vert d)

theorem node_unique (s : Shot) (d : ℝ) (n : ℕ) : ∀ x, x = s.node d n
  | .inl _ => rfl
  | .inr x => Empty.elim x.1

theorem portion_node (s : Shot) (d : ℝ) (a n : ℕ) (p : Portion) :
    (s.exit d p).portion a (s.node d n) = p := rfl

namespace At

open Sum C09

variable (c : Cfg) (q : At c.A) (d : ℝ)

/-- Node of appended shot. -/
def node (n : ℕ) : (q.add c d).NodeAll n :=
  (q.add c d).viaNode (.inl (q.vert c d))

theorem detached (n : ℕ) (x) :
    (q.face c d).detached x = q.node c d n := by
  rw [q.s.node_unique d n x]; rfl

def nodeEquiv (n : ℕ) : c.NodeAll n ⊕ Unit ≃ (q.add c d).NodeAll n where
  toFun := Sum.elim (q.face c d).nodeAll (fun _ => q.node c d n)
  invFun x := match x with
    | .inl ⟨.inl i,v⟩ => .inl (.inl ⟨i,v⟩)
    | .inl ⟨.inr _,_⟩ => .inr ()
    | .inr x => .inl (.inr x)
  left_inv := by rintro ((_|⟨(_|_),_⟩)|_) <;> rfl
  right_inv := by rintro (⟨(_|_),_⟩|⟨(_|_),_⟩) <;> rfl

@[simp]
theorem nodeEquiv_inl (n z) : q.nodeEquiv c d n (.inl z) = (q.face c d).nodeAll z := rfl

@[simp]
theorem nodeEquiv_inr (n x) : q.nodeEquiv c d n (.inr x) = q.node c d n := rfl

/-- Incoming waves from the shot. -/
def incoming (i : Ind) : c.NodeAll (spanN i) → WaveSum :=
  c.incoming _ (q.waves i)

theorem beam_vert (a : ℕ) (i : Ind) (j) :
    (q.add c d).beam a i j (.inl (q.vert c d)) = q.waves i j := rfl

theorem graph_node (a : ℕ) (i : Ind) (z) :
    (q.add c d).graph a i (q.node c d _) ((q.face c d).nodeAll z) =
      q.incoming c i z := by
  cases z using Config.viaRec with
  | viaAnc y => simp only [node, Config.Hom.nodeAll_viaAnc, Config.graph_node_anc]; rfl
  | viaNode x =>
    rw [node, Config.Hom.nodeAll_viaNode, Config.graph_node_node, incoming,
      Config.incoming_node]
    cases x
    · exact q.bg_vert' c d _
    · rfl

theorem graph_nodeEquiv (a : ℕ) (i : Ind) :
    ((q.add c d).graph a i).sub (q.nodeEquiv c d _) =
      (c.graph a i).aug (star (q.incoming c i)) := by
  apply Edges.ext
  rintro (z|_) (w|_)
  · exact (q.face c d).graph_nodeAll a i z w
  · simp only [Edges.sub_apply, nodeEquiv_inl, nodeEquiv_inr]
    rw [← Edges.rev, graph_node]; rfl
  · change (q.add c d).graph a i (q.node c d _) _ = star (star (q.incoming c i w))
    rw [star_star, nodeEquiv_inl, graph_node]
  · exact ((q.add c d).graph a i).diag _

theorem width_node {d : ℝ} (hd : 0 < d) (a : ℕ) (i : Ind) :
    (q.add c d).widthAll a i (q.node c d _) = a*d + waveCost i (q.waves i) := by
  simp only [node, Config.widthAll_node, Pack.width, Pack.fullWidth_inl,
    Config.cost_eq, q.fullLen_vert c hd, beam_vert]
  rfl

theorem width_nodeEquiv {d : ℝ} (hd : 0 < d) (a : ℕ) (i : Ind) :
    (q.add c d).widthAll a i ∘ q.nodeEquiv c d _ =
      Sum.elim (c.widthAll a i) (fun _ => a*d + waveCost i (q.waves i)) :=
  funext (Sum.rec ((q.face c d).widthAll_nodeAll a i) (fun _ => q.width_node c hd a i))

/-- Effective widths after charging for shot. -/
def reduced (a : ℕ) (i : Ind) (z) := c.eff a i z - (q.incoming c i z).mass

theorem eff_nodeEquiv {d : ℝ} (hd : 0 < d) (a : ℕ) (i : Ind) :
    (q.add c d).eff a i ∘ q.nodeEquiv c d _ =
      Sum.elim (q.reduced c a i) (fun _ => a*d) := by
  funext x
  cases x with
  | inl z =>
    rw [Config.eff, ← Edges.eff_sub_equiv, graph_nodeEquiv, q.width_nodeEquiv c hd]
    rw [Edges.eff_apply, Edges.mass_aug_l, elim_inl, elim_inl, Pi.star_apply, star_star, ← sub_sub]
    rfl
  | inr _ =>
    rw [Function.comp_apply, nodeEquiv_inr, node, Config.eff_node_ord, q.ordDiag_vert c hd]
    rfl

end At
end Shot
end OAI.NumberTheory.BSD.C10
