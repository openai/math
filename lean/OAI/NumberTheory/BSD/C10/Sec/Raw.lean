module

public import OAI.NumberTheory.BSD.C10.Sec.ExitJoin
public import OAI.NumberTheory.BSD.C10.Sec.Matrix
public import OAI.NumberTheory.BSD.C09.Spread.ExitLength
import OAI.NumberTheory.BSD.C10.Stage.ConfigPower

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open Function

/-- Vertices among the specified groups (individual + cloned auxiliary). -/
abbrev Pack.Node (p : Pack palette) (n : ℕ) := p.Vert ⊕ (p.aux.ix × Fin n)

/-- All vertices, ordered for compatibility with expansion. -/
abbrev Config.NodeAll (c : Cfg) (n : ℕ) := c.Vert ⊕ (c.Spd × Fin n)

variable {p q r : Pack palette} {c d e : Cfg} {n : ℕ}

namespace Pack.Hom

def node (f : p.Hom q) : p.Node n ↪ q.Node n :=
  f.vert.sumMap (f.aux.emb.prodMap (.refl _))

@[simp] theorem node_inl (f : p.Hom q) (v : p.Vert) :
    f.node (n := n) (.inl v) = .inl (f.vert v) := rfl

@[simp] theorem node_inr (f : p.Hom q) (x : p.aux.ix × Fin n) :
    f.node (.inr x) = .inr (f.aux.emb x.1, x.2) := rfl

@[simp] theorem id_node (p : Pack palette) : p.id.node (n := n) = .refl _ := by
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem trans_node (f : p.Hom q) (g : q.Hom r) :
    (f.trans g).node (n := n) = f.node.trans g.node := by
  unfold node
  rw [trans_vert]
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

theorem Bij.node {f : p.Hom q} (h : f.Bij) (n : ℕ) :
    Surjective (f.node (n := n)) := by
  rintro (v | ⟨j,k⟩)
  · obtain ⟨x,rfl⟩ := h.vert v
    exact ⟨.inl x,rfl⟩
  · obtain ⟨i,rfl⟩ := h.aux j
    exact ⟨.inr (i,k),rfl⟩

end Pack.Hom

theorem Pack.Partitioned.node {f : p.Hom r} {g : q.Hom r}
    (h : Partitioned f g) (n : ℕ) :
    Partition (f.node (n := n)) g.node :=
  h.vert.sumMap (h.aux.prodRight _)

namespace Config

/-- Non-anchor vertices. -/
def viaNode (c : Cfg) : c.Node n ↪ c.NodeAll n :=
  (Embedding.refl _).sumMap (Embedding.inr.prodMap (.refl _))

theorem viaNode_inl (c : Cfg) (v : c.Vert) :
    c.viaNode (n := n) (.inl v) = .inl v := rfl

theorem viaNode_inr (c : Cfg) (x : c.aux.ix × Fin n) :
    c.viaNode (.inr x) = .inr (.inr x.1, x.2) := rfl

/-- Anchor vertices. -/
def viaAnc (c : Cfg) : c.A × Fin n ↪ c.NodeAll n :=
  (Embedding.inl.prodMap (.refl _)).trans Embedding.inr

theorem viaAnc_apply (c : Cfg) (x : c.A × Fin n) :
    c.viaAnc x = .inr (.inl x.1, x.2) := rfl

@[elab_as_elim]
def viaRec {motive : c.NodeAll n → Sort*}
    (viaNode : ∀ x, motive (c.viaNode x))
    (viaAnc : ∀ y, motive (c.viaAnc y)) : ∀ z, motive z
  | .inl v => viaNode (.inl v)
  | .inr (.inl i,k) => viaAnc (i,k)
  | .inr (.inr j,k) => viaNode (.inr (j,k))

def viaElim {α : Sort*} (f : c.Node n → α) (g : c.A × Fin n → α) :
    c.NodeAll n → α :=
  fun z => viaRec (motive := fun _ => α) f g z

@[simp] theorem viaElim_node {α : Sort*} (f : c.Node n → α) (g : c.A × Fin n → α)
    (x) : viaElim f g (c.viaNode x) = f x := by cases x <;> rfl
@[simp] theorem viaElim_anc {α : Sort*} (f : c.Node n → α) (g : c.A × Fin n → α)
    (y) : viaElim f g (c.viaAnc y) = g y := rfl

theorem viaPartition (c : Cfg) (n : ℕ) :
    Partition (c.viaNode (n := n)) c.viaAnc where
  disjoint := by
    rintro (_ | _) _ h
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl (congrArg Prod.fst (Sum.inr.inj h))
  cover z := by
    cases z using viaRec with
    | viaNode x => exact .inl ⟨x,rfl⟩
    | viaAnc y => exact .inr ⟨y,rfl⟩

namespace Hom

def nodeAll (f : c.Hom d) : c.NodeAll n ↪ d.NodeAll n :=
  f.vert.sumMap (f.spd.prodMap (.refl _))

@[simp] theorem nodeAll_inl (f : c.Hom d) (v : c.Vert) :
    f.nodeAll (n := n) (.inl v) = .inl (f.vert v) := rfl

@[simp] theorem nodeAll_inr (f : c.Hom d) (x : c.Spd × Fin n) :
    f.nodeAll (.inr x) = .inr (f.spd x.1, x.2) := rfl

@[simp] theorem nodeAll_viaNode (f : c.Hom d) (x : c.Node n) :
    f.nodeAll (c.viaNode x) = d.viaNode (f.node x) := by cases x <;> rfl

@[simp] theorem nodeAll_viaAnc (f : c.Hom d) (x : c.A × Fin n) :
    f.nodeAll (c.viaAnc x) = d.viaAnc (f.anc x.1, x.2) := rfl

@[simp] theorem id_nodeAll (c : Cfg) : c.id.nodeAll (n := n) = .refl _ := by
  unfold nodeAll
  rw [id_spd]
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem trans_nodeAll (f : c.Hom d) (g : d.Hom e) :
    (f.trans g).nodeAll (n := n) = f.nodeAll.trans g.nodeAll := by
  unfold nodeAll
  rw [trans_pack, Pack.Hom.trans_vert, trans_spd]
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

end Hom

theorem Iso.nodeAll_surj (f : c.Iso d) (n : ℕ) :
    Surjective (f.nodeAll (n := n)) := by
  intro z
  cases z using viaRec with
  | viaNode x =>
      obtain ⟨v,rfl⟩ := f.pack_bij.node n x
      exact ⟨_, f.nodeAll_viaNode v⟩
  | viaAnc y =>
      obtain ⟨j,k⟩ := y
      obtain ⟨i,rfl⟩ := f.anc_surj j
      exact ⟨c.viaAnc (i,k), rfl⟩

end Config

theorem Block.spd_partition (b : Block c d e) :
    Partition b.spd b.rest.spd := b.ancPartition.sumMap b.auxPartition

theorem Block.nodePartition (b : Block c d e) (n : ℕ) :
    Partition (b.nodeAll (n := n)) b.rest.nodeAll :=
  b.partitioned.vert.sumMap (b.spd_partition.prodRight _)

namespace Face

/-- Detached vertices. -/
def detached (f : Face c d p) : p.Node n ↪ d.NodeAll n :=
  f.rest.node.trans d.viaNode

theorem detached_apply (f : Face c d p) (x : p.Node n) :
    f.detached x = d.viaNode (f.rest.node x) := rfl

theorem detached_inl (f : Face c d p) (v : p.Vert) :
    f.detached (n := n) (.inl v) = .inl (f.rest.vert v) := rfl

theorem detached_inr (f : Face c d p) (x : p.aux.ix × Fin n) :
    f.detached (.inr x) = .inr (.inr (f.rest.aux.emb x.1), x.2) := rfl

theorem nodePartition (f : Face c d p) (n : ℕ) :
    Partition (f.nodeAll (n := n)) f.detached where
  disjoint z v := by
    cases z using Config.viaRec with
    | viaNode x =>
        rw [Config.Hom.nodeAll_viaNode, detached_apply]
        exact d.viaNode.injective.ne ((f.partitioned.node n).disjoint x v)
    | viaAnc y =>
        rw [Config.Hom.nodeAll_viaAnc, detached_apply]
        exact Ne.symm ((d.viaPartition n).disjoint _ _)
  cover z := by
    cases z using Config.viaRec with
    | viaNode x =>
        rcases (f.partitioned.node n).cover x with ⟨v,rfl⟩ | ⟨v,rfl⟩
        · exact .inl ⟨_, f.nodeAll_viaNode v⟩
        · exact .inr ⟨v,rfl⟩
    | viaAnc y =>
        obtain ⟨j,k⟩ := y
        obtain ⟨i,rfl⟩ := f.surj j
        exact .inl ⟨c.viaAnc (i,k), rfl⟩

end Face

end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10

open C09 Real
open scoped Quaternion

/-- Number of clones (use this instead of `count` for reducible transparency). -/
abbrev spanN (i : Ind) := i.1 + 1

theorem spanN_pos (i : Ind) : 0 < spanN i := Nat.succ_pos _

/-- Single wave in the window. If win = 1, too short, it is zero. -/
def windowWave (i : Ind) (offset : ℝ) (q : ℍ) : WaveSum :=
  .single q (win i + offset) (2 * win i + offset)

@[simp] theorem windowWave_zero (i : Ind) (offset : ℝ) :
    windowWave i offset 0 = 0 := WaveSum.single_zero _ _

def QAtom.wave (u : QAtom) (i : Ind) : WaveSum :=
  windowWave i (u.offset i) ((1 / √(spanN i)) • u.actual i)

@[simp] theorem QAtom.wave_zero (i : Ind) : (0 : QAtom).wave i = 0 := by simp [wave]

namespace AuxClone

/-- Effective width on equal-unit expansion with first-clone rescaling. -/
def baseLen (a : ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then d ^ a else 1

theorem baseLen_pos (a : ℕ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    0 < baseLen a d k := by
  unfold baseLen
  split
  · exact pow_pos hd _
  · exact one_pos

def deg (a n : ℕ) (d : ℝ) (k : ℕ) (q : ℍ) : ℍ :=
  √(baseLen a d k) • (n : ℝ)⁻¹ • (√d)⁻¹ • q

/-- Outgoing wave on each expanded anchor vertex. -/
def wave (a : ℕ) (i : Ind) (d : ℝ) (k : ℕ) (q : ℍ) : WaveSum :=
  windowWave i 0 (deg a (spanN i) d k q)

@[simp] theorem wave_zero (a : ℕ) (i : Ind) (d : ℝ) (k : ℕ) :
    wave a i d k 0 = 0 := by simp [wave, deg]

end AuxClone

def OrdGroup.cost (g : OrdGroup) (i : Ind) (v : g.I) : ℝ :=
  spanN i * ∑ b, ((g.query b v).wave i).comass

def AuxGroup.cost (g : AuxGroup) (a : ℕ) (i : Ind) (k : ℕ) : ℝ :=
  spanN i * ∑ b, (AuxClone.wave a i g.diag k (g.q b)).comass

namespace Pack
variable (p : Pack palette) (a : ℕ) (i : Ind) {n : ℕ}

/-- Total query-wave cost charged at the vertex. -/
def cost : p.Node (spanN i) → ℝ :=
  Sum.elim (fun v => (p.ord.g v.1).cost i v.2)
    (fun x => (p.aux.g x.1).cost a i x.2)

@[simp] theorem cost_inl (v : p.Vert) :
    p.cost a i (.inl v) = (p.ord.g v.1).cost i v.2 := rfl

@[simp] theorem cost_inr (x : p.aux.ix × Fin (spanN i)) :
    p.cost a i (.inr x) = (p.aux.g x.1).cost a i x.2 := rfl

theorem cost_nonneg (x : p.Node (spanN i)) : 0 ≤ p.cost a i x := by
  cases x
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => WaveSum.comass_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => WaveSum.comass_nonneg _)

/-- Length used for the full exit. -/
def fullWidth : p.Node n → ℝ :=
  Sum.elim (p.fullLen a) (fun x => AuxClone.baseLen a (p.auxDiag x.1) x.2)

@[simp] theorem fullWidth_inl (v : p.Vert) :
    p.fullWidth a (n := n) (.inl v) = p.fullLen a v := rfl

@[simp] theorem fullWidth_inr (x : p.aux.ix × Fin n) :
    p.fullWidth a (.inr x) = AuxClone.baseLen a (p.auxDiag x.1) x.2 := rfl

/-- Actual width: full length plus query cost. -/
def width (x : p.Node (spanN i)) : ℝ :=
  p.fullWidth a x + p.cost a i x

theorem fullWidth_le (x : p.Node (spanN i)) :
    p.fullWidth a x ≤ p.width a i x :=
  le_add_of_nonneg_right (p.cost_nonneg a i x)

theorem width_inl (v : p.Vert) :
    p.width a i (.inl v) =
      p.fullLen a v + spanN i * ∑ b, ((((p.ord.g v.1).query b v.2).wave i)).comass := rfl

variable {a}

theorem fullWidth_pos (ha : 0 < a) (x : p.Node n) :
    0 < p.fullWidth a x := by
  cases x with
  | inl v => exact p.fullLen_pos ha v
  | inr v => exact AuxClone.baseLen_pos a (p.auxDiag_pos v.1) _

theorem width_pos (ha : 0 < a) (i : Ind) (x : p.Node (spanN i)) :
    0 < p.width a i x :=
  (p.fullWidth_pos ha x).trans_le (p.fullWidth_le a i x)

namespace Hom
variable {p} {q : Pack palette} (f : p.Hom q)

@[simp] theorem cost_node (a : ℕ) (i : Ind) (x : p.Node (spanN i)) :
    q.cost a i (f.node x) = p.cost a i x := by
  cases x with
  | inl v => exact f.ord.fiber_naturality (fun g => g.I) (fun g => g.cost i) v.1 v.2
  | inr v => exact congrArg (fun g => AuxGroup.cost g a i v.2) (f.aux.g v.1)

@[simp] theorem fullWidth_node (a : ℕ) (x : p.Node n) :
    q.fullWidth a (f.node x) = p.fullWidth a x := by
  cases x <;> simp

@[simp] theorem width_node (a : ℕ) (i : Ind) (x : p.Node (spanN i)) :
    q.width a i (f.node x) = p.width a i x := by simp [width]

end Hom
end Pack

namespace Config
variable (c : Cfg) (a : ℕ) (i : Ind)

/-- Actual widths. -/
def widthAll : c.NodeAll (spanN i) → ℝ :=
  viaElim (c.width a i) (fun _ => 1)

@[simp] theorem widthAll_node (x) :
    c.widthAll a i (c.viaNode x) = c.width a i x :=
  viaElim_node _ _ _

@[simp] theorem widthAll_anc (y) :
    c.widthAll a i (c.viaAnc y) = 1 := rfl

theorem widthAll_pos {a : ℕ} (ha : 0 < a) (i : Ind) (x : c.NodeAll (spanN i)) :
    0 < c.widthAll a i x := by
  cases x using viaRec with
  | viaNode x => rw [widthAll_node]; exact c.width_pos ha i x
  | viaAnc y => rw [widthAll_anc]; exact one_pos

/-- Wave from a non-anchor node to each clone of anchor b. -/
def beam (b : c.A) : c.Node (spanN i) → WaveSum :=
  Sum.elim (fun v => (c.atom b v).wave i)
    (fun x => AuxClone.wave a i (c.auxDiag x.1) x.2 (c.R b x.1))

@[simp] theorem beam_inl (b : c.A) (v : c.Vert) :
    c.beam a i b (.inl v) = (c.atom b v).wave i := rfl

@[simp] theorem beam_inr (b : c.A) (x : c.aux.ix × Fin (spanN i)) :
    c.beam a i b (.inr x) = AuxClone.wave a i (c.auxDiag x.1) x.2 (c.R b x.1) := rfl

/-- Additional graph (beyond background): just query edges, oriented
to anchors. -/
def rays : WGraph (c.NodeAll (spanN i)) where
  edge := viaElim
    (fun x => viaElim (fun _ => 0) (fun y => c.beam a i y.1 x))
    (fun y => viaElim (fun x => star (c.beam a i y.1 x)) (fun _ => 0))
  diag x := by cases x using viaRec <;> simp
  rev x y := by cases x using viaRec <;> cases y using viaRec <;> simp

@[simp] theorem rays_node_node (x y) :
    c.rays a i (c.viaNode x) (c.viaNode y) = 0 := by simp [rays]

@[simp] theorem rays_node_anc (x y) :
    c.rays a i (c.viaNode x) (c.viaAnc y) = c.beam a i y.1 x := by simp [rays]

@[simp] theorem rays_anc_node (y x) :
    c.rays a i (c.viaAnc y) (c.viaNode x) = star (c.beam a i y.1 x) := by simp [rays]

@[simp] theorem rays_anc_anc (x y) :
    c.rays a i (c.viaAnc x) (c.viaAnc y) = 0 := rfl

/-- Actual edge data (including background). -/
def graph : WGraph (c.NodeAll (spanN i)) :=
  c.bg.join 0 + c.rays a i

@[simp] theorem graph_node_node (x y) :
    c.graph a i (c.viaNode x) (c.viaNode y) = c.bg.join 0 x y := by
  rw [graph, Edges.add_apply, rays_node_node, add_zero]
  cases x <;> cases y <;> rfl

@[simp] theorem graph_node_anc (x y) :
    c.graph a i (c.viaNode x) (c.viaAnc y) = c.beam a i y.1 x := by
  rw [graph, Edges.add_apply, rays_node_anc]
  cases x <;> exact zero_add _

@[simp] theorem graph_anc_node (y x) :
    c.graph a i (c.viaAnc y) (c.viaNode x) = star (c.beam a i y.1 x) := by
  rw [← Edges.rev, graph_node_anc]

@[simp] theorem graph_anc_anc (x y) :
    c.graph a i (c.viaAnc x) (c.viaAnc y) = 0 := add_zero 0

theorem cost_eq (x : c.Node (spanN i)) :
    c.cost a i x = spanN i * ∑ b, (c.beam a i b x).comass := by
  rcases x with ⟨j,v⟩ | ⟨j,k⟩
  · rw [Pack.cost_inl, OrdGroup.cost]
    refine congrArg (fun s : ℝ => spanN i * s)
      (Fintype.sum_of_injective _ (c.ordEmb j).injective _ _ ?_ ?_)
    · intro b h
      rw [beam_inl, c.atom_out h, QAtom.wave_zero, WaveSum.comass_zero]
    · intro b
      rw [beam_inl, atom_in]
  · rw [Pack.cost_inr, AuxGroup.cost]
    refine congrArg (fun s : ℝ => spanN i * s)
      (Fintype.sum_of_injective _ (c.auxEmb j).injective _ _ ?_ ?_)
    · intro b h
      rw [beam_inr, c.R_out h, AuxClone.wave_zero, WaveSum.comass_zero]
    · intro b
      rw [beam_inr, R_in]
      rfl

theorem cost_eq_sum (x : c.Node (spanN i)) :
    c.cost a i x = ∑ y, (c.graph a i (c.viaAnc y) (c.viaNode x)).mass := by
  rw [cost_eq, Fintype.sum_prod_type_right]
  simp

@[simp] theorem rays_mass_node (x) :
    (c.rays a i).mass (c.viaNode x) = c.cost a i x := by
  rw [Edges.mass, ← (c.viaPartition _).equiv.sum_comp, Fintype.sum_sum_type, cost_eq_sum]
  simp

/-- Effective widths in the actual graph; not necessarily positive at anchors. -/
def eff : c.NodeAll (spanN i) → ℝ := (c.graph a i).eff (c.widthAll a i)

@[simp] theorem width_eff :
    (c.graph a i).width (c.eff a i) = c.widthAll a i :=
  Edges.width_eff _ _

@[simp] theorem eff_node_ord (v) :
    c.eff a i (c.viaNode (.inl v)) = a * c.ordDiag v := by
  rw [eff, Edges.eff_apply, graph, Edges.mass_add, Pi.add_apply,
    widthAll_node, rays_mass_node, viaNode_inl, Edges.mass_join_l,
    Pack.width, Pack.fullWidth_inl, Pack.fullLen, add_assoc, add_sub_cancel_right]

@[simp] theorem eff_node_aux (x : c.aux.ix × Fin (spanN i)) :
    c.eff a i (c.viaNode (.inr x)) = AuxClone.baseLen a (c.auxDiag x.1) x.2 := by
  rw [eff, Edges.eff_apply, graph, Edges.mass_add, Pi.add_apply,
    widthAll_node, rays_mass_node, viaNode_inr, Edges.mass_join_r, Edges.mass_zero,
    Pi.zero_apply, zero_add, Pack.width, Pack.fullWidth_inr, add_sub_cancel_right]

theorem graph_mass_anc (y) :
    (c.graph a i).mass (c.viaAnc y) = ∑ x, (c.beam a i y.1 x).mass := by
  rw [Edges.mass, ← (c.viaPartition _).equiv.sum_comp, Fintype.sum_sum_type]
  simp

theorem eff_anc (y) :
    c.eff a i (c.viaAnc y) = 1 - ∑ x, (c.beam a i y.1 x).mass := by
  rw [eff, Edges.eff_apply, widthAll_anc, graph_mass_anc]

/-- Centering order: anchors first. -/
def level {n : ℕ} : c.NodeAll n → ℕ := viaElim (fun _ => 1) (fun _ => 0)

@[simp] theorem level_node {n : ℕ} (x : c.Node n) : c.level (c.viaNode x) = 1 :=
  viaElim_node _ _ _

@[simp] theorem level_anc {n : ℕ} (y : c.A × Fin n) : c.level (c.viaAnc y) = 0 := rfl

end Config

namespace Config.Hom
variable {c d : Cfg} (f : c.Hom d) (a : ℕ) (i : Ind)

@[simp] theorem widthAll_nodeAll (z) :
    d.widthAll a i (f.nodeAll z) = c.widthAll a i z := by
  cases z using viaRec <;> simp

@[simp] theorem level_nodeAll {n : ℕ} (z : c.NodeAll n) :
    d.level (f.nodeAll z) = c.level z := by
  cases z using viaRec <;> simp

@[simp] theorem beam_in (b x) :
    d.beam a i (f.anc b) (f.node x) = c.beam a i b x := by
  cases x <;> simp

theorem beam_out {b} (hb : b ∉ Set.range f.anc) (x) :
    d.beam a i b (f.node x) = 0 := by
  cases x <;> simp [f.atom_out hb, f.R_out hb]

@[simp] theorem rays_nodeAll (z w) :
    d.rays a i (f.nodeAll z) (f.nodeAll w) = c.rays a i z w := by
  cases z using viaRec <;> cases w using viaRec <;> simp

theorem bg_nodeAll {n : ℕ} (z w : c.NodeAll n) :
    d.bg.join 0 (f.nodeAll z) (f.nodeAll w) = c.bg.join 0 z w := by
  cases z <;> cases w <;> simp

@[simp] theorem graph_nodeAll (z w) :
    d.graph a i (f.nodeAll z) (f.nodeAll w) = c.graph a i z w := by
  simp [graph, bg_nodeAll]

/-- No outside edges incident to any old non-anchor vertex. -/
theorem graph_node_out (x) {z} (hz : z ∉ Set.range f.nodeAll) :
    d.graph a i (d.viaNode (f.node x)) z = 0 := by
  cases z using viaRec with
  | viaAnc y =>
      rw [graph_node_anc]
      refine f.beam_out a i ?_ x
      rintro ⟨b,hb⟩
      exact hz ⟨c.viaAnc (b,y.2), by simp [hb]⟩
  | viaNode w =>
      rw [graph_node_node]
      cases x <;> cases w <;> simp
      apply f.bg_outside
      rintro ⟨v,rfl⟩
      exact hz ⟨.inl v,rfl⟩

namespace Separated
variable {f}

theorem beam_cross (s : f.Separated) (a : ℕ) (i : Ind) (b)
    {x} (hx : x ∉ Set.range f.node) :
    d.beam a i (f.anc b) x = 0 := by
  rcases x with v | ⟨j,k⟩
  · have h : v ∉ Set.range f.vert := by rintro ⟨v,rfl⟩; exact hx ⟨.inl v,rfl⟩
    simp [s.atom_cross b h]
  · have h : j ∉ Set.range f.aux.emb := by rintro ⟨j,rfl⟩; exact hx ⟨.inr (j,k),rfl⟩
    simp [s.R_cross b h]

theorem graph_cross (s : f.Separated) (a : ℕ) (i : Ind) (z)
    {w} (hw : w ∉ Set.range f.nodeAll) :
    d.graph a i (f.nodeAll z) w = 0 := by
  cases z using viaRec with
  | viaNode x =>
      rw [nodeAll_viaNode]
      exact f.graph_node_out a i x hw
  | viaAnc y =>
      rw [nodeAll_viaAnc]
      cases w using viaRec with
      | viaAnc _ => exact d.graph_anc_anc ..
      | viaNode x =>
          have h : x ∉ Set.range f.node := by
            rintro ⟨v,rfl⟩
            exact hw ⟨_, f.nodeAll_viaNode v⟩
          simp [s.beam_cross a i _ h]

end Separated
end Config.Hom

namespace Face
variable {c d : Cfg} {p : Pack palette} (f : Face c d p) (a : ℕ) (i : Ind)

@[simp] theorem widthAll_detached (x) :
    d.widthAll a i (f.detached x) = p.width a i x := by
  simp [detached_apply]

@[simp] theorem graph_detached (x y) :
    d.graph a i (f.detached x) (f.detached y) = p.bg.join 0 x y := by
  rw [detached_apply, detached_apply, Config.graph_node_node]
  cases x <;> cases y <;> simp

end Face

end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10

open C09
open scoped NNReal

variable {n : ℕ}

namespace AuxClone

theorem baseLen_eq_one (a : ℕ) (d : ℝ) {k : ℕ} (hk : k ≠ 0) :
    baseLen a d k = 1 := ite_eq_right hk

@[simp] theorem baseLen_zero (a : ℕ) (d : ℝ) :
    baseLen a d 0 = d ^ a := ite_eq_left rfl

theorem prod_baseLen (a : ℕ) (d : ℝ) (hn : 0 < n) :
    ∏ k : Fin n, baseLen a d k = d ^ a := by
  rw [Fintype.prod_eq_single ⟨0,hn⟩]
  · exact baseLen_zero _ _
  · exact fun k hk => baseLen_eq_one _ _ (fun h => hk (Fin.ext h))

/-- Length at clone k for auxiliary with diagonal d, exit pivot r. -/
def len (a : ℕ) (d r : ℝ) (k : Fin n) : ℝ :=
  baseLen a d k * exitLength a (r / d) k

variable (a : ℕ) {d r : ℝ}

theorem len_pos (hd : 0 < d) (hr : 0 < r) (k : Fin n) :
    0 < len a d r k :=
  mul_pos (baseLen_pos _ hd _) (exitLength_pos _ (div_pos hr hd) _)

theorem len_base (hd : 0 < d) (k : Fin n) :
    len a d d k = baseLen a d k := by simp [len, hd.ne']

theorem len_mono (hd : 0 < d) {s : ℝ} (hr : 0 < r) (hs : r ≤ s) (k : Fin n) :
    len a d r k ≤ len a d s k :=
  mul_le_mul_of_nonneg_left
    (exitLength_mono a (div_pos hr hd) (div_le_div_of_nonneg_right hs hd.le) k)
    (baseLen_pos _ hd _).le

theorem len_le (hr : r ∈ Set.Ioc 0 d) (k : Fin n) :
    len a d r k ≤ baseLen a d k :=
  have hd : 0 < d := hr.1.trans_le hr.2
  (len_mono a hd hr.1 hr.2 k).trans_eq (len_base a hd k)

theorem prod_len (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) :
    ∏ k : Fin n, len a d r k = r ^ a := by
  unfold len
  rw [Finset.prod_mul_distrib, prod_baseLen _ _ hn,
    prod_exitLength hn a (div_pos hr hd), ← mul_pow,
    mul_div_cancel₀ r hd.ne']

theorem prod_len_Ioi (d r : ℝ) (k : Fin n) :
    ∏ j ∈ Finset.Ioi k, len a d r j =
      ∏ j ∈ Finset.Ioi k, exitLength a (r / d) j := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have h : k.val < j.val := show k < j from Finset.mem_Ioi.mp hj
  rw [len, baseLen_eq_one _ _ (Nat.zero_le _ |>.trans_lt h).ne', one_mul]

end AuxClone

namespace Exit
variable {p q : Pack palette} (x : Exit p) (a : ℕ)

/-- Portions for the exit quotients at every vertex. -/
def portion : p.Node n → Portion :=
  Sum.elim x.ord fun j => .front
    ⟨_, (AuxClone.len_pos a (p.auxDiag_pos j.1) (x.aux_pos j.1) j.2).le⟩

@[simp] theorem portion_inl (v : p.Vert) :
    x.portion (n := n) a (.inl v) = x.ord v := rfl

@[simp] theorem portion_inr_start (j : p.aux.ix × Fin n) :
    (x.portion a (.inr j)).start = 0 := rfl

@[simp] theorem portion_inr_len (j : p.aux.ix × Fin n) :
    ((x.portion a (.inr j)).len : ℝ) =
      AuxClone.len a (p.auxDiag j.1) (x.aux j.1) j.2 := rfl

theorem prod_portion (hn : 0 < n) :
    ∏ z : p.Node n, ((x.portion a z).len : ℝ) = x.weight a := by
  have h (j : p.aux.ix) := AuxClone.prod_len a hn (p.auxDiag_pos j) (x.aux_pos j)
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, portion_inl,
    portion_inr_len, weight, h]

@[simp] theorem portion_full_start (z : p.Node n) :
    ((full a p).portion a z).start = 0 := by cases z <;> rfl

@[simp] theorem portion_full_len (z : p.Node n) :
    (((full a p).portion a z).len : ℝ) = p.fullWidth a z := by
  cases z with
  | inl v => rfl
  | inr j => exact AuxClone.len_base a (p.auxDiag_pos j.1) j.2

theorem portion_node (f : q.Hom p) (z : q.Node n) :
    x.portion a (f.node z) = (x.res f).portion a z := by
  cases z with
  | inl v => rfl
  | inr j => exact Portion.ext rfl (NNReal.eq (by simp))

variable {x a}

theorem Fits.portion_le (h : x.Fits a) (z : p.Node n) :
    ((x.portion a z).len : ℝ) ≤ p.fullWidth a z := by
  cases z with
  | inl v => exact h v
  | inr j => exact AuxClone.len_le a (x.mem j.1) j.2

theorem Fits.portion_width (h : x.Fits a) (i : Ind) (z : p.Node (spanN i)) :
    ((x.portion a z).len : ℝ) ≤ p.width a i z :=
  (h.portion_le z).trans (p.fullWidth_le a i z)

theorem portion_inside {y : Exit p} (h : x ≤ y) (a : ℕ) (z : p.Node n) :
    (x.portion a z).Inside (y.portion a z) := by
  cases z with
  | inl v => exact h.1 v
  | inr j => exact Portion.inside_front (NNReal.coe_le_coe.mp
      (AuxClone.len_mono a (p.auxDiag_pos j.1) (x.aux_pos j.1) (h.2 j.1) j.2))

end Exit

end OAI.NumberTheory.BSD.C10
