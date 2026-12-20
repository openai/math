module
public import OAI.NumberTheory.BSD.C10.Pair.Silk
public import OAI.NumberTheory.BSD.C10.Pair.Fusion
import OAI.NumberTheory.BSD.Cat.LinkCut

/-! The two-site graph geometry for reading sides and passive edge. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open C09 ShaFiniteness Stage Obj Sum Function
variable {G : PhaseGroup} {D : Deck G} (A : Actual D)

namespace Attach
variable (g : OrdGroup) (i : Ind) {β : Type} (e : β ≃ g.I)
variable {c : Cfg} (j : g.supp ↪ c.A)

def labels : β ≃ (pack g).Node (spanN i) :=
  have : IsEmpty (pack g).aux.ix := ⟨fun x => by cases x⟩
  (e.trans (vert g)).trans (Equiv.sumEmpty _ _).symm

def scene : WGraph (c.NodeAll (spanN i) ⊕ β) :=
  (Raw.scene A (via g j) i).sub (Sum.map id (labels g i e))

theorem old (z w) :
    scene A g i e j (inl z) (inl w) = c.graph A.engine.a i z w :=
  (via g j).graph_nodeAll _ _ _ _

theorem new (x y) :
    scene A g i e j (inr x) (inr y) = g.bg (e x) (e y) :=
  ((via g j).graph_detached _ _ (labels g i e x) (labels g i e y)).trans
    ((pack g).bg_same () (e x) (e y))

theorem off (z x) :
    scene A g i e j (inl (c.viaNode z)) (inr x) = 0 := by
  let f := via g j
  change (add g c j).graph A.engine.a i (f.nodeAll (c.viaNode z)) (f.detached (labels g i e x)) = 0
  rw [Config.Hom.nodeAll_viaNode]
  apply f.graph_node_out
  rintro ⟨w,hw⟩
  exact (f.nodePartition _).disjoint _ _ hw

open Classical in
theorem anc (z x) (s : g.supp) (h : ∀ b, b ≠ s → g.query b (e x) = 0) :
    scene A g i e j (inl (c.viaAnc z)) (inr x) =
      if z.1 = j s then star ((g.query s (e x)).wave i) else 0 := by
  let f := via g j
  change (add g c j).graph A.engine.a i (f.nodeAll (c.viaAnc z)) (f.detached (inl (vert g (e x)))) = _
  rw [Config.Hom.nodeAll_viaAnc, Face.detached_apply, Config.graph_anc_node]
  rw [Pack.Hom.node_inl, Config.beam_inl]
  change star (((add g c j).atom (f.restHom.anc z.1) (f.restHom.vert _)).wave i) = _
  rw [Config.Hom.atom_in]
  have dj : f.restCfg.ordEmb () = j := congrFun (c.addOrdFace_ordRest (list g) (fun _ => j)) ()
  generalize z.1 = t
  split
  · subst t
    rw [← congrArg (· s) dj]
    exact congrArg (fun a : QAtom => star (a.wave i)) (f.restCfg.atom_in () (e x) s)
  rename_i ne
  have hz : f.restCfg.atom t (vert g (e x)) = 0 := by
    by_cases h' : t ∈ Set.range (f.restCfg.ordEmb ())
    · obtain ⟨b,rfl⟩ := h'
      exact (f.restCfg.atom_in () (e x) b).trans
        (h b (by rintro rfl; exact ne (congrArg (· b) dj)))
    · exact f.restCfg.atom_out h'
  rw [hz, QAtom.wave_zero, star_zero]

theorem cost (x) :
    g.cost i (e x) = ∑ z, (scene A g i e j (inl z) (inr x)).mass := by
  let f := via g j
  let k := labels g i e x
  change f.restCfg.cost A.engine.a i k = _
  rw [Config.cost_eq_sum]
  refine Fintype.sum_of_injective _ c.viaAnc.injective _ _ ?_ ?_
  · intro z hz
    cases z using Config.viaRec
    · rw [off, WaveSum.mass_zero]
    · exact False.elim (hz ⟨_,rfl⟩)
  · intro y
    rw [← f.restHom.graph_nodeAll, Config.Hom.nodeAll_viaAnc, Config.Hom.nodeAll_viaNode]
    rfl

variable [A.Genuine] [Finite β]

abbrev stage : Curtain A.player β :=
  (Raw.curtain A (full g A.engine) i).pull (labels g i e)

theorem image_gate :
    D.A.nG.cut ((gate g A.engine c j).fin i).range =
      (stage A g i e).via (Raw.source A i c) (Raw.via A i c) (scene A g i e j) := by
  unfold stage scene
  rw [Curtain.pull_via]
  exact Raw.image ..

theorem start (x) : ((stage A g i e).q x).start = 0 := rfl

theorem size (x) :
    (((stage A g i e).q x).len : ℝ) = A.engine.a * g.diag (e x) + g.bg.mass (e x) := by
  change (pack g).fullLen A.engine.a (vert g (e x)) = _
  rw [Pack.fullLen, Pack.mass_bg]
  rfl

theorem wide (x) :
    (stage A g i e).w x = (((stage A g i e).q x).len : ℝ) + g.cost i (e x) := rfl

end Attach

open Attach

abbrev Sites (N : Numerics) := Here N false ⊕ Here N true

namespace Sites

variable (N : Numerics)

def both : Sites N ≃ Vertex N :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ => by simp))).trans
    (Equiv.sumCompl (fun v => locale N v = false))

def passive : Set (Sites N) := {x | Passive N (both N x)}
abbrev side : Sites N → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem side_eq (x) : locale N (both N x) = side N x := by
  cases x with
  | inl x => exact x.property
  | inr x => exact x.property

def single : (b : Bool) → Here N b → Sites N
| false => inl
| true => inr

theorem here (b) (x) : both N (single N b x) = x.val := by cases b <;> rfl

variable (n : ℕ) (i : Ind)

def halfE (b) : Here N b ≃ (half N n b).I := .refl _
def whole : Sites N ≃ (merged N n).I := both N

theorem here_cost (b) (x) :
    (merged N n).cost i (whole N n (single N b x)) =
      (half N n b).cost i (halfE N n b x) := by
  rw [whole, here, OrdGroup.cost, OrdGroup.cost]
  rw [Fintype.sum_eq_single (α := (merged N n).supp) b,
    Fintype.sum_eq_single (α := (half N n b).supp) ()]
  · rfl
  · rintro ⟨⟩ h; exact False.elim (h rfl)
  · intro k h
    rw [query_cross_zero _ _ _ _ (ne_of_eq_of_ne x.property h.symm), QAtom.wave_zero, WaveSum.comass_zero]

def internal : WGraph (Sites N) := (background N n).sub (both N)

end Sites

namespace Puzzle
open Sites

variable (n : ℕ) (i : Ind)
local notation "N" => A.engine.N

section
variable [A.Genuine]

abbrev one (b) : Curtain A.player (Here N b) :=
  stage A (half N n b) i (halfE N n b)
abbrev two : Curtain A.player (Sites N) := (one A n i false).pair (one A n i true)
abbrev allSites : Curtain A.player (Sites N) :=
  stage A (merged N n) i (whole N n)

theorem q_at (b x) :
    (allSites A n i).q (single N b x) = (one A n i b).q x := by
  unfold allSites one
  refine Portion.ext rfl ?_
  apply NNReal.eq
  rw [size, size, whole, here]
  exact (half_width N n b x).symm

theorem w_at (b x) :
    (allSites A n i).w (single N b x) = (one A n i b).w x := by
  unfold allSites one
  rw [wide, wide, here_cost]
  exact congrArg (fun q : Portion => (q.len : ℝ) + _) (q_at A n i b x)

theorem q : (allSites A n i).q = (two A n i).q := by
  funext x
  cases x with
  | inl x => exact q_at A n i false x
  | inr x => exact q_at A n i true x

theorem w : (allSites A n i).w = (two A n i).w := by
  funext x
  cases x with
  | inl x => exact w_at A n i false x
  | inr x => exact w_at A n i true x

end

variable {c : Cfg} (j : Bool ↪ c.A)

abbrev canvas := scene A (merged N n) i (whole N n) j

theorem detached : (canvas A n i j).sub inr = internal N n :=
  Edges.ext fun x y => new A (merged N n) i (whole N n) j x y

def peg (b : Bool) : Unit ↪ c.A := ⟨fun _ => j b, injective_of_subsingleton _⟩

theorem side_scene (b) :
    (canvas A n i j).sub (Sum.map _root_.id (Sites.single N b)) =
      scene A (half N n b) i (halfE N n b) (peg j b) := by
  have cross (z x) :
      (canvas A n i j) (inl z) (inr (Sites.single N b x)) =
        scene A (half N n b) i (halfE N n b) (peg j b) (inl z) (inr x) := by
    unfold canvas
    cases z using Config.viaRec with
    | viaNode => rw [off, off]
    | viaAnc y =>
      rw [anc (s := b), anc (s := ())]
      · rw [whole, here]; rfl
      · rintro ⟨⟩ h; exact False.elim (h rfl)
      · intro k h
        rw [whole, here]
        exact query_cross_zero _ _ _ _ (ne_of_eq_of_ne x.property h.symm)
  refine Edges.ext ?_
  rintro (z|x) (w'|y)
  · exact (old A (merged N n) i (whole N n) j z w').trans (old ..).symm
  · exact cross z y
  · rw [← Edges.rev, ← Edges.rev _ (inl w') _]
    exact congrArg star (cross w' x)
  · change canvas A n i j (inr (Sites.single N b x)) (inr (Sites.single N b y)) = _
    unfold canvas
    rw [new, new, whole, here, here]
    rfl

def ports (b : Bool) : Set (c.NodeAll (spanN i)) :=
  {z | ∃ y : Fin (spanN i), z = c.viaAnc (j b,y)}

theorem query (z x) (ne : canvas A n i j (inl z) (inr x) ≠ 0) :
    z ∈ ports i j (side N x) ∧ x ∉ Sites.passive N := by
  unfold canvas at ne
  cases z using Config.viaRec with
  | viaNode => exact False.elim (ne (off ..))
  | viaAnc y =>
    rw [anc (s := side N x)] at ne
    · split at ne
      · rename_i eq
        refine ⟨⟨y.2, congrArg _ (Prod.ext eq rfl)⟩, ?_⟩
        intro hp
        apply ne
        rw [whole, query_passive_zero _ _ _ hp, QAtom.wave_zero, star_zero]
      · exact False.elim (ne rfl)
    · intro k h
      exact query_cross_zero _ _ _ _ (ne_of_eq_of_ne (side_eq N x) h.symm)

theorem cross (x y) (hne : side N x ≠ side N y)
    (ne : canvas A n i j (inr x) (inr y) ≠ 0) : x ∈ Sites.passive N := by
  unfold canvas at ne
  rw [new, whole] at ne
  rw [← side_eq, ← side_eq] at hne
  exact passive_of_cross N n _ _ hne ne

variable [A.Genuine]

theorem coherent :
    (Curtain.partition (ports i j) (Sites.passive N)).Coherent (canvas A n i j)
      (Sum.elim (Raw.source A i c).w (two A n i).w) (two A n i).q where
  unique := by
    rintro z b d ⟨y,rfl⟩ ⟨t,he⟩
    exact j.injective (congrArg Prod.fst (c.viaAnc.injective he))
  isolate := by
    rintro z z' b d ⟨y,rfl⟩ ⟨t,rfl⟩ ne
    unfold canvas at ne
    rw [old] at ne
    exact False.elim (ne (Config.graph_anc_anc ..))
  query := query A n i j
  cross x y h ne := ⟨cross A n i j x y h ne, cross A n i j y x h.symm (by
    rw [← Edges.rev]
    exact mt star_eq_zero.mp ne)⟩
  length x := by
    rw [Sum.elim_inr, ← w, ← q]
    unfold allSites canvas
    rw [wide, ← Attach.cost]

def width (x : Sites N) : ℝ :=
  A.engine.a * (merged N n).diag (whole N n x) + (merged N n).bg.mass (whole N n x)

theorem len (x) : (((two A n i).q x).len : ℝ) = width A n x := by
  rw [← q]
  exact size A (merged N n) i (whole N n) x

variable [A.player.Full] [SilkAPI] [ArenaAPI]

include j in
theorem bridges :
    ∃ z : ∀ k, ((wing A.engine n false).fin k ⊗ₒ (wing A.engine n true).fin k).Cut,
      (∀ k, D.A.nG.cut (z k) = (two A n k).edge (internal N n) (Sites.passive N)) ∧
      UniformApprox z := by
  have pass (k x) (h : x ∈ Sites.passive N) :
      (two A n k).w x = (((two A n k).q x).len : ℝ) :=
    (coherent A n k j).pass h
  exact Curtain.edge_approx (fun k => one A n k false) (fun k => one A n k true)
    _ _ (fun x => width A n x.val) (fun k => funext fun x => ((pass k _ x.property).trans (len ..)).symm)
    (fun k x h => (pass k x h).le)

omit [A.player.Full] [SilkAPI] [ArenaAPI] in
private theorem side_via (b) :
    D.A.nG.cut ((gate (half N n b) A.engine c (peg j b)).fin i).range =
      (one A n i b).via (Raw.source A i c) (Raw.via A i c)
        ((canvas A n i j).sub (Sum.map _root_.id (Sites.single N b))) := by
  rw [side_scene]
  exact image_gate A _ _ (halfE N n b) _

omit [SilkAPI] in
theorem solve (z : ((wings A.engine n).fin i).Cut)
    (hz : D.A.nG.cut z = (two A n i).edge (internal N n) (Sites.passive N)) :
    ∃ k : (output A.engine n).fin i ≅ₒ (wings A.engine n).fin i,
      (((A.engine.sec c).fin i).id ⊗ₕ k.hom).map ((gate (merged N n) A.engine c j).fin i).range =
        left ((wing A.engine n true).fin i)
          ((gate (half N n false) A.engine c (peg j false)).fin i).range ⊓
        right ((wing A.engine n false).fin i)
          ((gate (half N n true) A.engine c (peg j true)).fin i).range ⊓
        (⊤ : ((A.engine.sec c).fin i).Cut) ⊗ₛ z := by
  obtain ⟨k,hk⟩ := (allSites A n i).align_via (Raw.source A i c) (Raw.via A i c)
    (two A n i) (canvas A n i j) (w ..) (q ..)
  refine ⟨k, Curtain.cut_injective ?_⟩
  rw [AddFun.cut_map, D.A.nG_map_tens, AddFun.map_id, AddFun.cut_inf, AddFun.cut_inf,
    cut_tens D, AddFun.cut_top, hz, cut_left D, cut_right D]
  rw [image_gate A _ i (whole N n) j, side_via, side_via, ← detached A n i j]
  exact hk.trans (Curtain.via_pair _ (one A n i false) (one A n i true) _
    (coherent A n i j) _ (D.A.nG.map_injective (A.embed_injective ..)))

end Puzzle
end OAI.NumberTheory.BSD.C10.Pair
