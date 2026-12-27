module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout

/-!
# Branch positions in a window

A branch layout is just a pair of ordinary star layouts (for the input
and retained ribbons), with branches between and fixed positions for
their removed leaf and their hook. In a singleton window these conditions
cost nothing; for families, also require the branch control (e.g. on the
inverse gap), and one can achieve fixed positions by a finite subdivision.
Most lemmas assume the family index nonempty (to nail down positions).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat


open BSD.Bound

namespace WX

variable {C : Context}
variable (W : WX C)

/-- Layout for a family of branch removals. -/
@[ext]
structure BranchPose {p q : W.Pose} {X Y : W.α → Ribbon}
    (hx : p.Lays X) (hy : q.Lays Y) (b : W.α → Branch) where
  fits : ∀ i, (b i).Fits (X i) (Y i)
  ctrl : Branch.Ctrl W.b.u b X
  leaf : W.I
  hook : W.I
  leaf_eq : ∀ i, W.k i leaf = (b i).leaf
  hook_eq : ∀ i, W.k i hook = (b i).hook

variable {W}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

instance [Nonempty W.α] : Subsingleton (W.BranchPose hx hy b) :=
  let i := Classical.ofNonempty (α := W.α)
  ⟨fun h k => BranchPose.ext ((W.k i).injective (by rw [h.leaf_eq,k.leaf_eq]))
    ((W.k i).injective (by rw [h.hook_eq,k.hook_eq]))⟩

section
variable [Nonempty W.α]
include h

lemma root : p.root = q.root := by
  let i : W.α := Classical.ofNonempty
  exact (W.k i).injective (by rw [hx.root,hy.root,(h.fits i).root])

lemma fresh : h.leaf ∉ q.leaves := by
  let i : W.α := Classical.ofNonempty
  rw [← hy.mem_leaves i,h.leaf_eq]
  exact fun m => (h.fits i).fresh ((Y i).mem_leaves.mp m).1

lemma mem_leaves (a) : a ∈ p.leaves ↔ a = h.leaf ∨ a ∈ q.leaves := by
  let i : W.α := Classical.ofNonempty
  rw [← hx.mem_leaves i,(h.fits i).leaves,Finset.mem_insert,hy.mem_leaves, ← h.leaf_eq]
  simp

lemma leaf_mem : h.leaf ∈ p.leaves := (h.mem_leaves _).mpr (Or.inl rfl)

lemma leaf_ne : h.leaf ≠ q.root := by rw [← h.root]; exact p.ne_root h.leaf_mem

lemma leaves : p.leaves = q.leaves.cons h.leaf h.fresh := by
  ext a; simp [h.mem_leaves]

lemma nodes : p.nodes.Perm (h.leaf :: q.nodes) :=
  Multiset.coe_eq_coe.mp (congrArg Finset.val h.leaves)

lemma hook_mem : h.hook = q.root ∨ h.hook ∈ q.leaves := by
  let i : W.α := Classical.ofNonempty
  rw [← hy.mem_face i,h.hook_eq]
  exact (h.fits i).hook_mem

lemma leaf_hook : h.leaf ≠ h.hook :=
  h.hook_mem.elim (fun e f => h.leaf_ne (f.trans e)) (fun m f => h.fresh (f.symm ▸ m))

lemma subset : q.leaves ⊆ p.leaves := fun a ha => (h.mem_leaves a).mpr (Or.inr ha)

lemma cut_eq (a) (ha : a ∈ q.leaves) : hx.cut a = hy.cut a :=
  hx.cut_eq hy (h.subset ha) ha (fun i => (h.fits i).root)
    (fun i => (h.fits i).spoke _ ((Y i).mem_leaves.mp ((hy.mem_leaves ..).mpr ha)))

lemma perm : hx.box.ps.Perm (hx.cut h.leaf :: hy.box.ps) := by
  have e : q.nodes.map hx.cut = q.nodes.map hy.cut :=
    List.map_inj_left.mpr h.cut_eq
  simpa [e] using h.nodes.map hx.cut

lemma box_subset : hy.box.ps ⊆ hx.box.ps :=
  fun _ ha => h.perm.mem_iff.mpr (List.mem_cons_of_mem _ ha)

end

include h in
lemma w : hx.box.w = hy.box.w :=
  hx.w_eq hy fun i => (h.fits i).word

lemma hook_root (i) :
    (b i).hook = (Y i).star.root ↔ h.hook = q.root := by
  rw [← h.hook_eq, ← hy.root]
  simp


/-- Requested place. -/
def place : W.Plc :=
  ⟨_,h.ctrl.place⟩

@[simp] lemma place_val : h.place.val = fun i => (b i).place := rfl

/-- Pin duration at the leaf. -/
def duration (_h : W.BranchPose hx hy b) : W.Depth :=
  ⟨fun i => (b i).pin (Y i), (hy.geo.width _).abs⟩

/-- Guard needed at the hook. -/
def lock : W.Depth := ⟨_,h.ctrl.lock hx.geo hy.geo⟩

/-- Pole charged at the root. -/
def cost : W.Cap := ⟨_,h.ctrl.costPole hx.geo hy.geo h.fits⟩


@[simp] lemma duration_apply (i) : h.duration i = (b i).pin (Y i) := rfl

@[simp] lemma lock_apply (i) : h.lock i = (b i).lock (X i) (Y i) := rfl

@[simp] lemma cost_apply (i) : h.cost i = (b i).costPole (X i) (Y i) := rfl

lemma duration_nonneg : 0 ≤ h.duration := fun i => (b i).pin_nonneg _

lemma lock_nonneg : 0 ≤ h.lock := fun i => (b i).lock_nonneg _ _

lemma cost_nonneg : 0 ≤ h.cost := fun i => (b i).costPole_nonneg _ _

lemma duration_eq (i) : h.duration i = (Y i).width (b i).leaf :=
  (h.fits i).pin (hy.valid i)

lemma pay (a c : W.Cap) : a + h.cost ≤ c ↔ ∀ i,
    ((b i).fee (X i) (Y i)).pay (a i) ≤ c i := by
  simp only [Branch.fee_pay]; rfl

lemma depthPay (v : W.Plc) (k l : W.Depth) : l ≤ k - v.get h.cost ↔
    ∀ i, l i ≤ ((b i).fee (X i) (Y i) (v i)).edge (k i) := by
  simp only [Branch.fee_edge]; rfl

lemma pay_le {a c} (pay : a + h.cost ≤ c) : a ≤ c :=
  (le_add_of_nonneg_right h.cost_nonneg).trans pay


/-- Recast with new source and target, preserving branch input width. -/
def recast {p' q' : W.Pose} {X' Y' : W.α → Ribbon}
    (hx' : p'.Lays X') (hy' : q'.Lays Y')
    (fit : ∀ i, (b i).Fits (X' i) (Y' i))
    (hw : ∀ i, (X i).width (b i).leaf = (X' i).width (b i).leaf) :
    W.BranchPose hx' hy' b where
  fits := fit
  ctrl := h.ctrl.of_width hw
  leaf := h.leaf
  hook := h.hook
  leaf_eq := h.leaf_eq
  hook_eq := h.hook_eq


def step {V : WX C} (s : W.Step V) :
    V.BranchPose (hx.step s) (hy.step s) (fun j => b (s.r j)) where
  fits _ := h.fits _
  ctrl := h.ctrl.reindex _ s.linLe.lin
  leaf := s.e h.leaf
  hook := s.e h.hook
  leaf_eq _ := (s.eq _ _).trans (h.leaf_eq _)
  hook_eq _ := (s.eq _ _).trans (h.hook_eq _)


end BranchPose


namespace Pose.Lays

variable (hx hy)

include hx hy in
private lemma locate (fit : ∀ i, (b i).Fits (X i) (Y i)) (i) :
    ∃ p : W.I × W.I, W.k i p.1 = (b i).leaf ∧ W.k i p.2 = (b i).hook := by
  obtain ⟨l,hl⟩ := hx.face i (fit i).toCover.leaf_X.1
  obtain ⟨k,hk⟩ := hy.face i (fit i).hook_mem
  exact ⟨(l,k),hl,hk⟩

/-- Positions in a singleton window. -/
lemma branchPose [Subsingleton W.α] (fit : ∀ i, (b i).Fits (X i) (Y i)) (i : W.α) :
    Nonempty (W.BranchPose hx hy b) := by
  obtain ⟨d,dl,dk⟩ := hx.locate hy fit i
  have hu : Branch.Ctrl W.b.u b X := by
    have eb : b = fun _ => b i := funext fun j => congrArg b (Subsingleton.elim ..)
    have ex : X = fun _ => X i := funext fun j => congrArg X (Subsingleton.elim ..)
    rw [eb, ex]
    exact .const _ _ (fit i).valid
  exact ⟨⟨fit,hu,d.1,d.2,
    fun j => Subsingleton.elim i j ▸ dl, fun j => Subsingleton.elim i j ▸ dk⟩⟩


/-- Positions on a finite partition (or any window step to the same piece). -/
lemma position (fit : ∀ i, (b i).Fits (X i) (Y i))
    (ctrl : Branch.Ctrl W.b.u b X) :
    ∃ p : W.α → W.I × W.I, ∀ {V : WX C} (s : W.Step V) d, (∀ j, p (s.r j) = d) →
      Nonempty (V.BranchPose (hx.step s) (hy.step s) (fun j => b (s.r j))) := by
  choose p hp using hx.locate hy fit
  refine ⟨p,fun s d e => ⟨⟨fun _ => fit _, ctrl.reindex _ s.linLe.lin,
    s.e d.1,s.e d.2,fun j => ?_,fun j => ?_⟩⟩⟩
  · rw [s.eq,← e j]; exact (hp _).1
  · rw [s.eq,← e j]; exact (hp _).2

end Pose.Lays


lemma Covers.branchPose {x y : Ribbon} {b : Branch} {i : W.α}
    (cw : W.Covers (x.axes C) i) (vx : x.Valid C) (vy : y.Valid C)
    (fit : b.Fits x y) :
    ∃ p q : W.Pose, ∃ (hx : p.Lays (fun _ => x)) (hy : q.Lays (fun _ => y)),
      Nonempty (W.BranchPose hx hy (fun _ => b)) := by
  have := cw.one
  obtain ⟨p,hx⟩ := cw.lays vx
  obtain ⟨q,hy⟩ := (cw.mono (fit.live _)).lays vy
  exact ⟨p,q,hx,hy,hx.branchPose hy (fun _ => fit) i⟩

end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
