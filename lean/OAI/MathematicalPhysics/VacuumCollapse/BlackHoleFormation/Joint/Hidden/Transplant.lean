module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Arrangement
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximalExistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureRide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.LorGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing

/-!
# Transplanting hidden sites

The final provider for `Hidden.API`. Given a development and any number
of model crossings on matching data (pairwise disjoint pieces of data),
make a copy of that development in which to place the patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff

open SmoothBranching.Lor

/-!
## Star gluing

A hub and countably many satellites. Each satellite glued to the hub by
an isometry on an open subset; disjoint images; relatively closed graphs.
We give a general lemma (`weld`) using equality of labels to describe the
gluing relation (no topology needed on the labels), then apply it to this
configuration.
-/

namespace Weld

/-- The identification along common labels is a closed graph of a
partial isometry. -/
def Overlap {α : Type} (X Y : Region) (p : X.M → α) (q : Y.M → α) : Prop :=
  ∃ D ⊆ X.U, ∃ f, X.g.IsoEmb Y.g ∞ D Y.U f ∧
    (∀ x ∈ X.U, ∀ y ∈ Y.U, (p x = q y ↔ x ∈ D ∧ f x = y)) ∧
    ∀ x ∈ X.U, ∀ y ∈ Y.U, p x ≠ q y → ∀ᶠ z in 𝓝 (x, y), p z.1 ≠ q z.2

namespace Overlap
variable {α : Type} {X Y : Region} {p : X.M → α} {q : Y.M → α}

lemma refl (hr : X.Regular ∞) (hp : Function.Injective p) : Overlap X X p p := by
  refine ⟨_, subset_rfl, _, hr.isoEmb_id, fun x hx y _ => ⟨fun e => ⟨hx, hp e⟩,
    fun e => congrArg p e.2⟩, ?_⟩
  intro x _ y _ ne
  have e : x ≠ y := fun h => ne (congrArg p h)
  exact ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
    (x := (x, y)) e).mono fun _ ne h => ne (hp h)

lemma empty (hy : Y.U.Nonempty) (dis : ∀ x y, p x ≠ q y) : Overlap X Y p q := by
  obtain ⟨y, -⟩ := hy
  refine ⟨∅, empty_subset _, (fun _ => y), ?_,
    fun x _ z _ => iff_of_false (dis x z) (fun h => h.1),
    fun _ _ _ _ _ => Eventually.of_forall fun _ => dis _ _⟩
  refine ⟨⟨isOpen_empty, mapsTo_empty .., fun _ hx => hx.elim, fun _ hx => hx.elim,
    fun _ hx => hx.elim⟩, injOn_empty _⟩

lemma symm (h : Overlap X Y p q) (hx : X.U.Nonempty) : Overlap Y X q p := by
  have : Nonempty X.M := hx.to_subtype.map Subtype.val
  obtain ⟨D, sub, f, iso, iff, cl⟩ := h
  refine ⟨_, iso.mapsTo.image_subset, _,
    iso.invFunOn.maps (iso.invFunOn.mapsTo.mono_right sub), ?_, ?_⟩
  · intro y hy x hx
    rw [eq_comm, iff x hx y hy]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨mem_image_of_mem _ hx, iso.injOn.leftInvOn_invFunOn hx⟩
    · rintro ⟨hy, rfl⟩; exact Function.invFunOn_pos hy
  · intro y hy x hx ne
    exact ((continuous_swap.tendsto (y, x)).eventually (cl x hx y hy ne.symm)).mono
      fun _ h => h.symm

end Overlap

/-- Gluing by common labels. Follows the amalgamation strategy. -/
theorem weld {ι α : Type} [Countable ι] (X : ι → Region) (p : ∀ i, (X i).M → α)
    (non : ∀ i, (X i).U.Nonempty)
    (op : ∀ i, IsOpen (X i).U)
    (inj : ∀ i, Function.Injective (p i))
    (over : ∀ i j, Overlap (X i) (X j) (p i) (p j)) :
    ∃ (N : Mfd 4) (g : Lor N) (e : ∀ i, (X i).M → N), Reg N 2 ∧
      (∀ i, (X i).g.IsoEmb g ∞ (X i).U univ (e i)) ∧
      ∀ i j, ∀ x ∈ (X i).U, ∀ y ∈ (X j).U, e i x = e j y ↔ p i x = p j y := by
  have oc : Glue.OpenCocycle (fun i => (X i).U) (fun i j x y => p i x = p j y) := by
    constructor
    · exact op
    · exact fun _ _ _ => (inj _).eq_iff
    · exact fun _ _ _ => Eq.symm
    · exact fun _ _ _ _ _ => Eq.trans
    · intro i j x hx y hy eq
      obtain ⟨D, sub, f, iso, k, -⟩ := over i j
      obtain ⟨hx, rfl⟩ := (k x hx y hy).mp eq
      exact ⟨_, rfl, iso.continuousAt hx, (iso.isOpen.eventually_mem hx).mono
        fun _ hz => (k _ (sub hz) _ (iso.mapsTo hz)).mpr ⟨hz, rfl⟩⟩
    · intro i j x hx y hy
      obtain ⟨_, -, _, -, -, cl⟩ := over i j
      exact cl x hx y hy
  obtain ⟨T, t, sc, t2, e, h⟩ := oc.realize non
  have compatible (i j) :
      let d := (e i).trans (e j).symm
      (X i).g.IsoEmb (X j).g ∞ d.source d.target d := by
    intro d
    obtain ⟨D, -, f, iso, k, -⟩ := over i j
    have step {x} (hx : x ∈ d.source) : x ∈ D ∧ f x = d x := by
      have hxi := (h.source i).subset hx.1
      have hxj : d x ∈ (X j).U := (h.source j).subset ((e j).map_target hx.2)
      exact (k _ hxi _ hxj).mp ((h.eq hxi hxj).mp ((e j).right_inv hx.2).symm)
    exact ((iso.restrict d.open_source (fun _ hx => (step hx).1)).congr
      (fun _ hx => (step hx).2.symm)).maps d.mapsTo

  let G : Glue T (∞ + 1) (fun i => (X i).M) :=
    ⟨e, h.cover, by decide, fun i j => (compatible i j).cd⟩
  obtain ⟨g, hg⟩ := G.lor (fun i => (X i).g) compatible
  refine ⟨G.mfd, g, fun i => e i, G.reg.of_le (by decide), ?_, fun _ _ _ hx _ hy => h.eq hx hy⟩
  intro i
  rw [← h.source i]
  exact (hg i).maps (mapsTo_univ ..)

end Weld

open Weld in
/-- Gluing satellites along disjoint parts of a hub. -/
theorem star_gluing {ι : Type} [Countable ι] (H : Region) (S : ι → Region)
    (hr : H.Regular ∞) (sr : ∀ i, (S i).Regular ∞)
    (hn : H.U.Nonempty) (sn : ∀ i, (S i).U.Nonempty)
    (D : ∀ i, Set (S i).M) (f : ∀ i, (S i).M → H.M)
    (sub : ∀ i, D i ⊆ (S i).U)
    (iso : ∀ i, (S i).g.IsoEmb H.g ∞ (D i) H.U (f i))
    (apart : Pairwise fun i j => Disjoint (f i '' D i) (f j '' D j))
    (closed : ∀ i, ∀ x ∈ (S i).U, ∀ y ∈ H.U, ¬ (x ∈ D i ∧ f i x = y) →
      ∀ᶠ z in 𝓝 (x, y), ¬ (z.1 ∈ D i ∧ f i z.1 = z.2)) :
    ∃ (N : Mfd 4) (g : Lor N) (j : H.M → N) (k : ∀ i, (S i).M → N), Reg N 2 ∧
      H.g.IsoEmb g ∞ H.U univ j ∧
      (∀ i, (S i).g.IsoEmb g ∞ (S i).U univ (k i)) ∧
      (∀ i, ∀ x ∈ (S i).U, k i x ∈ j '' H.U ↔ x ∈ D i) ∧
      (∀ i, EqOn (k i) (j ∘ f i) (D i)) ∧
      (Pairwise fun i j => Disjoint (k i '' (S i).U) (k j '' (S j).U)) := by
  classical
  let α := H.M ⊕ (Σ i, (S i).M)
  let p (i : ι) (x : (S i).M) : α :=
    if x ∈ D i then .inl (f i x) else .inr ⟨i, x⟩
  have inj (i) : Function.Injective (p i) := by
    intro x y
    unfold p
    split_ifs with hx hy hy
    · exact fun h => (iso i).injOn hx hy (Sum.inl.inj h)
    · simp
    · simp
    · simp [α]
  have eq (i x y) : p i x = .inl y ↔ x ∈ D i ∧ f i x = y := by
    by_cases hx : x ∈ D i <;> simp [p, hx, α]
  have dis {i j} (ne : i ≠ j) (x y) : p i x ≠ p j y := by
    unfold p
    split_ifs with hx hy hy
    · exact fun h => disjoint_left.mp (apart ne)
        (mem_image_of_mem _ hx) ⟨_, hy, Sum.inl.inj h.symm⟩
    · simp
    · simp
    · exact fun h => ne (congrArg Sigma.fst (Sum.inr.inj h))

  have edge (i) : Overlap (S i) H (p i) Sum.inl :=
    ⟨_, sub i, _, iso i, fun x _ y _ => eq i x y, fun x hx y hy ne =>
      (closed i x hx y hy (mt (eq ..).mpr ne)).mono fun _ => mt (eq ..).mp⟩

  let X (a : Option ι) := a.elim H S
  let q : ∀ a, (X a).M → α := Option.rec Sum.inl p
  have non : ∀ a, (X a).U.Nonempty := Option.rec hn sn
  have reg : ∀ a, (X a).Regular ∞ := Option.rec hr sr
  have inj' : ∀ a, Function.Injective (q a) :=
    Option.rec (fun _ _ => Sum.inl.inj) inj
  have over : ∀ a b, Overlap (X a) (X b) (q a) (q b) := by
    rintro (_ | i) (_ | j)
    · exact .refl (reg _) (inj' _)
    · exact (edge j).symm (sn j)
    · exact edge i
    · by_cases e : i = j
      · subst j; exact .refl (reg _) (inj' _)
      · exact .empty (non _) (dis e)
  obtain ⟨N, g, e, rn, isos, iff⟩ := weld X q non (fun a => (reg a).isOpen) inj' over

  let j := e none
  let k (i : ι) := e (some i)
  have core (i) : EqOn (k i) (j ∘ f i) (D i) :=
    fun _ hx => (iff (some i) none _ (sub i hx) _ ((iso i).mapsTo hx)).mpr
      ((eq ..).mpr ⟨hx, rfl⟩)
  refine ⟨N, g, j, k, rn, isos none, fun i => isos (some i), ?_, core, ?_⟩
  · intro i x hx
    refine ⟨?_, fun h => ⟨_, (iso i).mapsTo h, (core i h).symm⟩⟩
    rintro ⟨y, hy, h⟩
    exact ((eq ..).mp ((iff (some i) none x hx y hy).mp h.symm)).1
  · intro i t ne
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact dis ne x y ((iff (some i) (some t) x hx y hy).mp h.symm)

variable {X Y : Mission}

/-!
## Sleeves

Transport just the zone and post part of a model patch. We check this is
open and the identification of the zone with that of another development
has closed graph (in the product of sleeve and development).
-/

namespace Patch

def sleeve (a : Patch X) (s : Dir) (E : Set (V 3)) :=
  zone X s E ∪ (a.P \ X.U)

variable {a : Patch X} {s : Dir} {E : Set (V 3)}

lemma zone_sleeve : zone X s E ⊆ a.sleeve s E :=
  subset_union_left

lemma pre {x} (hx : x ∈ a.sleeve s E) : x ∈ zone X s E ↔ x ∈ X.U :=
  ⟨fun h => zone_sub h, fun h => hx.resolve_right (fun k => k.2 h)⟩

lemma face_sleeve (vx : X.Valid) : a.face ⊆ a.sleeve s E :=
  fun _ hx => Or.inr ⟨hx.1, (vx.isOpen.frontier_eq.subset hx.2).2⟩

namespace Raw
variable (h : a.Raw s E)
include h

lemma sleeve_sub : a.sleeve s E ⊆ a.P :=
  union_subset (zone_sub.trans h.sub) sdiff_subset

lemma sleeve_nonempty : (a.sleeve s E).Nonempty :=
  ⟨_, zone_sleeve (h.mem 0)⟩

lemma near_post (vx : X.Valid) (n : ℕ) {x} (hx : x ∈ a.P \ X.U) :
    ∀ᶠ z in 𝓝 x, z ∈ X.U →
      z ∈ zone X s E ∧ (s.orient X.g).Causal X.U (a.signal n) z := by
  by_cases hc : x ∈ closure X.U
  · exact h.near n x ⟨hx.1, vx.isOpen.frontier_eq.symm.subset ⟨hc, hx.2⟩⟩
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hc] with z hz k
  exact (hz (subset_closure k)).elim

lemma open_sleeve (vx : X.Valid) (op : IsOpen (zone X s E)) : IsOpen (a.sleeve s E) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x (hx | hx)
  · exact mem_of_superset (op.mem_nhds hx) zone_sleeve
  filter_upwards [h.ricciFlat.isOpen.mem_nhds hx.1, h.near_post vx 0 hx] with z hz near
  by_cases k : z ∈ X.U
  · exact Or.inl (near k).1
  exact Or.inr ⟨hz, k⟩

variable {f : X.M → Y.M}

lemma map_blowup [KAPI] (vy : Y.Valid) (i : X.g.IsoEmb Y.g ∞ (zone X s E) Y.U f) :
    Tendsto (fun n => |Y.g.kretsch (f (a.signal n))|) atTop atTop :=
  h.blowup.congr fun n => congrArg _ (i.two.kretsch_iso vy.toRegular.two (h.mem n)).symm

variable [PathTheory] [LimitAPI]

lemma map_signal (vx : X.Valid) (i : X.g.IsoEmb Y.g ∞ (zone X s E) Y.U f) {n x}
    (hx : x ∈ zone X s E) (c : (s.orient X.g).Causal X.U (a.signal n) x) :
    (s.orient Y.g).Causal Y.U (f (a.signal n)) (f x) :=
  (s.iso i).map_causal ((convex_zone vx).causal c (h.mem n) hx)

/-- Relatively closed graph. A limit on the post side cannot coincide
with a limit in Y.U: even one compact neighborhood in Y.U goes out of reach
of all sufficiently late signals, while each signal reaches a whole collar
near the post limit point. -/
theorem closed [KAPI] (vx : X.Valid) (vy : Y.Valid)
    (i : X.g.IsoEmb Y.g ∞ (zone X s E) Y.U f)
    (m : MapsTo f (zone X s E) (zone Y s E))
    {x y} (hx : x ∈ a.sleeve s E) (hy : y ∈ Y.U)
    (ne : ¬ (x ∈ zone X s E ∧ f x = y)) :
    ∀ᶠ z in 𝓝 (x, y), ¬ (z.1 ∈ zone X s E ∧ f z.1 = z.2) := by
  rcases hx with hx | hx
  · have e : f x ≠ y := fun h => ne ⟨hx, h⟩
    have t := ((i.continuousAt hx).tendsto.comp (continuous_fst.tendsto (x, y))).prodMk_nhds
      (continuous_snd.tendsto (x, y))
    filter_upwards [t.eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem e)] with z hz k
    exact hz k.2
  obtain ⟨K, hk, hyk, sub⟩ := exists_compact_subset vy.isOpen hy
  obtain ⟨n, hn⟩ := (late vy (h.map_blowup vy i) (fun n => m (h.mem n)) hk sub).exists
  filter_upwards [
    (continuous_fst.tendsto (x, y)).eventually (h.near_post vx n hx),
    (continuous_snd.tendsto (x, y)) (mem_interior_iff_mem_nhds.mp hyk)]
    with z near hz k
  exact hn ⟨_, k.2.symm ▸ hz, h.map_signal vx i k.1 (near (zone_sub k.1)).2⟩

end Raw
end Patch

/-!
## Transferring a hidden patch through a sleeve

Given a placement of a model sleeve in the new ambient space (as the
gluing will provide), verify the resulting extension.
-/

/-! ### Strong causality helpers -/

section
variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {A B : Set M}

lemma strong_image [PathCalc] {f} (i : g.IsoEmb h ∞ B univ f)
    (hs : g.StronglyCausal B) : h.StronglyCausal (f '' B) := by
  rintro _ ⟨x, hx, rfl⟩ V hv
  have : Nonempty M := ⟨x⟩
  obtain ⟨U, hu, k⟩ := hs hx _ ((i.continuousAt hx) hv)
  have back := i.invFunOn
  have nhds := (back.continuousAt (mem_image_of_mem f hx)).tendsto
  rw [i.injOn.leftInvOn_invFunOn hx] at nhds
  refine ⟨_, nhds hu, fun _ ha _ hb z c d => ?_⟩
  rw [← (Function.invFunOn_pos c.right_mem).2]
  exact k ha hb (back.map_causal c) (back.map_causal d)

lemma strong_union (oa : IsOpen A) (ob : IsOpen B)
    (past : g.PastSet (A ∪ B) A)
    (seam : g.CausallyConvex A (A ∩ B))
    (ha : g.StronglyCausal A) (hb : g.StronglyCausal B) :
    g.StronglyCausal (A ∪ B) := by
  have bridge {x y} (c : g.Causal (A ∪ B) x y) (hx : x ∈ A) (hy : y ∈ B) :
      ∃ z ∈ A ∩ B, g.Causal (A ∪ B) x z := by
    obtain ⟨p, hp, m, rfl, rfl⟩ := c
    obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := isPreconnected_Icc.image _ hp.continuousOn _ _ oa ob
      m.image_subset ⟨_, ⟨_, left_mem_Icc.mpr zero_le_one, rfl⟩, hx⟩
      ⟨_, ⟨_, right_mem_Icc.mpr zero_le_one, rfl⟩, hy⟩
    exact ⟨_, hz, hp.causal_of_le m ht.1 (Icc_subset_Icc_right ht.2)⟩

  have conv : g.CausallyConvex (A ∪ B) A := fun _ _ _ _ c _ hy => past c hy
  have cv : g.CausallyConvex (A ∪ B) B := by
    intro x z y c d hx hy
    rcases d.left_mem with hz | hz
    · obtain ⟨w, hw, e⟩ := bridge d hz hy
      have xa := past c hz
      exact (seam (conv.causal c xa hz) (conv.causal e hz hw.1) ⟨xa, hx⟩ hw).2
    exact hz
  rintro x (hx | hx)
  · exact conv.strongAt ha (.inl hx) (mem_nhdsWithin_of_mem_nhds (oa.mem_nhds hx))
  · exact cv.strongAt hb (.inr hx) (mem_nhdsWithin_of_mem_nhds (ob.mem_nhds hx))

end

/-! ### Transfer -/

lemma frontier_iff {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set M} {B : Set N} {x : M} {f : M → N} (mf : map f (𝓝 x) = 𝓝 (f x))
    (e : ∀ᶠ y in 𝓝 x, f y ∈ B ↔ y ∈ A) :
    f x ∈ frontier B ↔ x ∈ frontier A := by
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff,
    mem_closure_iff_frequently, mem_compl_iff, ← mf, frequently_map]
  exact and_congr (frequently_congr e) (frequently_congr (e.mono fun _ h => not_congr h))

namespace Patch

def transplant (a : Patch X) (s : Dir) (E : Set (V 3)) (Y : Mission) (f : X.M → Y.M) :
    Patch Y where
  P := Y.U ∪ f '' (a.sleeve s E)
  signal := f ∘ a.signal

variable [CurvatureAPI] [PathTheory] [LimitAPI] [SheetAPI] [KAPI]

/-- The destination already includes the sleeve, glued along the zone. -/
theorem Raw.transplant {a : Patch X} {s : Dir} {E : Set (V 3)} {f : X.M → Y.M}
    (h : a.Raw s E) (vx : X.Valid) (vy : Y.Valid)
    (i : X.g.IsoEmb Y.g ∞ (a.sleeve s E) univ f)
    (seam : ∀ x ∈ a.sleeve s E, f x ∈ Y.U ↔ x ∈ zone X s E)
    (zone_eq : f '' (zone X s E) = zone Y s E) :
    (a.transplant s E Y f).Raw s E := by
  let b := a.transplant s E Y f
  let A := a.sleeve s E
  let B := f '' A
  have ov : Y.U ∩ B = f '' (zone X s E) := by
    apply Subset.antisymm
    · rintro _ ⟨hy, x, hx, rfl⟩; exact mem_image_of_mem _ ((seam _ hx).mp hy)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(seam _ (zone_sleeve hx)).mpr hx, _, zone_sleeve hx, rfl⟩

  -- Face identification by locality of frontier.
  have fa : a.face ⊆ A := face_sleeve vx
  have fb : b.face ⊆ B :=
    fun _ hy => hy.1.resolve_left (vy.isOpen.frontier_eq.subset hy.2).2
  have fr {x} (hx : x ∈ A) : f x ∈ frontier Y.U ↔ x ∈ frontier X.U :=
    frontier_iff (i.map_nhds hx)
      ((i.isOpen.eventually_mem hx).mono fun _ hz => (seam _ hz).trans (pre hz))
  have face : b.face = f '' a.face := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := fb hy
      exact ⟨_, ⟨h.sleeve_sub hx, (fr hx).mp hy.2⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨.inr (mem_image_of_mem _ (fa hx)), (fr (fa hx)).mpr hx.2⟩

  have ric : Y.g.RicciFlat ∞ b.P := by
    apply ricciFlat_of_locally vy.reg₂ (vy.isOpen.union i.isOpen_image)
    rintro y (hy | hy)
    · exact ⟨_, hy, vy.toRicciFlat⟩
    · exact ⟨_, hy, i.ricciFlat_image (by decide)
        (h.ricciFlat.mono i.isOpen h.sleeve_sub) vy.reg₂⟩

  -- Transport the local optical geometry from a.face. Then Y.U is a
  -- past set (in this direction); its overlap with B is causally convex
  -- therein. So strong causality persists on their union.
  have pan : (s.orient Y.g).Panels Y.U b.face := by
    have pb : (s.orient Y.g).Panels (Y.U ∩ B) b.face := by
      rw [face, ov]
      exact (s.iso i).map_panels zone_sleeve fa (panels_change h.panels fun _ hx =>
        (i.isOpen.eventually_mem (fa hx)).mono fun _ => pre)
    exact panels_change pb fun _ hy =>
      (i.isOpen_image.eventually_mem (fb hy)).mono fun _ hz => (and_iff_left hz).symm
  have sh : Sheet (s.orient Y.g) Y.U b.P := ⟨vy.isOpen, subset_union_left, s.ricciFlat ric, pan⟩
  have strong : (s.orient Y.g).StronglyCausal b.P :=
    strong_union vy.isOpen i.isOpen_image sh.past
      (by rw [ov, zone_eq]; exact convex_zone vy)
      (s.strong vy.gh.strong) (s.strong (strong_image i (h.strong.mono h.sleeve_sub)))

  -- Transport signals.
  have op : IsOpen (zone X s E) := by
    have e : zone X s E = X.U ∩ A := Set.ext fun _ =>
      ⟨fun hx => ⟨zone_sub hx, zone_sleeve hx⟩, fun hx => (pre hx.2).mpr hx.1⟩
    exact e.symm ▸ vx.isOpen.inter i.isOpen
  have m : MapsTo f (zone X s E) (zone Y s E) :=
    (mapsTo_image ..).mono_right zone_eq.subset
  have iz := i.mono op zone_sleeve (m.mono_right zone_sub)

  change b.Raw s E
  refine ⟨sh.sub, ric, s.twice Y.g ▸ s.strong strong, face.symm ▸ h.nonempty.image _,
    pan, h.map_blowup vy iz, fun n => m (h.mem n), ?_⟩
  intro n y hy
  obtain ⟨x, hx, rfl⟩ := face.subset hy
  rw [← i.map_nhds (fa hx), eventually_map]
  filter_upwards [i.isOpen.eventually_mem (fa hx), h.near n x hx] with z hz near hu
  have k := (seam z hz).mp hu
  exact ⟨m k, h.map_signal vx iz k (near (zone_sub k)).2⟩

end Patch

/-!
## Zone identifications

On matching data the canonical isometry identifies the two zones.
Also repack a mission in new ambient space via isometric embedding.
-/

section
variable {s : Dir} {E F : Set (V 3)}
variable [PathTheory]

lemma maps_zone (vx : X.Valid) (sub : F ⊆ E) {f} (h : X.Link Y E f) :
    MapsTo f (zone X s F) (zone Y s F) := by
  rintro x ⟨⟨_, ⟨p, rfl⟩, c⟩, d⟩
  have dx := Mission.domain_mono sub d
  have hp : p ∈ E := by
    have k := c.causal (s.good vx.toGoodOn)
    apply dx.2
    cases s
    · exact Or.inl k
    · exact Or.inr k.of_reverse
  refine ⟨⟨_, mem_range_self p, ?_⟩, (h.iso.mapsTo dx).1,
    (h.shadow dx).subset.trans d.2⟩
  rw [← h.marking p hp]
  have dp := vx.domain_mark.mpr hp
  cases s
  · exact (h.chron dp dx).mpr c
  · exact ((h.chron dx dp).mpr c.of_reverse).reverse

lemma image_zone (vx : X.Valid) (vy : Y.Valid) (sub : F ⊆ E)
    {f g} (h : X.Links Y E f g) : f '' (zone X s F) = zone Y s F :=
  Subset.antisymm (maps_zone vx sub h.left).image_subset
    fun _ hy => ⟨_, maps_zone vy sub h.right hy,
      h.inverse.2 (Mission.domain_mono sub hy.2)⟩

variable [Mission.API]

lemma identify [LimitAPI] (vx : X.Valid) (vy : Y.Valid)
    (op : IsOpen E) (conn : IsConnected E) (eq : EqOn X.data Y.data E) (s : Dir) :
    ∃ f, X.g.IsoEmb Y.g ∞ (zone X s E) Y.U f ∧ f '' (zone X s E) = zone Y s E := by
  obtain ⟨f, g, h⟩ := Mission.API.links vx vy op conn eq
  have m := h.left.iso.restrict (open_zone vx (s := s) op) inter_subset_right
  exact ⟨f, m.maps (m.mapsTo.mono_right Mission.domain_sub), image_zone vx vy subset_rfl h⟩

/-! ### Copies -/

variable [Cau.DevAPI]

lemma image_zone_full (vx : X.Valid) (vy : Y.Valid) (e : X.data = Y.data)
    {j} (i : X.g.IsoEmb Y.g ∞ X.U Y.U j) (mark : j ∘ X.σ = Y.σ) :
    j '' (zone X s E) = zone Y s E := by
  obtain ⟨f, g, h⟩ := Mission.API.links vx vy isOpen_univ isConnected_univ
    (fun _ _ => congrFun e _)
  have du (Z : Mission) : Z.domain univ = Z.U :=
    Subset.antisymm Mission.domain_sub fun _ hz => ⟨hz, subset_univ _⟩
  have ii := h.left.iso
  rw [du, du] at ii
  have agree := vx.toDev.unique (by decide) vy.toRegular i.toLocalIso ii.toLocalIso
    (mark.trans (funext fun p => (h.left.marking p trivial).symm))
  exact (image_congr (agree.mono zone_sub)).trans (image_zone vx vy (subset_univ E) h)

variable {N : Mfd 4}

/-- The image mission. -/
def repack (X : Mission) (g : Lor N) (j : X.M → N) : Mission where
  M := N
  g := g
  U := j '' X.U
  σ := j ∘ X.σ

lemma repack_valid [CurvatureAPI] [SurfaceAPI] (vx : X.Valid)
    {g : Lor N} {j} (i : X.g.IsoEmb g ∞ X.U univ j) (r : Reg N 2) :
    (repack X g j).Valid ∧ (repack X g j).data = X.data ∧
      ∀ d F, j '' (zone X d F) = zone (repack X g j) d F := by
  have ii := i.maps (mapsTo_image ..)
  obtain ⟨dev, e⟩ := Cau.Maximal.copy_dev (by decide) vx.toDev
    (i.vacuum_image (by decide) vx.toVacuum r) ii
    (Cau.Maximal.copy_cauchy ii vx.cauchy)
  have vy : (repack X g j).Valid := vx.of_embeds dev e.symm j ii rfl
  exact ⟨vy, e, fun _ _ => image_zone_full vx vy e.symm ii rfl⟩

end

/-! ## Placing model patches -/

variable [PathTheory] [LimitAPI] [CurvatureAPI] [SurfaceAPI] [KAPI]
variable [Cau.DevAPI] [Mission.API] [SheetAPI]

theorem place {ι : Type} [Countable ι] {s : ι → Dir} {E : ι → Set (V 3)}
    {H : Mission} {X : ι → Mission} {a : ∀ i, Patch (X i)}
    (vh : H.Valid) (vx : ∀ i, (X i).Valid)
    (op : ∀ i, IsOpen (E i)) (conn : ∀ i, IsConnected (E i))
    (dis : Pairwise fun i j => Disjoint (E i) (E j))
    (eq : ∀ i, EqOn (X i).data H.data (E i))
    (raw : ∀ i, (a i).Raw (s i) (E i)) :
    ∃ Y : Mission, Y.Valid ∧ Y.data = H.data ∧ ∃ b : ι → Patch Y,
      (∀ i, (b i).Raw (s i) (E i)) ∧ (Pairwise fun i j => (b i).P ∩ (b j).P ⊆ Y.U) := by
  let S (i) : Region :=
    ⟨(X i).M, (X i).g, (a i).sleeve (s i) (E i)⟩
  have sr (i) : (S i).Regular ∞ :=
    (raw i).ricciFlat.toRegular.mono
      ((raw i).open_sleeve (vx i) (open_zone (vx i) (op i))) (raw i).sleeve_sub

  -- Isometric seams.
  let D i := zone (X i) (s i) (E i)
  choose f iso im using fun i => identify (vx i) vh (op i) (conn i) (eq i) (s i)
  have disjoint : Pairwise fun i l => Disjoint (f i '' D i) (f l '' D l) := by
    intro i l ne
    unfold D
    rw [im, im]
    apply disjoint_left.mpr
    intro y hi hl
    obtain ⟨p, hp⟩ := vh.nonempty_shadow hi.2.1
    exact disjoint_left.mp (dis ne) (hi.2.2 hp) (hl.2.2 hp)

  -- The assembly.
  obtain ⟨N, g, j, k, r, ij, ik, seam, core, d⟩ :=
    star_gluing H.toRegion S vh.toRegular sr vh.nonempty (fun i => (raw i).sleeve_nonempty)
      D f (fun _ => Patch.zone_sleeve) iso disjoint
      (fun i _ hx _ hy => (raw i).closed (vx i) vh (iso i)
        ((mapsTo_image ..).mono_right (im i).subset) hx hy)

  -- Repack and install the patches.
  let Y := repack H g j
  obtain ⟨vy, data, jm⟩ := repack_valid vh ij r
  let b i := (a i).transplant (s i) (E i) Y (k i)
  refine ⟨Y, vy, data, b, fun i => ?_, ?_⟩
  · have img : k i '' D i = zone Y (s i) (E i) :=
      (image_congr (core i)).trans ((image_comp ..).trans
        ((congrArg (j '' ·) (im i)).trans (jm ..)))
    exact (raw i).transplant (vx i) vy (ik i) (seam i) img
  · rintro i l ne y ⟨hi, hl⟩
    exact by_contra fun ny => disjoint_left.mp (d ne) (hi.resolve_left ny) (hl.resolve_left ny)

public theorem hiddenAPI [ModelAPI] [DisplayAPI] : API := by
  refine ⟨model, ModelAPI.stable, ?_⟩
  intro ι _ _ B s X dis vx h
  choose E sub op conn Y vy eq a raw using h
  have inside (i) := (sub i).trans (B i).disk_sub
  have d : Pairwise fun i j => Disjoint (E i) (E j) :=
    fun i j ne => (dis ne).mono (inside i) (inside j)
  obtain ⟨Z, vz, data, b, r, overlap⟩ := place vx vy op conn d eq raw
  refine ⟨Z, vz, data, fun out => DisplayAPI.display vz op d r overlap
    (fun i => (out i).trans (Mission.domain_mono (compl_subset_compl.mpr (inside i))))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.hiddenAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden
