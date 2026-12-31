module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.OpticsSelectContact
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.House
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Birth, then last contact

On a segment with already established last contact scenario, we select a
first threshold in the escape range: a birth of creases. The analysis has two parts:
a final tail on which a projected slope gap is guaranteed by near-contact transfer
in the Kerr regime; and the earlier selection via genericity and stable lens crossing.

Here we follow that selection on an abstract family of amplitude tapes. We will
later apply this in the inner selection, at a fixed prototype.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Following the first threshold

Here we set up a single segment, called a `Tape`: the backdrop, graph and address
as functions of amplitude. In the selection argument after we have already secured
last contact (the second threshold), the first threshold is the birth of multiple first
arrivals. On an interior interval, its stability is governed by lens crossing.
On the final tail before contact, we rely instead on Kerr optics.

We start with a notion of good behavior on a single segment.
-/

section

open Kerr

structure Tape where
  d : ℝ → Backdrop
  f : ℝ × V 3 → ℝ
  addr : ℝ × V 3 → V 3

namespace Tape

variable (t : Tape)

def edge (b : ℝ) (n : V 3) := t.f (b, n)

def arc : Arc where
  gap b n := level (t.d b) (dir n) - t.edge b n
  addr b n := t.addr (b, n)

def lens (b : ℝ) := (t.d b).cyl.lens (t.edge b)

lemma gap_eq (b) {n} (hn : rad n = 1) :
    t.arc.gap b n = level (t.d b) n - t.edge b n := by
  simp only [arc, dir_eq hn]

/-- Basic validity for a tape, independent of edge placement. -/
structure Stock (h : House) (t : Tape) : Prop where
  ok : ∀ b ∈ spanB, h.OK (t.d b)
  addr : ∀ b ∈ spanB, ∀ n ∈ shell, t.addr (b, n) ∈ shell
  cd : ∀ z ∈ Arc.band, ContDiffAt ℝ 6 t.f z
  cyl {b} : b ∈ spanB → Cyl.Tends 6 100 (𝓝 b) (fun x => (t.d x).cyl) (t.d b).cyl

/-- At every amplitude we have an edge. And we have controlled last contact. -/
structure Good (h : House) (t : Tape) : Prop extends Stock h t where
  radius : ∀ z ∈ Arc.band, t.f z ∈ Ioo 0.49 wallX
  tracks : t.arc.Good
  mild : t.arc.Mild

namespace Good

variable {h : House} {t : Tape} (g : Good h t) {b : ℝ}
include g

lemma edge (b) (hb : b ∈ spanB) : (t.d b).cyl.Edge 6 (t.edge b) := by
  refine ⟨(g.ok _ hb).out, (show (0:ℝ) ≤ 0 from le_rfl), fun x hx => ?_, fun x hx => ?_⟩
  · exact Ioo_subset_Ioo (by norm_num) le_rfl (g.radius (b, x) ⟨hb, hx⟩)
  · exact (g.cd (b, x) ⟨hb, hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma edgeTends (hb : b ∈ innerB) :
    Cyl.EdgeTends 6 (𝓝 b) (fun x => (t.d x).cyl) (t.d b).cyl t.edge (t.edge b) := by
  have mem := Ioo_subset_Icc_self hb
  refine ⟨g.edge b mem, ?_, fun n hn => ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hb] with x hx using g.edge _ (Ioo_subset_Icc_self hx)
  · exact ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post (g.cd _ ⟨mem, hn⟩)

lemma escape (hb : b ∈ spanB) (lt : b < t.arc.C) : Escape (t.d b) (t.edge b) := by
  have u := g.tracks.unit
  have pos := g.tracks.before g.tracks.toDescending hb lt
  rw [gap_eq t b u] at pos
  exact ⟨_, u, sub_pos.mp pos⟩

lemma has [Cyl.API] (hb : b ∈ spanB) (lt : b < t.arc.C) :
    (t.d b).cyl.HasLens (t.edge b) 100 :=
  hasLens (g.ok _ hb) (g.edge _ hb) (g.escape hb lt)

lemma sound [Cyl.API] [Bridge.CoreAPI]
    (hb : b ∈ spanB) (lt : b < t.arc.C) : (t.lens b).Sound :=
  Bridge.CoreAPI.sound (g.has hb lt)

lemma lenses [Cyl.API] [Bridge.CoreAPI] (hb : b ∈ innerB) (lt : b < t.arc.C) :
    Lens.Near (𝓝 b) t.lens (t.lens b) :=
  let mem := Ioo_subset_Icc_self hb
  Bridge.CoreAPI.near (g.has mem lt) (g.cyl mem) (g.edgeTends hb)

lemma mark_unit : rad t.arc.mark = 1 :=
  g.addr _ g.tracks.span _ g.tracks.unit

end Good
end Tape
end

/-!
## Framing the first threshold

Suppose we have a stable crossing up to a certain marker `m`, and the slope gap
criterion from there all the way to last contact. We spell out the resulting
scenario.
-/

section

open Kerr

/-- Common amplitude markers for a set of tapes. -/
structure Frame where
  a : ℝ
  m : ℝ
  test : Lens.Score

namespace Tape

variable (t : Tape) (k : Frame)

/-- Birth threshold and angle coordinates within the frame. -/
def start := Classical.epsilon fun z : ℝ × V 2 =>
  Lens.Crossing t.lens k.a z.1 k.m ∧ k.test.Mark t.lens z.1 z.2

def B := (t.start k).1
def first : sph 2 := (sph.stereo k.test.s).symm (t.start k).2

def birth : V 3 := sph.incl (t.first k)
def birthAddr := t.addr (t.B k, t.birth k)

lemma birth_unit : t.birth k ∈ shell := rad_eq_one.mpr (t.first k).property

/-- Birth on `[a,m]` and projected gaps from there through the escaping tail. -/
structure Framed (h : House) (k : Frame) (t : Tape) : Prop extends Good h t where
  left : k.a ∈ innerB
  right : k.m < t.arc.C
  exists_crossing : ∃ z : ℝ × V 2, Lens.Crossing t.lens k.a z.1 k.m ∧ k.test.Mark t.lens z.1 z.2
  tail : ∀ b ∈ Ico k.m t.arc.C, (t.lens b).Gap

namespace Framed

variable {t k} {h : House} (f : Framed h k t) {b : ℝ}
include f

lemma crossing : Lens.Crossing t.lens k.a (t.B k) k.m :=
  (Classical.epsilon_spec f.exists_crossing).1

lemma test : k.test.Mark t.lens (t.B k) (t.start k).2 :=
  (Classical.epsilon_spec f.exists_crossing).2

lemma between : t.B k < t.arc.C := f.crossing.right.trans f.right

lemma mem : t.B k ∈ Ioo k.a 1 :=
  ⟨f.crossing.left, f.between.trans f.tracks.mem.2⟩

lemma inner : Ioo k.a 1 ⊆ innerB := Ioo_subset_Ioo f.left.1.le le_rfl

lemma span : Ioo k.a 1 ⊆ spanB := f.inner.trans Ioo_subset_Icc_self

lemma birthAddr_unit : t.birthAddr k ∈ shell :=
  f.addr _ (f.span f.mem) _ (birth_unit ..)

lemma singular : (t.lens (t.B k)).Singular (t.first k) :=
  f.test.singular

lemma regular (z) (ne : z ≠ t.first k) :
    (t.lens (t.B k)).Regular ((t.lens (t.B k)).hit z) z := by
  by_contra bad
  exact ne (f.crossing.singular.unique bad f.singular)

lemma single (hb : b ∈ Ioo k.a 1) (le : b ≤ t.B k) : (t.lens b).Single := by
  rcases le.eq_or_lt with rfl|lt
  · exact f.crossing.single
  · exact (f.crossing.clear b ⟨hb.1.le, lt⟩).1

lemma gap (lo : t.B k < b) (hi : b < t.arc.C) : (t.lens b).Gap := by
  rcases le_total b k.m with le|le
  · exact f.crossing.gap b ⟨lo, le⟩
  · exact f.tail b ⟨le, hi⟩

omit f in
private lemma winning {y z} (w : (t.lens b).wins y z) :
    Winning (t.d b) (t.edge b) (sph.incl z) := by
  obtain ⟨r, win, _, eq⟩ := w
  exact ⟨r, win, eq⟩

variable [Cyl.API] [Bridge.CoreAPI] [Lens.API]

lemma win (hb : b ∈ Ioo k.a 1) (le : b ≤ t.B k) (n) (hn : rad n = 1) :
    Winning (t.d b) (t.edge b) n :=
  winning (Lens.API.all_winners (f.sound (f.span hb) (lt_of_le_of_lt le f.between))
    (f.single hb le) ⟨n, rad_eq_one.mp hn⟩)

lemma regime (hb : b ∈ Ioo k.a 1) :
    Regime (t.d b) (t.edge b) b (t.B k) t.arc.C t.arc.point where
  edge := f.edge _ (f.span hb)
  radius n hn := (f.radius (b, n) ⟨f.span hb, hn⟩).1
  escape := f.escape (f.span hb)
  full lt := (f.has (f.span hb) lt).full
  single le := (Bridge.CoreAPI.single
    (f.has (f.span hb) (lt_of_le_of_lt le f.between))).mp (f.single hb le)
  win := f.win hb
  outside le _ hn := outside (f.ok _ (f.span hb)) (f.edge _ (f.span hb)) hn (f.win hb le _ hn)
  gap lo hi := (Bridge.CoreAPI.gap (f.has (f.span hb) hi)).mp (f.gap lo hi)
  touch eq := by
    subst b
    have v := f.tracks.touch
    rw [gap_eq _ _ f.tracks.unit] at v
    exact (sub_eq_zero.mp v).symm
  strict le _ hn ne := by
    have v := f.tracks.after f.tracks.toDescending (f.span hb) le hn ne
    rw [gap_eq _ _ hn] at v
    exact sub_neg.mp v

omit [Lens.API] in
lemma sound_B : (t.lens (t.B k)).Sound :=
  f.sound (f.span f.mem) f.between

lemma stable_win (n : V 3) (hn : rad n = 1) (ne : n ≠ t.birth k) :
    ∀ᶠ bn in 𝓝 (t.B k, n), rad bn.2 = 1 →
      Winning (t.d bn.1) (t.edge bn.1) bn.2 := by
  let z : sph 2 := ⟨n, rad_eq_one.mp hn⟩
  have reg := f.regular z (fun eq => ne (congrArg sph.incl eq))
  have sound : ∀ᶠ b in 𝓝 (t.B k), (t.lens b).Sound := by
    filter_upwards [isOpen_Ioo.mem_nhds f.mem, gt_mem_nhds f.between] with b hb hi
    exact f.sound (f.span hb) hi
  have ev := Lens.API.regular (f.lenses (f.inner f.mem) f.between) sound
    f.sound_B f.crossing.single z reg
  obtain ⟨s, hs, u, hu, ok⟩ := mem_prod_iff.mp ev
  have eq : 𝓝 z = comap sph.incl (𝓝 n) := nhds_subtype_eq_comap
  obtain ⟨v, hv, sub⟩ := mem_comap.mp (eq ▸ hu)
  rw [nhds_prod_eq]
  refine mem_prod_iff.mpr ⟨s, hs, v, hv, fun bn p unit => ?_⟩
  let y : sph 2 := ⟨bn.2, rad_eq_one.mp unit⟩
  exact winning (ok (a := (bn.1, y)) ⟨p.1, sub p.2⟩).1

lemma stable_outside : ∀ᶠ b in 𝓝 (t.B k), ∀ n, rad n = 1 →
    t.edge b n < level (t.d b) n := by
  suffices ∀ᶠ b in 𝓝 (t.B k), ∀ n ∈ shell, 0 < t.arc.gap b n by
    filter_upwards [this] with b v n hn
    rw [← sub_pos, ← t.gap_eq b hn]
    exact v n hn
  apply (isCompact_rad_eq 1).eventually_all
  intro n hn
  have p : 0 < t.arc.gap (t.B k) n := by
    rw [t.gap_eq _ hn]; exact sub_pos.mpr ((f.regime f.mem).outside le_rfl n hn)
  rw [← nhds_prod_eq]
  exact (f.tracks.cd (t.B k, n) ⟨f.span f.mem, hn⟩).continuousAt.eventually (lt_mem_nhds p)

omit [Lens.API] [Cyl.API] [Bridge.CoreAPI] in
lemma middle (hb : b ∈ Ioo k.a k.m) : b ∈ innerB ∧ b < t.arc.C :=
  let lt := hb.2.trans f.right
  ⟨f.inner ⟨hb.1, lt.trans f.tracks.mem.2⟩, lt⟩

omit [Lens.API] in
lemma sound_middle (hb : b ∈ Ioo k.a k.m) : (t.lens b).Sound :=
  f.sound (Ioo_subset_Icc_self (f.middle hb).1) (f.middle hb).2

end Framed
end Tape
end

/-!
## Motion of tapes

Consider families of tapes with steering parameter `y` near a center, and a
filter of approximants. For stability we will already want convergence through
one steering derivative, in particular of the lens endpoint jets used for birth.
-/

namespace Tape

def graph (T : V 3 → Tape) : Panel 3 → ℝ := fun z => (T z.1.2).edge z.1.1 z.2
def addresses (T : V 3 → Tape) : Panel 3 → V 3 := fun z => (T z.1.2).addr (z.1.1, z.2)
/-- Observable pair (angular derivative of sky label, second derivative)
as a function of amplitude, steering and angular coordinates. -/
def jac (T : V 3 → Tape) (s v : Bool) (z : (ℝ × V 3) × V 2) :=
  ((T z.1.2).lens z.1.1).J s v z.2

variable {ι : Type}

/-- Motion of a family of tapes, with the center indexed as one of the approximants. -/
structure Motion (h : House) (l : Filter ι) (T : ι → V 3 → Tape) (i₀ : ι) (y : V 3) : Prop where
  center : pure i₀ ≤ l
  good : Good h (T i₀ y)
  stock : ∀ᶠ z in l ×ˢ 𝓝 y, Stock h (T z.1 z.2)
  shape : PanelTends 6 l (fun i => graph (T i)) (graph (T i₀)) y
  addr : PanelTends 1 l (fun i => addresses (T i)) (addresses (T i₀)) y
  gaps : Arc.Fine l (fun i => Arc.gapField (arc ∘ T i)) (Arc.gapField (arc ∘ T i₀)) y
  cyl : ∀ b ∈ innerB, Cyl.Tends 6 100 ((l ×ˢ 𝓝 y) ×ˢ 𝓝 b)
    (fun z => ((T z.1.1 z.1.2).d z.2).cyl) ((T i₀ y).d b).cyl
  jets : ∀ b ∈ innerB, b < (T i₀ y).arc.C →
    ∀ s v x, ((T i₀ y).lens b).Winner s v x →
    TendsCAt 1 l (fun i => jac (T i) s v) (jac (T i₀) s v) ((b, y), x)

namespace Motion

variable {h : House} {l : Filter ι} {T : ι → V 3 → Tape} {i₀ : ι} {y : V 3}
    (p : Motion h l T i₀ y)

include p

lemma here {q : Tape → Prop} (hq : ∀ᶠ z in l ×ˢ 𝓝 y, q (T z.1 z.2)) : q (T i₀ y) := by
  have le : pure (i₀, y) ≤ (l ×ˢ 𝓝 y) := by rw [← prod_pure_pure]; exact prod_mono p.center (pure_le_nhds _)
  exact le hq

lemma goods : ∀ᶠ z in l ×ˢ 𝓝 y, Good h (T z.1 z.2) := by
  have r : ∀ᶠ z in l ×ˢ 𝓝 y, ∀ w ∈ Arc.band, (T z.1 z.2).f w ∈ Ioo 0.49 wallX :=
    Arc.compact.eventually_all fun w hw =>
      (p.shape.slice w hw).tendsto.eventually (isOpen_Ioo.mem_nhds (p.good.radius w hw))
  have mild := p.good.mild.persist (f := fun z : ι × V 3 => (T z.1 z.2).arc) p.addr.slice
  filter_upwards [p.stock, r, (p.good.tracks.stable p.center p.gaps).1, mild] with
    _ stock radius tracks mild using ⟨stock, radius, tracks, mild⟩

lemma contact : TendsCAt 1 l (fun i w => (T i w).arc.stop)
    (fun w => (T i₀ w).arc.stop) y :=
  (p.good.tracks.stable p.center p.gaps).2

lemma mark : TendsCAt 1 l (fun i w => (T i w).arc.mark)
    (fun w => (T i₀ w).arc.mark) y :=
  ((p.contact.fst.prodMk tendsCAt_id).prodMk p.contact.snd).andThen
    (p.addr _ p.good.tracks.span _ p.good.tracks.unit)

variable {b : ℝ}

lemma jetsOn (hb : b ∈ innerB) (lt : b < (T i₀ y).arc.C)
    (s v x) (w : ((T i₀ y).lens b).Winner s v x) :
    TendsCAt 1 (l ×ˢ 𝓝 y) (fun i z => ((T i.1 i.2).lens z.1).J s v z.2)
      (fun z => ((T i₀ y).lens z.1).J s v z.2) (b, x) := by
  exact (((tendsCAt_fst (p := (b, x))).prodMk (tendsCAt_const tendsto_snd)).prodMk tendsCAt_snd).andThen
    ((p.jets b hb lt s v x w).reindex tendsto_fst)

variable [Cyl.API] [Bridge.CoreAPI]

/-- The geometry to play the lens theorem varies continuously
(in the sense of lens nearness) until contact. -/
lemma lenses (hb : b ∈ innerB) (lt : b < (T i₀ y).arc.C) :
    Lens.Near ((l ×ˢ 𝓝 y) ×ˢ 𝓝 b) (fun z => (T z.1.1 z.1.2).lens z.2) ((T i₀ y).lens b) := by
  have mem := Ioo_subset_Icc_self hb
  refine Bridge.CoreAPI.near (p.good.has mem lt) (p.cyl _ hb) ⟨p.good.edge _ mem, ?_, ?_⟩
  · filter_upwards [tendsto_fst.eventually p.goods, tendsto_snd.eventually (isOpen_Ioo.mem_nhds hb)]
      with z g hb using g.edge _ (Ioo_subset_Icc_self hb)
  · intro n hn
    exact ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((p.shape.slice (b, n) ⟨mem, hn⟩).reindex tendsto_fst)

/-!
### Smoothness when framed
-/

section

variable [Lens.API] {k : Frame}
    (fs : ∀ᶠ i in l ×ˢ 𝓝 y, Framed h k (T i.1 i.2))
include fs

omit [Cyl.API] [Bridge.CoreAPI] [Lens.API] p fs in
private lemma slice {G : ι → ℝ → Lens} {R : Lens} {B : ι → ℝ}
    (n : Lens.Near (l ×ˢ 𝓝 b) (fun z => G z.1 z.2) R) (v : Tendsto B l (𝓝 b)) :
    Lens.Near l (fun i => G i (B i)) R :=
  n.reindex (tendsto_id.prodMk v)

lemma tendsto_B : Tendsto (fun i => (T i.1 i.2).B k) (l ×ˢ 𝓝 y) (𝓝 ((T i₀ y).B k)) := by
  have f : Framed h k (T i₀ y) := p.here fs
  refine Lens.API.threshold (G := fun i : ι × V 3 => (T i.1 i.2).lens)
    (fun _ hb => f.sound_middle hb) (fun _ hb => fs.mono fun _ g => g.sound_middle hb)
    ?_ f.crossing (fs.mono fun _ g => g.crossing)
  intro b hb
  exact slice (p.lenses (f.middle hb).1 (f.middle hb).2) tendsto_const_nhds

lemma tendsto_first : Tendsto (fun i => (T i.1 i.2).first k) (l ×ˢ 𝓝 y) (𝓝 ((T i₀ y).first k)) := by
  have f : Framed h k (T i₀ y) := p.here fs
  have v := slice (G := fun i : ι × V 3 => (T i.1 i.2).lens)
    (p.lenses (f.inner f.mem) f.between) (p.tendsto_B fs)
  exact Lens.API.singular v (fs.mono fun _ g => g.sound_B) f.sound_B f.crossing.single
    _ f.regular _ (fs.mono fun _ g => g.singular)

lemma tendsto_birthAddr :
    Tendsto (fun i => (T i.1 i.2).birthAddr k) (l ×ˢ 𝓝 y) (𝓝 ((T i₀ y).birthAddr k)) := by
  have f : Framed h k (T i₀ y) := p.here fs
  exact (p.addr.slice _ ⟨f.span f.mem, birth_unit ..⟩).tendsto_apply
    ((p.tendsto_B fs).prodMk_nhds (continuous_subtype_val.continuousAt.tendsto.comp (p.tendsto_first fs)))

lemma tendsto_start : Tendsto (fun i => (T i.1 i.2).start k) (l ×ˢ 𝓝 y) (𝓝 ((T i₀ y).start k)) := by
  let s := sph.stereo (n := 2) k.test.s
  have all x : x ∈ s.target := (sph.stereo_target _).symm ▸ mem_univ _
  have v := s.continuousAt (s.map_target (all ((T i₀ y).start k).2))
  have e (u : Tape) : s (u.first k) = (u.start k).2 := s.right_inv (all _)
  have v' : Tendsto (fun i => s ((T i.1 i.2).first k)) (l ×ˢ 𝓝 y) (𝓝 (s ((T i₀ y).first k))) :=
    v.tendsto.comp (p.tendsto_first fs)
  simp only [e] at v'
  exact (p.tendsto_B fs).prodMk_nhds v'

omit [Cyl.API] [Bridge.CoreAPI] [Lens.API] p fs in
private lemma implicit {g : ι → V 3 → ℝ × V 2} {R : ι → V 3 × ℝ × V 2 → ℝ × V 2}
    (hp : pure i₀ ≤ l)
    (h : TendsCAt 1 l R (R i₀) (y, g i₀ y))
    (reg : (fderiv ℝ (fun z => R i₀ (y, z)) (g i₀ y)).IsInvertible)
    (v : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 y) (𝓝 (g i₀ y)))
    (ev : ∀ᶠ z in l ×ˢ 𝓝 y, R z.1 (z.2, g z.1 z.2) = 0) :
    TendsCAt 1 l g (g i₀) y := by
  have j : Tendsto (fun w => (i₀, w)) (𝓝 y) (l ×ˢ 𝓝 y) :=
    (tendsto_const_pure.mono_right hp).prodMk tendsto_id
  exact h.implicit le_rfl reg v (v.comp j) ev (j.eventually ev)

/-- At birth, apply implicit functions to the score in the common frame. -/
lemma birth : TendsCAt 1 l (fun i w => (T i w).start k)
    (fun w => (T i₀ w).start k) y := by
  have f : Framed h k (T i₀ y) := p.here fs
  let R i (v : V 3 × ℝ × V 2) := k.test.eval (T i v.1).lens v.2
  have r : TendsCAt 1 l R (R i₀) (y, (T i₀ y).start k) := by
    have pr := tendsCAt_snd (l := l) (n := 1) (p := (y, (T i₀ y).start k))
    have j := ((pr.fst.prodMk tendsCAt_fst).prodMk pr.snd).andThen
      (p.jets _ (f.inner f.mem) f.between _ _ _ f.test.winner)
    exact (pr.prodMk j).post f.test.smooth
  have ev : ∀ᶠ z in l ×ˢ 𝓝 y, R z.1 (z.2, (T z.1 z.2).start k) = 0 :=
    fs.mono fun _ g => g.test.zero
  exact implicit p.center r f.test.transverse (p.tendsto_start fs) ev

end

/-!
### Selecting the first threshold

We apply stable lens crossing to frame a set of approximating tapes.
This is done on an interval with Clear at left and Gap at right on the model tape.
The right endpoint is chosen via transfer so Gap is guaranteed on a final open
tail up to last contact, uniformly even on approximants.
-/

open Kerr

def Band (p : V 4) (n : V 3) := |dir (Model.spin p) ⬝ᵥ n| ≤ 1/8

/-- Spin and scale conditions needed for uniform transfer. -/
def Scale (l : Filter ι) (T : ι → V 3 → Tape) (i₀ : ι) (y : V 3) :=
  ∃ ε > 0, ∀ᶠ z in l ×ˢ 𝓝 y, ∀ b ∈ spanB,
    let d := (T z.1 z.2).d b
    ε ≤ d.ε ∧ Band d.p (T i₀ y).arc.point

omit [Bridge.CoreAPI] [Cyl.API] p in
private lemma cluster {a : Arc} (u : a.Good) {A : ι → Arc}
    (v : TendsCOn 1 l (fun i => Function.uncurry (A i).gap) (Function.uncurry a.gap) Arc.band)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in l ×ˢ 𝓝 a.C, ∀ x ∈ shell, 0 < (A z.1).gap z.2 x →
      dist x a.point + (A z.1).gap z.2 x < r := by
  apply (isCompact_rad_eq 1).eventually_all
  intro x hn
  have tg := (v (a.C, x) ⟨u.span, hn⟩).tendsto
  rw [nhds_prod_eq] at tg
  have gap := tg.comp tendsto_prodAssoc
  by_cases e : x = a.point
  · subst x
    have pos : dist a.point a.point + a.gap a.C a.point < r := by
      rw [dist_self, u.touch, add_zero]; exact hr
    exact (((tendsto_snd.dist tendsto_const_nhds).add gap).eventually (gt_mem_nhds pos)).mono
      fun _ lt _ => lt
  · have neg := u.after u.toDescending u.span le_rfl hn (.inr e)
    exact (gap.eventually (gt_mem_nhds neg)).mono fun _ lt pos => (lt.not_gt pos).elim

variable (s : Scale l T i₀ y)
include s

/-- For amplitude near the prototype last contact threshold, any
remaining escape comes with a projected gap. -/
lemma late :
    ∀ᶠ z in (l ×ˢ 𝓝 y) ×ˢ 𝓝 ((T i₀ y).arc.C), z.2 < (T z.1.1 z.1.2).arc.C → ((T z.1.1 z.1.2).lens z.2).Gap := by
  obtain ⟨ε, e, scale⟩ := s
  obtain ⟨r, hr, tr⟩ := h.transfer ε e
  have cl := cluster (A := fun z : ι × V 3 => (T z.1 z.2).arc) p.good.tracks p.gaps.value.slice hr
  filter_upwards [cl, tendsto_fst.eventually scale, tendsto_fst.eventually p.goods,
    tendsto_snd.eventually (isOpen_Ioo.mem_nhds p.good.tracks.mem)]
    with z cl sc g hb hi
  have mem := Ioo_subset_Icc_self hb
  apply (Bridge.CoreAPI.gap (g.has mem hi)).mpr
  refine tr _ (g.ok _ mem).transfer (sc _ mem).1 _ (g.edge _ mem) (g.escape mem hi)
    _ p.good.tracks.unit (sc _ mem).2 fun n hn pos => ?_
  specialize cl n hn
  rw [gap_eq _ _ hn] at cl
  exact cl (sub_pos.mpr pos)

/-- Goal on the final tail. -/
def Tail (m : ℝ) (u : Tape) :=
  m < u.arc.C ∧ ∀ b ∈ Ico m u.arc.C, (u.lens b).Gap

lemma marker (hb : b < (T i₀ y).arc.C) : ∃ m > b, ∀ᶠ i in l ×ˢ 𝓝 y, Tail m (T i.1 i.2) := by
  obtain ⟨v, hv, u, hu, gap⟩ := mem_prod_iff.mp (p.late s)
  obtain ⟨x, z, mem, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨m, lo, hi⟩ := exists_between (max_lt mem.1 hb)
  obtain ⟨xm, bm⟩ := max_lt_iff.mp lo
  have ev := p.contact.fst.tendsto.eventually (Ioo_mem_nhds hi mem.2)
  refine ⟨m, bm, ?_⟩
  filter_upwards [hv, ev] with i hv hi
  exact ⟨hi.1, fun a ha => gap (a := (i, a))
    ⟨hv, sub ⟨lt_of_lt_of_le xm ha.1, ha.2.trans hi.2⟩⟩ ha.2⟩

/-- With a clear seed and genericity up to contact at center, find a frame
working jointly in the approximation filter and near the steering center. -/
lemma pick (hb : b ∈ innerB) (hi : b < (T i₀ y).arc.C)
    (path : Lens.GoodPath (T i₀ y).lens (Ico b (T i₀ y).arc.C)) (clear : ((T i₀ y).lens b).Clear) :
    ∃ k, ∀ᶠ i in l ×ˢ 𝓝 y, Framed h k (T i.1 i.2) := by
  obtain ⟨m, bm, late⟩ := p.marker s hi
  obtain ⟨mc, tail⟩ := p.here late
  obtain ⟨a, ha, b', cross⟩ := path b m bm
    (fun _ v => ⟨v.1, lt_of_le_of_lt v.2 mc⟩)
    clear (tail m ⟨le_rfl, mc⟩)
  have mid : Icc a m ⊆ innerB := fun _ v =>
    ⟨lt_of_lt_of_le (hb.1.trans ha.1) v.1,
      lt_of_le_of_lt v.2 (mc.trans p.good.tracks.mem.2)⟩
  have pa : ∀ᶠ i in l ×ˢ 𝓝 y, Lens.PathOn (T i.1 i.2).lens a m := by
    filter_upwards [p.goods, late] with i g ta using
      ⟨fun _ hw => g.sound (Ioo_subset_Icc_self (mid hw)) (lt_of_le_of_lt hw.2 ta.1),
        fun _ hw => g.lenses (mid hw) (lt_of_le_of_lt hw.2 ta.1)⟩
  obtain ⟨D, ev⟩ := cross.stable _ _ pa
    (fun _ hw => p.lenses (mid hw) (lt_of_le_of_lt hw.2 mc))
    (p.jetsOn (mid ⟨cross.left.le, cross.right.le⟩) (cross.right.trans mc))
  refine ⟨⟨a, m, D⟩, ?_⟩
  filter_upwards [p.goods, ev, late] with i g cr ta
  obtain ⟨c, cross', x, mark⟩ := cr
  exact ⟨g, mid ⟨le_rfl, ha.2.le⟩, ta.1, ⟨(c, x), cross', mark⟩, ta.2⟩

end Motion
end Tape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select
