module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Caption
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Monitor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Finish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Endpoint


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open Set _root_.Filter Filter Topology

namespace BSD.H.Restrict.Microscope
open P2 P2.H Primary SharedCat
open Score OrderDual

variable {u : Ultrafilter ℕ} {π : Plate u}
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)]
variable {M : Microscope Y π}
  {K : ℕ → Level}

def orbit {s : Sector} (h : ∀ᶠ n in u, s.Here (K n)) : Orbit u (fun n => shares (K n)) where
  s n := s.district (K n)
  ω := s.pole.width
  weight := tendsto_const_nhds.congr' (h.mono fun _ hn => hn.weight.symm)

section
variable {s : Sector} {h : ∀ᶠ n in u, s.Here (K n)}
  {B : ∀ n, Body (Y n) (shares (K n))}
  {F : M.Film} {D t : ℝ}
  (Z : Zone F B (orbit h) D)

lemma Zone.tendsto_miss (ht : t ∈ Icc 0 D) (k a b) :
    Tendsto (M.miss B s t k a b) ↑π.v
      (𝓝 (dirDist (Z.mesh.r t (F.q a) ⊓ Z.mesh.r t (F.q b)) (Z.mesh.r t (F.q k)))) := by
  rw [dirDist_eq_size_sup_sub,Z.red ht,Z.red ht,Z.red ht, ← InfHomClass.map_inf,
    ← SupHomClass.map_sup]
  refine ((Z.size_limit _).sub (Z.size_limit _)).congr fun i => ?_
  simp only [Lens.valn, ← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
  rfl

def Cross (F : M.Film) (B : ∀ n, Body (Y n) (shares (K n)))
    {s : Sector} (h : ∀ᶠ n in u, s.Here (K n)) (t : ℝ) (k a b : F.T) : Prop :=
  ∀ ⦃D⦄ (Z : Zone F B (orbit h) D), t ∈ Icc 0 D →
    Z.mesh.r t a ⊓ Z.mesh.r t b ≤ Z.mesh.r t k

lemma Zone.cross (ht : t ∈ Icc 0 D) {k a b}
    (hx : Z.mesh.r t a ⊓ Z.mesh.r t b ≤ Z.mesh.r t k) : Cross F B h t k a b := by
  intro D' Z' ht'
  obtain ⟨k,rfl⟩ := F.surj k
  obtain ⟨a,rfl⟩ := F.surj a
  obtain ⟨b,rfl⟩ := F.surj b
  rw [← dirDist_eq_zero,tendsto_nhds_unique
    (Z'.tendsto_miss ht' k a b) (Z.tendsto_miss ht k a b),dirDist_eq_zero]
  exact hx

def Paid (F : M.Film) (B : ∀ n, Body (Y n) (shares (K n))) (x : F.T) :=
  ∃ c, F.Good (fun n => (B n).cost) x c

lemma realize (m : F.Monitor B) (ht : 0 ≤ t)
    {k a b} (hk : Paid F B k) (ha : Paid F B a) (hb : Paid F B b)
    (hx : Cross F B h t k a b) :
    sat (m.pick k) ≤ sat (m.pick a) ⊔ sat (m.pick b) ⊔ (m.A.sector s t).down m.T := by
  obtain ⟨Z⟩ := F.zone B (orbit h) ht
  obtain ⟨_,k,rfl,hk⟩ := hk
  obtain ⟨_,a,rfl,ha⟩ := ha
  obtain ⟨_,b,rfl,hb⟩ := hb
  rw [← Depth.miss_zero,tendsto_nhds_unique
    (m.gap hk ha hb s ht) (Z.tendsto_miss ⟨ht,le_rfl⟩ k a b),dirDist_eq_zero]
  exact hx Z ⟨ht,le_rfl⟩

end

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
  [∀ n, CompleteSpace (Y n)]

namespace Frame

variable {A : ∀ n, Body (X n) (shares (K n))}
  {B : ∀ n, Body (Y n) (shares (K n))}
  {T : ∀ n, Twin (A n) (B n)}
  (D : Base u (fun n => (A n).cost))
  (F : M.Frame (fun n => (T n).G) (fun n => (B n).cost))

/-- Corresponding recovered nonnegative scores. -/
def Tested (f : Score D.T) (g : Score F.T) : Prop :=
  ∃ z, (D.transport F).Rec z ∧ (∀ᶠ n in u, z n ≤ 0) ∧
    f = D.record (emit z) ∧ g = F.record (emit z)

structure Exhibited (x : D.T) (y : F.T) : Prop where
  test : ∃ f g, Tested D F f g ∧ f.strict 0 = x ∧ g.strict 0 = y
  paid : Paid D.toFilm A x

variable {D F} {x : D.T} {y : F.T} {f : Score D.T} {g : Score F.T}

lemma Exhibited.matching (hx : Exhibited D F x y) : FiniteMatch D F x y :=
  let ⟨_,_,⟨z,hz,_,hf,hg⟩,e,e'⟩ := hx.test
  ⟨⟨emit z,0,D.agrees F hz,hf ▸ e.symm,hg ▸ e'.symm⟩,hx.paid⟩

lemma Exhibited.paid₂ (hx : Exhibited D F x y) : Paid F.toFilm B y :=
  let ⟨_,hp⟩ := hx.paid
  ⟨_,(transfer_heights D F x y hx.matching.agree _).mp hp⟩

lemma Tested.trial (ht : Tested D F f g) : Trial D F f g := by
  obtain ⟨z,hz,hn,rfl,rfl⟩ := ht
  have ag := D.agrees F hz
  obtain ⟨_,b,hb⟩ := ag.uniform
  let r := max b 0
  let f n := clip 0 r (emit z n)
  have he : ∀ᶠ n in u, emit z n = f n := by
    filter_upwards [hb,hn] with n hb hn
    refine (clip_eq ⟨?_,hb.2.trans (const_mono (le_max_left ..))⟩).symm
    simpa [emit] using! (op_le_op ..).mpr hn
  exact ⟨f,r,le_max_right ..,fun _ => clip_bounds (le_max_right ..) _,
    ag.congr he,(D.record_congr he).symm,(F.record_congr he).symm⟩

lemma Tested.bound (ht : Tested D F f g) (t : ℝ) :
    ∃ b, t ≤ b ∧ f ≤ const b ∧ g ≤ const b := by
  obtain ⟨_,_,_,hf,_,rfl,rfl⟩ := ht.trial
  exact ⟨_,le_max_left ..,(D.bounds hf).2.trans (const_mono (le_max_right ..)),
    (F.bounds hf).2.trans (const_mono (le_max_right ..))⟩

lemma Tested.scale (ht : Tested D F f g) (c : ℝ) : Tested D F (f.scale c) (g.scale c) := by
  obtain ⟨z,hz,hn,rfl,rfl⟩ := ht
  refine ⟨_,hz.scale c,hn.mono (fun _ h => (scale_mono c h).trans (by simp)),?_⟩
  rw [show emit (fun n => (z n).scale c) = fun n => (emit z n).scale c from
      funext fun n => op_scale (z n) c,D.record_scale (emit_uniform hz.uniform),
    F.record_scale (emit_uniform hz.uniform)]
  exact ⟨rfl,rfl⟩

private lemma op_injective {L : Type} [CompleteLattice L] :
    Function.Injective (fun f : Score L => f.op) :=
  Function.LeftInverse.injective (g := fun f : Score Lᵒᵈ => f.op) op_op

lemma Tested.sup {f' g'} (ht : Tested D F f g) (ht' : Tested D F f' g') :
    Tested D F (f ⊔ f') (g ⊔ g') := by
  obtain ⟨z,hz,hn,rfl,rfl⟩ := ht
  obtain ⟨w,hw,_,rfl,rfl⟩ := ht'
  refine ⟨_,hz.inf hw,hn.mono (fun _ => inf_le_of_left_le),?_,?_⟩
  · apply op_injective
    dsimp only
    rw [op_sup]
    exact ((D.transport F).bar_inf hz.uniform hw.uniform).symm
  · apply op_injective
    dsimp only
    rw [op_sup]
    exact ((D.transport F).send_inf hz hw).symm

variable {k : D.T} {j : F.T} {b : ℝ}

theorem net {S : Orbit u (fun n => shares (K n))}
    (Z : Zone D.toFilm A S b) (W : Zone F.toFilm B S b)
    (hk : Exhibited D F k j) (hx : Exhibited D F x y)
    (hl : k ≤ x) (hl' : j ≤ y)
    (ht : Tested D F f g) (hf : f ≤ const b) (hg : g ≤ const b) :
    Z.mesh.net b k x f = W.mesh.net b j y g :=
  let ⟨_,_,hp,e,e'⟩ := hk.test
  charge_net Z W hk.matching hx.matching hl hl' hf hg e e'
    (fun c _ => ((hp.scale c).sup ht).trial)

variable {s : Sector} (h : ∀ᶠ n in u, s.Here (K n))

lemma zero {x' y'} (hk : Exhibited D F k j) (hx : Exhibited D F x y) (hx' : Exhibited D F x' y')
    (hl : k ≤ x) (hl' : j ≤ y) (hle : k ≤ x')
    (hc : ∀ t : ℝ, 0 < t → Cross D.toFilm A h t k x x')
    (t : ℝ) (ht : 0 < t) : Cross F.toFilm B h t j y y' := by
  obtain ⟨f,g,hf,e,e'⟩ := hx'.test
  intro a V ha
  have lim := g.tendsto_strict_right 0
  rw [e'] at lim
  refine le_of_tendsto (tendsto_const_nhds.inf_nhds
    (((V.mesh.continuous ha).tendsto _).comp lim)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  let c := t/r
  have cp : 0 < c := div_pos ht hr
  obtain ⟨b,hb,h1,h2⟩ := (hf.scale c).bound t
  obtain ⟨Z⟩ := D.zone A (orbit h) (ht.le.trans hb)
  obtain ⟨W⟩ := F.zone B (orbit h) (ht.le.trans hb)
  have eq : W.mesh.net b j y (g.scale c) = 0 := by
    rw [← net Z W hk hx hl hl' (hf.scale c) h1 h2]
    exact Z.mesh.zero_net ⟨Z.dur,le_rfl⟩ hl hle _
      (by rw [strict_scale _ cp, zero_div,e]) (hc b (ht.trans_le hb) Z ⟨Z.dur,le_rfl⟩)
  refine W.cross ⟨ht.le,hb⟩ ?_ V ha
  have z := W.mesh.of_zero ⟨W.dur,le_rfl⟩ hl' eq ⟨ht,hb⟩
  rw [strict_scale _ cp, show t/c=r from div_div_cancel₀ ht.ne'] at z
  exact (inf_le_inf le_rfl (W.mesh.mono ⟨ht.le,hb⟩ le_sup_right)).trans z

lemma full (all : Exhibited D F ⊤ ⊤)
    (hk : Exhibited D F k j) (hx : Exhibited D F x y)
    (hl : k ≤ x) (hl' : j ≤ y) (hf : Tested D F f g)
    (hc : ∀ {b} (Z : Zone D.toFilm A (orbit h) b),
      ∀ t ∈ Ioc 0 b, Z.mesh.r t (k ⊔ f.strict t) ≤ Z.mesh.r t x)
    {t : ℝ} (ht : 0 < t) :
    Cross F.toFilm B h t y (j ⊔ g.strict t) (j ⊔ g.strict t) := by
  obtain ⟨b,hb,h1,h2⟩ := hf.bound t
  obtain ⟨Z⟩ := D.zone A (orbit h) (ht.le.trans hb)
  obtain ⟨W⟩ := F.zone B (orbit h) (ht.le.trans hb)
  refine W.cross ⟨ht.le,hb⟩ ?_
  rw [inf_idem]
  refine (W.mesh.full ⟨W.dur,le_rfl⟩ hl' g).mp ?_ t ⟨ht,hb⟩
  rw [← net Z W hk hx hl hl' hf h1 h2, ← net Z W hk all le_top le_top hf h1 h2,
    Z.mesh.full ⟨Z.dur,le_rfl⟩ hl]
  exact hc Z

/-! ### Interface -/

section

variable (D F)

abbrev edge (x : ∀ n, (X n)ᵒᵈ) := D.cut fun n => ofDual (x n)

variable {D F}

lemma primary {t} {k a b : ∀ n, (X n)ᵒᵈ}
    (hc : ∀ᶠ n in u, ∀ v ∈ s.district (K n),
      (A n).red v t (ofDual (a n)) ⊓ (A n).red v t (ofDual (b n)) ≤
        (A n).red v t (ofDual (k n))) :
    Cross D.toFilm A h t (D.edge k) (D.edge a) (D.edge b) := by
  intro d Z hd
  rw [← dirDist_eq_zero]
  apply tendsto_nhds_unique (Z.tendsto_miss hd _ _ _)
  refine tendsto_const_nhds.congr' (hc.mono fun n hn => ?_)
  have e : (A n).miss (s.district (K n)) t (ofDual (k n)) (ofDual (a n)) (ofDual (b n)) = 0 :=
    Finset.sum_eq_zero fun v hv => by rw [H2.gap,sup_eq_right.mpr (hn v hv),sub_self,mul_zero]
  simpa only [miss,pack,unit,page,id_eq,oneLens,one_mul,mul_one,div_one] using! e.symm

variable (D F)

lemma strict₂ (z t) :
    (F.record (emit z)).strict t = ofDual (((D.transport F).send z).level (-t)) := by
  have he := level_op (F.record (emit z)) (-t)
  rw [neg_neg] at he
  exact congrArg ofDual he.symm

lemma witness {x y} (hx : (D.transport F).Pair x y) {c : ℝ}
    (hc : ∀ᶠ n in u, (A n).cost (ofDual (x n)) ≤ ↑c) :
    Exhibited D F (D.edge x) (ofDual y) ∧
    F.Good (fun n => (B n).cost) (ofDual y) c := by
  have hp := D.cut_good (fun n => ofDual (x n)) c
    (fun _ hd => hc.mono fun _ hn => hn.trans (WithTop.coe_le_coe.mpr hd.le))
  suffices Exhibited D F (D.edge x) (ofDual y) from
    ⟨this,(transfer_heights D F _ _ this.matching.agree _).mp hp⟩
  obtain ⟨z,hz,hn,e,e'⟩ := hx
  refine ⟨⟨_,_,⟨z,hz,hn.mono fun _ => And.left,rfl,rfl⟩,?_,?_⟩,_,hp⟩
  · have he := level_op (D.record (emit z)) 0
    rw [neg_zero] at he
    exact congrArg ofDual (he.symm.trans e)
  · rw [D.strict₂ F,neg_zero,e']

lemma exhibited_top : Exhibited D F ⊤ ⊤ := by
  rw [← TopHomClass.map_top D.cut]
  exact (witness D F (Transport.Pair.bot _) (.of_forall fun n => (A n).cost_top.le)).1

variable {L : ∀ n, LocTests (X n)ᵒᵈ} {D F}
  (m : F.toFilm.Monitor B)
  (checked : ∀ n, (A n).Checked (L n))

include checked

lemma shows {x y} (hx : (D.transport F).Priced L x y) :
    Exhibited D F (D.edge x) (ofDual y) :=
  let ⟨_,hc⟩ := hx.cost
  (witness D F hx.pair (hc.mono fun n hn => (checked n).cost hn)).1

include h

lemma span {k a b j u' v}
    (hk : (D.transport F).Priced L k j)
    (ha : (D.transport F).Priced L a u')
    (hb : (D.transport F).Priced L b v)
    (hl : ∀ᶠ n in u, a n ≤ k n ∧ b n ≤ k n ∧ (L n).span s (k n) (a n) (b n)) :
    (cutTests m.T).span s (m.pick (ofDual j)) (m.pick (ofDual u')) (m.pick (ofDual v)) := by
  intro d
  rcases le_or_gt d 0 with hd | hd
  · rw [Shift.of_nonpos _ hd, Depth.zero_down,sup_top_eq]
    exact le_top
  have sk := shows checked hk
  have sa := shows checked ha
  have sb := shows checked hb
  have le := hl.mono fun _ hn => hn.1
  refine realize m hd.le sk.paid₂ sa.paid₂ sb.paid₂
    (zero h sk sa sb (D.cut_mono le) (ha.pair.le hk.pair le)
      (D.cut_mono (hl.mono fun _ hn => hn.2.1)) ?_ d hd)
  intro t ht
  apply primary h
  filter_upwards [hl,h] with n hl hn p hp
  exact (checked n).span hn hl.2.2 p hp t ht.le

lemma curve {x y} (hx : (D.transport F).Priced L x y)
    {k j} (hk : (D.transport F).Priced L k j)
    {z} (hr : (D.transport F).Rec z)
    (hl : ∀ᶠ n in u, x n ≤ k n ∧ z n ≤ 0 ∧
      ∀ t : ℝ, 0 < t → (L n).le s t (x n) ((z n).level (-t) ⊓ k n))
    {d} (hd : 0 < d)
    {b} (hb : (D.transport F).Priced L b ((((D.transport F).send z).level (-d)) ⊓ j)) :
    (cutTests m.T).le s d (m.pick (ofDual y))
      (m.pick (ofDual ((((D.transport F).send z).level (-d)) ⊓ j))) := by
  have g : Tested D F _ _ := ⟨z,hr,hl.mono fun _ hn => hn.2.1,rfl,rfl⟩
  have sk := shows checked hk
  have sx := shows checked hx
  have bp := (shows checked hb).paid₂
  have le := hl.mono fun _ hn => hn.1
  have p := full h (D.exhibited_top F) sk sx (D.cut_mono le) (hx.pair.le hk.pair le) g ?_ hd
  · rw [D.strict₂ F,sup_comm (ofDual j)] at p
    have q := realize m hd.le sx.paid₂ bp bp p
    rw [sup_idem] at q
    exact q
  · intro c Z t ht
    let r n := (z n).level (-t)
    have cross : Cross D.toFilm A h t (D.edge x)
        (D.edge fun n => r n ⊓ k n) (D.edge fun n => r n ⊓ k n) := by
      apply primary h
      filter_upwards [hl,h] with n hl hn v hv
      rw [inf_idem]
      exact (checked n).le hn ht.1 (hl.2.2 t ht.1) v hv
    have hi : t ∈ Icc 0 c := ⟨ht.1.le,ht.2⟩
    have q := cross Z hi
    rw [inf_idem] at q
    refine (Z.mesh.mono hi ?_).trans q
    rw [sup_comm]
    have hz := (D.transport F).cut_le_level_bar hr.uniform (-t)
    change _ ≤ (D.record (emit z)).op.level (-t) at hz
    rw [level_op,neg_neg] at hz
    change (D.record (emit z)).strict t ≤ D.edge r at hz
    exact (sup_le_sup hz le_rfl).trans (D.cut.map_sup' _ _).ge

omit h in
theorem realized (hf : Tendsto K ↑u atTop) :
    Nonempty ((D.transport F).Realized L m.T) := by
  refine ⟨{
    neutral := m.neutral
    R := fun y => m.cast (ofDual y)
    pick := fun y => m.pick (ofDual y)
    clone := m.clone
    rank := m.rank
    top := m.empty
    picked := ?_
    cost := ?_
    span := fun t => span (hf.eventually t.eventually_here) m checked
    le := fun t => curve (hf.eventually t.eventually_here) m checked
  }⟩
  · intro x y hx
    obtain ⟨_,k,e,p⟩ := (shows checked hx).paid₂
    exact e ▸ (m.sells p).1
  · intro x y c hx hc
    obtain ⟨k,e,p⟩ := (witness D F hx (hc.mono fun n hn => (checked n).cost hn)).2
    exact e ▸ (m.sells p).2

end
end Frame
end BSD.H.Restrict.Microscope

end

/-!
# Recognition on a sector

We can recognize law recovery for a new test if we have component
criteria relating it to a test already recovered: the criteria
show specializations equal and the new test has height zero,
so use the joined charge argument from Lift.
-/

public section
open Set _root_.Filter Filter Topology
namespace BSD.H.Restrict
open P2 Primary Score SharedCat OrderDual

variable {s : Sector}

section
variable {K : Level} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteSpace X]
  {B : Body X (shares K)}
  {L : LocTests Xᵒᵈ}

private lemma solid (v : FPlace K) {f : Score X} (hf : 0 ≤ f ∧ f ≤ const 1) :
    H2.Solid 1 (fun t => B.red v 1 (f.strict t)) (B.spec v f) := by
  have h := (B.solid_point hf.1 hf.2).spec (B.R v) zero_le_one
  rw [CAT.scale_one (B.point f)] at h
  exact h

private noncomputable abbrev flip (z : Score Xᵒᵈ) : Score X := z.op

private lemma emit_eq {z d : Score Xᵒᵈ} (he : ∀ t, size (z.level t) = size (d.level t)) :
    (flip z).law = (flip d).law := by
  apply law_op_eq_iff.mp
  erw [op_op z,op_op d]
  exact law_eq_iff_level.mpr he

private lemma layer (hs : s.Here K) (checked : B.Checked L)
    {d z : Score Xᵒᵈ} (h : Transport.TwinTest L s d z) :
    (0 ≤ z.op ∧ z.op ≤ const 1) ∧ (0 ≤ d.op ∧ d.op ≤ const 1) ∧
    B.h (B.point d.op) = 0 ∧
    ∀ v ∈ s.district K, B.spec v z.op = B.spec v d.op := by
  have hz : 0 ≤ z.op ∧ z.op ≤ const 1 := by simpa using! Microscope.Frame.op_bounds h.bounds.2.2
  have hd : 0 ≤ d.op ∧ d.op ≤ const 1 := by
    simpa using! Microscope.Frame.op_bounds (show _ ≤ d ∧ _ from ⟨h.bounds.1,h.bounds.2.1⟩)
  have e := emit_eq (fun r => (h.sizes r).symm)
  refine ⟨hz,hd,?_,?_⟩
  · have q := B.cheap_of_levels hd.1 hd.2 (C := 0) (fun t _ => by
      rw [mul_zero]
      erw [strict_op d t]
      exact checked.cost (h.cost _))
    unfold Body.Cheap at q
    rw [mul_zero,WithTop.coe_zero] at q
    exact q.antisymm (B.ar.nonneg _)
  · intro v hv
    have n := (B.spec_near v z.op).symm.trans (B.spec_near v d.op)
    refine n.eq_of_vol ((solid (B := B) v hz).compare (solid (B := B) v hd) ?_) ?_
    · intro t r hr hrt ht
      apply B.clip_le_pad v zero_le_one hr hrt.le ht
      rw [one_mul]
      erw [strict_op z t,strict_op d r]
      exact checked.le hs (sub_pos.mpr hrt) (h.le hr hrt ht) v hv
    · rw [B.vol_spec _ (Bounded.l2 ⟨_,_,hz⟩), B.vol_spec _ (Bounded.l2 ⟨_,_,hd⟩),
        trace,trace]
      erw [e]

end

namespace Microscope.Frame

variable {u : Ultrafilter ℕ} {π : Plate u}
  {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
  {K : ℕ → Level}
  {A : ∀ n, Body (X n) (shares (K n))}
  (D : Base u (fun n => (A n).cost))

private lemma bar_call {f : ∀ n, Score (X n)} (hf : Uniform u f) (t) :
    Tendsto (fun n => (f n).call t) ↑u (𝓝 ((D.record f).call t)) := by
  have h := (D.cut_tracks hf).sup (.const t)
  obtain ⟨_,b,hb⟩ := hf
  exact (h.tendsto_trace D.cut_size (a := t) (b := max b t)
    (hb.mono fun _ hn => ⟨le_sup_right,sup_le (hn.2.trans (const_mono (le_max_left ..)))
      (const_mono (le_max_right ..))⟩)).sub (D.rank.const_mul t)

variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
  {M : Microscope Y π}
  {B : ∀ n, Body (Y n) (shares (K n))}
  {T : ∀ n, Twin (A n) (B n)}
  (F : M.Frame (fun n => (T n).G) (fun n => (B n).cost))
  {L : ∀ n, LocTests (X n)ᵒᵈ}

theorem receives (hf : Tendsto K ↑u atTop) (checked : ∀ n, (A n).Checked (L n)) :
    (D.transport F).Receives L := by
  intro s d z hz h
  have ud : Uniform u d := ⟨_,_,h.mono fun _ hn => ⟨hn.bounds.1,hn.bounds.2.1⟩⟩
  refine ⟨ud,?_, fun hx => (D.transport F).send_mono hx ud (h.mono fun _ hn => hn.split)⟩
  change (F.record (emit d)).op.law = (D.record (emit d)).op.law
  apply law_op_eq_iff.mpr
  have p := emit_uniform ud
  have ag := D.agrees F hz
  have e : (D.record (emit z)).law = (D.record (emit d)).law := by
    refine (law_eq_iff_call (D.bounded ag.uniform).l1 (D.bounded p).l1).mpr fun t =>
      tendsto_nhds_unique_of_eventuallyEq (D.bar_call ag.uniform t) (D.bar_call p t) ?_
    exact h.mono fun _ hn =>
      call_congr (emit_eq (fun r => (hn.sizes r).symm)) _
  rw [← e,ag.law]
  symm
  have hs := hf.eventually s.eventually_here
  refine recognition (S := orbit hs) ?_ zero_le_one (hs.mono fun _ hn => hn.weight) ag ?_
  · suffices 0 < s.pole.width from this
    cases s
    · rw [Sector.pole,Pole.width_atBase]; exact zero_lt_one
    · rw [Sector.pole,Cell.width_pole]; exact Cell.mass_pos _
  · exact (hs.and h).mono fun n hn => layer hn.1 (checked n) hn.2

end Microscope.Frame
end BSD.H.Restrict

end
end OAI.NumberTheory.BirchSwinnertonDyer
