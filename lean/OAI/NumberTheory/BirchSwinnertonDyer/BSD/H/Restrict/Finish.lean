module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Prox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope.Frame.Penalty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Zone

/-!
# Transfer from lenses

Build the coupled potentials from AR master inequalities on each
side, taking limits of the lens estimates. The responses match by
the twin relation. Apply strict-level penalties to get the transfer.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
open Set _root_.Filter Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score P2.Primary

/-! ### Arithmetic of tracked totals -/
section
variable {u : Ultrafilter ℕ} {π : Plate u}
variable {Y : ℕ → Type}

@[expose] def Tally (M : Microscope Y π) (f : π.I → ℝ) (a : ℝ) :=
  Tendsto ((fun i => (M.row i).w * f i)) ↑π.v (𝓝 a)

namespace Tally
variable {M : Microscope Y π} {f g : π.I → ℝ} {a b : ℝ}

lemma add (hf : M.Tally f a) (hg : M.Tally g b) :
    M.Tally (fun i => f i + g i) (a+b) :=
  (Tendsto.add hf hg).congr fun _ => (mul_add _ _ _).symm

lemma sub (hf : M.Tally f a) (hg : M.Tally g b) :
    M.Tally (fun i => f i - g i) (a-b) :=
  (Tendsto.sub hf hg).congr fun _ => (mul_sub _ _ _).symm

lemma mul (hf : M.Tally f a) (c) :
    M.Tally (fun i => c * f i) (c*a) :=
  (Tendsto.const_mul c hf).congr fun _ => by dsimp only; rw [mul_left_comm]

lemma mul_row (hf : M.Tally f a) {c : π.I → ℝ} (hc : Tendsto c ↑π.v (𝓝 b)) :
    M.Tally (fun i => c i * f i) (b*a) :=
  (Tendsto.mul hc hf).congr fun _ => by dsimp only; rw [mul_left_comm]

lemma plus_bound (hf : M.Tally f a)
    (hg : ∀ c, b < c → ∀ᶠ n in π.v, (M.row n).w * g n < c)
    {r : π.I → ℝ} (hr : ∀ i, r i ≤ g i + f i) :
    ∀ c, b+a < c → ∀ᶠ n in π.v, (M.row n).w * r n < c := by
  intro c hc
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_sub_iff_add_lt.mpr hc)
  have ha := lt_sub_comm.mp hd'
  filter_upwards [hg d hd,Tendsto.eventually hf (gt_mem_nhds ha)] with n hg' hf'
  refine (mul_le_mul_of_nonneg_left (hr _) (M.row n).w_pos.le).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add hg' hf').trans_eq (add_sub_cancel ..)

end Tally

end

namespace Frame

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {V : ℕ → Type} {wt : ∀ n, V n → ℝ}
  {A : ∀ n, Body (X n) (wt n)} {B : ∀ n, Body (Y n) (wt n)}
  {u : Ultrafilter ℕ} {π : Plate u} {M : Microscope Y π}

variable {G : ∀ n, Score (X n) → Score (Y n)}

section

variable {k : ∀ n, Y n → WithTop ℝ} (F : M.Frame G k) {a b : ℝ}

lemma tally_size (x) : M.Tally (fun i => size (x i)) (size (F.q x)) := F.size_limit x

lemma tally_deg {p : ∀ i, Score (M.Piece i)} {q}
    (ht : Tracks F.q p q) (hb : Box p a b) (x) :
    M.Tally (fun i => (p i).deg (x i)) (q.deg (F.q x)) := by
  exact (ht.restrict x).tendsto_linear_trace (eval M)
    (.of_forall (eval_mono M))
    (fun y => F.size_limit (fun i => y i))
    (fun i => ⟨restrict_low (hb i).1 _, restrict_high (hb i).2 _⟩)

variable {f : ∀ n, Score (X n)}

lemma tally_loss (hab : a ≤ b) (hf : Box f a b) :
    M.Tally (fun i => lossAt a (F.raw f i)) 0 :=
  F.loss_limit hab hf

lemma tracks_clip (hf : Uniform u f) (a b) :
    Tracks F.q (fun i => clip a b (F.raw f i)) (clip a b (F.record f)) :=
  ((F.tracks hf).sup (.const a)).inf (.const b)

lemma tracks_box (hf : Box f a b) :
    Tracks F.q (fun i => clip a b (F.raw f i)) (F.record f) := by
  have ht := F.tracks_clip hf.uniform a b
  rwa [clip_eq (F.bounds hf)] at ht

lemma tracks_min (hf : Uniform u f) (ha : const a ≤ F.record f) (t) :
    Tracks F.q (fun i => clip a t (F.raw f i)) (F.record f ⊓ const t) := by
  have ht := F.tracks_clip hf a t
  unfold clip at ht
  rwa [sup_eq_left.mpr ha] at ht

private lemma aggregate {y d} (hy : F.Good k y d) (t : ℝ)
    (q g : F.T → ℝ) (Q R : ∀ i, M.Piece i → ℝ) (s v : π.I → ℝ)
    (hq : ∀ x, M.Tally (fun i => Q i (x i)) (q (F.q x)))
    (hg : ∀ x, M.Tally (fun i => R i (x i)) (g (F.q x)))
    (hs : M.Tally s 0) (hv : M.Tally v 0)
    {p : ∀ i, Score (M.Piece i)} {r₀} (hp : Tracks F.q p r₀)
    (h : ∀ i (b : M.Piece i) (r : ℝ), k (π.n i) b ≤ ((r * (M.row i).Δ : ℝ) : WithTop ℝ) →
      let a := b ⊓ (p i).level t
      ∃ (e : ℝ), k (π.n i) a ≤ ((e * (M.row i).Δ : ℝ) : WithTop ℝ) ∧
        e - Q i a + t * size a ≤ r - Q i b + R i b + s i + v i) :
    ∃ x e, y ⊓ r₀.strict t ≤ x ∧ x ≤ y ⊓ r₀.level t ∧
      F.Good k x e ∧ e - q x + t * size x ≤ d - q y + g y := by
  obtain ⟨y,rfl,r,hk,hr⟩ := hy
  let x := y ⊓ fun i => (p i).level t
  choose l hc hl using fun i => h i _ _ (hk i)
  have ht := (((((hq x).sub (hq y)).sub ((F.tally_size x).mul t)).add (hg y)).add hs).add hv
  have hb := ht.plus_bound hr (r := l) (fun i => by simp only [x,Pi.inf_apply]; linarith only [hl i])
  refine ⟨_,_,?_,?_, ⟨x,rfl,l,hc,hb⟩, by linarith only⟩
  · unfold x
    rw [InfHomClass.map_inf]
    exact inf_le_inf le_rfl ((hp.strict_le t).trans
      (OrderHomClass.mono F.q fun _ => strict_le_level ..))
  · unfold x
    rw [InfHomClass.map_inf]
    exact inf_le_inf le_rfl (hp.le_level t)
end

variable {S : Orbit u wt} {b : ℝ}
variable {f p z d : ∀ n, Score (X n)}

section
variable (F : M.Frame G (fun n => (B n).cost))
  (Z : Zone F.toFilm B S b)

lemma shines (hz : Box z 0 b) :
    Zone.Shine F.toFilm (fun i => G (π.n i) (z (π.n i))) (F.record z) :=
  ⟨F.tracks hz.uniform,(F.bounded hz.uniform).l1,(F.bounds hz).1⟩

abbrev value (w : Z.T) : Potential F where
  nonneg n := (B n).cost_nonneg
  j y := size (Z.mesh.r b y ⊓ w)
  bot := by rw [Z.mesh.bot ⟨Z.dur,le_rfl⟩,bot_inf_eq,size_bot]
  L := S.ω * b
  lip y z := by
    refine le_trans ?_ (Z.mesh.dist_le ⟨Z.dur,le_rfl⟩ y z)
    exact (size_sub_le_dist ..).trans (dist_inf_right_le ..)

abbrev lamp (z : ∀ n, Score (X n)) := Z.mesh.gen b (F.record z)

abbrev valOf (z : ∀ n, Score (X n)) := F.value Z (F.lamp Z z)

lemma val_top (w : Z.T) : (F.value Z w).j ⊤ = size w := by
  have h : Z.mesh.r b ⊤ = ⊤ := by
    rw [← TopHomClass.map_top F.q,Z.red ⟨Z.dur,le_rfl⟩]
    exact TopHomClass.map_top Z.q
  change size _ = _
  rw [h,top_inf_eq]

lemma lamp_size (hz : Box z 0 b) :
    size (F.lamp Z z) = S.ω * (F.record z).trace := by
  rw [lamp,Z.mesh.size_gen ⟨Z.dur,le_rfl⟩ (F.bounds hz).1
    (F.bounded hz.uniform).l1,inf_eq_left.mpr (F.bounds hz).2]

lemma valOf_top (hz : Box z 0 b) :
    (F.valOf Z z).j ⊤ = S.ω * (F.record z).trace :=
  (F.val_top Z _).trans (F.lamp_size Z hz)

lemma master_pair (hz : Box z 0 b) (hd : Box d 0 b)
    (he : ∀ n v, v ∈ S.s n →
      (B n).spec v (G n (z n)) = (B n).spec v (G n (d n)))
    {a c} (hac : a ≤ c) (hf : Box f a c) (hp : Uniform u p)
    (hr : ∀ n, G n (p n) = (B n).solve (S.s n) (G n (f n)) (G n (z n))) :
    (F.value Z (F.lamp Z z ⊔ F.lamp Z d)).Master (F.record f) (F.record p) := by
  obtain ⟨r,_,lo,_⟩ := F.bounded hp
  intro y e hy t
  let a₀ := min r t
  have ht := F.tracks_min hp ((const_mono (min_le_left r t)).trans lo) t
  have loss := ((F.tally_loss Z.dur hz).add (F.tally_loss Z.dur hd)).mul_row
    (S.weight.comp π.tendsto)
  rw [add_zero,mul_zero] at loss
  refine F.aggregate hy t
    (fun x => (F.record f).deg x + size (Z.mesh.r b x ⊓ (F.lamp Z z ⊔ F.lamp Z d)))
    (fun x => (F.record p ⊓ const t).deg x)
    (fun i x => (clip a c (F.raw f i)).deg x +
      (M.row i).fee (B _) (S.s _) b (G _ (z (π.n i))) (G _ (d (π.n i))) x)
    (fun i x => (clip a₀ t (F.raw p i)).deg x) _ _
    (fun x => (F.tally_deg (F.tracks_box hf) (fun _ => clip_bounds hac _) x).add
      (Z.fee (F.shines hz) (F.shines hd) ⟨Z.dur,le_rfl⟩ x))
    (F.tally_deg ht (fun _ => clip_bounds (min_le_right r t) _))
    (F.tally_loss hac hf) loss (F.tracks hp) ?_
  intro i x v hv
  simp only [raw,hr]
  exact (M.row i).master (B _) (S.s _)
    (F.lift.l2 _ (hf.bounded _)) (F.lift.l2 _ (hz.bounded _)) Z.dur
    (F.lift.l2 _ (hd.bounded _)) (he _) a c a₀ t hv

lemma master (hz : Box z 0 b)
    {a c} (hac : a ≤ c) (hf : Box f a c) (hp : Uniform u p)
    (hr : ∀ n, G n (p n) = (B n).solve (S.s n) (G n (f n)) (G n (z n))) :
    (F.valOf Z z).Master (F.record f) (F.record p) := by
  have h := F.master_pair Z hz hz (fun _ _ _ => rfl) hac hf hp hr
  rw [sup_idem] at h
  exact h

end

/-! ### Coupling -/

variable {T : ∀ n, Twin (A n) (B n)}
  (D : Base u (fun n => (A n).cost))
  (F : M.Frame (fun n => (T n).G) (fun n => (B n).cost))
  (Y₁ : Zone D.toFilm A S b) (Y₂ : Zone F.toFilm B S b)

lemma solve (hz : Box z 0 b)
    {a c} (hf : Box f a c)
    (he : ∀ n, p n = (A n).solve (S.s n) (f n) (z n)) :
    Uniform u p ∧ (D.record p).trace = (D.record f).trace + (D.valOf Y₁ z).j ⊤ := by
  have hp : Uniform u p := by
    refine ⟨a,c + (S.ω+1)*b,?_⟩
    filter_upwards [S.weight.eventually (ge_mem_nhds (lt_add_one S.ω))] with n hn
    rw [he]
    obtain ⟨hl,hu⟩ := (A n).solve_bounds (S.s n) Y₁.dur (hf n).1 (hf n).2
      (hz n).1 (hz n).2
    exact ⟨hl,hu.trans (const_mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hn Y₁.dur)))⟩
  refine ⟨hp,?_⟩
  rw [D.valOf_top Y₁ hz]
  apply tendsto_nhds_unique (D.cut_trace hp)
  refine ((D.cut_trace hf.uniform).add (S.weight.mul (D.cut_trace hz.uniform))).congr
    (fun n => ?_)
  rw [he,(A n).solve_trace _ (hf.bounded n).l2 (hz.bounded n).l2]

lemma coupled (hz : Box z 0 b) (ag : Agrees D F z) :
    Coupled (D.valOf Y₁ z) (F.valOf Y₂ z) where
  top := by rw [D.valOf_top Y₁ hz,F.valOf_top Y₂ hz,ag.trace]
  response f _ ha hf := by
    let p n := (A n).solve (S.s n) (f n) (z n)
    obtain ⟨hp,he⟩ := D.solve Y₁ hz (p := p) hf fun _ => rfl
    have hac := (neg_nonpos.mpr ha).trans ha
    refine ⟨p,hp,he.le,
      D.master Y₁ hz hac hf hp (fun _ => rfl),
      F.master Y₂ hz hac hf hp ?_⟩
    exact fun n => ((T n).solve_G (S.s n) (hf.bounded n) (hz.bounded n)).symm

lemma transfer_heights : Heights D F := by
  let S : Orbit u wt := ⟨fun _ => ∅, 0, by simp⟩
  have h : Box (X := X) (fun _ => 0) 0 0 := Box.const le_rfl le_rfl
  obtain ⟨Y₁⟩ := D.zone _ S le_rfl
  obtain ⟨Y₂⟩ := F.zone _ S le_rfl
  exact (coupled D F Y₁ Y₂ h .zero).heights (mul_zero _) (mul_zero _)

structure FiniteMatch (x : D.T) (y : F.T) : Prop where
  agree : Match D F x y
  finite : ∃ c, D.Good (fun n => (A n).cost) x c

/-- Instances of tests usable to compare charges. -/
@[expose] def Trial (f : Score D.T) (g : Score F.T) : Prop :=
  ∃ z r, 0 ≤ r ∧ Box z 0 r ∧ Agrees D F z ∧ D.record z = f ∧ F.record z = g

variable {D F}
variable {k x : D.T} {K y : F.T}

lemma charge (hz : Box z 0 b) (ag : Agrees D F z)
    (hx : FiniteMatch D F x y) :
    size (Y₁.mesh.r b x ⊓ Y₁.mesh.gen b (D.record z)) =
      size (Y₂.mesh.r b y ⊓ Y₂.mesh.gen b (F.record z)) :=
  let ⟨_,h⟩ := hx.finite
  (coupled D F Y₁ Y₂ hz ag).charge (transfer_heights D F) hx.agree h

/-- Comparing increments on a prefix. The ordinary charge may use a
longer duration; the tail generators disappear in the quotient. -/
lemma charge_diff (hk : FiniteMatch D F k K) (hx : FiniteMatch D F x y)
    (hl : k ≤ x) (hL : K ≤ y)
    {f : Score D.T} {g : Score F.T} (ht : Trial D F f g)
    (hf : f.strict b ≤ k) (hg : g.strict b ≤ K) :
    Y₁.mesh.diff b k x f = Y₂.mesh.diff b K y g := by
  obtain ⟨z,c,_,hz,ag,rfl,rfl⟩ := ht
  let r := max b c
  have hr : b ≤ r := le_max_left ..
  have hp := Y₁.dur.trans hr
  obtain ⟨Z₁⟩ := D.zone A S hp
  obtain ⟨Z₂⟩ := F.zone B S hp
  have hz' : Box z 0 r := hz.mono le_rfl (le_max_right ..)
  rw [Y₁.diff Z₁ (D.shines hz) ⟨Y₁.dur,le_rfl⟩ ⟨Y₁.dur,hr⟩,
    Y₂.diff Z₂ (F.shines hz) ⟨Y₂.dur,le_rfl⟩ ⟨Y₂.dur,hr⟩,
    ← Z₁.mesh.diff_trim Y₁.dur hr le_rfl hl hf,
    ← Z₂.mesh.diff_trim Y₂.dur hr le_rfl hL hg,
    Mesh.diff, Mesh.diff, charge Z₁ Z₂ hz' ag hk, charge Z₁ Z₂ hz' ag hx]

private lemma endBoost {T : Type} [CompleteLattice T] [MetricSpace T]
    [LengthLattice T] [CompleteSpace T] (hb : 0 ≤ b)
    {f g : Score T} (hf : f ≤ const b) {a} (ha : 0 < a) :
    (g.scale a ⊔ f).strict b ≤ g.strict 0 := by
  rw [strict_sup, strict_scale _ ha]
  refine sup_le (g.antitone_strict (div_nonneg hb ha.le)) (iSup₂_le fun t ht => ?_)
  rw [level_bot_of_lt hf ht]; exact bot_le

/-- Comparing quotient charges. -/
theorem charge_net (hk : FiniteMatch D F k K) (hx : FiniteMatch D F x y)
    (hl : k ≤ x) (hL : K ≤ y)
    {f g : Score D.T} {f' g' : Score F.T}
    (hf : f ≤ const b) (hf' : f' ≤ const b)
    (hg : g.strict 0 = k) (hg' : g'.strict 0 = K)
    (ht : ∀ a, 0 < a → Trial D F (g.scale a ⊔ f) (g'.scale a ⊔ f')) :
    Y₁.mesh.net b k x f = Y₂.mesh.net b K y f' := by
  apply tendsto_nhds_unique _ (Y₂.mesh.boost ⟨Y₂.dur,le_rfl⟩ hL hg' f')
  refine (Y₁.mesh.boost ⟨Y₁.dur,le_rfl⟩ hl hg f).congr fun n => ?_
  have hn : 0 < (n : ℝ)+1 := by positivity
  exact charge_diff Y₁ Y₂ hk hx hl hL (ht _ hn)
    ((endBoost Y₁.dur hf hn).trans hg.le) ((endBoost Y₂.dur hf' hn).trans hg'.le)

end Frame
end BSD.H.Restrict.Microscope

end

/-!
# The joined charge argument for recognition

Generic reference zero. A local reference has agreeing laws.
If it agrees locally with another of height zero, we can use a
master with joined charge. Both secondary specializations must
have the same size as their join, so equal; thus their score
laws agree as well.
-/

public noncomputable section
open Set _root_.Filter Filter Topology
namespace BSD.H.Restrict
open SharedCat P2 P2.Score P2.Primary

section
variable {X Y : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  {V : Type} {wt : V → ℝ} {A : Body X wt} {B : Body Y wt}

lemma Twin.spec_G (T : Twin A B) {z d} {v} (he : A.spec v z = A.spec v d) :
    B.spec v (T.G z) = B.spec v (T.G d) := by
  rw [← dist_eq_zero,Body.spec,Body.spec,T.point_G,T.point_G,T.loc]
  exact dist_eq_zero.mpr he

lemma Body.solve_zero [CompleteSpace X] {z d : Score X} (hd : d.L2)
    (hh : A.h (A.point d) = 0) (s : Finset V) (he : ∀ v ∈ s, A.spec v z = A.spec v d) :
    A.solve s 0 z = d.scale (∑ v ∈ s, wt v) := by
  have e : A.mini s (A.point 0) (A.point z) =
      H2.prox (H2.aug wt A.R A.h s (fun v => A.R v (A.point d))) := by
    unfold Body.mini; congr 1
    funext x
    unfold Body.spec at he
    rw [A.point_zero,H2.expense,(show CAT.pair x 0 = 0 by simp),neg_zero,WithTop.coe_zero,add_zero,
      H2.aug,H2.aug,H2.Jsum,H2.Jsum]
    congr 3
    exact Finset.sum_congr rfl fun v hv => by rw [he v hv]
  rw [Body.solve,e,A.ar.prox_geom s hh,A.score_scale,A.score_point hd]

end

namespace Microscope.Frame

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {V : ℕ → Type} {wt : ∀ n, V n → ℝ}
  {A : ∀ n, Body (X n) (wt n)} {B : ∀ n, Body (Y n) (wt n)}
  {u : Ultrafilter ℕ} {π : Plate u} {M : Microscope Y π}

variable {T : ∀ n, Twin (A n) (B n)}
  {D : Base u (fun n => (A n).cost)}
  {F : M.Frame (fun n => (T n).G) (fun n => (B n).cost)}
  {S : Orbit u wt} {z d : ∀ n, Score (X n)} {b : ℝ}

lemma law_lamp (hω : 0 < S.ω) (Z : Zone F.toFilm B S b)
    (hz : Box z 0 b) (hd : Box d 0 b) (h : F.lamp Z z = F.lamp Z d) :
    (F.record z).law = (F.record d).law := by
  have f := F.bounds hz
  have g := F.bounds hd
  have hf := (F.bounded hz.uniform).l1
  have hg := (F.bounded hd.uniform).l1
  have he : (F.record z).trace = (F.record d).trace := by
    rw [← mul_right_inj' hω.ne', ← F.lamp_size Z hz, ← F.lamp_size Z hd, h]
  refine law_eq_of_nonneg_call hf hg rfl f.1 g.1 fun t ht => ?_
  rcases le_total b t with k|k
  · rw [call_high (f.2.trans (const_mono k)),call_high (g.2.trans (const_mono k))]
  rw [call_via_inf hf,call_via_inf hg,he]
  congr 1
  rw [← mul_right_inj' hω.ne', ← Z.mesh.size_gen ⟨ht,k⟩ f.1 hf,
    ← Z.mesh.size_gen ⟨ht,k⟩ g.1 hg,
    ← Z.mesh.gen_crop ht k le_rfl, ← Z.mesh.gen_crop ht k le_rfl]
  unfold lamp at h
  rw [h]

private lemma boxed (hω : 0 < S.ω) (hb : 0 ≤ b)
    (hw : ∀ᶠ n in u, ∑ v ∈ S.s n, wt n v = S.ω)
    (ag : Agrees D F z) (hz : Box z 0 b) (hd : Box d 0 b)
    (hh : ∀ n, (A n).h ((A n).point (d n)) = 0)
    (he : ∀ n v, v ∈ S.s n → (A n).spec v (z n) = (A n).spec v (d n)) :
    (F.record z).law = (F.record d).law := by
  let p n := (A n).solve (S.s n) 0 (z n)
  obtain ⟨Y⟩ := D.zone A S hb
  obtain ⟨Z⟩ := F.zone B S hb
  have h0 : Box (X := X) (fun _ => 0) 0 0 := Box.const le_rfl le_rfl
  obtain ⟨hp,ht⟩ := D.solve Y hz (p := p) h0 (fun _ => rfl)
  rw [D.record_zero,D.valOf_top Y hz,ag.trace,trace_zero,zero_add,
    ← F.lamp_size Z hz] at ht
  have m := F.master_pair Z hz hd
    (fun n v hv => (T n).spec_G (he n v hv))
    le_rfl h0 hp (fun n => ((T n).solve_G (S.s n) (h0.bounded n) (hz.bounded n)).symm)
  have h := m.full (F.bounded hp)
  rw [F.record_zero,trace_zero,zero_add,F.val_top] at h
  apply law_lamp hω Z hz hd
  apply Eq.trans (eq_of_le_of_size_le le_sup_left
    (h.trans ((trace_le D F hp).trans ht.le)))
  symm
  apply eq_of_le_of_size_le le_sup_right
  have eq : ∀ᶠ n in u, p n = (d n).scale S.ω :=
    hw.mono fun n hn => by
      rw [← hn]; exact Body.solve_zero (hd.bounded n).l2 (hh n) _ (he n)
  refine h.trans ?_
  rw [F.record_congr eq,F.record_scale hd.uniform, trace_scale _ hω.le,F.lamp_size Z hd]

theorem recognition (hω : 0 < S.ω) (hb : 0 ≤ b)
    (hw : ∀ᶠ n in u, ∑ v ∈ S.s n, wt n v = S.ω)
    (ag : Agrees D F z)
    (h : ∀ᶠ n in u,
      (0 ≤ z n ∧ z n ≤ const b) ∧ (0 ≤ d n ∧ d n ≤ const b) ∧
      (A n).h ((A n).point (d n)) = 0 ∧
      ∀ v ∈ S.s n, (A n).spec v (z n) = (A n).spec v (d n)) :
    (F.record z).law = (F.record d).law := by
  classical
  obtain ⟨P,hP,k⟩ := h.exists_mem
  let z' n := if n ∈ P then z n else 0
  let d' n := if n ∈ P then d n else 0
  have hz : ∀ᶠ n in u, z n = z' n :=
    (eventually_mem_set.mpr hP).mono fun _ hn => (_root_.ite_eq_left hn).symm
  have hd : ∀ᶠ n in u, d n = d' n :=
    (eventually_mem_set.mpr hP).mono fun _ hn => (_root_.ite_eq_left hn).symm
  rw [F.record_congr hz,F.record_congr hd]
  refine boxed hω hb hw (ag.congr hz) ?_ ?_ ?_ ?_
  · intro n; unfold z'; split
    · exact (k n ‹_›).1
    · exact ⟨le_rfl,const_mono hb⟩
  · intro n; unfold d'; split
    · exact (k n ‹_›).2.1
    · exact ⟨le_rfl,const_mono hb⟩
  · intro n; unfold d'; split
    · exact (k n ‹_›).2.2.1
    · rw [Body.point_zero,(A n).ar.zero]
  · intro n v hv; unfold z' d'; split
    · exact (k n ‹_›).2.2.2 v hv
    · rfl

end Microscope.Frame
end BSD.H.Restrict

end
end OAI.NumberTheory.BirchSwinnertonDyer
