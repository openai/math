module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Recover.Soundings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Recover

open Canvas Real

variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil} {F : Level}

lemma descent {A B : Type} [Fintype A] (M : Matrix B A Qbar)
    (inj : Function.Injective M.mulVec)
    (hm : ∀ i j, M i j ∈ F.toIntermediateField)
    (x) (hx : ∀ i, M.mulVec x i ∈ F.toIntermediateField) :
    ∀ j, x j ∈ F.toIntermediateField := by
  let f := Algebra.linearMap F Qbar
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F Qbar).injective)
  let p := f ∘ₗ g
  have r i : p (M.mulVec x i) = M.mulVec x i := by
    exact congrArg f (LinearMap.congr_fun hg (⟨_, hx i⟩:F))
  have e : x = p ∘ x := by
    apply inj
    ext i
    rw [←r i, Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun j _ => p.map_smul (⟨_, hm i j⟩:F) (x j)
  rw [e]; exact fun j => (g (x j)).property

lemma pair_lift {σ : Count.Scale} {a b : Coords σ} {p q : Pole} {I : Index}
    (hp : p.Valid F) (hq : q.Valid F)
    {M : Mat a b} (hM : MatBound σ F (q-p) M)
    (iM : ∀ᶠ n in σ.f, Function.Injective (M n).mulVec)
    {x : Lists I b} (hx : BB σ F q x)
    (h : ∀ᶠ r in pairs σ I,
      ∃ z, (M r.n).mulVec z = delta x r ∧
        ∀ (v : AbsPlace) j, v.abs (z j) ≤ σ.rad r.n (p (.inl v))) :
    In (roomRead b F q I x) (imageSubobject (roomMap a b F p q M)) := by
  have hw : ∀ᶠ r in pairs σ I,
      ∃ z, (M r.n).mulVec z = delta x r ∧ ∀ j, Exact σ F p r.n (z j) := by
    filter_upwards [h, (pairs_tendsto _ _).eventually iM,
      (pairs_tendsto _ _).eventually hM.mem, BB.pairs_exact b hx hq]
      with r h i m e
    obtain ⟨z, hz, bz⟩ := h
    rw [← hz] at e
    exact ⟨z, hz, fun j => ⟨descent _ i (fun i j => m (i, j)) z (fun i => (e i).1) j,
      fun v => bz v j⟩⟩
  obtain ⟨g, hg, hh⟩ := pairs_center hw
  obtain ⟨s, hs, hh⟩ := eventually_iff_exists_mem.mp hh
  choose! y hy by' using hh
  have by'' : BB σ F p y := Bound.of_exact
    ((eventually_mem_set.mpr hs).mono fun n h i => by' n h i.1 i.2)
  refine in_image.mpr ⟨_, (roomMap_read hp hq hM by'').trans
    ((roomRead_eq hq hx (MatBound.run hM by'')).mpr ?_).symm⟩
  rw [← cost_sub_center hg x]
  exact cost_congr ((eventually_mem_set.mpr hs).mono fun n h =>
    congrArg (x n - ·) (funext (hy n h)))

namespace Stage

variable (d : Stage P) (Z : Rectangle K) (e : Twist P)

@[expose] public def lifts (r : Reading P) : Prop :=
  ∃ f, Sec.Pure f (degrees P Z.2 r.n) ∧ r.s = e.play r.n * f ∧
    ∀ (v : AbsPlace) m, v.abs (f.coeff m) ≤ exp (r.n.factorial * std Z.1 (.inl v))

/-- Lift the finite test intersection and compare lengths. -/
public lemma landing
    (hz : 0 ≤ Z.2) (hw : Z.2 + e.width = d.Y.2)
    (h : ∀ᶠ r in d.evidence, lifts Z e r) :
    ∃ A, ∀ᶠ F in atTop, size (d.screen F A) ≤ Z.vol := by
  let W : Rectangle K := (d.Y.1 ⊔ (Z + e.sharp).1, d.Y.2)
  have le : std d.Y.1 ≤ std W.1 := std_mono le_sup_left
  have maps : Maps Z W e := .basic ⟨le_sup_right, hw.le⟩
  obtain ⟨A, h⟩ := d.ensure.mp h
  use A
  filter_upwards [h, std_valid Z.1, std_valid d.Y.1, std_valid W.1, maps.fits, pen_lvl P]
    with F h z y w fit p
  let i : tape P d.c F d.Y ⟶ tape P d.c F W := roomIncl _ _ _ _
  have : Mono i := roomIncl_mono y w le
  rw [← size_push_of_mono i]
  apply le_trans (b := rk (mu d.c F Z W e)) _
    ((rk_le_len_source _).trans_eq (tape_len ..))
  have ready : Ready d.c F Z W e.play := fit.ready p z w le_rfl _
  have girth : Girth e.play (W.2-Z.2) := by
    rw [show W.2-Z.2=e.width by rw [sub_eq_iff_eq_add, add_comm, hw]]
    exact fit.girth
  have inj : ∀ᶠ n in d.c.f, Function.Injective (ink Z.2 W.2 e.play n).mulVec := by
    apply d.c.toFilter_le
    filter_upwards [girth.inflate hz] with n hn x y h
    apply inflate_injective
    apply mul_right_cancel₀ (show e.play n ≠ 0 from TSec.ne _)
    rw [←hn, ←hn, h]
  rw [← size_imageSubobject, mu_play _ _ (Y:=W) hw, ready.stamp_eq]
  apply size_mono
  apply le_of_in
  intro I x hx'
  obtain ⟨x, hx, rfl⟩ := in_push.mp hx'
  obtain ⟨x, bx, rfl⟩ := roomRead_surj y x
  unfold i
  rw [roomIncl_read y w le bx]
  apply pair_lift z w ready.inkBound inj (bx.mono le)
  filter_upwards [h I x bx hx] with r hr
  obtain ⟨f, hf, ef, bf⟩ := hr
  use restrict P (degrees P Z.2 r.n) f
  refine ⟨?_, fun v j => bf v _⟩
  dsimp only [diff] at ef hf
  rw [ink_mulVec, inflate_restrict _ _ hf, mul_comm, ←ef]
  exact restrict_inflate ..

end Stage

@[expose] public section
open Topology

structure Batch (d : Stage P) where
  m : ℕ
  pos : 0 < m
  clears : d.t.Good m

namespace Batch
variable {d : Stage P} (b : Batch d)

section
omit [DecidableEq K]

omit [Fintype K] in
lemma nonempty (d : Stage P) : Nonempty (Batch d) := by
  obtain ⟨n, h⟩ := d.t.good_factorial.exists
  exact ⟨⟨_, n.factorial_pos, h⟩⟩

abbrev σ := d.t.atIndex b.m
def top : ℚ≥0 := (b.m:ℚ≥0)⁻¹

omit [Fintype K] in
lemma top_pos : 0 < b.top := by
  have := b.pos
  unfold top; positivity

lemma toReal : Continuous (fun q : ℚ≥0 => (q:ℝ)) := by
  have h : Continuous (fun q : ℚ≥0 => ((q:ℚ):ℝ)) := by
    exact Rat.continuous_coe_real.comp continuous_subtype_val
  simpa using h

omit [Fintype K] in
lemma has_left : (𝓝[<] b.top).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨_, b.top_pos⟩

/-- Freed width after peeling `q` per unit scale, where `q ↑ 1/m`. -/
def slack (q : ℚ≥0) : K → ℚ := d.Y.2 - (twist b.σ q).width

lemma endpoint : b.slack b.top = d.X.2 := by
  ext i
  have : (b.m:ℚ) ≠ 0 := by exact_mod_cast b.pos.ne'
  simp [slack, Stage.Y, Twist.enlarge, top, σ, d.t.atIndex_width b.clears]
  field_simp; ring

lemma slack_nonneg (hx : 0 ≤ d.X.2) {q} (hq : q ≤ b.top) : 0 ≤ b.slack q := by
  apply hx.trans
  rw [←b.endpoint]
  apply sub_le_sub_left
  rw [Twist.width_twist, Twist.width_twist]
  intro i
  exact mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)

lemma degree (hx : 0 ≤ d.X.2) {q} (hq : q ≤ b.top) :
    ∀ᶠ n in atTop, degrees P d.Y.2 n =
      degrees P (b.slack q) n + takes q n • b.σ.weight := by
  have h := deg_plus P (b.slack_nonneg hx hq) (twist b.σ q).width_nonneg
  rw [show b.slack q + _ = _ from sub_add_cancel ..] at h
  filter_upwards [h, takes_degrees b.σ q] with n h k
  rw [h, Twist.width_twist, k]

lemma budget (W : Pole) {a} (ha : d.X.vol < a) :
    ∃ η > (0:ℝ), ∀ᶠ q in 𝓝[<] b.top,
      Rectangle.vol (d.X.1 + η • W, b.slack q) ≤ a := by
  have h : Continuous (fun η : ℝ => Rectangle.vol (d.X.1 + η • W, d.X.2)) := by
    simp only [Rectangle.vol, Pole.width_add, Pole.width_smul, posPart_def]
    fun_prop
  obtain ⟨η, hv, hη⟩ := (((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by simpa using ha))).and (self_mem_nhdsWithin (s:=Set.Ioi 0)) |>.exists
  have h : Continuous (fun q => Rectangle.vol (d.X.1 + η • W, b.slack q)) := by
    simp [Rectangle.vol, Rectangle.factor, posPart_def, slack]
    have := toReal
    fun_prop
  exact ⟨η, hη, ((h.tendsto b.top).mono_left nhdsWithin_le_nhds).eventually
    (ge_mem_nhds (by rw [b.endpoint]; exact hv))⟩

def Ratio (q : ℚ≥0) (r : Reading P) (f : Sec P) :=
  f.Pure (degrees P (b.slack q) r.n) ∧ r.s = b.σ.s ^ takes q r.n * f

end

lemma criterion (hx : 0 ≤ d.X.2)
    (ratio : ∀ q < b.top, ∀ᶠ r in d.evidence, ∃ f, b.Ratio q r f)
    (W : Pole) (hW : W.IsPin)
    (bound : ∀ η : ℝ, 0 < η → ∀ᶠ q in 𝓝[<] b.top,
      ∀ᶠ r in d.evidence, ∀ f, b.Ratio q r f →
        ∀ (v : AbsPlace) m, v.abs (f.coeff m) ≤ exp (r.n.factorial *
          (std d.X.1 (.inl v) + η * W (.inl v))))
    {a} (ha : d.X.vol < a) :
    ∃ A, ∀ᶠ F in atTop, size (d.screen F A) ≤ a := by
  have := b.has_left
  obtain ⟨η, hη, h⟩ := b.budget W ha
  obtain ⟨q, v, s, hq⟩ := (h.and ((bound η hη).and self_mem_nhdsWithin)).exists
  let Z : Rectangle K := (d.X.1 + η • W, b.slack q)
  obtain ⟨A, h⟩ := d.landing Z (twist b.σ q) (b.slack_nonneg hx (le_of_lt hq))
    (sub_add_cancel ..) (by
      filter_upwards [ratio q hq, s] with r h s
      obtain ⟨f, hf⟩ := h
      refine ⟨f, hf.1, by simpa using hf.2, ?_⟩
      simpa [Z, std_pin (hW.smul η)] using s f hf)
  exact ⟨A, h.mono fun _ e => e.trans v⟩

end Batch

omit [DecidableEq K] in
lemma Stage.degree_bound (d : Stage P) (hx : 0 ≤ d.X.2) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ i, degrees P d.Y.2 n i ≤ D * n.factorial := by
  let g (i) : ℝ := d.Y.2 i / ((P i).deg : ℝ)
  obtain ⟨C, hC⟩ := (Set.finite_range g).bddAbove
  use ⌈C⌉₊
  have hy : 0 ≤ d.Y.2 := add_nonneg hx d.t.width_nonneg
  filter_upwards [eventually_degrees P hy] with n h i
  rw [←Nat.cast_le (α:=ℝ), h, Nat.cast_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans (Nat.le_ceil _)) (by positivity)

end
end Recover
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
