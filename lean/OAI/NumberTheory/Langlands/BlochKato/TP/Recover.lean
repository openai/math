module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Surj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

section Interval
/-! Partial lifts along a booster edge over an interval of levels. -/

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

def interval {x y} (e : C.Edge x y) (S : Finset ℕ) (t : C.Test) (r : ℝ≥0) (j k : ℕ) :
    Set (C.Score × C.Stream x) :=
  {p | p.1 ∈ C.Ball S t r ∧
    (∀ i l (h : i ≤ l), l ≤ k → C.lower x h (p.2 l) = p.2 i) ∧
    (∀ i, j ≤ i → i ≤ k → C.Kick e i p.1 (p.2 i))}

/-- Good level for the booster. -/
structure Tempo {x y} (e : C.Edge x y) (S : Finset ℕ) (t : C.Test) (r : ℝ≥0) (i) : Prop where
  compact (a b) : E.Compact (C.gear e i ∩
    ((C.voice x i).ball a ×ˢ (C.voice y (C.lag e i)).ball b))
  start (z) : z ∈ C.Ball S t r →
    E.cost {m | ∃ a, C.Kick e i (m • z) a} ≤ debit i
  step (z) : z ∈ C.Ball S t r → ∀ a, C.Kick e (i+1) z a →
    E.cost {m | C.Kick e i (m • z) (m • (C.lower x (Nat.le_succ i) a))} ≤ debit i

variable {S : Finset ℕ} {t : C.Test} {r : ℝ≥0}
  {x y : ℕ} {e : C.Edge x y}

theorem tempo_of (b : C.Boost e S t) (r) :
    ∀ᶠ i in atTop, C.Tempo e S t r i := by
  filter_upwards [b.framed,b.start r,b.step r] with i hi s h
  exact ⟨hi,s,h⟩

theorem interval_anti (j) : Antitone (C.interval e S t r j) := by
  intro k l h p hp
  exact ⟨hp.1,fun i m g h' => hp.2.1 _ _ g (h'.trans h),
    fun i g f => hp.2.2 i g (f.trans h)⟩

theorem interval_compact (ok : C.Ready S t)
    {j k} (h : ∀ i ≥ j, C.Tempo e S t r i) :
    E.Compact (C.interval e S t r j k) := by
  let K i (p : C.Score × C.Stream x) :=
    (p.2 i,p.1 y (C.lag e i)) ∈ C.gear e i ∩
      ((C.voice x i).ball (w i) ×ˢ
       (C.voice y (C.lag e i)).ball (w (C.lag e i)*r))
  unfold interval
  have eq (p : C.Score × C.Stream x) (hp : p.1 ∈ C.Ball S t r) i :
      C.Kick e i p.1 (p.2 i) ↔ K i p :=
    ⟨fun a => ⟨a.2,a.1,(hp.1 y).1 _⟩,fun a => ⟨a.2.1,a.1⟩⟩
  let P (p : C.Score × C.Stream x) :=
    ∀ i l (f : i ≤ l), l ≤ k → C.lower x f (p.2 l) = p.2 i
  suffices hc : E.Compact ({p : C.Score × C.Stream x | p.1 ∈ C.Ball S t r} ∩
      ({p | P p} ∩ {p | ∀ i, j ≤ i → i ≤ k → K i p})) by
    convert hc using 1
    ext p
    simp only [mem_ofPred, mem_inter_iff]
    exact and_congr_right fun hp => and_congr Iff.rfl (by simp only [eq p hp])
  have ss := C.stage.stone.prod (C.tune x).stone
  apply ss.inter (ss.preimage C.stage.stone Point.equivar_fst (ACloud.Cuts.compact ok _))
  apply ss.inter
  · unfold P
    simp only [ofPred_forall]
    refine ss.iInter fun i => ss.iInter fun l => ss.iInter fun f => ss.iInter fun _ => ?_
    apply ss.equalizer (C.voice x i).stone _ (fun _ _ => rfl)
    exact fun m p => E.equivar_linearMap (C.lower x f) m (p.2 l)
  · simp only [ofPred_forall]
    refine ss.iInter fun i => ss.iInter fun a => ss.iInter fun _ => ?_
    exact ss.preimage (f := fun p => (p.2 i,p.1 y (C.lag e i)))
      ((C.voice x i).stone.prod (C.voice y _).stone) (fun _ _ => rfl)
      ((h i a).compact _ _)

end Concerto

end Interval

section Descent
/-! Boost.start and step control cost of attaining interval lifts. -/

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {S : Finset ℕ} {t : C.Test} {r : ℝ≥0}
  {x y : ℕ} {e : C.Edge x y}

theorem interval_start (ok : C.Ready S t) (low : C.LowerOK x)
    {k} (h : C.Tempo e S t r k) (z) (hz : z ∈ C.Ball S t r) :
    E.cost {m | m • z ∈ Prod.fst '' C.interval e S t r k k} ≤ debit k := by
  refine E.payMono (h.start z hz) ?_
  rintro m ⟨a,ha⟩
  let u : C.Stream x := fun i => if g : i ≤ k then C.lower x g a else 0
  have atame := (C.voice x k).bounded ha.1
  refine ⟨(m • z,u),⟨(ACloud.Cuts.compact ok r).stable m hz, ?_, ?_⟩,rfl⟩
  · intro i j f g
    change C.lower x f (u j) = u i
    rw [show u j = _ from dite_eq_left g,show u i = _ from dite_eq_left (f.trans g)]
    exact low.trans _ _ atame
  · intro i f g
    obtain rfl := f.antisymm g
    change C.Kick e k (m • z) (u k)
    simpa [u,low.refl atame]

theorem interval_step (ok : C.Ready S t)
    {j k} (jk : j+1 ≤ k) (h : ∀ i ≥ j, C.Tempo e S t r i)
    (z) (hz : z ∈ Prod.fst '' C.interval e S t r (j+1) k) :
    E.cost {m | m • z ∈ Prod.fst '' C.interval e S t r j k} ≤ debit j := by
  obtain ⟨p,hp,rfl⟩ := hz
  have top := hp.2.2 (j+1) le_rfl jk
  have w := (h j le_rfl).step _ hp.1 _ top
  rw [hp.2.1 _ _ _ jk] at w
  refine E.payMono w fun m hm => ?_
  have q : m • p ∈ C.interval e S t r (j+1) k :=
    (C.interval_compact ok (fun i g => h i ((Nat.le_succ _).trans g))).stable m hp
  refine ⟨m • p, ⟨q.1,q.2.1,fun i ji ik => ?_⟩,rfl⟩
  rcases ji.eq_or_lt with rfl|ji
  · exact hm
  · exact q.2.2 i ji ik

theorem interval_cost (ok : C.Ready S t) (low : C.LowerOK x)
    {j k} (jk : j ≤ k) (h : ∀ i ≥ j, C.Tempo e S t r i)
    (z) (hz : z ∈ C.Ball S t r) :
    E.cost {m | m • z ∈ Prod.fst '' C.interval e S t r j k} ≤ debit j * 2 := by
  induction jk using Nat.decreasingInduction with
  | self =>
    rw [mul_two]
    exact (C.interval_start ok low (h k le_rfl) z hz).trans le_self_add
  | of_succ j jk ih =>
    specialize ih (fun i g => h i ((Nat.le_succ _).trans g))
    rw [debit_succ] at ih
    rw [mul_two]
    refine E.payBind ih fun m hm => ?_
    simp only [mul_smul]
    exact C.interval_step ok jk h _ hm

end Concerto

end Descent

section Crescendo
/-! Compact limiting lifts from `interval`. -/

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

def finale {x y} (e : C.Edge x y) (S) (t) (r) (j) :=
  ⋂ k, C.interval e S t r j (max j k)

variable {S : Finset ℕ} {t : C.Test} {r : ℝ≥0}
  {x y : ℕ} {e : C.Edge x y}
variable {j : ℕ}

theorem finale_compact (ok : C.Ready S t) (h : ∀ i ≥ j, C.Tempo e S t r i) :
    E.Compact (C.finale e S t r j) :=
  (C.stage.stone.prod (C.tune x).stone).iInter fun _ => C.interval_compact ok h

theorem finale_cost (ok : C.Ready S t) (low : C.LowerOK x)
    (h : ∀ i ≥ j, C.Tempo e S t r i) :
    E.h (C.Ball S t r) (Prod.fst '' C.finale e S t r j) ≤ debit j * 2 := by
  let I (k) := C.interval e S t r j (max j k)
  have ic (k) : E.Compact (I k) := C.interval_compact ok h
  have ia : Antitone I := fun _ _ g => C.interval_anti j (max_le_max le_rfl g)
  have fa : Antitone (fun k => Prod.fst '' I k) := fun _ _ g => image_mono (ia g)
  have zs := C.stage.stone
  rw [finale, (zs.prod (C.tune x).stone).image_iInter zs Point.equivar_fst ia.directed_ge ic,
    zs.h_iInter fa.directed_ge (fun k => (ic k).image Point.equivar_fst)]
  exact iSup_le fun k => E.h_le.mpr (C.interval_cost ok low (le_max_left j k) h)

variable {p : C.Score × C.Stream x}

theorem finale_base (hp : p ∈ C.finale e S t r j) : p.1 ∈ C.Ball S t r :=
  (mem_iInter.mp hp j).1

theorem finale_compatible (hp : p ∈ C.finale e S t r j) : C.Compatible p.2 :=
  fun _ l g => (mem_iInter.mp hp l).2.1 _ _ g (le_max_right _ _)

theorem finale_kick (hp : p ∈ C.finale e S t r j) {i} (hi : j ≤ i) :
    C.Kick e i p.1 (p.2 i) :=
  (mem_iInter.mp hp i).2.2 _ hi (le_max_right _ _)

theorem finale_tame (low : C.LowerOK x) (hp : p ∈ C.finale e S t r j) :
    p.2 ∈ (C.tune x).tame := by
  have tm (i) : p.2 i ∈ (C.voice x i).tame := by
    rw [← C.finale_compatible hp (le_max_right j i)]
    apply low.tame
    exact (C.voice x _).bounded (C.finale_kick hp (le_max_left ..)).1
  refine C.tune_tame _ (C.finale_compatible hp) tm (r := 1) _ debit_fin ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  rw [mul_one,(C.voice x i).fee_free (C.finale_kick hp hi).1]
  exact zero_le

theorem finale_horizontal (ok : C.Ready S t) (h : ∀ i ≥ j, C.Tempo e S t r i)
    (hp : p ∈ C.finale e S t r j) :
    C.Horizontal e p.2 (p.1 y) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun _ _ => ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  exact E.payFree fun m => (C.finale_kick ((C.finale_compact ok h).stable m hp) hi).2

end Concerto

end Crescendo

section Lift
/-! Booster lifting at arbitrarily small cost. -/

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {S : Finset ℕ} {t : C.Test} {r : ℝ≥0}
  {x y : ℕ} {e : C.Edge x y}

private theorem attains (b : C.Boost e S t) {z : C.Score} (hz : z ∈ C.Ball S t r)
    {s u} (hu : u ∈ (C.tune x).ball s) (a : C.Horizontal e u (z y)) :
    z ∈ C.keep S '' C.Ball (insert x S) t (max r s) := by
  refine ⟨_,⟨?_,b.extend hz hu a⟩,?_⟩
  · intro v
    by_cases h : v = x
    · subst v
      rw [Function.update_self]
      exact (C.tune x).mono (le_max_right r s) hu
    · rw [Function.update_of_ne h]
      exact (C.tune v).mono (le_max_left r s) (hz.1 v)
  · funext v
    rw [keep_apply]
    split_ifs with h
    · exact Function.update_of_ne (ne_of_mem_of_not_mem h b.fresh) _ _
    · exact (hz.2.1 v h).symm

private theorem uniform {E : Point} {X : Type} [MulAction E.M X] (T : ℝ≥0 → Set X)
    {D} (hc : E.Compact D) {c : ℝ≥0∞} (h : ∀ z ∈ D, ∃ s, E.cost {m | m • z ∈ T s} ≤ c) :
    ∃ s, E.h D (T s) ≤ c := by
  rcases hc with rfl | ⟨z,rfl⟩
  · exact ⟨0, by rw [E.h_empty_left]; exact zero_le⟩
  · simp_rw [E.h_orbit]
    exact h z (MulAction.mem_orbit_self z)

private theorem uniform_fst {E : Point} {X : Type} [MulAction E.M X]
    {Y : Type} [AddCommGroup Y] [Module E.R Y] (A : ACloud E Y)
    (T : ℝ≥0 → Set X) (g : ℝ≥0 → ℝ≥0)
    {F : Set (X × Y)} (fc : E.Compact F)
    (tame : ∀ p ∈ F, p.2 ∈ A.tame)
    (move : ∀ p ∈ F, ∀ s, p.2 ∈ A.ball s → p.1 ∈ T (g s))
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ s, E.h (Prod.fst '' F) (T s) ≤ c := by
  apply uniform T (fc.image Point.equivar_fst)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨s,hs⟩ := tame p hp c hc
  exact ⟨g s,E.payMono hs fun m hm => move _ (fc.stable m hp) s hm⟩

private theorem finale_lift (ok : C.Ready S t) (b : C.Boost e S t)
    {j} (h : ∀ i ≥ j, C.Tempo e S t r i) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ s, E.h (Prod.fst '' C.finale e S t r j)
      (C.keep S '' C.Ball (insert x S) t s) ≤ c :=
  uniform_fst (C.tune x) _ (max r) (C.finale_compact ok h)
    (fun _ => C.finale_tame b.lower)
    (fun _ hp _ g => C.attains b (C.finale_base hp) g (C.finale_horizontal ok h hp)) hc

theorem boost_lift (ok : C.Ready S t) (b : C.Boost e S t)
    (r) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ s, E.h (C.Ball S t r) (C.keep S '' C.Ball (insert x S) t s) ≤ c := by
  have hp := ENNReal.half_pos hc.ne'
  obtain ⟨j,h,g⟩ := ((eventually_forall_ge_atTop.mpr (C.tempo_of b r)).and
    (ENNReal.tendsto_nhds_zero.mp debit_double _ hp)).exists
  obtain ⟨s,hs⟩ := C.finale_lift ok b h _ hp
  have st : E.Stable (C.Ball S t r) := (ACloud.Cuts.compact ok r).stable
  refine ⟨s,(st.h_triangle (Prod.fst '' C.finale e S t r j) _).trans ?_⟩
  exact (add_le_add ((C.finale_cost ok b.lower h).trans g) hs).trans (ENNReal.add_halves c).le

end Concerto

end Lift

section Recover
/-! Booster recovery. -/

open Set Filter
open scoped NNReal ENNReal

theorem ACloud.injOn_of_ball {E : Point} {X Y : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    (A : ACloud E X) (f : X →ₗ[E.R] Y)
    (h : ∀ r, ∀ z ∈ A.ball r, f z = 0 → z = 0) :
    InjOn f A.tame := by
  suffices k : ∀ z ∈ A.tame, f z = 0 → z = 0 from
    fun _ hx _ hy e => sub_eq_zero.mp
      (k _ (A.tame.sub_mem hx hy) ((map_sub f _ _).trans (sub_eq_zero.mpr e)))
  intro z hz eq
  change z ∈ ({0} : Set X)
  apply E.valid.reflect A.stone E.compact_zero
  refine le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense ?_)
  intro c hc
  obtain ⟨r,hr⟩ := hz c hc
  refine E.payMono hr fun m hm => h r _ hm ?_
  rw [E.equivar_linearMap f m z,eq,smul_zero]

namespace Concerto

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {S : Finset ℕ} {t : C.Test} {r : ℝ≥0}
  {x y : ℕ} {e : C.Edge x y}

theorem recover_of_boost (b : C.Boost e S t)
    (ok : C.Ready S t) (big : C.Ready (insert x S) t) :
    C.Recovers (insert x S) S t := by
  have inj : InjOn (C.keep S) (C.hall (insert x S) t).tame := by
    apply ACloud.injOn_of_ball
    simp_rw [big.ball]
    exact fun _ _ => b.unique
  refine ⟨fun _ hz => C.solution_keep hz (Finset.subset_insert ..),
    fun _ h _ h' => inj (big.tame.mpr h) (big.tame.mpr h'),?_⟩
  have sur := ACloud.surjective_of_cost _ (C.hall S t) _ inj (by
    simp_rw [ok.ball,big.ball]
    exact C.boost_lift ok b)
  intro z hz
  obtain ⟨u,hu,e⟩ := sur (ok.tame.mpr hz)
  exact ⟨u,big.tame.mp hu,e⟩

end Concerto

end Recover

end OAI.NumberTheory.Langlands.BlochKato.TP
