module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Wager
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.RankStone
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Script

/-!
# Complete rank metric on endomorphisms of a Stone finite-length module
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open Filter Topology Function

variable (E : Point)
variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
variable {ι : Type*} {l : Filter ι}

structure SolidRank (X : Type) [AddCommGroup X] [Module E.R X] : Prop where
  stone : E.Stone X
  finite : E.length X ≠ ⊤

structure RankMetric (X : Type) [AddCommGroup X] [Module E.R X]
    [MetricSpace (Module.End E.R X)] : Prop extends E.SolidRank X where
  formula (a b : Module.End E.R X) : dist a b = E.rk (a-b)

variable {E}

theorem SolidRank.exists_metric (s : E.SolidRank X) :
    ∃ _ : MetricSpace (Module.End E.R X), E.RankMetric X := by
  let : MetricSpace (Module.End E.R X) :=
    { dist := fun a b => E.rk (a-b)
      dist_self := fun a => by simp
      dist_comm := E.rk_sub_comm
      dist_triangle := fun a b c => E.rk_triangle _ _ _ s.finite
      eq_of_dist_eq_zero := fun h => sub_eq_zero.mp ((E.rk_eq_zero _ s.stone s.finite).mp h) }
  exact ⟨inferInstance,s,fun _ _ => rfl⟩

namespace RankMetric

variable [MetricSpace (Module.End E.R X)] (s : E.RankMetric X)
include s

theorem sub (a b c d : Module.End E.R X) :
    dist (a-b) (c-d) ≤ dist a c + dist b d := by
  rw [s.formula,s.formula,s.formula,sub_sub_sub_comm]
  exact E.rk_sub_le _ _ s.finite

theorem mul (a b c d : Module.End E.R X) :
    dist (a*b) (c*d) ≤ dist a c + dist b d := by
  apply (dist_triangle _ (c*b) _).trans
  simp only [s.formula,← mul_sub,← sub_mul]
  exact add_le_add (E.rk_mul_le_left _ _ s.finite) (E.rk_mul_le_right _ _ s.finite)

omit s in
private theorem two_lip {Z : Type} [MetricSpace Z] {f : Z → Z → Z}
    (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) :
    UniformContinuous (uncurry f) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ⟨_,half_pos hε,?_⟩
  intro x y lt
  rw [Prod.dist_eq,max_lt_iff] at lt
  exact (h _ _ _ _).trans_lt ((add_lt_add lt.1 lt.2).trans_eq (add_halves ε))

theorem uniformAdd : IsUniformAddGroup (Module.End E.R X) := ⟨two_lip s.sub⟩

theorem topRing : IsTopologicalRing (Module.End E.R X) := by
  have := s.uniformAdd
  have : ContinuousMul (Module.End E.R X) := ⟨(two_lip s.mul).continuous⟩
  exact {}

theorem cost (a b : Module.End E.R X) :
    edist a b = E.h Set.univ ((a-b) ⁻¹' {0}) := by
  rw [edist_dist,s.formula,rk,ENNReal.ofReal_toReal (E.rk_fin _ s.finite)]
  exact E.length_range _

omit s [MetricSpace (Module.End E.R X)] in
private theorem wager_eq (a b : Module.End E.R X) (x) :
    E.wager (a x - b x) = E.cost {m | m • x ∈ (a-b) ⁻¹' {0}} := by
  simp only [Set.mem_preimage,Set.mem_singleton_iff, E.equivar_linearMap (a-b) _ _]
  rfl

theorem wager_le (a b : Module.End E.R X) (x) : E.wager (a x - b x) ≤ edist a b := by
  rw [wager_eq,s.cost]
  exact E.le_h (Set.mem_univ _) _

theorem tends {f : ι → Module.End E.R X} {g} :
    Tendsto f l (𝓝 g) ↔ ∀ x, E.Rides l (fun i => f i x) (g x) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine ⟨fun h x => Rides.of_le h (fun _ => s.wager_le _ _ x), fun h => ?_⟩
  obtain emp | ⟨x,hx⟩ := s.stone.compact
  · exact False.elim (Set.univ_nonempty.ne_empty emp)
  apply (h x).tendsto.congr
  intro i
  rw [wager_eq,s.cost, ← h_orbit,hx]

theorem complete : CompleteSpace (Module.End E.R X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f h => ?_
  simp only [s.tends]
  refine linear_limit s.stone.firm f fun x => ?_
  apply s.stone.rides_of_cauchy
  intro ε pos
  obtain ⟨n,hn⟩ := EMetric.cauchySeq_iff.mp h ε pos
  exact ⟨n,fun i hi j hj => (s.wager_le _ _ x).trans (hn i hi j hj).le⟩

theorem packed : Local.Patching.Packed (Module.End E.R X) := by
  intro U hU
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,lt⟩ := exists_nat_gt ((E.length X).toReal / ε)
  refine ⟨n,?_⟩
  intro a h
  choose e eq z using h
  by_contra! no
  have le := E.rk_pack Finset.univ LinearMap.id e a
    (fun i _ j _ ne => z j i ne.symm) s.finite
  have sm : n * ε ≤ ∑ i, E.rk (a i * e i) := by
    calc
      _ = ∑ _i : Fin n, ε := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [eq]
        by_contra! lo
        apply no i
        apply sub
        rw [Metric.mem_ball,s.formula,sub_zero]
        exact lo
  rw [E.rk_id] at le
  exact (div_lt_iff₀ pos).mp lt |>.not_ge (sm.trans le)

end RankMetric

open LinearMap (range ker)

/-- Endomorphism reduction map afforded by a quotient by a central element. -/
structure ModSpace (p : ℕ) (q : X →ₗ[E.R] Y) : Prop where
  surj : Surjective q
  exact : range (p : Module.End E.R X) = ker q

namespace ModSpace

variable {p : ℕ} {q : X →ₗ[E.R] Y} (w : ModSpace p q)
include w

theorem lift (a : Module.End E.R X) :
    ∃ b : Module.End E.R Y, ∀ x, b (q x) = q (a x) := by
  have i : ker q ≤ ker (q ∘ₗ a) := by
    rw [← w.exact]
    rintro _ ⟨x,rfl⟩
    change (a * p) x ∈ ker q
    rw [← (Nat.cast_commute p a).eq,← w.exact]
    exact ⟨a x,rfl⟩
  refine ⟨(ker q).liftQ _ i ∘ₗ (q.quotKerEquivOfSurjective w.surj).symm.toLinearMap,
    fun x => ?_⟩
  simp

theorem hom : ∃ b : Module.End E.R X →+* Module.End E.R Y,
    ∀ a x, b a (q x) = q (a x) := by
  choose f h using w.lift
  have ext {u v : Module.End E.R Y} (e : ∀ x, u (q x) = v (q x)) : u = v :=
    LinearMap.ext (w.surj.forall.mpr e)
  exact ⟨{
    toFun := f
    map_zero' := ext (by simp [h])
    map_one' := ext (by simp [h])
    map_add' := fun _ _ => ext (by simp [h])
    map_mul' := fun _ _ => ext (by simp [h]) }, h⟩

def red : Module.End E.R X →+* Module.End E.R Y := w.hom.choose

theorem red_apply (a x) : w.red a (q x) = q (a x) := w.hom.choose_spec a x

theorem square (a) : w.red a ∘ₗ q = q ∘ₗ a := LinearMap.ext (w.red_apply a)

theorem step (fin : E.length X ≠ ⊤) (t a : Module.End E.R X) :
    E.rk (t*a) ≤ E.rk (w.red a) + E.rk (t * (p : Module.End E.R X)) := by
  let K := range (t * (p : Module.End E.R X))
  have i : ker (q ∘ₗ a) ≤ ker (K.mkQ ∘ₗ (t*a)) := by
    intro x (hx : a x ∈ ker q)
    rw [← w.exact] at hx
    obtain ⟨y,h⟩ := hx
    change t (a x) ∈ ker K.mkQ
    rw [K.ker_mkQ,← h]
    exact ⟨y,rfl⟩
  rw [← E.rk_comp_add K.mkQ (t*a) fin]
  apply add_le_add
  · rw [← E.rk_comp_surjective _ q w.surj,w.square]
    exact E.rk_le_of_ker i fin
  · rw [K.ker_mkQ]
    exact ENNReal.toReal_mono (E.rk_fin _ fin) (E.length_mono inf_le_right)

theorem many (fin : E.length X ≠ ⊤) (a : Module.End E.R X) (n : ℕ) (t) :
    E.rk (t * a^n) ≤ n * E.rk (w.red a) + E.rk (t * (p : Module.End E.R X)^n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    apply (w.step fin _ a).trans
    rw [mul_assoc t, ← (Nat.cast_commute p _).eq,← mul_assoc]
    apply (add_le_add le_rfl (ih (t * (p : Module.End E.R X)))).trans
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul]
    exact le_of_eq (by ac_rfl)

variable [MetricSpace (Module.End E.R X)] [MetricSpace (Module.End E.R Y)]
variable (s : E.RankMetric X) (t : E.RankMetric Y)
include s t

theorem red_continuous : Continuous w.red := by
  apply UniformContinuous.continuous
  refine Metric.uniformContinuous_iff.mpr fun ε pos => ⟨_,pos,?_⟩
  intro a b h
  rw [s.formula] at h
  rw [t.formula,← map_sub]
  exact (E.rk_quot_square q q (w.square _) w.surj s.finite).trans_lt h

theorem gain [Fact p.Prime] (n : ℕ) (hn : 0 < n) (hp : (p : Module.End E.R X) ^ n = 0) :
    Local.WickGain w.red (p ^ (n+n)) := by
  intro ε pos
  have nn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨ε/n,div_pos pos nn,?_⟩
  intro a b hab h
  rw [t.formula,← map_sub,lt_div_iff₀' nn] at h
  obtain ⟨c,hc⟩ := Local.dvd_high p n hp a b hab
  rw [s.formula,hc]
  apply (E.rk_mul_le_left _ _ s.finite).trans_lt
  have le := w.many s.finite (a-b) n 1
  rw [one_mul,hp,mul_zero,E.rk_zero,add_zero] at le
  exact le.trans_lt h

end ModSpace
end OAI.NumberTheory.Langlands.BlochKato.TP.Point

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stalks

open Filter Point

variable {p : ℕ} [Fact p.Prime] {E : Point} (S : Stalks p) (d : Depth)
variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]

/-- Result of calibrating on a high module X. -/
structure Flash (φ : ScriptWord p →+* Module.End E.R X)
    (τ : Light p →+* Module.End E.R X) : Prop where
  tends (z x) : E.Rides (filter p) (fun i => φ (S.script z i) x) (τ z x)
  spot (U : Spot p) : τ U.sector.ind = φ (ScriptWord.bit U)
  jump (kill : ∀ x : X, p • x = 0) (J U) : gap d J U →
    τ U.ind * φ (J.left ScriptWord.pen) =
      τ (U.ind * Light.teich J.value) * φ (J.right ScriptWord.pen)

theorem calibrateRank (x : E.SolidRank X) (y : E.SolidRank Y)
    {q : X →ₗ[E.R] Y} (w : ModSpace p q)
    (φ : ScriptWord p →+* Module.End E.R X) (air : Air φ)
    (vis : ∀ a, w.red (φ a) ≠ 0 → a.Visible d.1)
    (n : ℕ) (hp : ∀ x : X, p^n • x = 0) :
    ∃ τ, S.Flash d φ τ := by
  obtain ⟨_,s⟩ := x.exists_metric
  obtain ⟨_,t⟩ := y.exists_metric
  have := s.complete
  have := t.complete
  have := s.topRing
  have := t.topRing
  have := s.uniformAdd
  have := t.uniformAdd
  have hz : (p : Module.End E.R X) ^ (n+1) = 0 := by
    rw [pow_succ, ← Nat.cast_pow]
    have : ((p^n : ℕ) : Module.End E.R X) = 0 := by ext; simp [-Nat.cast_pow,hp]
    rw [this,zero_mul]
  obtain ⟨τ,g,h⟩ := S.shine d φ air w.red (w.red_continuous s t)
    ⟨vis,t.packed⟩ _ (w.gain s t _ (Nat.succ_pos n) hz) n hz
  refine ⟨τ,(fun z => s.tends.mp (g.tends z)),g.spot,?_⟩
  intro kill J U j
  have inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, ← w.exact]
    have : (p : Module.End E.R X) = 0 := by ext; simp [kill]
    rw [this,LinearMap.range_zero]
  ext x
  apply inj
  rw [← w.red_apply, ← w.red_apply, h J U j]
