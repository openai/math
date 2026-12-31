module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Trace
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


abbrev Thread := ∀ n : ℕ, SS (Fin n)

structure Tight (B : Bank) (w : Thread) : Prop where
  mem n : w n ∈ B n
  proj {n m : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} : Frame C → project C (w n) = w m
  lane n g : (w n).w ((route g).total _) = n

variable {κ : Fin 2 → ℝ} {δ L : ℝ}

private lemma compact_page {B : Bank} (h : Bank.Good κ δ L 0 B) (n : ℕ) :
    IsCompact {s ∈ B n | ∀ g, s.w ((route g).total _) = n} := by
  apply legal_compact _ (fun _ hs => h.legal hs.1) one_interior
  · intro Y _
    refine ⟨templateE κ _ Y Y,templateE κ _ Y Y,fun s hs => ?_⟩
    rw [(h.seed hs.1).e_eq]; exact ⟨le_rfl,le_rfl⟩
  · exact ⟨_,fun _ hs => (h.legal hs.1).w_one fun g => (hs.2 g).le⟩
  · refine (h.closed n).inter ?_
    change IsClosed {s : SS (Fin n) | ∀ g, s.w ((route g).total _) = n}
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (State.w_cont _) continuous_const

lemma compact_tight {B : Bank} (h : Bank.Good κ δ L 0 B) :
    IsCompact {w | Tight B w} := by
  have e : {w | Tight B w} =
      (univ.pi fun n => {s ∈ B n | ∀ g, s.w ((route g).total _) = n}) ∩
        {w | ∀ n m : ℕ, ∀ C : Matrix (Fin n) (Fin m) ℝ,
          Frame C → project C (w n) = w m} := by
    ext w
    simp only [mem_ofPred_eq,mem_inter_iff,mem_univ_pi]
    exact ⟨fun v => ⟨fun n => ⟨v.mem n,v.lane n⟩, @v.proj⟩,
      fun v => ⟨fun n => (v.1 n).1, v.2 _ _ _, fun n => (v.1 n).2⟩⟩
  rw [e]
  apply (isCompact_univ_pi (compact_page h)).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun C =>
    isClosed_iInter fun _ => isClosed_eq ((continuous_project C).comp (continuous_apply n))
      (continuous_apply m)

variable {I : Type*} {u : Ultrafilter I} {n : I → ℕ} {B : I → Bank}
variable {v : ∀ i, SS (Fin (n i))}

structure Track (κ : Fin 2 → ℝ) (δ L : ℝ) (u : Ultrafilter I)
    (B : I → Bank) {n : I → ℕ} (v : ∀ i, SS (Fin (n i))) : Prop where
  params : Params κ δ
  grows : Tendsto n ↑u atTop
  good ε : 0 < ε → ∀ᶠ i in (↑u : Filter I), Bank.Good κ δ L ε (B i)
  mem : ∀ᶠ i in (↑u : Filter I), v i ∈ B i (n i)

structure Cool (κ : Fin 2 → ℝ) (δ L : ℝ) (u : Ultrafilter I)
    (B : I → Bank) {n : I → ℕ} (v : ∀ i, SS (Fin (n i))) : Prop
    extends Track κ δ L u B v where
  small g : Tendsto (fun i => (v i).w ((route g).avg _)) ↑u (𝓝 0)
  round : ∀ᶠ i in (↑u : Filter I), Round (v i)

namespace Track

variable (h : Track κ δ L u B v)
include h

lemma limit : Bank.Good κ δ L 0 (Bank.limit ↑u B) :=
  Bank.good_zero fun _ he => Bank.good_limit (h.good _ he)

lemma legal : ∀ᶠ i in (↑u : Filter I), Legal (tests _) (v i) :=
  ((h.good _ zero_lt_one).and h.mem).mono fun _ hh => hh.1.legal hh.2

lemma seed ε (he : 0 < ε) : ∀ᶠ i in (↑u : Filter I), Seed κ δ L ε (v i) :=
  ((h.good ε he).and h.mem).mono fun _ hh => hh.1.seed hh.2

lemma roundize (hs : ∀ g, Tendsto (fun i => (v i).w ((route g).avg _)) ↑u (𝓝 0)) :
    ∃ v' : ∀ i, SS (Fin (n i)), Cool κ δ L u B v' ∧
      ∀ᶠ i in (↑u : Filter I), v' i ∈ spins (v i) := by
  choose! w hw rw' using fun i hi => Legal.exists_round (s := v i) hi
  have he := h.legal.mono hw
  refine ⟨w,⟨⟨h.params,h.grows,h.good,?_⟩,?_, h.legal.mono rw'⟩,he⟩
  · filter_upwards [h.good 1 zero_lt_one,h.mem,he] with i hi hm hw
    exact hi.spins_mem hm hw
  · intro g
    apply (hs g).congr'
    filter_upwards [he] with i hi
    exact ((route g).central_avg.w hi (route g).avg_mem).symm

lemma e_trace (g g' : Lane) :
    Tendsto (fun i => (v i).e ((route g).avg _) ((route g').avg _)) ↑u
      (𝓝 (if g=g' then -κ g.1 / 2 else 0)) := by
  let q := if g=g' then -κ g.1 / 2 else 0
  let p := (if g.2=g'.2 then 1 else -1) - if g=g' then κ g.1 else 0
  have t := (tendsto_const_nhds (x:=p-q)).div_atTop (tendsto_natCast_atTop_atTop.comp h.grows)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.seed _ (half_pos he),Metric.tendsto_nhds.mp t _ (half_pos he),
    h.grows.eventually (eventually_gt_atTop 0)] with i hi ht hp
  have : Nonempty (Fin (n i)) := ⟨⟨0,hp⟩⟩
  have he' := hi.e_bound (route g).avg_mem (route g').avg_mem
  rw [mass_lane_avg,mass_lane_avg,(kernel_templateE _ _ _).avg,
    Fintype.card_fin,mul_one,mul_one,abs_le] at he'
  rw [Real.dist_eq, sub_zero, Function.comp_apply,abs_lt] at ht
  rw [Real.dist_eq,abs_lt]
  unfold p q at ht
  constructor <;> linarith

lemma e_lim (m : ℕ) :
    ∃ f, Tendsto (fun i => (project (prefixFrame (n i) m) (v i)).e) ↑u (𝓝 f) := by
  refine Form.exists_limit (tests_cone _) ?_
  intro X hX
  refine ⟨templateE κ _ X X, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have hp : 0 < (mass X)^2 + 1 := by positivity
  filter_upwards [h.seed _ (div_pos he hp),h.grows.eventually (eventually_ge_atTop m)]
    with i hi hm
  rw [Real.dist_eq]
  refine ((hi.projected (frame_prefix hm)).e_bound hX hX).trans_lt ?_
  rw [mul_assoc,div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith

end Track

namespace Cool

variable (h : Cool κ δ L u B v)
include h

lemma pivot : ∀ᶠ i in (↑u : Filter I),
    ∀ X ∈ interior (tests _), ∃ t, Pivot κ (v i) X t := by
  filter_upwards [h.good _ zero_lt_one,h.mem,h.round] with i hi hm hr X hx
  obtain ⟨t,_,ht⟩ := hi.pivot h.params hm hr X hx
  exact ⟨t,ht⟩

lemma cap (g : Lane) (m : ℕ) {d : ℝ} (hd : m < d) :
    ∀ᶠ i in (↑u : Filter I),
      (project (prefixFrame (n i) m) (v i)).w ((route g).total _) < d := by
  have hp := h.params.pos (route g).blk
  have he := h.e_trace g g
  rw [ite_eq_left rfl] at he
  have pos : 0 < κ (route g).blk*d + 2*(m*(-κ g.1 / 2)) := by
    change 0 < _ + 2*(m*(-κ (route g).blk / 2))
    linarith [mul_lt_mul_of_pos_left hd hp]
  refine (compress_limit (v:=fun i => (v i).unmarked) h.grows ?_ (route g)
    hp ?_ ?_ m pos).mono ?_
  · exact h.pivot.mono fun _ p X hx => (p X hx).imp fun _ hi => hi.unmarked
  · simpa using h.small g
  · simpa using he

  · intro i hi
    rw [project_def,State.r_pull _ _ (Route.total_mem _),State.r_unmarked] at hi
    rwa [project_def,State.w_pull _ _ (Route.total_mem _)]

end Cool

def Converges {n : I → ℕ} (u : Ultrafilter I) (v : ∀ i, SS (Fin (n i))) (w : Thread) : Prop :=
  ∀ m, Tendsto (fun i => project (prefixFrame (n i) m) (v i)) ↑u (𝓝 (w m))

lemma Cool.compress (h : Cool κ δ L u B v) :
    ∃ w, Tight (Bank.limit ↑u B) w ∧ Converges u v w := by
  have get (m) : ∃ t, Tendsto (fun i => project (prefixFrame (n i) m) (v i)) ↑u (𝓝 t) := by
    obtain ⟨e,he⟩ := h.e_lim m
    have hl : ∀ᶠ i in (↑u : Filter I), Legal (tests _) (project (prefixFrame (n i) m) (v i)) :=
      h.legal.mono fun _ hi => hi.pull (tests_cone _) (turn_mem _)
    apply state_ul_limit (tests_cone _) hl he tendsto_const_nhds one_interior
      (b:=16*((m:ℝ)+1))
    filter_upwards [hl,eventually_all.mpr (fun g => h.cap g m (lt_add_one _))]
      with i hi hc using hi.w_one fun g => (hc g).le
  choose w hw using get
  have mem (m) : w m ∈ Bank.limit ↑u B m := attained_limit (hw m) (by
    filter_upwards [h.grows.eventually (eventually_ge_atTop m),h.good _ zero_lt_one,h.mem]
      with i hm hi hv using hi.map (frame_prefix hm) hv)
  refine ⟨w, ⟨mem,?_,?_⟩,hw⟩
  · intro m k C hC
    refine tendsto_nhds_unique (((continuous_project C).tendsto _).comp (hw m))
      ((hw k).congr' ?_)
    filter_upwards [h.grows.eventually (eventually_ge_atTop m),
      h.grows.eventually (eventually_ge_atTop k),h.round] with i hm hk hr
    rw [Function.comp_apply,project_project]
    exact hr.proj_eq (frame_prefix hk) ((frame_prefix hm).mul hC)
  · intro m g
    apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun d hd =>
        le_of_tendsto ((State.w_cont _).tendsto _ |>.comp (hw m))
          ((h.cap g m hd).mono fun _ h => h.le)
    · have hh := (h.limit.seed (mem m)).calibration (route g).total_mem
      simpa [Route.total,template_lane_part] using hh

lemma Cool.compress_const {A : Bank} (h : Cool κ δ L u (fun _ => A) v) :
    ∃ w, Tight A w ∧ Converges u v w := by
  have hh := h.compress
  obtain ⟨i,hi⟩ := (h.good _ zero_lt_one).exists
  rwa [Bank.limit_const hi.closed] at hh

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
