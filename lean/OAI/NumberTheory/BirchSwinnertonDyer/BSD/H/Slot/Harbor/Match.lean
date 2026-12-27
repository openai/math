module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim

/-!
# Joint tests: Frobenius matching
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open Filter Real Topology SharedCat _root_.CategoryTheory CategoryTheory
open scoped Classical

namespace Harbor

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff} (H : Harbor A t)
  {c : Coords σ} {w : ℝ}

lemma single_F (g : F.G) :
    Shade.single F g = Shade.ofTint (.single F g) (show F ≤ F from le_rfl) := rfl

/-!
Translating by *minus* one period goes from test box B to possibly
thicker old box C. Prime condition therefore
`oldColor = testColor * frob⁻¹`. The duration contributing to excess
can be taken to be

exp B.x * (C.h−B.h) * log p / p.

We trim candidate log-prime windows and durations pessimistically,
using fixed upper bounds δ for length and thickness of tests.
-/

def Hits (C : FreqBox) (f : F.G) (δ x : ℝ) (g : F.G) (v : FPlace F) : Prop :=
  F.Unram v.p ∧ v.frobOver ℚ = f⁻¹ * g ∧
    logPeriod v.p - x ∈ Set.Ico (δ - C.y) (-C.x)

def rate (C : FreqBox) (δ : ℝ) (v : FPlace F) :=
  (C.h-δ) * logPeriod v.p / v.p

lemma rate_nn {C : FreqBox} {δ : ℝ} (h : δ < C.h) (v : FPlace F) :
    0 ≤ rate C δ v :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (logPeriod_pos _).le) (Nat.cast_nonneg _)

namespace Hits

variable {C : FreqBox} {f : F.G} {δ x : ℝ} {g : F.G} {v : FPlace F}

lemma turn (h : Hits C f δ x g v) : g * (v.frobOver ℚ) ^ (-1:ℤ) = f := by
  rw [h.2.1]
  group

lemma point (h : Hits C f δ x g v) (hδ : 0 < δ) :
    x - logPeriod v.p ∈ C.band :=
  ⟨by linarith only [h.2.2.2], by linarith only [hδ,h.2.2.1]⟩

lemma cross (B : FreqBox) (h : Hits C f δ B.x g v)
    (hl : B.len ≤ δ) (hs : B.h ≤ δ) (ht : δ < C.h) (ha : B.Active v.p w)
    (Y : A.gen.Cut (wire F c w)) (hy : Y ≤ H.ker c w C (.single F f)) :
    let D := exp B.x * rate C δ v
    A.red v D Y ≤ A.red v D (H.ker c w B (.single F g)) := by
  intro D
  have hD : 0 ≤ D := mul_nonneg (exp_pos _).le (rate_nn ht v)
  rw [H.red_eq v hD c B ha]
  let hw := active_width_nonneg ha
  let T := (B.trans ((-1:ℤ) * logPeriod v.p)).resize C.h C.pos
  have e : T ≤ C := by
    refine ⟨FreqBox.band_subset.mpr ?_,le_rfl⟩
    simp only [T,FreqBox.resize_x,FreqBox.resize_y,FreqBox.trans_x,FreqBox.trans_y,Int.cast_neg,
      Int.cast_one]
    unfold FreqBox.len at hl
    exact ⟨by linarith only [h.2.2.2], by linarith only [hl,h.2.2.1]⟩
  refine (A.red_mono v hD hy).trans ((H.red_le v hD c hw C _).trans
    ((H.anti v hD c hw e _).trans ?_))
  rw [← h.turn]
  refine H.cross v hD (.single F v g) (show F ≤ F from le_rfl) (inPart_self v)
    h.1 c hw (-1) B T rfl (hs.trans_lt ht) ?_
  change D ≤ B.crossDur v.p T
  have hp := logPeriod_pos v.p
  have hx : T.x = B.x - logPeriod v.p := by simp [T,sub_eq_add_neg]
  rw [FreqBox.crossDur,hx,min_eq_right (exp_le_exp.mpr (sub_le_self _ hp.le)),exp_sub,
    show exp (logPeriod v.p) = v.p from exp_log (by exact_mod_cast v.p.2.pos)]
  have hD' : D = exp B.x / v.p * logPeriod v.p * (C.h-δ) := by unfold D rate; ring
  rw [hD']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hs _) (by positivity)

end Hits

lemma hits_finite (C : FreqBox) (f : F.G) (δ x : ℝ) (g : F.G) :
    Set.Finite {v | Hits C f δ x g v} :=
  (P1.finite_place_log_le F (x - C.x)).subset fun v (h : Hits C f δ x g v) => by
    change logPeriod v.p ≤ x - C.x
    linarith only [h.2.2.2]

def hitsSet (C : FreqBox) (f : F.G) (δ x : ℝ) (g : F.G) :=
  (hits_finite C f δ x g).toFinset

lemma mem_hits {C : FreqBox} {f g : F.G} {δ x} {v} :
    v ∈ hitsSet C f δ x g ↔ Hits C f δ x g v :=
  Set.Finite.mem_toFinset _

def supply (C : FreqBox) (f : F.G) (δ x : ℝ) (g : F.G) :=
  ∑ v ∈ hitsSet C f δ x g, weight v * rate C δ v

lemma supply_lim (C : FreqBox) (f : F.G) {δ : ℝ} (hl : δ < C.len) (g : F.G) :
    Tendsto (fun x => supply C f δ x g) atTop (𝓝 ((C.h-δ) * ((C.len-δ) / F.degree))) := by
  rw [show C.len-δ = -C.x-(δ-C.y) by unfold FreqBox.len; ring]
  have h : δ-C.y ≤ -C.x := by unfold FreqBox.len at hl; linarith
  refine ((P1.chebotarev_log (S := {p | F.Unram p}) F.eventually_unram (f⁻¹ * g) h).const_mul _).congr
    (fun x => ?_)
  change _ * ∑' v, {v | Hits C f δ x g v}.indicator
    (fun v => weight v * logPeriod v.p / v.p) v = _
  rw [tsum_eq_sum (s := hitsSet C f δ x g),Finset.mul_sum]
  swap
  · intro v hv
    rw [Set.indicator_of_notMem]
    exact fun h => hv (mem_hits.mpr h)
  exact Finset.sum_congr rfl fun v hv => by
    rw [Set.indicator_of_mem (show v ∈ {v | Hits C f δ x g v} from mem_hits.mp hv)]
    unfold rate; ring

variable {ι : Type} (I : Finset ι) (C : ι → FreqBox) (f : ι → F.G)

lemma sum_supply (hw : w < ∑ i ∈ I, (C i).μ / F.degree) :
    ∃ δ > 0, (∀ i ∈ I, δ < (C i).h) ∧
      ∀ᶠ x in atTop, ∀ g, w < ∑ i ∈ I, supply (C i) (f i) δ x g := by
  let p (δ : ℝ) := ∑ i ∈ I, ((C i).h-δ) * (((C i).len-δ) / F.degree)
  have hp : Continuous p := by unfold p; fun_prop
  have h₀ : w < p 0 := by simpa [p,FreqBox.μ,mul_div_assoc] using hw
  obtain ⟨δ,hδ,h,hp⟩ : ∃ δ > 0, (∀ i ∈ I, δ < min (C i).h (C i).len) ∧ w < p δ := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    refine (eventually_mem_nhdsWithin).and <| (eventually_nhdsWithin_of_eventually_nhds ?_)
    exact ((Filter.eventually_all_finset I).mpr fun i _ =>
      gt_mem_nhds (lt_min (C i).pos (C i).len_pos)).and
      ((hp.tendsto _).eventually (lt_mem_nhds h₀))
  simp only [lt_min_iff] at h
  exact ⟨δ,hδ,fun i hi => (h i hi).1,eventually_all.mpr fun g =>
    (tendsto_finsetSum _ (fun i hi => supply_lim (C i) (f i) (h i hi).2 g)).eventually
      (lt_mem_nhds hp)⟩

lemma collect {V : Type} (sets : ι → Finset V) (a : ι → V → ℝ) (mass : V → ℝ)
    (P : V → ℝ → Prop)
    (disj : (I : Set ι).PairwiseDisjoint sets)
    (h : ∀ i ∈ I, ∀ v ∈ sets i, P v (a i v)) :
    ∃ (S : Finset V) (d : V → ℝ), (∀ v ∈ S, P v (d v)) ∧
      ∑ v ∈ S, mass v * d v = ∑ i ∈ I, ∑ v ∈ sets i, mass v * a i v := by
  let d v := ∑ i ∈ I, if v ∈ sets i then a i v else 0
  have e {i} (hi : i ∈ I) {v} (hv : v ∈ sets i) : d v = a i v := by
    unfold d
    rw [Finset.sum_eq_single_of_mem _ hi
      (fun j hj he => _root_.ite_eq_right <| Finset.disjoint_left.mp (disj hi hj he.symm) hv), _root_.ite_eq_left hv]
  refine ⟨I.biUnion sets,d,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    rw [e hi hv]
    exact h i hi v hv
  · rw [Finset.sum_biUnion disj]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun v hv => by rw [e hi hv]

@[expose] def Apart : Prop :=
  (I : Set ι).Pairwise (fun i j => f i = f j → Disjoint (C i).band (C j).band)

@[expose] def Thin (Y : A.gen.Cut (wire F c w)) : Prop :=
  ∃ k > 0, ∃ δ > 0, ∃ N > logPeriod two,
    ∀ B : FreqBox, N ≤ B.x → B.h ≤ δ → B.len ≤ δ → B.h * (B.x+N) ≤ w →
      ∀ g, k * dirDist Y (H.ker c w B (.single F g)) ≤ cost A Y / exp B.x +
        c.volume * B.μ * remainder t F w B.h B.len

lemma thin (hw : w < ∑ i ∈ I, (C i).μ / F.degree) (sep : Apart I C f)
    (Y : A.gen.Cut (wire F c w)) (hy : A.ht Y ≠ ⊤)
    (hy' : ∀ i ∈ I, Y ≤ H.ker c w (C i) (.single F (f i))) :
    H.Thin Y := by
  obtain ⟨r,hr,hr'⟩ := exists_between hw
  obtain ⟨δ,hδ,h,he⟩ := sum_supply I C f hr'
  have hen : ∀ᶠ N in atTop, ∀ i ∈ I, -(C i).x ≤ N :=
    (eventually_all_finset I).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (hen.and (eventually_gt_atTop (logPeriod two))))
  have hn := (hN N le_rfl).2.1
  have hn' := (hN N le_rfl).2.2
  refine ⟨r-w,sub_pos.mpr hr,δ,hδ,N,hn',fun B hx hs hl hwide g => ?_⟩
  have act (p : Nat.Primes) (hp : logPeriod p ≤ B.x + N) : B.Active p w :=
    le_trans (mul_le_mul_of_nonneg_left hp B.pos.le) hwide
  obtain ⟨S,d,hd,heq⟩ := collect I
    (fun i => hitsSet (C i) (f i) δ B.x g)
    (fun i v => exp B.x * rate (C i) δ v)
    weight
    (fun v D => 0 ≤ D ∧ A.red v D Y ≤ A.red v D (H.ker c w B (.single F g)))
    (by
      intro i hi j hj hij
      refine Finset.disjoint_left.mpr fun v hi' hj' => ?_
      have hi' := mem_hits.mp hi'
      have hj' := mem_hits.mp hj'
      exact Set.disjoint_left.mp (sep hi hj hij (hi'.turn.symm.trans hj'.turn))
        (hi'.point hδ) (hj'.point hδ))
    (by
      intro i hi v hv
      have hv := mem_hits.mp hv
      refine ⟨mul_nonneg (exp_pos _).le (rate_nn (h i hi) _),
        hv.cross H B hl hs (h i hi) (act _ ?_) Y (hy' i hi)⟩
      linarith only [hv.2.2.2,hn i hi])
  refine H.single_test c Y hy B (act two (by linarith [logPeriod_pos two])) g S d ?_ hd
  rw [add_sub_cancel,heq]
  refine (mul_le_mul_of_nonneg_left ((hN B.x hx).1 g).le (exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [supply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor
