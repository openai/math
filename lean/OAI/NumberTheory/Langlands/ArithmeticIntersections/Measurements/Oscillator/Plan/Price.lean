module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Plan.Feedback
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Wire

/-!
Uniform upper price at fixed oscillator penalty with all caps and varying gates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Plan

variable {f : Frame s} {M : Osc p L} {d : Penalty} {R : Rack s p L} {l : L}
variable (P : Plan f M d l R)

def mass (e : P.E) (i : s.ι) (a : P.Pr e → ℕ) : ℝ :=
  ∑ u : P.Pr e, P.depth e u * f.pos i (a u)

lemma mass_mul (e i a) :
    P.mass e i a * f.k i = ∑ u, (a u : ℝ) * P.depth e u := by
  rw [mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Frame.pos,mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (f.k_pos i).ne'),mul_comm]

lemma weight_keys (e a) :
    weight (P.depth e) (P.keys e a) = ∑ u, (a u : ℝ) * P.depth e u := by
  classical
  unfold keys
  induction (Finset.univ : Finset (P.Pr e)) using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    rw [Finset.sum_insert hu,Finset.sum_insert hu,weight_add,weight_single,ih]

lemma grade_local {i} {U} {r} (h : Gauss M.base U (r * f.k i)) (e a b) :
    Grade (P.localCoeff e U a b) ((r + (P.mass e i b - P.mass e i a)) * f.k i) := by
  rw [← add_sub_assoc,sub_mul,add_mul,mass_mul,mass_mul,← P.weight_keys e a]
  unfold localCoeff cell
  exact ((P.gauss_chart e h).mul
    (gauss_prod fun (u : P.Pr e) _ ↦ (P.gauss_W e u).pow (b u))).coeff _

def loss (e : P.E) := ∑ u : P.Pr e, (P.error u + P.error u)

private lemma bounded (A : Bundle s) : ∃ b : ℝ, ∀ᶠ i in s.U, ∀ x, A.score i x ≤ b := by
  choose b hb using fun j => (A.scores j).bound
  let := Fintype.ofFinite A.Slot
  refine ⟨∑ j, b j, ?_⟩
  filter_upwards [eventually_all.mpr hb] with i hi x
  rw [Bundle.score,finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hi j _)

lemma stamp_bound (e) : ∃ c : ℝ, ∀ᶠ i in s.U, ∀ y x,
    Gauss M.base (P.stock e i y x)
      (((P.slab e true).score i x + (P.slab e false).score i y - c) * f.k i) := by
  obtain ⟨cx,hx⟩ := bounded (P.slab e true)
  obtain ⟨cy,hy⟩ := bounded (P.slab e false)
  obtain ⟨m,hm⟩ := (P.tame_stock e).degree
  obtain ⟨b,hb⟩ := (P.tame_stock e).grade
  obtain ⟨d,hd⟩ := ((M.dom.finite_toSet.image M.base).insert 0).bddBelow
  have hd' : 0 ≤ -d := neg_nonneg.mpr (hd (Set.mem_insert _ _))
  have hlo (o) (ho : o ∈ M.dom) : (0 : Var → ℝ) o ≤ M.base o + -d :=
    sub_nonneg.mpr (hd (.inr ⟨o,ho,rfl⟩))
  refine ⟨cx+cy - (b + m * d) * f.m,?_⟩
  filter_upwards [hm,hb,f.mul_k,hx,hy] with i hi hi' hk hix hiy y x
  have h := (hi' _ ⟨y,x,rfl⟩).reweight_on
    ((P.here_stock e i y x).dom P.valid) hd' hlo (hi _ ⟨y,x,rfl⟩)
  simp only [← hk,Nat.cast_mul] at h
  refine h.mono ((mul_le_mul_of_nonneg_right
    (sub_le_sub (add_le_add (hix x) (hiy y)) le_rfl)
    (Nat.cast_nonneg _)).trans_eq ?_)
  ring

def charge (e : P.E) : ℝ := (P.stamp_bound e).choose

def allowance (cost : ℝ) (e : P.E) :=
  P.charge e + if e = P.gate then cost+1 else 0

def nodeFee (cost : ℝ) (e : P.E) := P.allowance cost e + P.loss e

def edgeFee (g : P.Edge) :=
  Wire.fee (P.time g.src) (P.time g.dst) (P.rate g.src g.var false) (P.rate g.dst g.var true)

lemma edgeSlope (g : P.Edge) : 0 < P.rate g.src g.var false + P.rate g.dst g.var true := by
  cases h : P.row g.var <;>
    simpa [rate,h,Edge.far,Edge.near,power,Edge.event] using g.decay

def totalFee (cost) := (∑ᶠ e, P.nodeFee cost e) + ∑ᶠ g, P.edgeFee g

namespace Venue

variable {P} (v : Venue P) (n : ℕ) {cost : ℝ}

lemma score_le (hd : ∀ o ∈ M.dom, (d o).isSome) (e i y x) :
    (v.site n e true).score i x + (v.site n e false).score i y ≤
      P.mass e i (v.pick n P.power e i y x) - P.mass e i (v.pick n P.row e i y x) +
      P.loss e + (v.bonus n e true i x + v.bonus n e false i y) := by
  rw [score_eq, score_eq,add_add_add_comm,← Finset.sum_add_distrib,
    mass,mass,← Finset.sum_sub_distrib,loss,← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum (fun u _ ↦ ?_)) le_rfl
  refine (add_le_add (v.points_le n e true i hd x u)
    (v.points_le n e false i hd y u)).trans (le_of_eq ?_)
  cases h : P.row u <;> simp [rate,h,pick,power] <;> ring

def tagScore (e : P.E) (t : v.G.I) : ℝ :=
  if e = P.gate then v.G.score t else 0

lemma factor_bound (hf : v.G.Fits f M cost) (e : P.E) (t : v.G.I) :
    ∀ᶠ i in s.U, ∀ y x, Gauss M.base (v.factor n t e i y x)
      ((v.bonus n e true i x + v.bonus n e false i y +
        v.tagScore e t - P.allowance cost e) * f.k i) := by
  have hs : ∀ᶠ i in s.U, ∀ y x, Gauss M.base (P.stock e i y x)
      (((P.slab e true).score i x + (P.slab e false).score i y - P.charge e) * f.k i) :=
    (P.stamp_bound e).choose_spec
  filter_upwards [hs,hf (cost+1) (by linarith)] with i hi hg y x
  rw [factor,bonus,bonus,slabScore,slabScore,gateScore,gateScore,tagScore,allowance]
  split
  next he =>
    refine ((hi _ _).mul (hg _ _ _ _)).mono (le_of_eq ?_)
    rw [Gate.total]
    simp only [Bool.cond_true,Bool.cond_false]
    ring
  next =>
    simp only [add_zero,mul_one]
    exact hi _ _

lemma node_le (hd : ∀ o ∈ M.dom, (d o).isSome) (hf : v.G.Fits f M cost)
    (e : P.E) {c : ℝ} (hc : P.nodeFee cost e < c) (t : v.G.I) :
    ∀ᶠ i in s.U, ∀ y x, (localBudget f p).le i (v.node n t e i y x)
      (c - ((v.site n e true).score i x + (v.site n e false).score i y + v.tagScore e t)) := by
  filter_upwards [v.factor_bound n hf e t] with i hi y x
  refine (P.grade_local (hi y x) e _ _).mono
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold nodeFee at hc
  linarith only [v.score_le n hd e i y x, hc]

variable {r : Reader s (QpBar p) N D} (law : r.Law (localBudget f p))
  (hd : ∀ o ∈ M.dom, (d o).isSome) (hf : v.G.Fits f M cost)
include law hd hf

lemma gate_bound :
    r.price (v.site n P.gate true) (v.site n P.gate false) v.G.tag
      (fun t ↦ v.node n t P.gate) ≤ P.nodeFee cost P.gate := by
  refine law.instant _ _ _ (fun j ↦ ?_) (fun j ↦ ?_) (v.site_grade n P.gate)
    (fun t ↦ v.allowed n t P.gate) _ (fun _ hc t ↦ ?_)
  · rw [v.at_site _ _ _ j,v.time]
  · rw [v.at_site _ _ _ j,v.time]
  · have h := v.node_le n hd hf P.gate hc t
    simp only [tagScore, ite_true] at h
    exact h

lemma event_bound (e : P.E) (hne : e ≠ P.gate) (t : v.G.I) :
    r.cost (v.site n e true) (v.site n e false) (v.node n t e) ≤ P.nodeFee cost e := by
  refine Wire.instant law (v.at_site _ _ _) (v.at_site _ _ _) (v.allowed n t e) _
    (fun _ hc ↦ ?_)
  have h := v.node_le n hd hf e hc t
  simp only [tagScore,ite_eq_right hne,add_zero] at h
  exact h

lemma price_bound [DAGTheorem] :
    r.price (v.side true) (v.side false) v.G.tag v.target ≤ P.totalFee cost := by
  obtain ⟨n,hn⟩ := v.exists_matches
  have he : r.price (v.side true) (v.side false) v.G.tag
      (fun t ↦ (v.dag n).contract (v.node n t)) =
      r.price (v.side true) (v.side false) v.G.tag v.target :=
    congrArg Probe.price (law.congr
      ⟨v.grade,fun _ t ↦ DAGTheorem.runs _ (v.forward n) _ (v.valid n t)⟩
      (fun _ ↦ hn))
  rw [← he]
  exact DAGTheorem.price law _ (v.forward n) v.grade v.G.tag _ (v.valid n)
    P.gate (fun _ hne ↦ v.node_indep n hne)
    (P.nodeFee cost) P.edgeFee
    (v.gate_bound n law hd hf) (v.event_bound n law hd hf)
    (fun g ↦ Wire.bound law (P.mono g.cover.lt.le) (P.edgeSlope g) n)

end Venue

/-- Uniform price bound, labels restored. -/
theorem growth [DAGTheorem] [Helpers] [Finite L] {r : Reader s (QpBar p) N D}
    (law : r.Law (localBudget f p))
    {T : Stamp s p N L} (hm : M.Valid) (ht : T.Legal M)
    (d : Penalty) (hd : ∀ o ∈ M.dom, (d o).isSome)
    (t cost : ℝ) (bg : D.Fam L) :
    ∃ C : ℝ, ∀ G : Gate s p L, G.time = t → G.Legal M → G.Fits f M cost →
      (f.dampGate r M d T G).eval bg ≤ C := by
  classical
  choose P htm _ he using fun (z : L × T.tag.Val) ↦ schedule f d hm (ht.2 z.1 z.2) ht.1 t true
  obtain ⟨B,hB⟩ := (Set.finite_range (fun z ↦ (P z).totalFee cost)).bddAbove
  let w : Finset (Book N) := insert (0,t) <|
    (Set.finite_range fun j => ((0,(T.rack.cell j).time) : Book N)).toFinset ∪
    (M.dom.image (fun o ↦ (0,(M.port o).lo)) ∪
    M.dom.image (fun o ↦ (0,(M.port o).hi)))
  obtain ⟨C,hC⟩ := Helpers.split law bg w T.tag
  refine ⟨C+B,fun G htg hg hf ↦ ?_⟩
  rw [Frame.dampGate,Probe.eval_iSup]
  have hgt : (0,G.time) ∈ w := htg ▸ Finset.mem_insert_self ..
  refine iSup_le (fun c ↦ hC (valid_gate f d c hm ht hg) ?_ ?_ ?_ B ?_)
  · rintro ((o|j)|j)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o,o.property,rfl⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset _).mpr
          ⟨j.1,Prod.ext rfl ((ht.1 j.1).src j.2).symm⟩))
    · show (0,G.src.time j) ∈ w
      rwa [hg.src]
  · rintro ((o|j)|j)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o,o.property,rfl⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset _).mpr
          ⟨j.1,Prod.ext rfl ((ht.1 j.1).dst j.2).symm⟩))
    · show (0,G.dst.time j) ∈ w
      rwa [hg.dst]
  · intro x hx a b
    exact (Tags.single_eqAt ..).mpr fun h ↦ False.elim (hx (h.symm ▸ hgt))
  · intro l a
    have htm' := (htm (l,a)).trans htg.symm
    have heq := (P (l,a)).target_entries c hg htm' (he (l,a))
    rw [heq]
    exact (((P (l,a)).castGate c hg htm').price_bound law hd hf).trans
      (EReal.coe_le_coe_iff.mpr (hB ⟨(l,a),rfl⟩))

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
