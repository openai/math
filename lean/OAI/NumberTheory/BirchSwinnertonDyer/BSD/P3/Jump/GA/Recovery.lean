module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Gauss

/-!
# Triangular recovery by finite tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

open MvPolynomial Filter
variable {ι : Type} [Fintype ι]
variable (T : Tri ι (Cp p)) (w : ι → ℝ) {ε : ℝ}

omit [Fintype ι] in
lemma upd {i : ι} {B : Finset ι} [DecidableEq ι] (hi : i ∉ B) (x : ι → Cp p) (z)
    (j) (hj : j ∈ B) : Function.update x i z j = x j :=
  Function.update_of_ne (by rintro rfl; exact hi hj) _ _

/-- Finite probe lemma for pullbacks of grids, to arbitrary precision.
Once the precision of source balls is fixed, sufficiently fine
target balls suffice. -/
private def Covered (ε : ℝ) (A : Finset ι) : Prop :=
  ∀ u : ℝ, ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → (∀ i, w i * T.d i ≤ t) →
    ∀ g : (i : ι) → Grid p (w i*T.d i) t ε,
    ∃ S : Finset (ι → Cp p),
      (∀ y ∈ S, ∀ i ∈ A, V (w i*T.d i) (eval y (T.F i))) ∧
      ∀ x, (∀ i ∈ A, (g i).ok (eval x (T.F i))) →
        ∃ y ∈ S, ∀ i ∈ A, V u (x i-y i)

private lemma covered (ε : ℝ) : Covered T w ε Finset.univ := by
  classical
  refine up_ind (P := Covered T w ε) ?_ ?_ _ (up_univ T.height)
  · exact fun _ => ⟨0,fun _ _ _ _ => ⟨{0},by simp⟩⟩
  intro i B hi hA hB ih u
  let r := u*T.d i + 1
  obtain ⟨v,hv⟩ := uniform T w r
  obtain ⟨t₀,H⟩ := ih (max u v)
  refine ⟨max t₀ r, ?_⟩
  intro t ht hw g
  obtain ⟨S,hS,h⟩ := H t ((le_max_left ..).trans ht) hw g
  choose P hP hd he using fun y => specialize T y i
  choose z hz using fun y => fiber (hP y) (hd y) (T.pos i)
  let probes := S.biUnion fun y => (g i).S.biUnion fun a =>
    Finset.univ.image fun k => Function.update y i (z y a k)
  refine ⟨probes, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.forall_mem_insert, he, fiber_root (hz y a)]
    refine ⟨(g i).center _ ha, fun j hj => ?_⟩
    rw [up_eval T hB hj (upd hi y _)]
    exact hS y hy j hj
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h x fun j hj => hx j (Finset.mem_insert_of_mem hj)
  have hi' := Finset.mem_insert_self i B
  obtain ⟨a,ha,hxa⟩ := hx i hi'
  have hnear : V r (eval x (T.F i) - eval (Function.update y i (x i)) (T.F i)) := by
    refine hv _ hA x _ (fun j hj => (g j).bound (hw j) (hx j hj)) ?_ i hi'
    rw [Finset.forall_mem_insert, Function.update_self, sub_self]
    exact ⟨V.zero, fun j hj => by
      rw [upd hi _ _ j hj]
      exact (hxy j hj).mono (le_max_right ..)⟩
  have hprod := hnear.flip.chain (hxa.mono ((le_max_right ..).trans ht))
  rw [he, fiber_eval (hz y a)] at hprod
  obtain ⟨k, hk⟩ : ∃ k, V u (x i - z y a k) := by
    by_contra! H
    have hle := WithTop.coe_le_coe.mp
      (hprod.trans (upper_prod (w := fun _ => u) fun k _ => (not_le.mp (H k)).le))
    simp [r, mul_comm] at hle
    linarith
  refine ⟨_, Finset.mem_biUnion.mpr ⟨y,hy, Finset.mem_biUnion.mpr
    ⟨a,ha, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩, ?_⟩
  rw [Finset.forall_mem_insert, Function.update_self]
  exact ⟨hk, fun j hj => by
    rw [upd hi _ _ j hj]
    exact (hxy j hj).mono (le_max_left ..)⟩

private lemma ball (u : ℝ) (hu : 0 ≤ u) (y : Cp p) :
    ∃ d : Disc p, ∀ z, z ∈ d.region ↔ V u (z-y) := by
  by_cases hy : V 0 y
  · exact ⟨⟨false,y,u,0,(valp_nonneg p).mp hy,hu,by simp,by simp⟩, by
      simp [Disc.region,Disc.den,Disc.num,V]⟩
  have hlt : valp p y < 0 := not_le.mp hy
  have hfin := hlt.trans (WithTop.coe_lt_top (0 : ℝ))
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  let e := -r
  have he : 0 < e := neg_pos.mpr (WithTop.coe_lt_coe.mp (hr.trans_lt hlt))
  have hc : valp p y⁻¹ = ↑e := by rw [AddValuation.map_inv, ← hr]; rfl
  refine ⟨⟨true,y⁻¹,u+e+e,e,(valp_nonneg p).mp ((WithTop.coe_le_coe.mpr he.le).trans hc.ge),
    by linarith, by simp, fun _ => ⟨he.le,Or.inl ⟨hc,by linarith⟩⟩⟩, ?_⟩
  intro z
  change V (-e) z ∧ V (u+e+e-e) (1-y⁻¹*z) ↔ _
  rw [add_sub_cancel_right, show 1-y⁻¹*z = y⁻¹*(y-z) by
    rw [mul_sub, inv_mul_cancel₀ ((valp_lt_top p).mp hfin)]]
  constructor
  · exact fun h => ((h.2.cancel hc.le).mono (by linarith)).flip
  · intro h
    refine ⟨?_, ?_⟩
    · have : V (-e) y := by simpa [V,e] using hr.le
      simpa using (h.mono (by linarith : -e ≤ u)).add this
    · rw [add_comm]
      exact (show V e y⁻¹ from hc.ge).mul h.flip

private lemma probes (hε : 0 < ε) (b : ℝ) :
    ∃ (S : Finset (Gauss p ι)) (t : ℝ) (g : (i : ι) → Grid p (w i*T.d i) t ε),
      (∀ G ∈ S, G.q ≤ (T.region w, b)) ∧
      (∀ i, w i*T.d i ≤ t) ∧
      ∀ k f, (∀ G ∈ S, f ∈ G.lat k) →
      ∀ x, (∀ i, (g i).ok (eval x (T.F i))) →
      V (k*b) (eval x f) := by
  classical
  obtain ⟨m,_,hm⟩ := common (fun i => w i*T.d i)
  obtain ⟨v,hv⟩ := uniform T w m
  let u := max v 0
  obtain ⟨t₀,H⟩ := covered T w ε u
  let t := max t₀ (m+1)
  have ht (i) : w i*T.d i < t :=
    (hm i).trans_lt ((lt_add_one m).trans_le (le_max_right ..))
  let g i := (grid p (ht i) hε).some
  obtain ⟨C,hC,h⟩ := H t (le_max_left ..) (fun i => (ht i).le) g
  choose d hd using ball (p := p) u (le_max_right ..)
  let D (y : ι → Cp p) : Gauss p ι := ⟨fun i => d (y i), b⟩
  refine ⟨C.image D,t,g,?_,fun i => (ht i).le,?_⟩
  · intro G hG
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hG
    refine ⟨?_,le_rfl⟩
    intro x hx i
    have hnear := hv _ (up_univ _) y x (hC y hy)
      (fun j _ => ((hd _ _).mp (hx j)).flip.mono (le_max_left ..)) i (Finset.mem_univ _)
    simpa [V] using (hnear.flip.mono (hm i)).add (hC y hy i (Finset.mem_univ _))
  · intro k f hf x hx
    obtain ⟨y,hy,hxy⟩ := h x (fun i _ => hx i)
    exact hf (D y) (Finset.mem_image_of_mem _ hy) x fun i =>
      (hd _ _).mpr (hxy i (Finset.mem_univ i))

section Tensor
variable [DecidableEq ι]

/-- Reading coefficients dimension by dimension. Local conditions
and factors may depend on higher variables; in a single variable a
cost is paid for extraction at a given exponent. -/
theorem tensor
    (h : ι → ℕ)
    (ok : (ι → Cp p) → ι → Prop)
    (atom : (ι → Cp p) → ι → ℕ → Cp p)
    (stable : ∀ B, Up h B → ∀ x, (∀ j ∈ B, ok x j) →
      ∀ y, (∀ j ∈ B, y j = x j) →
      ∀ j ∈ B, ok y j ∧ atom y j = atom x j)
    {α : Type} (S : Finset α) (k : α → ι → ℕ) (c : α → Cp p)
    (hinj : Function.Injective k)
    (j : α) (hj : j ∈ S)
    (cost : ι → ℝ)
    (step : ∀ i B, i ∉ B → Up h (insert i B) → Up h B →
      ∀ x, (∀ l ∈ B, ok x l) →
      ∀ S' ⊆ S, ∀ (c' : α → Cp p) m,
        (∀ z, ok (Function.update x i z) i →
          V m (∑ l ∈ S', c' l * atom (Function.update x i z) i (k l i))) →
        V (m-cost i) (∑ l ∈ S' with k l i = k j i, c' l))
    (m : ℝ)
    (he : ∀ x, (∀ i, ok x i) →
      V m (∑ l ∈ S, c l * ∏ i, atom x i (k l i))) :
    V (m - ∑ i, cost i) (c j) := by
  let P (A : Finset ι) := ∀ S' ⊆ S, j ∈ S' → (∀ l ∈ S', ∀ i ∉ A, k l i = k j i) →
    ∀ m, (∀ x, (∀ i ∈ A, ok x i) →
      V m (∑ l ∈ S', c l * ∏ i ∈ A, atom x i (k l i))) →
      V (m - ∑ i ∈ A, cost i) (c j)
  refine up_ind (P := P) ?_ ?_ _ (up_univ h) S (by exact fun _ h => h) hj (by simp)
    m (fun x hx => he x (fun i => hx i (Finset.mem_univ _)))
  · intro S' _ hj' heq m H
    specialize H 0 (by simp)
    rw [Finset.sum_eq_single_of_mem j hj'] at H
    · simpa using H
    exact fun l hl ne => (ne (hinj (funext fun i => heq l hl i (by simp)))).elim
  intro i B hi hA hB ih S' hS' hj' heq m H
  rw [Finset.sum_insert hi, ← sub_sub]
  let S'' := S'.filter fun l => k l i = k j i
  refine ih S'' (fun _ hl => hS' (Finset.mem_filter.mp hl).1)
    (Finset.mem_filter.mpr ⟨hj',rfl⟩) ?_ _ ?_
  · intro l hl i' hi'
    obtain ⟨hl,eq⟩ := Finset.mem_filter.mp hl
    by_cases e : i' = i
    · rwa [e]
    · exact heq _ hl _ (by simp [e,hi'])
  intro x hx
  refine step i B hi hA hB x hx S' hS' (fun l => c l * ∏ j ∈ B, atom x j (k l j)) _ ?_
  intro z hz
  have hs := stable B hB x hx _ (upd hi x z)
  specialize H (Function.update x i z) (by
    rw [Finset.forall_mem_insert]; exact ⟨hz,fun j hj => (hs j hj).1⟩)
  convert H using 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_insert hi, mul_assoc, mul_comm (∏ j ∈ B, atom x j (k l j))]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [(hs j hj).2]

end Tensor

private lemma recover (hε : 0 < ε) (b : ℝ) :
    ∃ (S : Finset (Gauss p ι)) (C : ℝ),
      (∀ G ∈ S, G.q ≤ (T.region w, b)) ∧
      ∀ k f, (∀ G ∈ S, f ∈ G.lat k) →
      ∀ N : ℝ, 0 ≤ N →
      (∀ j ∈ (T.basis.repr f).support, ∀ i, (j i : ℝ) ≤ N) →
      ∀ j, V (k*b - (C + Fintype.card ι * (ε*N)) - Tri.weight w j) (T.basis.repr f j) := by
  classical
  obtain ⟨S,t,g,hS,ht,he⟩ := probes T w hε b
  obtain ⟨r,hr,hbelow⟩ := bounded T w
  choose cost hc using fun i => (g i).recover (T.pos i) hε.le hr
  refine ⟨S,∑ i, cost i,hS,?_⟩
  intro k f hf N hN hd j
  by_cases hj : j ∈ (T.basis.repr f).support
  swap
  · rw [Finsupp.notMem_support_iff.mp hj]
    exact V.zero
  let ok (x : ι → Cp p) (i : ι) := (g i).ok (eval x (T.F i))
  refine (tensor T.height ok (atom T) ?_ _ id (T.basis.repr f) Function.injective_id j hj
    (fun i => w i*j i + cost i + ε*N) ?_ (k*b) ?_).mono ?_
  · intro B hB x hx y hy j hj
    unfold ok atom
    rw [up_eval T hB hj hy, hy j hj]
    exact ⟨hx j hj,rfl⟩
  · intro i B hi hA hB x hx U hU c m H
    obtain ⟨P,hP,hdP,e⟩ := specialize T x i
    refine hc i P hP hdP ?_ U (fun l => l i) c m N hN (fun l hl => hd l (hU hl) i) ?_ (j i)
    · intro z hz
      have hlow := hbelow _ hA (Function.update x i z) (by
        rw [Finset.forall_mem_insert, e]
        refine ⟨(g i).bound (ht i) hz, fun j hj => ?_⟩
        rw [up_eval T hB hj (upd hi x z)]
        exact (g j).bound (ht j) (hx j hj)) i (Finset.mem_insert_self ..)
      rwa [Function.update_self] at hlow
    · simpa [atom,ok,e] using H
  · simpa [ok,repr_eval T f] using he k f hf
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Tri.weight]
    linarith

private lemma linear (a : ι → Marker.Ori) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ f ∈ cube p a k, ∀ j ∈ (T.basis.repr f).support,
      ∀ i, (j i : ℝ) ≤ k*C := by
  obtain ⟨v,hv,hpos⟩ := T.exists_valid
  let m := ∑ i, v i * (a i).aperture
  obtain ⟨C,hC,h⟩ := common (fun i => m/v i)
  refine ⟨C,hC,?_⟩
  intro k f hf j hj i
  have hw : Tri.weight v j ≤ k*m := by
    refine (T.weight_le_iff hv f _).mpr ?_ j hj
    intro l hl
    unfold m
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hf.1 l hl i) (hpos i).le).trans_eq (by ring)
  have hle : v i*j i ≤ Tri.weight v j :=
    Finset.single_le_sum (f := fun i => v i * j i)
      (fun i _ => mul_nonneg (hpos i).le (by positivity)) (Finset.mem_univ _)
  refine le_trans (b := k*(m/v i)) ?_ (by gcongr; exact h i)
  rw [← mul_div_assoc, le_div_iff₀ (hpos i), mul_comm]
  exact hle.trans hw

theorem finite_gauss (T : TriTest p ι) (a : ι → Marker.Ori)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Gauss p ι), (∀ g ∈ S, g.q ≤ T.q) ∧
      ∀ᶠ k in atTop, ∀ f ∈ cube p a k, (∀ g ∈ S, f ∈ g.lat k) →
        f ∈ T.T.level T.w ((k : ℝ) * (T.b - ε)) := by
  obtain ⟨M,hM,h⟩ := linear T.T a
  let δ := (ε/2)/(Fintype.card ι * M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ*(Fintype.card ι * M + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨S,C,hS,H⟩ := recover T.T T.w hδ T.b
  refine ⟨S,hS,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C / (ε/2)))]
    with k hk f hf hg
  rw [Tri.mem_level]
  intro j
  refine (H k f hg (k*M) (by positivity) (h k f hf) j).mono ?_
  have hc := (div_le_iff₀ (half_pos hε)).mp hk
  linarith [congrArg ((k : ℝ) * ·) hsmall, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ.le]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
