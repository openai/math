module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The rank criterion via thermal theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H2 P2 P2.Gauss _root_.CategoryTheory CategoryTheory Limits Preadditive SharedCat

variable {d : Type} {p : SVal d} {l : Set Law}
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

/-- Restrict a matrix on both sides. -/
def pack {a b : ℕ} (i : Fin a → (Y ⟶ X)) (π : Fin b → (X ⟶ Z))
    (M : Matrix (Fin b) (Fin a) ℤ) : Y ⟶ Z :=
  ∑ w : Fin a × Fin b, M w.2 w.1 • (i w.1 ≫ π w.2)

/-- Test a window law on factorizations. -/
def Temperate [Length C] (l : Set Law) (X : C) : Prop :=
  ∀ L ∈ l, 0 < L.a → 0 < L.b → L.k ∈ Set.Ico 0 1 →
  ∀ {Y Z} (i : Fin L.a → (Y ⟶ X)) (π : Fin L.b → (X ⟶ Z)),
    (∀ u, pack i π (L.M u) = 0) →
      (1 - L.k) * rk (pack i π L.W) ≤ L.c * len X

theorem Temperate.division [Length C] (h : Temperate l X) (g : Warm l) {n : ℕ} (hn : 0 < n) :
    IsIso (n • 𝟙 X) := by
  suffices Mono (n • 𝟙 X) from isIso_of_mono_of_len_le _ le_rfl
  apply mono_of_cancel_zero
  intro Y f hf
  simp at hf
  have hh := h _ (g.division n hn) (Nat.succ_pos _) (Nat.succ_pos _) ⟨le_rfl,zero_lt_one⟩
    (fun _ => f) (fun _ => 𝟙 _)
  dsimp [divisionLaw] at hh
  simp [pack, hf] at hh
  exact (rk_eq_zero _).mp (hh.antisymm (rk_nonneg _))

open _root_.Filter Filter Topology

theorem Experiment.rate_limit (hp : Scalar p) (E : Experiment d) {w : ℝ} (hw : 0 < w) :
    Tendsto (E.rate p w) atTop (𝓝 (E.budget p / E.price p)) := by
  have hw' := inv_pos.mpr hw
  have h : Tendsto (fun M => Real.exp (-M) * E.b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (E.b : ℝ)
  have k := (((((h.rpow_const (Or.inr hw'.le)).const_mul (E.m : ℝ)).const_add
    (E.budget p ^ w⁻¹)).rpow_const (Or.inr hw.le)).div_const (E.price p)).add h
  rwa [Real.zero_rpow hw'.ne',mul_zero,add_zero,add_zero,
    Real.rpow_inv_rpow (show 0 ≤ E.budget p from hp.nonneg ..) hw.ne'] at k

/-- Consequence of all the experiments, letting the ratio
approach the threshold. -/
theorem Temperate.bound [Length C] (h : Temperate l X) (hp : Scalar p) (hl : Heats p l)
    (E : Experiment d) (hs : E.s ≠ 0) (ht : E.t ≠ 0)
    (i : Fin E.a → (Y ⟶ X)) (π : Fin E.b → (X ⟶ Z)) (M : ∀ u, pack i π (E.D u) = 0) :
    E.price p * rk (pack i π E.W) ≤ E.budget p * len X := by
  have epos : 0 < E.price p := hp.pos _ (by simpa [funext_iff] using ht)
  classical
  let T := insert 0 (insert e E.F.finite_support.toFinset)
  have hf : E.F.On T := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (E.F.finite_support.mem_toFinset.mpr hx))
  obtain ⟨s,t⟩ := hl T (by simp [T]) (by simp [T])
  rw [← le_div_iff₀' epos, ← div_mul_eq_mul_div]
  apply ge_of_tendsto ((E.rate_limit hp (zero_lt_one.trans_le s)).mul_const _)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have k : 1-m⁻¹ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hm),
      sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le hm))⟩
  obtain ⟨⟨_,a,b⟩,_⟩ : ∃ x, E.s x ≠ 0 := by simpa [funext_iff] using hs
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr k.2)
  rw [← mul_assoc, mul_comm _ (E.rate ..)]
  exact h _ (t E hs ht hf m hm) a.pos b.pos k i π M

namespace TestChange

private theorem denom {I : Type} [Fintype I] (f : I → ℚ) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ g : I → ℤ, ∀ i, g i = c * f i := by
  classical
  let c := ∏ i, (f i).den
  refine ⟨↑c, by exact_mod_cast Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _, ?_⟩
  suffices ∀ i, ∃ z : ℤ, z = c * f i from Classical.skolem.mp this
  intro i
  obtain ⟨k,hk⟩ : (f i).den ∣ c := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨(f i).num * k, ?_⟩
  rw [hk]
  push_cast
  rw [(div_eq_iff (by exact_mod_cast Rat.den_ne_zero (f i))).mp (Rat.num_div_den (f i))]
  ring

private def reindex {P I J : Type} [Finite I] (F : Gauss.Format P J) (e : I ≃ J) :
    Gauss.Format P I where
  finite := ‹_›
  agrees x i j := F.agrees x (e i) (e j)
  equivalence x := (F.equivalence x).comap e
  sep h := e.injective (F.sep h)
  splice f hi := by
    obtain ⟨j,hj⟩ := F.splice (fun x => e (f x)) (hi.map e)
    exact ⟨e.symm j, by simpa using hj⟩
  finite_support := F.finite_support.subset fun _ h h' => h (fun _ _ => h' _ _)

/-- Renumber legs and clear denominators separately, then
take W the j-th cleared coefficient
and scale once more by cleared t_j. -/
private theorem integral (T : Gauss.Test d) (j : T.I) :
    ∃ E : Experiment d, ∃ a : Fin E.a ≃ T.n, ∃ b : Fin E.b ≃ T.m,
    ∃ m : Fin E.m ≃ T.I,
    (∀ {x i i'}, E.F.agrees x i i' ↔ T.F.agrees x (m i) (m i')) ∧
    ∃ f c : ℚ, f ≠ 0 ∧ c ≠ 0 ∧
      (∀ i, E.t i = f * T.t (m i)) ∧
      (∀ v u, E.W v u = c * T.s (j, a u, b v)) ∧
      (∀ i u v, E.s (i,u,v) = (f * T.t j * c) * T.s (m i, a u, b v)) := by
  obtain ⟨f,hf,t,ht⟩ := denom T.t
  obtain ⟨c,hc,s,hs⟩ := denom T.s
  let m := (Fintype.equivFin T.I).symm
  let a := (Fintype.equivFin T.n).symm
  let b := (Fintype.equivFin T.m).symm
  let E : Experiment d := {
    a := _, b := _, m := _, F := reindex T.F m
    D i := Matrix.of fun v u =>
      t j * s (m i,a u,b v) - t (m i) * s (j,a u,b v)
    W := Matrix.of fun v u => s (j,a u,b v)
    t := fun i => t (m i)
  }

  refine ⟨E,a,b,m,fun {_ _ _} => .rfl,f,c,hf,hc,fun _ => ht _,fun _ _ => hs _,fun i u v => ?_⟩
  simp [E,Experiment.s,ht,hs,mul_assoc]

private theorem val_eq {I J : Type} (hp : Scalar p)
    {F : Gauss.Format (Gauss.Point d) I} {G : Gauss.Format (Gauss.Point d) J}
    {s : I → ℚ} {t : J → ℚ}
    (e : I ≃ J) (h : ∀ {x i i'}, F.agrees x i i' ↔ G.agrees x (e i) (e i'))
    {c : ℚ} (hc : c ≠ 0) (ha : ∀ i, s i = c * t (e i)) :
    p F s = p G t := by
  have : Nonempty (Gauss.Point d) := ⟨0⟩
  rw [← hp.reindex t e h]
  apply le_antisymm
  · rw [funext ha]
    exact hp.scale_le _ (.const c)
  · simpa [ha,hc] using hp.scale_le (F := F) s (.const c⁻¹)

variable [Linear ℚ C]

private theorem pack_eq (T : Gauss.Test d) {g : Y ⟶ Z} {i : T.n → (Y ⟶ X)}
    {π : T.m → (X ⟶ Z)}
    (h : ∀ j, T.t j • g = ∑ z : T.n × T.m, T.s (j,z) • (i z.1 ≫ π z.2))
    {A B} (a : Fin A ≃ T.n) (b : Fin B ≃ T.m) (c r : ℚ) (j : T.I)
    (M : Matrix (Fin B) (Fin A) ℤ)
    (e : ∀ v u, M v u = c * T.s (j,a u,b v)) :
    pack (fun u => i (a u)) (fun v => r • π (b v)) M =
      (r * c * T.t j) • g := by
  rw [mul_smul _ (T.t j), h, Finset.smul_sum]
  apply Fintype.sum_equiv (a.prodCongr b)
  intro z
  rw [← Int.cast_smul_eq_zsmul ℚ, e, Linear.comp_smul, smul_smul, smul_smul,
    mul_comm (_ * _) r, ← mul_assoc]
  rfl

end TestChange

open TestChange

theorem Temperate.safe [Length C] [Linear ℚ C] (h : Temperate l X)
    (hp : Scalar p) (hl : Heats p l) : Safe p X := by
  intro T Y Z g hg
  obtain ⟨i,π,k⟩ := hg
  have hpos : 0 ≤ T.budget p * len X := mul_nonneg (hp.nonneg ..) (len_nonneg _)
  by_cases ht : T.t = 0
  · rw [Gauss.Test.price, ht,hp.zero, zero_mul]
    exact hpos
  obtain ⟨j,hj⟩ : ∃ j, T.t j ≠ 0 := by simpa [funext_iff] using ht
  by_cases hs : T.s = 0
  · have : g = 0 := by simpa [hs,hj] using k j
    rw [this, rk_zero, mul_zero]
    exact hpos
  obtain ⟨E,a,b,m,em,f,c,hf,hc,et,ew,es⟩ := integral T j
  have hcost : E.price p = T.price p := val_eq hp m em hf et
  have hbud : E.budget p = T.budget p := by
    refine val_eq hp (m.prodCongr (a.prodCongr b)) ?_
      (mul_ne_zero (mul_ne_zero hf hj) hc) (fun ⟨_,_,_⟩ => es ..)
    simp [ends,em]
  have ht' : E.t ≠ 0 := by
    intro h0
    simpa [h0,hf,hj] using et (m.symm j)
  have hs' : E.s ≠ 0 := by
    intro h0
    apply hs
    refine funext fun ⟨i',u,v⟩ => ?_
    simpa [h0,hf,hj,hc] using (es (m.symm i') (a.symm u) (b.symm v)).symm
  let r := (c * T.t j)⁻¹
  let i' := i ∘ a
  let π' v := r • π (b v)
  have w : pack i' π' E.W = g := by
    refine (pack_eq T k a b c r j E.W ew).trans ?_
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hj), one_smul]
  rw [← hcost, ← hbud, ← w]
  refine h.bound hp hl E hs' ht' i' π' fun n => ?_
  let S := Matrix.of fun v u => E.s (n,u,v)
  apply add_left_inj (E.t n • pack i' π' E.W) |>.mp
  calc
    pack i' π' (E.D n) + E.t n • pack i' π' E.W = pack i' π' S := by
      simp [pack,S,Experiment.s,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
    _ = (r * (f * T.t j * c) * T.t (m n)) • g :=
      pack_eq T k a b _ _ _ _ (fun v u => es n u v)
    _ = _ := by
      rw [w, zero_add, ← Int.cast_smul_eq_zsmul ℚ,et]
      congr 1
      unfold r
      field_simp

/-- Recover the factorization test from a cut law. -/
theorem Temperate.of_cuts [Length C]
    (h : ∀ L ∈ l, 0 < L.a → 0 < L.b → L.k ∈ Set.Ico 0 1 →
      ∃ A B, ∃ p : Copies X L.a A, ∃ q : Copies X L.b B,
        ∀ (u : Subobject A) (v : Subobject B),
          (∀ i, u.push (p.mat q (L.M i)) ≤ v) →
          (1 - L.k) * dirDist (u.push (p.mat q L.W)) v ≤ L.c * len X) :
    Temperate l X := by
  intro L hl ha hb hk Y Z i π e
  obtain ⟨A,B,p,q,t⟩ := h L hl ha hb hk
  let f := ∑ r, i r ≫ p.ι r
  let g := ∑ s, q.π s ≫ π s
  have he (M) : pack i π M = (f ≫ p.mat q M) ≫ g := by
    simp only [f, sum_comp]
    simp [pack,g, comp_sum, Fintype.sum_prod_type]
  rw [he, rk_comp_eq_dirDist, Subobject.image_comp]
  exact t _ _ <| fun j => by rw [← Subobject.image_comp,
    Subobject.image_le_kernel_iff, ← he, e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
