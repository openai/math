module

public import OAI.NumberTheory.BSD.C04.Diagonal.HighPlace
public import OAI.NumberTheory.BSD.C03.Lit.Defs
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.ShaFiniteness.Green.Height
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# High paths and local totals

* A `March` is a path `P+nV`, used with `High.U`.
* `Climate` fixes a finite Galois field and a cofinite set of good
  primes where we will be able to use local results on field labels.
  Its sites are places (`Spot`), not embeddings. `total` sums
  weighted contacts over them. We give convergence on all the sites
  at once (subtract finitely many exceptional primes from height).
* Choices of paths, fields and primes for the three uses of
  contacts: slope comparison (`companion`); the diagonal argument
  first on high paths (`separated`), then at fixed labels (`interpolate`).
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Diagonal

public structure Climate (E : Geo) where
  F : Amb
  [nf : NumberField F]
  [gal : IsGalois ℚ F]
  ok : Nat.Primes → Prop
  cofinite : ∀ᶠ p in cofinite, ok p
  good {p} : ok p → E.Good p

variable {E : Geo}

namespace Climate

@[expose] public section

attribute [instance] Climate.nf Climate.gal

variable (C : Climate E)

abbrev Holds (P : Algebraic E) : Prop := (P : Pt) ∈ Defined E C.F

abbrev Pr := {p // C.ok p}

abbrev Site := (p : C.Pr) × Spot C.F (some p.1)

namespace Site

variable {C} (v : C.Site)

def L (P Q : Algebraic E) : ℝ := contact E v.2.world P Q

lemma finite : ∃ e : ℂ ≃+* Cp v.1.1, v.2.world = World.fin e := by
  have h := v.2.base_world
  generalize v.2.world = w at h ⊢
  cases w with
  | inf => cases h
  | fin e => cases Option.some.inj h; exact ⟨e,rfl⟩

lemma good : E.Good v.1.1 := C.good v.1.2

lemma nonneg (P Q) : 0 ≤ v.L P Q := by
  obtain ⟨e, he⟩ := v.finite
  rw [L,he]; exact contact_nonneg _ v.good ..

lemma L_comm (P Q) : v.L P Q = v.L Q P := contact_comm ..

end Site

def total (P Q : Algebraic E) : ℝ :=
  ∑' v : C.Site, v.2.weight * v.L P Q

lemma total_sub (P Q : Algebraic E) : C.total P Q = C.total (P-Q) 0 := by
  unfold total Site.L contact
  simp

end

variable {C : Climate E} {P Q : Algebraic E}

private def lump (C : Climate E) (P Q : Algebraic E) (p : Option Nat.Primes) : ℝ :=
  ∑ v : Spot C.F p, v.weight * contact E v.world P Q

private lemma hasSum_height (hp : C.Holds P) (hq : C.Holds Q) :
    HasSum (C.lump P Q) (height E (P-Q)) := by
  let f w := contact E w P Q
  have h : Lit.OnField C.F f := fun _ _ e =>
    contact_congr (fun _ hx => e ⟨_, hx⟩) hp hq
  rw [← contact_asum]
  exact h.hasSum (WFinite.log_green ((Algebraic E).sub_mem P.2 Q.2)).neg

private def key (C : Climate E) (p : C.Pr) : Option Nat.Primes := some p.1

private lemma key_inj : Function.Injective C.key :=
  fun _ _ h => Subtype.ext (Option.some.inj h)

public lemma summable (hp : C.Holds P) (hq : C.Holds Q) :
    Summable (fun v : C.Site => v.2.weight * v.L P Q) := by
  rw [summable_sigma_of_nonneg (fun v : C.Site => mul_nonneg v.2.weight_pos.le (v.nonneg P Q))]
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  exact (hasSum_height hp hq).summable.comp_injective key_inj

public lemma hasSum (hp : C.Holds P) (hq : C.Holds Q) :
    HasSum (fun v : C.Site => v.2.weight * v.L P Q) (C.total P Q) :=
  (summable hp hq).hasSum

private def Bad (C : Climate E) := (Set.range C.key)ᶜ

private lemma bad_fin : C.Bad.Finite := by
  apply (((eventually_cofinite.mp C.cofinite).image some).insert none).subset
  rintro (_|p) h
  · exact Set.mem_insert ..
  · exact Set.mem_insert_of_mem _ ⟨p, fun hp => h ⟨⟨p,hp⟩, rfl⟩, rfl⟩

private lemma total_eq (hp : C.Holds P) (hq : C.Holds Q) :
    C.total P Q = height E (P-Q) - ∑' p : C.Bad, C.lump P Q p := by
  have h := hasSum_height hp hq
  rw [← h.tsum_eq, ← h.summable.tsum_subtype_add_tsum_subtype_compl (Set.range C.key),
    Bad, add_sub_cancel_right]
  rw [total, (summable hp hq).tsum_sigma]
  simp only [tsum_fintype]
  exact (Equiv.ofInjective C.key key_inj).tsum_eq (fun p => C.lump P Q p)

end Climate

public structure March (E : Geo) where
  P : Algebraic E
  V : Algebraic E
  pos : 0 < height E V

namespace March

variable (m : March E)

@[expose] public section

def pt (n : ℕ) := m.P + n • m.V

def H := height E m.V

theorem H_pos : 0 < m.H := m.pos

theorem holds {C : Climate E} (hp : C.Holds m.P) (hv : C.Holds m.V) :
    ∀ n, C.Holds (m.pt n) :=
  fun n => add_mem hp (nsmul_mem hv n)

theorem high :
    Tendsto (fun n : ℕ => height E (m.pt n) / (n:ℝ)^2) High.U (𝓝 m.H) :=
  High.height_limit m.P.2 m.V.2

theorem eventually_ne (Q : Algebraic E) :
    ∀ᶠ n : ℕ in High.U, m.pt n ≠ Q := by
  filter_upwards [High.eventually_ne (m.P-Q).2 m.V.2 m.pos] with n hn
  exact fun he => hn (by rw [← he]; simp [pt])

end

variable {C : Climate E}

public theorem tendsto_total_zero (h : ∀ n, C.Holds (m.pt n)) :
    Tendsto (fun n : ℕ => C.total (m.pt n) 0 / (n:ℝ)^2) High.U (𝓝 m.H) := by
  let : Fintype C.Bad := Climate.bad_fin.fintype
  have hzero : C.Holds 0 := (Defined E C.F).zero_mem
  simp_rw [Climate.total_eq (h _) hzero, sub_div, ZeroMemClass.coe_zero, sub_zero,
    tsum_fintype, Climate.lump, Finset.sum_div, mul_div_assoc]
  have hlocal (p : C.Bad) (v : Spot C.F p) :
      Tendsto (fun n : ℕ => v.weight * (contact E v.world (m.pt n) 0 / (n:ℝ)^2))
        High.U (𝓝 0) := by
    simpa only [mul_zero, contact, sub_zero] using!
      (High.green_limit m.P m.V.2 m.pos v.world).const_mul v.weight
  simpa only [Finset.sum_const_zero, sub_zero] using!
    m.high.sub (tendsto_finsetSum Finset.univ fun p _ =>
      tendsto_finsetSum Finset.univ fun v _ => hlocal p v)

public theorem against {Q : Algebraic E} (h : ∀ n, C.Holds (m.pt n)) (hq : C.Holds Q) :
    Tendsto (fun n : ℕ => C.total (m.pt n) Q / (n:ℝ)^2) High.U (𝓝 m.H) := by
  let l : March E := ⟨m.P-Q,m.V,m.pos⟩
  have he (n) : m.pt n - Q = l.pt n := by simp [pt, l, sub_eq_add_neg, add_right_comm]
  simp_rw [C.total_sub (m.pt _) Q, he]
  exact l.tendsto_total_zero fun n => he n ▸ sub_mem (h n) hq

end March

/-- Eventual condition on sites, after choosing any field. -/
public abbrev Weather :=
  (F : Amb) → [NumberField F] → [IsGalois ℚ F] →
    (p : Nat.Primes) → Spot F (some p) → Prop

@[expose] public def Usually (W : Weather) : Prop :=
  ∀ (F : Amb) [NumberField F] [IsGalois ℚ F], ∀ᶠ p in cofinite, ∀ v, W F p v

public theorem Usually.and {W W' : Weather} (h : Usually W) (h' : Usually W') :
    Usually (fun F _ _ p v => W F p v ∧ W' F p v) := by
  intro F _ _
  filter_upwards [h F, h' F] with p hp hp' v
  exact ⟨hp v, hp' v⟩

public abbrev Climate.Ensures (C : Climate E) (W : Weather) : Prop :=
  ∀ v : C.Site, W C.F v.1.1 v.2

private theorem defined (S : Finset (Algebraic E)) :
    ∃ K : Amb, NumberField K ∧ ∀ P ∈ S, (P:Pt) ∈ Defined E K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | @insert P S _ ih =>
    obtain ⟨K, _, hk⟩ := ih
    obtain ⟨L, _, hl⟩ := exists_defined P.2
    refine ⟨K ⊔ L, inferInstance, fun Q hQ => ?_⟩
    rcases Finset.mem_insert.mp hQ with rfl | h
    · exact Defined.mono le_sup_right hl
    · exact Defined.mono le_sup_left (hk _ h)

public theorem Usually.climate {W : Weather} (h : Usually W) (S : Finset (Algebraic E)) :
    ∃ C : Climate E, C.Ensures W ∧ ∀ P ∈ S, C.Holds P := by
  obtain ⟨K, _, hk⟩ := defined S
  let F := hull K
  let C : Climate E := {
    F := F
    ok := fun p => E.Good p ∧ ∀ v, W F p v
    cofinite := (cofinite_good E).and (h F)
    good := And.left
  }
  exact ⟨C, fun v => v.1.2.2 _, fun P hp =>
    Defined.mono (le_hull K) (hk _ hp)⟩

public theorem March.climate (m : March E) :
    ∃ C : Climate E, ∀ n, C.Holds (m.pt n) := by
  classical
  have h : Usually (fun _ _ _ _ _ => True) := fun _ _ _ => Eventually.of_forall fun _ _ => trivial
  obtain ⟨C, _, H⟩ := h.climate {m.P,m.V}
  exact ⟨C, m.holds (H _ (by simp)) (H _ (by simp))⟩

public theorem March.exists_base (P : Algebraic E) : ∃ m : March E, m.P = P := by
  obtain ⟨V,hv,h⟩ := High.exists_positive E
  exact ⟨⟨P,⟨V,hv⟩,h⟩,rfl⟩

public theorem alg_infinite (E : Geo) : Infinite (Algebraic E) := by
  obtain ⟨m, _⟩ := March.exists_base (E:=E) 0
  refine ⟨fun h => ?_⟩
  obtain ⟨n, hn⟩ := (eventually_all.mpr m.eventually_ne).exists
  exact hn _ rfl

/-- Fixed distinct anchors: no label meets two. -/
public theorem March.separated (m : March E) {W : Weather}
    (h : Usually W) (S : Finset (Algebraic E)) :
    ∃ C : Climate E, C.Ensures W ∧ (∀ n, C.Holds (m.pt n)) ∧
      (∀ P ∈ S, C.Holds P) ∧
      ∀ (v : C.Site) X, {P : Algebraic E | P ∈ S ∧ 0 < v.L X P}.Subsingleton := by
  classical
  let T : Weather := fun _ _ _ p _ =>
    ∀ e : ℂ ≃+* Cp p, ∀ X, {P : Algebraic E | P ∈ S ∧ 0 < contact E (.fin e) X P}.Subsingleton
  have ht : Usually T := by
    intro F _ _
    have hs : ∀ P ∈ S.image Subtype.val, P ∈ Algebraic E := by
      intro P hP; obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hP; exact P.2
    filter_upwards [High.cofinite_separated _ hs] with p hp
    rintro _ e X P ⟨hp',pos⟩ Q ⟨hq',pos'⟩
    by_contra hn
    exact pos'.ne' (hp e X P (Finset.mem_image_of_mem _ hp') pos Q
      (Finset.mem_image_of_mem _ hq') (Subtype.val_injective.ne (Ne.symm hn)))
  obtain ⟨C,H,K⟩ := (h.and ht).climate (insert m.P (insert m.V S))
  refine ⟨C, fun v => (H v).1, m.holds (K _ (by simp)) (K _ (by simp)),
    fun P hp => K _ (by simp [hp]), fun v X => ?_⟩
  obtain ⟨e, he⟩ := v.finite
  unfold Climate.Site.L
  rw [he]
  exact (H v).2 e X

namespace March

variable (m : March E)

private theorem sep_aux {C : Climate E} (v : C.Site) {X Y : Algebraic E} {a d : ℕ}
    (h : a • (X-m.P) + d • (Y-m.P) = m.V)
    (hv : ∀ e : ℂ ≃+* Cp v.1.1, contact E (.fin e) m.V 0 = 0) :
    v.L X m.P = 0 ∨ v.L Y m.P = 0 := by
  obtain ⟨e,he⟩ := v.finite
  have u (Z : Algebraic E) (hz : v.L Z m.P ≠ 0) : E.rho (World.fin e) (Z - (m.P:Pt)) < 1 := by
    have g := lt_of_le_of_ne (v.nonneg _ _) (Ne.symm hz)
    rw [Climate.Site.L, he] at g
    exact (contact_pos_iff _ v.good (fun h => g.ne' (contact_eq_zero_of_eq _ _ h))).mp g
  by_contra! hn
  have ne : (m.V:Pt) ≠ 0 := fun g => m.pos.ne' (by rw [g,height_zero])
  have hg : E.rho (.fin e) ((m.V:Pt)-0) < 1 := by
    rw [sub_zero, ← h]
    change E.rho _ (a • (X-(m.P:Pt)) + d • (Y-(m.P:Pt))) < 1
    exact (E.rho_ultra _ _ _).trans_lt (max_lt
      ((E.rho_nsmul_le _ _ _).trans_lt (u _ hn.1))
      ((E.rho_nsmul_le _ _ _).trans_lt (u _ hn.2)))
  exact ((contact_pos_iff _ v.good ne).mpr hg).ne' (hv e)

/-- Companion for slope comparison. The third (fixed) label is `m.P`.
Choose R with `d • R = V` and companion
`P+n*(-a • R)+R` so simultaneous contact with the third is
impossible off a fixed finite set. -/
public theorem companion {W : Weather} (h : Usually W) {r : ℚ} (hr : 0 < r) :
    ∃ (q : March E) (C : Climate E), C.Ensures W ∧ C.Holds m.P ∧
      (∀ n, C.Holds (m.pt n)) ∧ (∀ n, C.Holds (q.pt n)) ∧
      q.H = (r : ℝ)^2*m.H ∧
      (∀ᶠ n in High.U, m.pt n ≠ q.pt n) ∧
      (∀ (v : C.Site) (n : ℕ), v.L (m.pt n) m.P = 0 ∨ v.L (q.pt n) m.P = 0) ∧
      Tendsto (fun n => C.total (m.pt n) (q.pt n) / (n:ℝ)^2)
        High.U (𝓝 ((1+(r : ℝ))^2*m.H)) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨a, d, hd, e⟩ : ∃ a d : ℕ, 0 < d ∧ (r : ℝ)*d = a := by
    refine ⟨r.num.toNat, r.den, r.den_pos, ?_⟩
    have e : r * r.den = r.num.toNat := by
      rw [Rat.mul_den_eq_num]
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hr).le).symm
    exact_mod_cast e
  obtain ⟨R,hR⟩ : ∃ R : Algebraic E, d • R = m.V := by
    have : NeZero d := ⟨hd.ne'⟩
    have e := DivisibleBy.div_cancel (m.V:Pt) hd.ne'
    refine ⟨⟨DivisibleBy.div (m.V:Pt) d, ?_⟩, Subtype.ext e⟩
    rw [← nsmul_mem_algebraic d, e]
    exact m.V.2
  have eq1 : height E ((-(a • R) : Algebraic E) : Pt) = (r:ℝ)^2*m.H := by
    change height E (-(a • (R:Pt))) = _ * height E m.V
    rw [height_neg, height_nsmul _ R.2, ← e, ← hR]
    change _ = _ * height E (d • (R:Pt))
    rw [height_nsmul _ R.2, mul_pow, mul_assoc]
  have eq2 : height E (((d+a) • R : Algebraic E) : Pt) = (1+(r:ℝ))^2*m.H := by
    change height E ((d+a) • (R:Pt)) = _ * height E m.V
    rw [height_nsmul _ R.2, Nat.cast_add, ← e, ← one_add_mul, ← hR]
    change _ = _ * height E (d • (R:Pt))
    rw [height_nsmul _ R.2, mul_pow, mul_assoc]
  have hm := m.H_pos
  let q : March E := ⟨m.P+R, -(a • R), by rw [eq1]; positivity⟩
  let diff : March E := ⟨-R, (d+a) • R, by rw [eq2]; positivity⟩
  have ed (n) : m.pt n - q.pt n = diff.pt n := by
    simp only [pt, q, diff, add_smul, hR, smul_neg, smul_add]
    abel
  have rel (n) : a • (m.pt n - m.P) + d • (q.pt n - m.P) = m.V := by
    have e : q.pt n - m.P = R - n • (a • R) := by
      simp only [pt,q,smul_neg]
      abel
    rw [e, pt, add_sub_cancel_left, smul_sub, ← hR,
      smul_comm d n, smul_comm d a, smul_comm n a]
    abel
  classical
  have sep : Usually (fun _ _ _ p _ => ∀ e : ℂ ≃+* Cp p, contact E (.fin e) m.V 0 = 0) :=
    fun _ _ _ => (High.cofinite_contact m.V.2 (zero_mem _)).mono fun _ h _ => h
  obtain ⟨C,K,G⟩ := (h.and sep).climate {m.P,m.V,q.P,q.V}
  have hp := G m.P (by simp)
  have hp' := m.holds hp (G _ (by simp))
  have hq' := q.holds (G _ (by simp)) (G _ (by simp))
  refine ⟨q,C,fun v => (K v).1,hp,hp',hq',eq1,
    (diff.eventually_ne 0).mono (fun n hn => sub_ne_zero.mp (ed n ▸ hn)),
    fun v n => sep_aux m v (rel n) (K v).2, ?_⟩
  simp_rw [C.total_sub (m.pt _) (q.pt _), ed]
  rw [← eq2]
  exact diff.tendsto_total_zero fun n => ed n ▸ sub_mem (hp' n) (hq' n)

private theorem pair_aux {C : Climate E} (v : C.Site) {P Q X Y : Algebraic E}
    (h : 0 < v.L P Q) {i : ℕ} (hi : 0 < i) (hi' : i < v.1.1.val)
    (e : X - Y = i • (P-Q)) :
    v.L X Y = v.L P Q := by
  obtain ⟨j,hj⟩ := v.finite
  unfold Climate.Site.L at *
  rw [hj] at h ⊢
  have ne : (P:Pt) ≠ Q := fun e => h.ne' (contact_eq_zero_of_eq _ _ e)
  have eq : (X:Pt) - Y = i • (P-(Q:Pt)) := congrArg Subtype.val e
  have hr := E.rho_unit _ ((contact_pos_iff _ v.good ne).mp h)
    ((World.v_nat_unit j i).mpr (Nat.not_dvd_of_pos_of_lt hi hi'))
  rw [← eq] at hr
  have ne' : (X:Pt) ≠ Y := by
    intro he
    rw [he,sub_self,Model.rho_zero] at hr
    exact (E.rho_pos _ (sub_ne_zero.mpr ne)).ne hr
  rw [contact_rho _ v.good ne, contact_rho _ v.good ne', hr]

/-- Paths for interpolation at a fixed label (the base). At all contacts
with the base, the points on these paths and the base have equal mutual
contact. -/
public theorem interpolate {W : Weather} (h : Usually W) (k : ℕ) :
    ∃ (q : Fin k → March E) (C : Climate E), C.Ensures W ∧ C.Holds m.P ∧
      (∀ n, C.Holds (m.pt n)) ∧ (∀ i n, C.Holds ((q i).pt n)) ∧
      ∀ (v : C.Site) (n : ℕ) (_ : 0 < v.L (m.pt n) m.P),
        (∀ i, v.L m.P ((q i).pt n) = v.L (m.pt n) m.P) ∧
        Pairwise (fun i j => v.L ((q i).pt n) ((q j).pt n) = v.L (m.pt n) m.P) := by
  let q (i : Fin k) : March E :=
    ⟨m.P, (i.val+1) • m.V, by
      change 0 < height E ((i.val+1) • (m.V:Pt))
      rw [height_nsmul _ m.V.2]
      exact mul_pos (by positivity) m.pos⟩
  have gt : Usually (fun _ _ _ p _ => k < p.val) := by
    have := Nat.Primes.coe_nat_injective.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    exact fun _ _ _ => (this.eventually (eventually_gt_atTop k)).mono fun _ h _ => h
  classical
  obtain ⟨C,K,G⟩ := (h.and gt).climate {m.P,m.V}
  have hp := G m.P (by simp)
  have hv := G m.V (by simp)
  refine ⟨q,C,fun v => (K v).1,hp,m.holds hp hv,
    fun i => (q i).holds hp (nsmul_mem hv _), fun v n h => ?_⟩
  have e (i : Fin k) : (q i).pt n - m.P = (i.val+1) • (m.pt n - m.P) := by
    simp only [pt,q,add_sub_cancel_left]
    exact smul_comm ..
  have g := (K v).2
  refine ⟨fun i => (v.L_comm ..).trans (pair_aux v h (Nat.succ_pos _) (by omega) (e i)), ?_⟩
  have pair (i j : Fin k) (hij : j < i) :
      v.L ((q i).pt n) ((q j).pt n) = v.L (m.pt n) m.P := by
    apply pair_aux v h (i := (i.val+1) - (j.val+1)) (by omega) (by omega)
    rw [sub_nsmul _ (by omega), ← e, ← e]
    abel
  intro i j hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (v.L_comm ..).trans (pair j i hij)
  · exact pair i j hji

end March
end OAI.NumberTheory.BSD.Diagonal
