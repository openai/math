module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Thermal

/-!
# Movement and bounds

Adapts RC.QPrice.Movement and HW.T prices API.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I K : Type} [Field K]

namespace OAI.NumberTheory.RankCircuits.QPrice

lemma nn_log_card (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

section Move

variable {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)

structure Bearing (a b : S) (d : ℝ) : Prop where
  nn : 0 ≤ d
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout S Y) (T) :
    |p.real ((Layout.atom a X).prod L) T - p.real ((Layout.atom b X).prod L) T| ≤
      d * Real.log (Nat.card X)

variable [Finite X]

lemma Bearing.one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) {d : ℝ} (hd : p.Bearing (f i) (g i) d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      d * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg hd.nn (nn_log_card _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact hd.move ..

lemma bearing_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i)
    (d : I → ℝ) (hd : ∀ i ∈ s, p.Bearing (f i) (g i) (d i)) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, d i * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · exact Bearing.one p L T f k i ko (ki.symm ▸ hd i (by simp))
    · exact ih k h' (fun j hj => by
        rw [← ko _ (ne_of_mem_of_not_mem hj hi)]
        exact hd j (Finset.mem_insert_of_mem hj))

lemma bearing_all (L : Layout I X) (T : X → K) (f g : I → S)
    (d : I → ℝ) (hd : ∀ i ∈ L.supp, p.Bearing (f i) (g i) (d i)) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, d i * Real.log (Nat.card (L.Leg i)) :=
  p.bearing_on L T f g _
    (fun _ hi hn => (hn (L.finite_supp.mem_toFinset.mpr hi)).elim)
    d (fun _ hi => hd _ (L.finite_supp.mem_toFinset.mp hi))

variable {p} in
lemma Bearing.dist {a b : S} {d : ℝ} (h : p.Bearing a b d) (c : S) :
    |p.dist a c - p.dist b c| ≤ d := by
  have g := h.move (Layout.atom c Bool) (wire Bool K)
  change |p.real (Layout.wire ..) _ - p.real (Layout.wire ..) _| ≤ _ at g
  simp [real, val_wire] at g
  rwa [← sub_mul, abs_mul, abs_of_pos (Real.log_pos one_lt_two),
    mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)] at g

end Move

variable {v : Flavor K} {t : ℕ+} (p : QPrice S v.av v.na (v.k / (t : ℝ)))

lemma flavor_singleton (a : S) : p.width {a} = (v.tariff t).c := by
  rw [v.c]
  cases v
  · exact width_singleton_na p _
  · exact width_singleton_na p _
  · exact width_singleton_arch p (by change ‖(2:ℂ)‖ = 2; norm_num) _

lemma flavor_atom [Finite X] (a : S) (T : X → v.L) :
    p.val (Layout.atom a X) T = (v.tariff t).mass T := by
  let := Fintype.ofFinite X
  simp_rw [val_atom, flavor_singleton, OAI.NumberTheory.HeckeWeil.T.Tariff.mass_eq, v.scalar]

lemma flavor_atom_real [Finite X] (a : S) (T : X → v.L) :
    p.real (Layout.atom a X) T = v.k / (t : ℝ) * v.mass T := by
  by_cases h : T = 0
  · simp [h, v.mass_zero]
  rw [real, flavor_atom, v.tariff_mass t h]
  rfl

lemma bearing_bound [Finite X] (a : S) (d : S → ℝ) (hd : ∀ x, p.Bearing x a (d x))
    (L : Layout S X) (T : X → v.L) :
    |p.real L T| ≤
      (∑ i ∈ L.finite_supp.toFinset, d i * Real.log (Nat.card (L.Leg i))) +
        |v.k / (t : ℝ) * v.mass T| := by
  have h := p.bearing_all L T id (fun _ => a) d (fun i _ => hd i)
  rw [Layout.map_id, Layout.map_const, flavor_atom_real] at h
  exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans
    ((abs_add_le ..).trans (add_le_add h le_rfl))

end OAI.NumberTheory.RankCircuits.QPrice

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {v : Flavor K} {t : ℕ+}

section Panel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {P : Primer D K}

lemma Panel.bearing (p : Panel P v t) {a b : D.S.Site} {d} (h : Scene.Step a b d) :
    p.price.Bearing a b d where
  nn := h.nonneg
  move L T := abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (p.move L T h.symm), sub_le_iff_le_add'.mpr (p.move L T h)⟩

lemma Panel.bounded [Finite X] (L : Layout D.S.Site X) (T : X → v.L) :
    Mean.Bounded (fun p : Panel P v t => p.price.real L T) := by
  have h (x : D.S.Site) : ∃ d, Scene.Step x 0 d := by
    obtain ⟨a,y,rfl⟩ := Scene.exists_site x
    exact ⟨_, a.site_zero ▸ Scene.Step.apt a y 0⟩
  choose d hd using h
  exact ⟨_, fun p => p.price.bearing_bound 0 d (fun x => p.bearing (hd x)) L T⟩

end Panel

variable [MetricSpace S] [Finite X]

namespace Quote

variable (q : Quote S v t)

lemma bearing (a b : S) : q.price.Bearing a b (dist a b) where
  nn := dist_nonneg
  move L T := abs_sub_le_iff.mpr
    ⟨by rw [dist_comm]; exact sub_le_iff_le_add'.mpr (q.move ..),
      sub_le_iff_le_add'.mpr (q.move ..)⟩

lemma move_all (L : Layout I X) (T : X → v.L) (f g : I → S) :
    |q.price.real (L.map f) T - q.price.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) :=
  q.price.bearing_all L T f g _ (fun _ _ => q.bearing ..)

lemma bounded [Zero S] (L : Layout S X) (T : X → v.L) :
    Mean.Bounded (fun q : Quote S v t => q.price.real L T) :=
  ⟨_, fun q => q.price.bearing_bound 0 _ (fun x => q.bearing x 0) L T⟩

lemma price_dist (a b : S) :
    q.price.dist a b ≤ dist a b + (v.tariff t).c := by
  classical
  have h := (abs_le.mp ((q.bearing a b).dist b)).2
  simpa [QPrice.dist_eq, QPrice.flavor_singleton] using sub_le_iff_le_add.mp h

lemma width_le (a : S) (s : Finset S) :
    q.price.width s ≤ (v.tariff t).c + ∑ x ∈ s, (dist a x + (v.tariff t).c) :=
  (q.price.width_le_star a s).trans (add_le_add (by simpa using q.price_dist a a)
    (Finset.sum_le_sum fun _ _ => q.price_dist ..))

variable {S' : Type} [MetricSpace S']

def pull (f : S' → S) (hf : Isometry f) : Quote S' v t where
  price := q.price.pull f
  move L T x y := by
    simp only [QPrice.pull_real, Layout.map_prod, Layout.map_atom]
    rw [← hf.dist_eq]
    exact q.move ..
  burst g h inj _ _ hU eq := q.burst g (fun i => (h i).map f) inj hU eq

lemma pull_real (f : S' → S) (hf : Isometry f) (L : Layout S' X) (T) :
    (q.pull f hf).price.real L T = q.price.real (L.map f) T := rfl

lemma move_val [Finite Y] (L : Layout S Y) (T : X × Y → v.L) (a b : S) :
    q.price.val ((Layout.atom b X).prod L) T ≤
      q.price.val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X)) := by
  by_cases h : T = 0
  · simp [h]
  rw [q.price.val_eq_real _ h, q.price.val_eq_real _ h, ← WithBot.coe_add,
    WithBot.coe_le_coe]
  exact q.move ..

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def toHW (q : Quote E v t)
    (h : ∀ s : Finset E, s.Nonempty → q.price.width s = OAI.NumberTheory.HeckeWeil.T.width s + (v.tariff t).c) :
    OAI.NumberTheory.HeckeWeil.T.Price E (v.tariff t) where
  val := q.price.val
  val_eq_bot := q.price.val_eq_bot
  val_tmul := q.price.val_tmul
  val_smul := by intros; rw [v.scalar]; exact q.price.val_smul ..
  val_mv hA T := by
    rw [← OAI.NumberTheory.HeckeWeil.T.Tariff.feeOp]
    exact v.local_fee t q.price hA T
  direct hs hL hT := by rw [q.price.direct hs hL hT, h _ hs]
  move _ _ _ _ := q.move_val ..

end Quote

lemma Law.bounded [SMul ℝ S] [Zero S] {σ₀ : Arch K} {H : Frost S ℂ}
    (l : Law σ₀ H v t) (L : Layout S X) (T : X → v.L) :
    Mean.Bounded (fun ω => (l.q ω).price.real L T) :=
  (Quote.bounded L T).comp l.q

end OAI.NumberTheory.BSD.RADCOM.TPM
