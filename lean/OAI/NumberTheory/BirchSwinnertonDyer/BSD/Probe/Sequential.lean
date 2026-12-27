module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
public import Mathlib.Analysis.SpecificLimits.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe

universe u v

variable {P : Probe.{u}} {U V : P.C}

theorem cost_loc {p : {V : P.C} → (V ⟶ U) → Prop} :
    cost (fun f => Loc (fun g => p (g ≫ f))) ≥ cost p := by
  apply le_cost
  intro V f hf
  simpa only [hf.cost_zero,add_zero] using cost_le_restrict p f

theorem cost_loc_eq (p : {V : P.C} → (V ⟶ U) → Prop)
    (res : ∀ {V W} (f : V ⟶ U) (g : W ⟶ V), p f → p (g ≫ f)) :
    cost (fun f => Loc (fun g => p (g ≫ f))) = cost p :=
  le_antisymm (cost_mono fun _ h => Loc.pure (fun g => res _ g h)) cost_loc

variable [P.Saturated]


theorem Saturated.cone_tsum {X : ℕ → P.C} (f : ∀ n, X (n+1) ⟶ X n)
    (c : ℕ → ℝ≥0∞) (hf : ∀ n, P.loss (f n) ≤ c n) :
    ∃ (T : P.C) (p : ∀ n, T ⟶ X n),
      (∀ n, p (n+1) ≫ f n = p n) ∧ P.loss (p 0) ≤ ∑' n, c n := by
  let g : ∀ n, X n ⟶ X 0 := Nat.rec (𝟙 _) (fun n g => f n ≫ g)
  have b (n) : P.loss (g n) ≤ ∑ i ∈ Finset.range n, c i := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_comm _ (c n)]
      exact (P.loss_comp ..).trans (add_le_add (hf n) ih)
  obtain ⟨T,p,hp,e⟩ := Saturated.cone f g (fun _ => rfl)
    (fun n => (b n).trans (ENNReal.sum_le_tsum _))
  exact ⟨T,p,hp,by simpa [g] using e⟩

/-- Successive extension, in a form allowing general persistent relations
on a family of presheaves of states.

If every good state can be extended along relation `R` after paying the cost `c n`,
then the cost of obtaining a whole sequence of good states connected by `R` is
bounded by `∑' n, c n`. -/
theorem cost_seq
    (S : ℕ → P.Pre)
    (G : ∀ n, {V : P.C} → S n V → Prop)
    (R : ∀ n, {V : P.C} → S n V → S (n+1) V → Prop)

    (c : ℕ → ℝ≥0∞)
    (x : S 0 U)
    (resG : ∀ n {V W} (f : W ⟶ V) {x : S n V},
      G n x → G n ((S n).res f x))
    (resR : ∀ n {V W} (f : W ⟶ V) {x y},
      R n x y → R n ((S n).res f x) ((S (n+1)).res f y))
    (step : ∀ n {V} (x : S n V), G n x →
      cost (fun f => ∃ y, G (n+1) y ∧ R n ((S n).res f x) y) ≤ c n)
    (hx : G 0 x) :
    cost (fun {V} (f : V ⟶ U) => ∃ z : ∀ n, S n V,
      z 0 = (S 0).res f x ∧ (∀ n, G n (z n)) ∧ (∀ n, R n (z n) (z (n+1)))) ≤
        ∑' n, c n := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨d,hd,hd'⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr hε).ne' ℕ
  let A (n) := Σ V : P.C, {x : S n V // G n x}
  have (n) (a : A n) : ∃ (b : A (n+1)) (f : b.1 ⟶ a.1),
      P.loss f ≤ c n + d n ∧ R n ((S n).res f a.2) b.2 := by
    have e : c n < c n + d n :=
      ENNReal.lt_add_right ((ENNReal.le_tsum n).trans_lt hfin).ne (hd n).ne'

    obtain ⟨V,f,⟨y,hy,hR⟩,hf⟩ := get_of_cost_lt ((step n a.2.val a.2.property).trans_lt e)
    exact ⟨⟨V,y,hy⟩,f,hf.le,hR⟩
  choose next map hm hr using this
  let a : ∀ n, A n := Nat.rec ⟨U,x,hx⟩ next
  let f : ∀ n, (a (n+1)).1 ⟶ (a n).1 := fun n => map n (a n)
  obtain ⟨T,p,hp,e⟩ := Saturated.cone_tsum (P := P) (X := fun n => (a n).1) f (fun n => c n + d n)
    (fun n => hm n (a n))
  rw [ENNReal.tsum_add] at e
  refine (cost_le (p 0) ?_).trans (e.trans (add_le_add le_rfl hd'.le))
  refine ⟨fun n => (S n).res (p n) (a n).2, rfl, fun n => resG _ _ (a n).2.property, ?_⟩
  intro n
  beta_reduce
  rw [← hp n, (S n).res_comp]
  exact resR _ _ (hr n (a n))

/-- Successively impose conditions on an arrow. -/
theorem cost_all_nat
    (p : ℕ → {V : P.C} → (V ⟶ U) → Prop)
    (c : ℕ → ℝ≥0∞)
    (res : ∀ n {V W} (f : V ⟶ U) (g : W ⟶ V), p n f → p n (g ≫ f))
    (step : ∀ n {V} (f : V ⟶ U), cost (fun g => p n (g ≫ f)) ≤ c n) :
    cost (fun f => ∀ n, p n f) ≤ ∑' n, c n := by
  let S : P.Pre := {
    val := fun V => V ⟶ U
    res := (· ≫ ·)
    res_id := by simp
    res_comp := by simp
  }
  let R (n : ℕ) {V : P.C} (f g : V ⟶ U) := g = f ∧ p n f
  refine (cost_mono ?_).trans (cost_seq (fun _ => S) (fun _ _ _ => True)
    R c (𝟙 U) (fun _ _ _ _ _ _ => trivial) ?_ ?_ trivial)
  · rintro V f ⟨z,hz,_,h⟩ n
    have e : z n = f := by
      induction n with
      | zero => simpa [S] using hz
      | succ n ih => exact (h n).1.trans ih
    exact e ▸ (h n).2
  · rintro n V W a f g ⟨rfl,h⟩
    exact ⟨rfl,res _ _ _ h⟩
  · intro n V f _
    exact (cost_mono (fun g hg => ⟨_,trivial,rfl,hg⟩)).trans (step n f)

theorem cost_all {ι : Type*} [Countable ι]
    (p : ι → {V : P.C} → (V ⟶ U) → Prop)
    (c : ι → ℝ≥0∞)
    (res : ∀ i {V W} (f : V ⟶ U) (g : W ⟶ V), p i f → p i (g ≫ f))
    (step : ∀ i {V} (f : V ⟶ U), cost (fun g => p i (g ≫ f)) ≤ c i) :
    cost (fun f => ∀ i, p i f) ≤ ∑' i, c i := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let d := Function.extend e c (fun _ => 0)
  have E : (∑' n, d n) = ∑' i, c i := by
    rw [← he.tsum_eq]
    · simp [d,he.extend_apply]
    · intro n hn
      by_contra h
      exact hn (Function.extend_apply' _ _ n h)
  rw [← E]
  refine (cost_mono ?_).trans (cost_all_nat (fun n {_} f => ∀ i, e i = n → p i f) d ?_ ?_)
  · exact fun _ h i => h _ i rfl
  · exact fun _ _ _ f g h i hi => res i f g (h i hi)
  · intro n V f
    by_cases h : ∃ i, e i = n
    · obtain ⟨i,rfl⟩ := h
      simpa [d,he.extend_apply,he.eq_iff] using step i f
    · exact (cost_le (𝟙 _) (fun i hi => (h ⟨i,hi⟩).elim)).trans (by simp)


instance (priority := low) {ι : Type*} [Countable ι] : LocChoice P ι where
  all {U} p hp := by
    constructor
    · exact fun f hf i => (hp i).silent f hf
    · intro V f
      have e := cost_all (fun i {_} g => Persistent (p i) (g ≫ f)) (fun _ => 0)
        (fun i _ _ g k hg {_} a => by simpa using hg.res k a)
        (fun i _ g => by simpa using ((hp i).zero (g ≫ f)).le)
      rw [tsum_zero] at e
      apply nonpos_iff_eq_zero.mp
      exact (cost_mono (fun {_} _ h {_} g i => (h i) g)).trans e

variable {X : P.RAb}

theorem h_iInf_le {ι : Type*} [Countable ι] (A : X.Part) (B : ι → X.Part) :
    h A (⨅ i, B i) ≤ ∑' i, h A (B i) := by
  apply h_le
  intro U x hx
  simp only [RAb.Part.cost,RAb.Part.iInf_apply]
  exact cost_all _ _
    (fun i _ _ f g h => by simpa using (B i).res g h)
    (fun i _ f => by simpa [RAb.Part.cost] using cost_le_h (B i) (A.res f hx))

theorem cost_seq_part
    {X : ℕ → P.RAb} (A : ∀ n, (X n).Part)
    (f : ∀ n, X (n+1) ⟶ X n)
    {x : X 0 U} (hx : A 0 x) :
    cost (fun {V} (g : V ⟶ U) => ∃ z : ∀ n, X n V,
      z 0 = (X 0).res g x ∧ (∀ n, A n (z n)) ∧ (∀ n, f n (z (n+1)) = z n)) ≤
        ∑' n, h (A n) ((A (n+1)).image (f n)) := by
  refine cost_seq (fun n => (X n).toPre) (fun n => @RAb.Part.has _ _ (A n))
    (fun n {_} x y => f n y = x) _ x ?_ ?_ ?_ hx
  · exact fun n _ _ g _ h => (A n).res g h
  · rintro n V W g x y rfl
    simp
  · intro n V x hx
    refine LE.le.trans cost_loc ?_
    simpa only [RAb.Part.cost,RAb.Part.image_apply,Pre.res_comp] using
      cost_le_h ((A (n+1)).image (f n)) hx

theorem h_iInf_seq_le (A : ℕ → X.Part) :
    h (A 0) (⨅ n, A n) ≤ ∑' n, h (A n) (A (n+1)) := by
  apply h_le
  intro U x hx
  have e := cost_seq_part (X := fun _ => X) A (fun _ => 𝟙 _) hx
  simp only [RAb.id_apply,RAb.Part.image_id] at e
  refine (cost_mono ?_).trans e
  rintro V g ⟨z,hz,ha,h⟩
  rw [RAb.Part.iInf_apply]
  intro n
  have he : z n = X.res g x := by induction n with
    | zero => exact hz
    | succ n ih => exact (h n).trans ih
  exact he ▸ ha n

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
