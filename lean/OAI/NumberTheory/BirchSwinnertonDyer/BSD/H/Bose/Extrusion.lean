module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Star

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open MvPolynomial hiding vars rename
open scoped Classical

variable {P Q K R S Λ Γ I J : Type} [Field K]


open Flat

variable [NormedAddCommGroup P]
variable {a b c : Pair P}

/-- Allowed strict displacement. We include zero for convenience. -/
def Down (d : Pair P) := d = 0 ∨ d.2 < 0

lemma Down.snd (h : Down a) : a.2 ≤ 0 := by
  rcases h with rfl|h
  · simp
  · exact h.le

lemma Down.add (h : Down a) (g : Down b) : Down (a+b) := by
  rcases h with rfl|h
  · simpa
  · exact .inr (add_neg_of_neg_of_nonpos h g.snd)

lemma Down.zero : Down (0 : Pair P) := .inl rfl

def toll (t : ℝ) (d : Pair P) :=
  -‖d.1‖ * Real.log (1 - Real.exp (d.2 / (t*‖d.1‖)))

lemma star_toll {p : TF P K} {t} (hp : p.Realizes) (ht : 0 < t) (h : Down (b - a)) :
    star p t a [b] = ↑(toll t (b - a)) := by
  rcases h with h|h
  · obtain rfl := sub_eq_zero.mp h
    rw [sub_self,star]
    refine (price_row_impl p t (fun _ => b) 1 (s := []) ()).trans ?_
    rw [val_nil,Factor.price_one]
    simp [toll]
  · rw [star_single p t ht (sub_neg.mp h),hp,dist_eq_norm]; rfl

variable {ρ : R → Pair P} {m n : Model P R K}

def Strict (ρ : R → Pair P) (m : Model P R K) :=
  ∀ a ∈ m, a.1 ∈ forms {i | Down (a.2 - ρ i)}

def Full (ρ : R → Pair P) (m : Model P R K) :=
  ∀ i, (Signal.X i, ρ i) ∈ m

def shift (a : Pair P) : Model P R K → Model P R K := move (· + a)

lemma shift_zero (m : Model P R K) : shift 0 m = m := by simp [shift,move]
lemma shift_append : shift a (m ++ n) = shift a m ++ shift a n := List.map_append
lemma shift_shift : shift b (shift a m) = shift (a+b) m := by
  simp [shift,move,Function.comp_def,add_assoc]

lemma Strict.linear (h : Strict ρ m) : Linear m :=
  fun _ g => forms_mono (Set.subset_univ _) (h _ g)

lemma Strict.append (h : Strict ρ m) (g : Strict ρ n) : Strict ρ (m ++ n) :=
  fun _ ha => (List.mem_append.mp ha).elim (h _) (g _)

lemma Strict.shift (h : Strict ρ m) (d : Pair P) :
    Strict (fun i => ρ i + d) (Bose.shift d m) := by
  intro a ha
  obtain ⟨a,hx,rfl⟩ := List.mem_map.mp ha
  simpa using h a hx

lemma Strict.down (h : Strict ρ m) (g : Down a) : Strict ρ (Bose.shift a m) := by
  intro b hb
  obtain ⟨b,hx,rfl⟩ := List.mem_map.mp hb
  refine forms_mono ?_ (h b hx)
  exact fun _ hi => by simpa [add_sub_right_comm] using Down.add hi g

lemma Full.shift (h : Full ρ m) (d : Pair P) :
    Full (fun i => ρ i + d) (Bose.shift d m) :=
  fun i => List.mem_map.mpr ⟨_,h i,rfl⟩

lemma feed_id (a : Signal R K Unit) : feed Signal.X a = a := by
  have e := run_X (P:=Unit) [(a,(),0)]
  simpa [run] using e

variable [Fintype R] {p : TF P K} {t : ℝ}

omit [NormedAddCommGroup P] in
lemma fee_pipe {σ : R → Pair P}
    (h : ∀ i, Has p t ρ 1 m (Signal.X i) (σ i)) (n) :
    fee p t ρ (n ++ m) ≤ fee p t ρ m + fee p t σ n := by
  simpa [run_X,fee] using pipe p t ρ 1 σ Signal.X n h

omit [NormedAddCommGroup P] in
lemma fee_subadd (n) : fee p t ρ (n ++ m) ≤ fee p t ρ m + fee p t ρ n :=
  fee_pipe (fun i => Has.row i) n

lemma real_sum (s : Finset I) (f : I → ℝ) : (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, ↑(f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]

lemma fee_wires_toll (hp : p.Realizes) (ht : 0 < t) {σ : R → Pair P}
    (h : ∀ i, Down (σ i - ρ i)) :
    fee p t ρ (wires σ Signal.X) = ↑(∑ i, toll t (σ i - ρ i)) := by
  rw [fee_wires, real_sum]
  exact Finset.sum_congr rfl fun i _ => star_toll hp ht (h i)

lemma fee_shift_bound (hp : p.Realizes) (ht : 0 < t) (h : Strict ρ m) :
    ∃ C : ℝ, ∀ d, fee p t (ρ · + d) (shift d m) ≤ ↑C := by
  induction m with
  | nil =>
    exact ⟨0,fun d => by simp [shift,move,fee_nil]⟩
  | cons a m ih =>
    obtain ⟨C,hC⟩ := ih (fun _ g => h _ (List.mem_cons_of_mem _ g))
    let σ i := if Down (a.2 - ρ i) then a.2 else ρ i
    refine ⟨C + ∑ i, toll t (σ i - ρ i), fun d => ?_⟩
    let w : Model P R K := wires (σ · + d) Signal.X
    change fee p t (ρ · + d) ([(a.1,a.2+d)] ++ shift d m) ≤ _
    rw [EReal.coe_add]
    refine (fee_subadd _).trans (add_le_add (hC d) ?_)
    calc
      _ ≤ fee p t (ρ · + d) w := ?_
      _ = _ := ?_
    · refine Has.bound ?_
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      refine forms_le (G := Has.group p t (ρ · + d) 1 w (a.2+d)) ?_
        (h a (List.mem_cons_self ..))
      intro i hi
      exact Has.mem (List.mem_map.mpr ⟨i,by simp,by simp [σ, show Down _ from hi]⟩)
    · rw [fee_wires_toll hp ht]
      · simp
      · intro i; rw [add_sub_add_right_eq_sub]
        unfold σ
        split
        · assumption
        · rw [sub_self]; exact Down.zero

def num (p : TF P K) (t : ℝ) (ρ : R → Pair P) (m : Model P R K) : ℝ :=
  (fee p t ρ m).toReal

lemma fee_num (hp : p.Realizes) (ht : 0 < t) (h : Strict ρ m) :
    fee p t ρ m = ↑(num p t ρ m) := by
  obtain ⟨C,g⟩ := fee_shift_bound hp ht h
  have e : fee p t ρ m ≤ ↑C := by simpa [shift_zero] using g 0
  exact (EReal.coe_toReal (ne_top_of_le_ne_top (by simp) e)
    (ne_bot_of_le_ne_bot (by simp) (fee_nonneg ..))).symm

lemma kill {r : ℝ → Prop} {C : ℝ} (hc : ∀ x, r x → x ≤ C)
    (h : ∀ x, r x → ∃ y, r y ∧ x+x ≤ y)
    {x} (hx : r x) : x ≤ 0 := by
  let M := sSup {z | r z}
  have u z (g : r z) : z ≤ M :=
    le_csSup (s := {z | r z}) ⟨C, fun z => hc z⟩ g
  have e : M ≤ M / 2 := csSup_le ⟨x,hx⟩ (by
    intro z g
    obtain ⟨y,hy,ey⟩ := h z g
    linarith [u y hy])
  linarith [u x hx]

lemma num_mid (hp : p.Realizes) (ht : 0 < t) {σ τ : R → Pair P}
    {l : Model P R K}
    (hm : Strict ρ m) (hn : Strict σ n) (hl : Strict τ l)
    (hi : Zip3 (Tap.Interp (1/2)) m n l)
    (hr : ∀ i, Pair.Interp (1/2) (ρ i) (σ i) (τ i)) :
    2 * num p t τ l ≤ num p t ρ m + num p t σ n := by
  have e := val_interp t 1 hp (by constructor <;> norm_num) hi hr
  rw [←fee,←fee,←fee,fee_num hp ht hm,fee_num hp ht hn,fee_num hp ht hl,
      ←EReal.coe_mul,←EReal.coe_mul,←EReal.coe_add,EReal.coe_le_coe_iff] at e
  linarith

variable [NormedSpace ℝ P]

lemma twice (x : P) : ‖x+x‖ = 2 * ‖x‖ := by
  rw [←two_smul ℝ, norm_smul]; norm_num

lemma interp_add (u d : Pair P) :
    Pair.Interp (1/2) u (u+(d+d)) (u+d) := by
  simp [Pair.Interp,Step,dist_eq_norm,twice]
  constructor <;> ring

omit [Fintype R] in
lemma shift_interp (m : Model P R K) (d : Pair P) :
    Zip3 (Tap.Interp (1/2)) m (shift (d+d) m) (shift d m) := by
  induction m with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl,rfl,interp_add ..⟩ ih

lemma num_shift_le (hp : p.Realizes) (ht : 0 < t) (h : Strict ρ m)
    (d : Pair P) :
    num p t (ρ · + d) (shift d m) ≤ num p t ρ m := by
  obtain ⟨C,hC⟩ := fee_shift_bound hp ht h
  let f d := num p t (ρ · + d) (shift d m)
  let x := num p t ρ m
  refine sub_nonpos.mp (kill (r := fun z => ∃ b, z = f b - x)
    (C := C - x) ?_ ?_ ⟨d,rfl⟩)
  · rintro _ ⟨b,rfl⟩
    have e := hC b
    rw [fee_num hp ht (h.shift _),EReal.coe_le_coe_iff] at e
    gcongr
  · rintro _ ⟨b,rfl⟩
    refine ⟨_,⟨b+b,rfl⟩,?_⟩
    have e : 2 * f b ≤ x + f (b+b) := num_mid hp ht h (h.shift _) (h.shift _)
      (shift_interp ..) (fun _ => interp_add ..)
    linarith

lemma fee_shift (hp : p.Realizes) (ht : 0 < t) (h : Strict ρ m) (d : Pair P) :
    fee p t (ρ · + d) (shift d m) = fee p t ρ m := by
  rw [fee_num hp ht h,fee_num hp ht (h.shift _)]
  congr 1
  refine le_antisymm (num_shift_le hp ht h d) ?_
  simpa [shift_shift,shift_zero] using num_shift_le hp ht (h.shift d) (-d)

/-- Extrusion by d: copy every tap (assumed to include rows),
shifted by d. -/
def extr (d : Pair P) (m : Model P R K) := shift d m ++ m

omit [Fintype R] [NormedSpace ℝ P] in
lemma Strict.extr (h : Strict ρ m) (ha : Down a) : Strict ρ (Bose.extr a m) :=
  (h.down ha).append h

variable (hp : p.Realizes) (ht : 0 < t) (h : Strict ρ m) (hf : Full ρ m)
include hp ht h hf

lemma fee_triangle (ha : Down a) :
    fee p t ρ (extr (a+a) m) + fee p t ρ m ≤
      fee p t ρ (extr a m) + fee p t ρ (extr a m) := by
  have hi (b : Pair P) : Linear (shift b m) := (h.shift b).linear
  have e := compare_model p t ρ 1 (ρ · + a) Signal.X (s := extr a m)
    (hi a) (hi (a+a))
    (fun i => Has.mem (List.mem_append_left _ (hf.shift a i)))
    (fun b hb => by rw [feed_id]; exact Has.mem (List.mem_append_left _ hb))
  rw [run_X,fee_shift hp ht h] at e
  have eq := fee_shift hp ht (h.extr ha) a
  unfold extr at eq
  rw [shift_append,shift_shift] at eq
  rw [eq] at e
  refine (add_le_add (val_mono _ _ _ _ ?_) le_rfl).trans e
  intro x
  simp only [extr,List.mem_append]
  exact Or.imp id Or.inr

lemma extr_double (ha : Down a) :
    num p t ρ (extr (a+a) m) + num p t ρ m =
      2 * num p t ρ (extr a m) := by
  have e := fee_triangle hp ht h hf ha
  rw [fee_num hp ht h,fee_num hp ht (h.extr ha),fee_num hp ht (h.extr (ha.add ha)),
    ← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at e
  have g := num_mid hp ht (h.append h) (h.extr (ha.add ha)) (h.extr ha)
    ((shift_interp m a).append (.of_refl (fun _ _ => .refl ..))) (fun _ => .refl ..)
  have x : num p t ρ (m ++ m) = num p t ρ m :=
    congrArg EReal.toReal (val_congr p t ρ 1 (by simp))
  rw [x] at g
  linarith
lemma extr_bound (ha : Down a) :
    |num p t ρ (extr a m) - num p t ρ m - Fintype.card R * toll t a| ≤ num p t ρ m := by
  let w : Model P R K := wires (ρ · + a) Signal.X
  have ew : fee p t ρ w = ↑(Fintype.card R * toll t a) := by
    simpa [w] using fee_wires_toll hp ht (ρ := ρ) (σ := (ρ · + a))
      (fun _ => by simpa)
  have g : fee p t ρ w ≤ fee p t ρ (extr a m) := by
    apply val_mono
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact List.mem_append_left _ (hf.shift a i)
  have e : fee p t ρ (extr a m) ≤
      fee p t ρ m + (fee p t ρ w + fee p t ρ m) := by
    refine (fee_subadd _).trans (add_le_add le_rfl ?_)
    have i := fee_pipe (ρ := ρ) (p := p) (t := t) (m := w) (σ := (ρ · + a))
      (fun j => Has.mem (List.mem_map.mpr ⟨j,by simp,rfl⟩)) (shift a m)
    rw [fee_shift hp ht h] at i
    exact (val_mono _ _ _ _ (List.subset_append_left _ _)).trans i
  rw [ew,fee_num hp ht (h.extr ha),EReal.coe_le_coe_iff] at g
  rw [ew,fee_num hp ht h,fee_num hp ht (h.extr ha),
    ← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Extrusion identity. Each shift costs the hinge price (toll)
times the number of rows. -/
lemma num_extr (ha : Down a) :
    num p t ρ (extr a m) = num p t ρ m + Fintype.card R * toll t a := by
  let f d := num p t ρ (extr d m) - num p t ρ m - Fintype.card R * toll t d
  suffices |f a| ≤ 0 by
    have := abs_nonpos_iff.mp this
    unfold f at this
    linarith
  refine kill (r := fun z => ∃ d, Down d ∧ z = |f d|) (C := num p t ρ m)
    ?_ ?_ ⟨a,ha,rfl⟩
  · rintro _ ⟨d,g,rfl⟩; exact extr_bound hp ht h hf g
  · rintro _ ⟨d,g,rfl⟩
    refine ⟨_,⟨d+d,g.add g,rfl⟩,?_⟩
    have e : f (d+d) = 2 * f d := by
      have et : toll t (d+d) = 2 * toll t d := by
        have j : (d.2+d.2)/(t*(2*‖d.1‖)) = d.2/(t*‖d.1‖) := by
          rw [←two_mul,mul_left_comm t,mul_div_mul_left _ _ (by norm_num)]
        simp [toll,twice,j]
        ring
      unfold f
      rw [et]; linarith [extr_double hp ht h hf g]
    rw [e,abs_mul,abs_of_pos (by norm_num : (2:ℝ) > 0),two_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
