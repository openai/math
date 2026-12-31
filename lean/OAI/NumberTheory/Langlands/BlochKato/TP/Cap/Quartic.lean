module

public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.ED.Code.Grid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic

/-!
# Quartic coordinates and spanning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

open ED.Code

variable [Division] [TorsionData] [Phases]

lemma lin_eval {d : ℤ} {u} (b : Module.Basis Vec K0 (code d u)) {f} (hf : f ∈ code d u) :
    ∃ c : Vec → K0, ∀ x, f x = ∑ i, c i * (b i).val x := by
  refine ⟨b.repr ⟨f,hf⟩, fun x => ?_⟩
  simpa [-Module.Basis.sum_repr] using congrFun (congrArg Subtype.val (b.sum_repr ⟨f,hf⟩)).symm x

variable [UnaryLaws]


lemma exists_quartic :
    ∃ _ : Quartic, QuarticLaws := by
  let b : Module.Basis Vec K0 (code 4 0) :=
    Module.finBasisOfFinrankEq K0 _ (UnaryLaws.finrank (by decide) _)
  let v (x : P) (i : Vec) := (b i).val x
  have ne x : v x ≠ 0 := by
    obtain ⟨f,h⟩ := eval_surjective (d := 4) (t := fun _ : Unit => x) 0
      (fun _ _ _ => rfl) (by decide) 1
    obtain ⟨c,hc⟩ := lin_eval b f.property
    intro h₀
    have hv : f.val x = 1 := congrFun h ()
    have hz i : (b i).val x = 0 := congrFun h₀ i
    simp [hc,hz] at hv
  have iff (x y : P) : (∃ c : K0, c • v x = v y) ↔ red x = red y := by
    constructor
    · rintro ⟨c,hc⟩
      by_contra hne
      let t (i : Bool) := if i then y else x
      have hi : Function.Injective (red ∘ t) := by rintro (_|_) (_|_) <;> simp [t,hne,Ne.symm hne]
      obtain ⟨f,h⟩ := eval_surjective (d := 4) 0 hi (by decide) (fun i => if i then 1 else 0)
      have hx : f.val x = 0 := congrFun h false
      have hy : f.val y = 1 := congrFun h true
      obtain ⟨a,ha⟩ := lin_eval b f.property
      have he : c * f.val x = f.val y := by
        rw [ha,ha,Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_left_comm]
        exact congrArg _ (congrFun hc i)
      simp [hx,hy] at he
    · intro h
      refine ⟨multiplier 4 0 (y-x) x, funext fun i => ?_⟩
      simpa [v] using ((mem_code.mp (b i).property).1 x (y-x) (red_eq_iff.mp h.symm)).symm
  let : Quartic := ⟨v, ne, iff _ _⟩
  refine ⟨this, ?_, ?_⟩
  · rw [← code_no_twist]
    exact ⟨b,fun _ _ => rfl⟩
  · intro i
    rw [← code_no_twist]
    exact (b i).property

variable [Quartic] [QuarticLaws]

def coord (i : Vec) (x : P) := coords x i

lemma coord_mem (i) : coord i ∈ code 4 0 := by
  rw [code_no_twist]; exact coords_section i

lemma basis_code : ∃ b : Module.Basis Vec K0 (code 4 0), ∀ i, (b i).val = coord i := by
  rw [code_no_twist]
  obtain ⟨b,h⟩ := QuarticLaws.basis
  exact ⟨b,fun i => funext fun x => (h x i).symm⟩

lemma lin_coord {f} (hf : f ∈ code 4 0) : ∃ c : Vec → K0, ∑ i, c i • coord i = f := by
  obtain ⟨b,h⟩ := basis_code
  obtain ⟨c,hc⟩ := lin_eval b hf
  exact ⟨c,funext fun x => by simp [hc,h]⟩

/-- Multiplication with quartic coordinates spans. -/
lemma peel {d : ℤ} (hd : 4 ≤ d) {u f} (hf : f ∈ code (4+d) u) :
    ∃ g : Vec → P → K0, (∀ i, g i ∈ code d u) ∧ f = ∑ i, coord i * g i := by
  classical
  obtain ⟨t,ht,hz⟩ : ∃ t : Vec → P, Function.Injective (red ∘ t) ∧ ∑ i, t i = 0 := by
    let e := Fin.valEmbedding (n := 4) |>.trans (Infinite.natEmbedding DeckMod)
    choose x hx using fun i => red_surjective (e i)
    refine ⟨fun i => x i - (∑ j, x j)/4, fun i j h => e.injective ?_, ?_⟩
    · simpa [hx] using h
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
  have prescribe {a : ℤ} {v} (ha : 4 ≤ a) (k : Vec) (w : Vec → K0) :
      ∃ p ∈ code a v, ∀ i ≠ k, p (t i) = w i := by
    let s := Finset.univ.erase k
    have h : (Fintype.card s : ℤ) < a := by
      simp only [s,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨p,hp⟩ := eval_surjective v (t := fun i : s => t i)
      (fun _ _ he => Subtype.ext (ht he)) h (fun i => w i)
    exact ⟨_,p.property,fun i hi => congrFun hp ⟨i,by simp [s,hi]⟩⟩
  have ex (i : Vec) :
      ∃ p ∈ code 4 0, ∃ q ∈ code d u, ∀ j, p (t j) * q (t j) = if j=i then f (t i) else 0 := by
    obtain ⟨k,l,hk,hl,hkl⟩ := (show ∀ i : Vec, ∃ k l, i ≠ k ∧ i ≠ l ∧ k ≠ l by decide) i
    obtain ⟨p,hp,ep⟩ := prescribe (v := 0) le_rfl k (fun j => if j=i then f (t i) else 0)
    obtain ⟨q,hq,eq⟩ := prescribe (v := u) hd l (fun j => if j=i then 1 else 0)
    refine ⟨_,hp,_,hq,fun j => ?_⟩
    by_cases h : j=i
    · subst j; simp [ep i hk, eq i hl]
    by_cases h' : j=k
    · subst j; simp [eq k hkl,h]
    · simp [ep j h',h]
  choose p hp q hq e using ex
  have hr : f - ∑ i, p i * q i ∈ code (4+d) u := by
    refine sub_mem hf (Submodule.sum_mem _ (fun i _ => ?_))
    simpa using code_add_mul (hp i) (hq i)
  obtain ⟨q₀,⟨hq₀,h⟩,-⟩ := code_div hr ht (by intro j; simp [e])
  simp [hz] at hq₀
  let p₀ (x : P) := ∏ i, thetaFn (x - t i)
  have hp₀ : p₀ ∈ code 4 0 := by
    have := code_prod (s := Finset.univ) (fun i _ => theta_shift (-t i))
    simpa [hz, Finset.prod_fn, sub_eq_add_neg,p₀] using this
  have he : f = p₀ * q₀ + ∑ i, p i * q i :=
    sub_eq_iff_eq_add.mp (by rw [mul_comm]; exact funext h)
  choose a ha using fun i => lin_coord (hp i)
  obtain ⟨b,hb⟩ := lin_coord hp₀
  refine ⟨fun j => b j • q₀ + ∑ i, a i j • q i,
    fun j => add_mem (Submodule.smul_mem _ _ hq₀)
      (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hq i))), ?_⟩
  rw [he,← hb]
  simp_rw [← ha,Finset.sum_mul, mul_add, Finset.mul_sum, mul_smul_comm,
    smul_mul_assoc, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

abbrev Word (d : ℕ) := Fin d → Vec

def mon {d : ℕ} (w : Word d) : P → K0 := ∏ i, coord (w i)

omit [Division] [TorsionData] [Phases] [UnaryLaws] [QuarticLaws] in
lemma mon_apply {d} (w : Word d) (x) : mon w x = ∏ i, coords x (w i) := by
  simp [mon, coord]

lemma mon_mem {d} (w : Word d) : mon w ∈ code (4*d) 0 := by
  simpa [mon,mul_comm] using
    code_prod (s := Finset.univ) (fun i _ => coord_mem (w i))

lemma normal {d : ℕ} (hd : 0 < d) {f} (hf : f ∈ code (4*d) 0) :
    ∃ c : Word d → K0, ∑ w, c w • mon w = f := by
  induction d, hd using Nat.le_induction generalizing f with
  | base =>
    norm_num at hf
    obtain ⟨c,rfl⟩ := lin_coord hf
    rw [← Submodule.mem_span_range_iff_exists_fun]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨fun _ => i,by simp [mon]⟩
  | succ d hd ih =>
    rw [Nat.cast_add, mul_add, add_comm, Nat.cast_one, mul_one] at hf
    obtain ⟨g,hg,rfl⟩ := peel (by omega) hf
    rw [← Submodule.mem_span_range_iff_exists_fun]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    obtain ⟨c,hc⟩ := ih (hg i)
    rw [← hc,Finset.mul_sum]
    refine Submodule.sum_mem _ (fun w _ => ?_)
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Fin.cons i w,by simp [mon,Fin.prod_univ_succ]⟩)

omit [Division] [TorsionData] [Phases] [UnaryLaws] [QuarticLaws] [Quartic] in
lemma phase_period {n : ℤ} [NeZero n] (i : Grid n) :
    Period (0 - n * grid n 0 i) := by
  rw [← red_eq_zero, map_sub, grid_red_mul, sub_self]

lemma times_split {n : ℤ} (hn : n ≠ 0) {f} (hf : f ∈ code (n^2*(4+4)) 0) :
    ∃ g : Vec → P → K0, (∀ x, f x = ∑ i, coords (n*x) i * g i x) ∧
      ∀ i j, (fun x => coords (n*x) i * g j x) ∈ code (n^2*(4+4)) 0 := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨h, ⟨hh,e⟩, -⟩ := code_deck hn (grid_injective 0) grid_card phase_period hf
  choose g hg eg using fun i => peel (by decide) (hh i)
  refine ⟨fun j x => ∑ i, g i j (n*x) * phase (0-n*grid n 0 i) x, ?_, ?_⟩
  · intro x
    rw [e]
    simp_rw [eg,Finset.sum_apply,Pi.mul_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [coord,mul_comm,mul_left_comm,mul_assoc]
  · intro j k
    have hm (i) : (fun x => (coord j (n*x) * g i k (n*x)) * phase (0-n*grid n 0 i) x)
        ∈ code (n^2*(4+4)) 0 := by
      simpa using! code_phase (code_scale (code_add_mul (coord_mem j) (hg i k)) n) (phase_period i)
    simpa only [Finset.mul_sum, ← mul_assoc, ← Finset.sum_fn] using!
      Submodule.sum_mem _ (t := Finset.univ) (fun i _ => hm i)

omit [QuarticLaws] [Quartic] in
lemma torsion_split {n : ℕ} (hn : 0 < n) (a : DeckMod → K0)
    {f} (hf : f ∈ code (4*n^2) 0) :
    ∃ g ∈ code (4*n^2) 0, ∀ x, n • red x = 0 → g x = a (red x) * f x := by
  have : NeZero (n : ℤ) := ⟨by exact_mod_cast hn.ne'⟩
  let t := grid (n:ℤ) 0
  have h : (Fintype.card (Grid (n:ℤ)) : ℤ) < 4*n^2 := by
    have h : 0 < (n:ℤ)^2 := pow_pos (by omega) _
    rw [grid_card]
    omega
  obtain ⟨g,hg⟩ := eval_surjective 0 (grid_injective 0) h (fun i => a (red (t i)) * f (t i))
  refine ⟨_,g.property,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := grid_cover (show (n : ℤ) • red x = red 0 by simpa)
  have he : g.val (t i) = _ := congrFun hg i
  have ht := red_eq_iff.mp hi.symm
  change Period (x - t i) at ht
  change red (t i) = _ at hi
  conv_lhs => rw [← add_sub_cancel (t i) x]
  rw [(mem_code.mp g.property).1 _ _ ht, he, hi, mul_left_comm,
    ← (mem_code.mp hf).1 _ _ ht, add_sub_cancel]

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
