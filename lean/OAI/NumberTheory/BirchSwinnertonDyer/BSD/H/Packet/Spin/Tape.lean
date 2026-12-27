module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spin.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Shows

@[expose] public section
noncomputable section

/-!
A tape: many markers written onto the output lanes at higher
place values than the native prefix digits. On quiet pairs,
the tape signal changes by multiples of M; if it agrees
(on every pair), we get agreement of the symbols. Probe markers successively to get payback.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spin

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    {β : Basis K} {g : K →ₐ[ℚ] F} {C : ℕ} {R : ℝ} {v : FPlace F}

variable (w : Spin C R)

structure Tape (β : Basis K) (g : K →ₐ[ℚ] F) (v : FPlace F) (L : Type) where
  Card : Type
  X : Stock F Card
  tape : Card → L → 𝓞 K
  shows : Shows β g (w.target.resize ((w.Q+2)*w.side)) X tape
  multiple {B : Type} {Z : Stock F B} {q : B → Card} :
    X.Yields w.e Z q →
    ∀ (u : Z.QuietPair w.e v) (l), ↑w.M ∣ tape (q u.a) l - tape (q u.b) l
  recover {B : Type} {Z : Stock F B} {q : B → Card} :
    X.Yields w.e Z q → Z.Agree w.e v (tape ∘ q) → Z.Agree w.e v q
  pay : w.Payback X v (size L * Module.finrank ℚ K * w.n * w.ticket)

section
variable {w} {I : Type} {D : I → Type} {X : ∀ i, Stock F (D i)} {t : I → ℝ}

/-- Successive paybacks. -/
private lemma Payback.several (p : ∀ i, w.Payback (X i) v (t i))
    {Z : Stock F B} (r : Z.Ready w.e) (q : B → ∀ i, D i)
    (d : ∀ i, (X i).Yields w.e Z (fun b => q b i))
    (s : Finset I) :
    ∃ Y, Z.Yields w.e Y id ∧
      (∀ {A : Type} {U : Stock F A} {f : A → B}, Y.Yields w.e U f →
        ∀ i ∈ s, U.Agree w.e v (fun a => q (f a) i)) ∧
      w.later Y + ∑ i ∈ s, w.now (X i) ≤ w.later Z + ∑ i ∈ s, t i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,r.self,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Y,y,a,c⟩ := ih
    obtain ⟨U,u,b,k⟩ := p i ((d i).trans y)
    refine ⟨U,y.trans u,?_,?_⟩
    · intro _ _ _ h j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact b h
      · exact a (u.trans h) j hj
    · rw [Finset.sum_insert hi,Finset.sum_insert hi]
      linarith only [c,k]

lemma Payback.aggregate [Fintype I] (p : ∀ i, w.Payback (X i) v (t i)) :
    ∃ T : Stock F (∀ i, D i),
      (∀ i, (X i).Yields w.e T (fun a => a i)) ∧
      w.Payback T v (∑ i, t i) := by
  let T := (Stock.pi X).promote w.e
  have y i : (X i).Yields w.e T (fun a => a i) :=
    ⟨(Stock.continues_pi ..).trans ((Stock.continues_promote ..).map _),Stock.ready_promote ..⟩
  refine ⟨T,y,?_⟩
  have low : w.now T ≤ ∑ i, w.now (X i) := by
    simp only [now,Stock.pot,T,Stock.entropy_promote,Stock.entropy_pi,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      ((Stock.height_promote ..).trans (Stock.height_pi X)) w.pos.le) le_rfl
  intro B Z q d
  obtain ⟨Y,k,a,c⟩ := several p d.ready q (fun i => (y i).trans d) Finset.univ
  exact ⟨Y,k,fun h u => funext fun i => a h i (Finset.mem_univ _) u,
    (add_le_add le_rfl low).trans c⟩

end

namespace Tape

variable {n : ℕ}

private def digits (x : Fin n → ℤ) : ℤ :=
  ∑ i, 2^i.val * x i

private lemma succ (x : Fin (n+1) → ℤ) :
    digits x = x 0 + 2 * digits (fun i => x i.succ) := by
  simp only [digits,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',mul_assoc,← Finset.mul_sum]

private lemma inj (x y : Fin n → Fin 2)
    (h : digits (fun i => (x i).val) = digits (fun i => (y i).val)) : ∀ i, x i = y i := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [succ,succ] at h
    exact Fin.cases (by omega) (ih (fun i => x i.succ) (fun i => y i.succ) (by omega))

private lemma sub (x y b c : Fin n → ℤ) (M : ℤ)
    (h : ∀ i, x i - M * b i = y i - M * c i) :
    digits x - digits y = M * (digits b - digits c) := by
  rw [digits,digits,digits,digits,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by linear_combination 2^i.val * h i

private lemma range (x : Fin n → ℤ) (L U : ℝ) (h : ∀ i, L ≤ x i ∧ (x i : ℝ) ≤ U) :
    (2^n - 1) * L ≤ digits x ∧ (digits x : ℝ) ≤ (2^n - 1) * U := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have t := ih (fun i => x i.succ) (fun i => h _)
    rw [succ,pow_succ]
    push_cast
    constructor <;> linarith [h 0]

private lemma width (x : Fin w.n → ℤ) (b : Fin w.n → Fin 2)
    (h : ∀ i, |(x i : ℝ) - w.M * (b i).val| ≤ w.M / (w.Q : ℝ)) :
    digits x + w.side ∈ Set.Ico (0:ℤ) ↑((w.Q+2)*w.side) := by
  have mp := Nat.cast_pos (α := ℝ) |>.mpr w.M_pos
  have span : 2^w.n * w.M ≤ w.Q * (w.side : ℝ) := by
    rw [M,Q,Spool.side]
    push_cast
    rw [← pow_add, ← pow_add,Nat.mul_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := w.limit; omega)
  have margin : (2^w.n - 1) * (w.M / (w.Q : ℝ)) < w.side := by
    rw [← mul_div_assoc, div_lt_iff₀' w.Qpos]
    linarith only [span,mp]
  have r := range x (-(w.M/(w.Q : ℝ))) (w.M + w.M/(w.Q : ℝ)) (fun i => by
    have bound : ((b i).val : ℝ) ≤ 1 := by exact_mod_cast (show (b i).val ≤ 1 by omega)
    have lb := mul_nonneg mp.le (Nat.cast_nonneg (b i).val)
    have ub := mul_le_of_le_one_right mp.le bound
    constructor <;> linarith only [abs_le.mp (h i),lb,ub])
  constructor
  · exact_mod_cast (show (0:ℝ) ≤ digits x + w.side by linarith only [r,margin])
  · exact_mod_cast (show (digits x : ℝ) + w.side < (w.Q+2)*w.side by
      linarith only [r,margin,span,mp])

private lemma tag_sum {w : Spin C R} {T : Stock F A} (β : Basis K)
    (x : A → Coord K → Fin w.n → ℤ)
    (h : ∀ i j, T.Tagged w.e g w.J w.m (fun a => x a i j)) :
    T.Tagged w.e g w.J w.m
      (fun a => β.equivFun.symm (fun i => digits (x a i) + w.side)) := by
  have tag i : T.Tagged w.e g w.J w.m (fun a => digits (x a i)) :=
    (Stock.Tagged.sum (S := Finset.univ) (fun j _ =>
      (h i j).smul (2 ^ j.val))).congr (by intro; simp [digits])
  exact (Stock.Tagged.sum (S := Finset.univ) (fun i _ =>
    ((tag i).add (.const (w.side : 𝓞 K))).smul (β i))).congr (by
      intro; simp [Module.Basis.equivFun_symm_apply,zsmul_eq_mul,mul_comm,add_mul])

private def word (β : Basis K) (x : Coord K → Fin w.n → ℤ) : 𝓞 K :=
  β.equivFun.symm (fun i => digits (x i) + w.side)

private lemma diff (β : Basis K) (x y : Coord K → Fin w.n → ℤ)
    (b c : Coord K → Fin w.n → Fin 2)
    (h : ∀ i j, x i j - w.M * (b i j).val = y i j - w.M * (c i j).val) :
    (w.M : 𝓞 K) ∣ word w β x - word w β y ∧
    (word w β x = word w β y → ∀ i j, b i j = c i j) := by
  have eq i := sub _ _ _ _ _ (h i)
  constructor
  · refine ⟨β.equivFun.symm (fun i => digits (fun j => (b i j).val) -
        digits (fun j => (c i j).val)),?_⟩
    rw [word,word,← map_sub,← nsmul_eq_mul,← map_nsmul]
    apply congrArg
    funext i
    rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,add_sub_add_right_eq_sub]
    exact eq i
  · intro e i
    apply inj
    have k : digits (x i) = digits (y i) :=
      add_right_cancel (congrFun (β.equivFun.symm.injective e) i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((eq i).symm.trans
      (sub_eq_zero.mpr k))).resolve_left (by exact_mod_cast w.M_pos.ne'))

lemma exists_tape (β : Basis K) (g : K →ₐ[ℚ] F) (hv : v.p.val = 2)
    (hc : markerCost ≤ C) (L : Type) [Finite L] :
    Nonempty (w.Tape β g v L) := by
  let := Fintype.ofFinite L
  let P := L × Coord K × Fin w.n
  let m (p : P) := (w.marker g hv hc (Nat.zero_le _ |>.trans_lt p.2.2.isLt)).some
  let Card := ∀ p, (m p).Card
  obtain ⟨T,y,pay⟩ := Payback.aggregate (fun p => (m p).pay)
  let x (a : Card) l i j := (m (l,i,j)).t (a (l,i,j))
  let b (a : Card) l i j := (m (l,i,j)).bit (a (l,i,j))
  let tape (a : Card) l := word w β (x a l)
  have info {B} {Z : Stock F B} {q : B → Card} (d : T.Yields w.e Z q)
      (u : Z.QuietPair w.e v) (l) :=
    diff w β (x (q u.a) l) (x (q u.b) l) (b (q u.a) l) (b (q u.b) l)
      (fun i j => (m (l,i,j)).quiet ((y (l,i,j)).trans d) u)
  refine ⟨⟨Card,T,tape,?_,fun d u l => (info d u l).1,?_,?_⟩⟩
  · refine ⟨fun _ h => (Finset.notMem_empty _ h).elim,?_,?_⟩
    · intro a ha l i
      change β.equivFun (word w β _) i ∈ _
      rw [word,LinearEquiv.apply_symm_apply]
      exact width w _ (b a l i) (fun j => (m (l,i,j)).width _ ((y _).mem ha))
    · intro l
      change T.Tagged w.e g w.J (w.m * 1) _
      rw [mul_one]
      exact tag_sum β (fun a => x a l)
        (fun i j => (m (l,i,j)).tag.yields (y _))
  · intro B Z q d eq u
    funext p
    exact (m p).recover ((y p).trans d)
      (fun u => (info d u p.1).2 (congrFun (eq u) p.1) p.2.1 p.2.2) u
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P, Fintype.card_prod,
      Fintype.card_fin,card_coord,Nat.cast_mul,← mul_assoc] at pay
    rw [size_card]
    exact pay

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spin.Tape
