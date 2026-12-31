module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Record
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime
import OAI.NumberTheory.Langlands.BlochKato.TP.Feedback
import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-!
# Local divisibility

The feedback record on a q-guarded slot is zero for coefficients killed by q.
Thus its action on degree-zero cycles is divisible by q, under
slot regularity and upper vanishing (for all coefficients).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Local DC Studio.Fabric

private def track (n : ℕ) : List (ℝ × ℕ) :=
  (List.range (count n)).map fun j => (knob n j, bit n j)

private lemma covers {q : Nat.Primes} {n} (hn : 0 < time n) (hq : q ∈ basket n) :
    Lever.Covers q (time n) (track n) := by
  rintro a ⟨l,u⟩
  obtain ⟨j,hj,le,ge⟩ := pick_freq hn hq l u
  refine ⟨_, List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,le,ge.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (freq_pos hn _).le

private lemma recording {g : Globe} {n} (ok : Audible g n) :
    record g n = Lever.feedback g.op (track n) := by
  rw [record,ite_eq_left ok]
  unfold echo track Lever.feedback
  rw [List.map_map]
  rfl


variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {S : Spools R D} {pin : ℕ → Pin →+o D} {G : ℕ → Globe} {K : Set D}
variable {C : Carillon S pin G}

variable {n i : ℕ} {q : Nat.Primes} {s t : D} {M N : Coef}

private lemma kill (L : Chimes C)
    (ok : Audible (G i) n) (hn : 0 < time n) (hq : q ∈ basket n)
    {d : ℝ} (hd : 0 ≤ d) (hs : d ≤ time n / (100*q.val))
    (guard : (S.F M).Guard K (timer q (pin i) d)) (mk : ∀ x : M, q.val • x = 0)
    (cost : (G i).pays (record (G i) n) (debit n)) :
    (C.act i M).op cost K = 0 := by
  revert cost
  rw [recording ok]
  exact L.feedback_zero _ mk hn hd hs (covers hn hq) guard
    (by simpa using OrderHomClass.monotone (pin i) (debit_nonneg n))


private lemma square (C : Carillon S pin G) (f : M →+ N) {g : (G i).S} {a}
    (cost : (G i).pays g a) (h : s + pin i a ≤ t)
    (z : (S.F M).slot K s) :
    (S.slot f K t).f ((((C.act i M).op cost K).map h).f z) =
      (((C.act i N).op cost K).map h).f ((S.slot f K s).f z) := by
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj K s z
  unfold Act.op
  rw [Carries.op_map,Carries.op_map,Carries.map_rf,S.slot_rf,S.slot_rf,Carries.map_rf]
  congr 1
  exact Subtype.ext (congrArg (fun w => w.f x.val) (C.natural i f g))

private lemma preserve (h : S.Vertical) (hr : ∀ N, (S.F N).Reg K)
    (hv : ∀ N, ((S.F N).slot K t).Van 1) :
    Spools.PreservesSES (fun N => .of R (((S.F N).slot K t).cycles 0))
      (fun f => (S.slot f K t).cycles 0) :=
  fun _ _ _ _ _ j e p => (Short.ofSES (h.slot_ses _ _ j e p (hr _) t)).ses_cycles 0 (hv _)

lemma drop_cycle (L : Chimes C)
    (ok : Audible (G i) n) (hn : 0 < time n) (hq : q ∈ basket n)
    {d : ℝ} (hd : 0 ≤ d) (hs : d ≤ time n / (100*q.val))
    (guard : ∀ N, (S.F N).Guard K (timer q (pin i) d))
    (vert : S.Vertical) (hr : ∀ N, (S.F N).Reg K) (hv : ∀ N, ((S.F N).slot K t).Van 1)
    (h : s + pin i (debit n) ≤ t) (x : ((S.F M).slot K s).cycles 0) :
    ∃ y, ((((C.act i M).op (record_cost _ n) K).map h).cycles 0) x = q.val • y := by
  let a := q.val • AddMonoidHom.id M
  let := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective a.range)
  let B := Coef.of (M ⧸ a.range)
  let b : M →+ B := QuotientAddGroup.mk' a.range
  have e : Function.Exact a b := fun z =>
    (QuotientAddGroup.eq_zero_iff z).trans AddMonoidHom.mem_range
  have mk (z : B) : q.val • z = 0 := by
    obtain ⟨w,rfl⟩ : ∃ w, b w = z := QuotientAddGroup.mk'_surjective a.range z
    rw [← map_nsmul]
    exact (e _).mpr ⟨w,rfl⟩

  have dead := kill L ok hn hq hd hs (guard B) mk (record_cost ..)
  have ex := (preserve vert hr hv).exact (fun g f => by rw [S.slot_comp]; rfl) a b e
  have elim : (S.slot b K t).cycles 0
      ((((C.act i M).op (record_cost _ n) K).map h).cycles 0 x) = 0 := by
    apply Subtype.ext
    refine (square C b (record_cost _ n) h x.val).trans ?_
    rw [dead,Op.zero_map]
    rfl
  obtain ⟨y,hy⟩ := (ex _).mp elim
  refine ⟨y, hy.symm.trans ?_⟩
  dsimp only [a]
  rw [S.slot_nsmul,S.slot_id]
  rfl

lemma drop_H (L : Chimes C)
    (ok : Audible (G i) n) (hn : 0 < time n) (hq : q ∈ basket n)
    {d : ℝ} (hd : 0 ≤ d) (hs : d ≤ time n / (100*q.val))
    (guard : ∀ N, (S.F N).Guard K (timer q (pin i) d))
    (vert : S.Vertical) (hr : ∀ N, (S.F N).Reg K) (hv : ∀ N, ((S.F N).slot K t).Van 1)
    (h : s + pin i (debit n) ≤ t) (x : ((S.F M).slot K s).H 0) :
    ∃ y, (((C.act i M).carries (record_cost _ n)).map K h).H 0 x = q.val • y := by
  obtain ⟨z,rfl⟩ := DC.mkH_surjective _ _ x
  obtain ⟨w,hw⟩ := drop_cycle L ok hn hq hd hs guard vert hr hv h z
  rw [Act.op,Carries.op_map] at hw
  rw [Hom.H_mkH,hw,map_nsmul]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
