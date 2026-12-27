module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.ArchUnique

/-!
# Arch comparison estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure

open _root_.CategoryTheory CategoryTheory
open BSDSpec Laurent Ports Thermo
open BSD.P3.Spec.Rigidity Armor Grain.Map

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
variable {M : Menu} {S : Finset Nat.Primes}
  {N : Lookout L} {s : Scene M S}
  {A B : Chronicle N.rig s.W} {I J : Inventory M S C D s.W.V}
  {h : Entry N s A I} {k : Entry N s B J}

lemma exists_dose (hB : B.Rules) (a : Shape N.I) (v : s.W.V)
    {m n : ℤ} (hm : 0 ≤ m) (hn : N.b ≤ n) :
    ∃ d, Rise a (Set.univ : Set s.W.V) N.base d ∧ Dose N s v a m n d := by
  have hp := N.pos.le.trans hn
  obtain ⟨e,he⟩ := exists_pin hB N.base a.root s.arch ⊤ hp
  obtain ⟨d,hd,u⟩ := exists_pins hB a (Set.mem_univ v)
    (fun i => if i = a.root then (n : ℝ) - N.b else m)
    (fun i => by split; exact sub_nonneg.mpr hn; exact_mod_cast hm) e
  refine ⟨d,.trans (.pin a.root_mem trivial hp he) hd, fun i => ?_⟩
  by_cases eq : i.val = a.root
  · rw [u, _root_.ite_eq_left (eq.symm ▸ a.root_mem), (he i).1 eq, _root_.ite_eq_left eq, _root_.ite_eq_left eq]
  · rw [u, _root_.ite_eq_right eq, _root_.ite_eq_right eq, (he i).2 eq]

variable (hh : Fits N s A I h) (hk : Fits N s B J k)
  (hB : B.Rules)
  {f : Chronicle.Maps A B} (hf : Chronicle.Compares f)
  (th : h.Seasoned) (tk : k.Seasoned)
  {v : s.W.V} (hv : s.range v ⟨2,Nat.prime_two⟩)
  (X : M.Entries S) (a : Test) (ha : N.fits a)

local notation "Src" => fun r => I.L X a r s.arch
local notation "Tgt" => fun r => J.L X a r s.arch

lemma align_cost {d} {X Y : Reel C D} {ι : Type} [Fintype ι] {k l : ℤ}
    (H : Hearth N d X ι k l) (K : Hearth N d Y ι k l) :
    C.R.cost (align H K).arch 0 = 0 := by
  rw [Board.cost_eq, mapCost, Real.exp_zero]
  refine nonpos_iff_eq_zero.mp ?_
  refine iSup_le (fun U => iSup_le (fun x => iSup_le (fun hx => ?_)))
  exact iInf_le_of_le U (iInf_le_of_le (𝟙 U) (iInf_le_of_le
    ((C.R.gauge _).restrict (𝟙 U) (align_ball H K _ _ zero_le_one x hx))
    (L.S.loss_iso (Iso.refl U)).le))

include hk hB hf th tk hv in
/-- The canonical integral matrix block has an explicit formula
with column and row bound exponents independent of window under
the hypothesis of seasoned heat. -/
lemma window_formula :
    ∃ n₀ : ℤ, ∃ q q' : ℕ, ∀ n ≥ n₀, ∀ r t g,
    Arch.Integral (Arch.compare hh k f X a ha r t) g →
    ∃ d, ∃ H : Hearth N d (Src r) (M.systemOf X).ι (-n) n,
    ∃ K : Hearth N d (Tgt t) (M.systemOf X).ι (-n) n,
    ∀ i j, (Src r).d i ∈ Set.Ico (-n) n → (Tgt t).d j ∈ Set.Ico (-n) n →
      g i j = stitch H K i j ∧
      (∀ w, Soft q (|r| + lg n) (H.row w i)) ∧
      (∀ w, Soft q' (|t| + lg n + 2 * n / Real.exp t) (K.column w j)) := by
  obtain ⟨m,hm⟩ := th X a ha v hv
  obtain ⟨m',hm'⟩ := tk X a ha v hv
  obtain ⟨n₁,q,_,h₁⟩ := hm (max 0 (max m m')) (by omega)
  obtain ⟨n₂,_,q',h₂⟩ := hm' (max 0 (max m m')) (by omega)
  refine ⟨max ⌈N.b⌉ (max n₁ n₂),q,q',fun n hn r t g hg => ?_⟩
  obtain ⟨d,u,hd⟩ := exists_dose hB (N.shape a ha) v (le_max_left 0 (max m m'))
    (Int.ceil_le.mp ((le_max_left ..).trans hn))
  obtain ⟨H,l,row,_⟩ := h₁ n (by omega) d hd u.le r
  obtain ⟨K,l',_,col⟩ := h₂ n (by omega) d hd u.le t
  refine ⟨d,H,K,fun i j hi hj =>
    ⟨?_,fun w => row w i hi,fun w => col w j hj⟩⟩
  exact red_ext two (fun z =>
    (forced _ hg i j).symm.trans
      (compare_cell hh hk hf hB X a ha r t u l l' i j hi hj two z))

open BSD.Bound

variable {α : Type*} {r t u : α → ℝ}

lemma envelope (n₀ : ℤ) {i j : α → ℤ}
    (hr : Poly u r) (ht : Poly u t)
    (hz : Poly u (fun p => 1 / Real.exp (t p)))
    (hi : Poly u (fun p => i p / Real.exp (t p)))
    (hj : Poly u (fun p => j p / Real.exp (t p))) :
    ∃ n : α → ℤ,
      Poly u (fun p => |r p| + lg (n p)) ∧
      Poly u (fun p => |t p| + lg (n p) + 2 * n p / Real.exp (t p)) ∧
      ∀ p, n₀ ≤ n p ∧ i p ∈ Set.Ico (-(n p)) (n p) ∧ j p ∈ Set.Ico (-(n p)) (n p) := by
  let n (p) := (|n₀| + 1) + |i p| + |j p|
  have w : Poly u (fun p => n p / Real.exp (t p)) := by
    refine ((((Poly.const u (|n₀| + 1)).mul hz).add hi.abs).add hj.abs).congr (fun p => ?_)
    unfold n
    push_cast
    rw [abs_div,abs_div,abs_of_pos (Real.exp_pos _),add_div,add_div,←mul_div_assoc,mul_one]
  have h : Moderate u (fun p => (n p : ℝ)) :=
    (w.moderate.mul ht.exp).congr (fun p => div_mul_cancel₀ _ (Real.exp_pos _).ne')
  refine ⟨n,hr.abs.add h,(ht.abs.add h).add ?_,fun p => ?_⟩
  · exact ((Poly.const u 2).mul w).congr (fun _ => (mul_div_assoc ..).symm)
  · simp only [n, Set.mem_Ico, abs_eq_max_neg]; omega

open BSD.P3.Vol

lemma fixed_sum {Y : Type*} [Category* Y] [Preadditive Y] [CostCat Y]
    {D E : α → Y} {ι : Type*} {f : ∀ p, ι → (D p ⟶ E p)} (F : Finset ι)
    (h : ∀ i, Weight u (fun _ => 0) (fun p => f p i)) :
    Weight u (fun _ => 0) (fun p => ∑ i ∈ F, f p i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

open scoped Armor.Weights

lemma soft_weight {X Y : α → Grain C.R} {f : ∀ p, (X p).Map (Y p)}
    {q : ℕ} (hr : Poly u r)
    (soft : ∀ p, Soft q (r p) (f p)) :
    Weight u (fun _ => 0) (fun p => (f p).arch) :=
  (weigh_iff.mp ⟨q,soft⟩).mono hr

lemma stitch_weight {X Y : α → Reel C D} {ι : Type} [Fintype ι]
    {d : α → _} {k l : α → ℤ}
    (H : ∀ p, Hearth N (d p) (X p) ι (k p) (l p))
    (K : ∀ p, Hearth N (d p) (Y p) ι (k p) (l p))
    (i : ∀ p, (X p).ι) (j : ∀ p, (Y p).ι)
    {q q' : ℕ} (hr : Poly u r) (ht : Poly u t)
    (row : ∀ p w, Soft q (r p) ((H p).row w (i p)))
    (col : ∀ p w, Soft q' (t p) ((K p).column w (j p))) :
    Weight u (fun _ => 0) (fun p => (stitch (H p) (K p) (i p) (j p)).arch) := by
  have a : Weight u (fun _ => 0) (fun p => (align (H p) (K p)).arch) :=
    .of_ocost_zero (fun p => align_cost ..)
  simp only [stitch, arch_sum, arch_chain]
  refine fixed_sum _ (fun w => ?_)
  exact ((soft_weight hr (fun p => row p w)).comp
    (a.comp (soft_weight ht (fun p => col p w)))).of_le (fun _ => by simp)

include hk hB hf th tk hv in
/-- Weight of the comparison entries. Inputs: polynomial log scales
and depths controlled at the **target** scale
(`(1+|depth|)/exp t` polynomial). -/
lemma compare_weight
    {g : ∀ p, Arch.Mat (Src (r p)) (Tgt (t p))}
    (hg : ∀ p, Arch.Integral (Arch.compare hh k f X a ha (r p) (t p)) (g p))
    (i : ∀ p, (Src (r p)).ι) (j : ∀ p, (Tgt (t p)).ι)
    (hr : Poly u r) (ht : Poly u t)
    (hz : Poly u (fun p => 1 / Real.exp (t p)))
    (hi : Poly u (fun p => (Src (r p)).d (i p) / Real.exp (t p)))
    (hj : Poly u (fun p => (Tgt (t p)).d (j p) / Real.exp (t p))) :
    Weight u (fun _ => 0) (fun p => (g p (i p) (j p)).arch) := by
  obtain ⟨n₀,q,q',h⟩ := window_formula hh hk hB hf th tk hv X a ha
  obtain ⟨n,h₁,h₂,hn⟩ := envelope n₀ hr ht hz hi hj
  choose d H K hk using fun p => h (n p) (hn p).1 _ _ _ (hg p)
  have w (p) := hk p (i p) (j p) (hn p).2.1 (hn p).2.2
  exact (stitch_weight H K i j h₁ h₂ (fun p => (w p).2.1) (fun p => (w p).2.2)).congr
    (fun p => by rw [(w p).1])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure
