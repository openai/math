module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Evaluation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Lift

/-!
# Evaluating the factorization through the last column
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {ι : Type} [Fintype ι]
variable {m i j k : ℤ}

namespace Factor

open Matrix

variable (W : RObj R C) {p : Set I} {T : S.Move a b} {r s : ℤ}

local notation "A₀" => Act.full σ W
local notation "V" => S.term a W.X
local notation "α" => S.step a A₀
local notation "∂" => S.d a A₀
local notation "Cy" => S.cyc a A₀ m

lemma step_dot (i) (r t : ι → R) (x) :
    ap ((α i) (∑ l, r l * t l)) x =
      ∑ l, ap ((α i) (r l)) (ap ((α i) (t l)) x) := by
  refine pr_ext fun l => ?_
  erw [map_sum, pr_pow]
  change ap (W.act _) _ = _
  simp only [RObj.act_sum, RObj.act_mul, ap_sum, ap_comp]
  exact Finset.sum_congr rfl fun k _ => by erw [pr_pow, pr_pow]; rfl

namespace Frame

variable (F : Frame m p T)
local notation "G" => F.reel W
local notation "P" => Reel.period G

variable {κ : Type}

def col (c : Matrix F.L κ R) (t : κ) (i) : V i ⟶ (G).X i :=
  biproduct.lift fun l => (α i) (c l t)

lemma pr_col (c : Matrix F.L κ R) (t : κ) (i x l) :
    pr l (ap (F.col W c t i) x) = ap ((α i) (c l t)) x := by
  change ap (biproduct.π _ l) _ = _
  erw [← ap_comp, col, biproduct.lift_π]

lemma d_col {c : Matrix F.L κ R} (h : Supp σ (p ∪ b.s) c) (t : κ) (i j x) :
    ap ((G).d i j) (ap (F.col W c t i) x) =
      ap (F.col W c t j) (ap (∂ i j) x) := by
  change ap (amap _ _) _ = _
  refine pr_ext fun l => ?_
  rw [pr_amap, pr_col, pr_col, ← ap_comp, (F.vertical W _ _).here (h l t), ap_comp]

lemma D_col (c : Matrix F.L κ R) (t : κ) (i x) :
    ap ((G).D i) (ap (F.col W c t i) x) =
      ap (F.col W (F.D * c) t i) x := by
  refine pr_ext fun l => ?_
  change pr l (ap (F.op _) _) = _
  rw [Frame.pr_op, pr_col, Matrix.mul_apply, step_dot]
  exact Finset.sum_congr rfl fun _ _ => by rw [pr_col]

def Loads (i) (c : Matrix F.L (S.col b i) R) (r) (x : El (V r))
    (s : El (S.term b (P).Z i)) : Prop :=
  ∀ t, (G).Spike r (pr t s) (ap (F.col W c t r) x)

lemma slot_boundary (i j k s t) :
    ap ((G).slot k) (pr t (ap (S.d b (P).A i j) s)) =
      ∑ l : S.index b i, ap ((G).A k (S.md b i j t l)) (ap ((G).slot k) (pr l s)) := by
  erw [← pr_amap, natural (A := (P).A) ((G).slotv k), pr_d]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (pr_amap _ _ _)

lemma load_boundary {x s} (h : F.Loads W i (F.c i) r x s) (j) :
    F.Loads W j (post (S.md b i j) (F.c i)) r x (ap (S.d b (P).A i j) s) := by
  intro t
  constructor
  · rw [slot_boundary]
    refine pr_ext fun l => ?_
    rw [pr_col, map_sum, post_apply, step_dot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(h k).1]
    change pr _ (ap (((α r).pow _) _) _) = _
    rw [pr_pow, pr_col]
  · intro l hl
    rw [slot_boundary]
    exact Finset.sum_eq_zero fun k _ => by rw [(h k).2 _ hl, map_zero]

lemma load_ev {x z} (h : F.Loads W r (F.c r) r x z) :
    ap (amap _ (F.ev W)) z =
      run (ι := S.index a r) (κ := S.index b r) W (F.e r * F.c r) x := by
  refine pr_ext fun t => ?_
  rw [pr_amap]
  refine ((G).pair_spike _ (h t)).trans ?_
  symm
  exact run_mul W _ _ _ _ _ fun l t => by erw [pr_col,pr_pow]; rfl

lemma load_coev (hr : r+1=s) (x) (z : (P).Table S) (y)
    (hi : i+1=j) (hj : j<m)
    (h : ∀ l, F.Loads W l (F.c l) r x (z l))
    (g : F.Loads W j (F.c j) s (ap (∂ r s) x) y) :
    (P).fill r z i j = y := by
  have bd := F.load_boundary W (h i) j
  rw [F.coev _ _ hi hj] at bd
  refine pr_ext fun t => (G).ext fun k => ?_
  erw [Period.fill,map_add,map_add,map_alt,map_alt,pr_amap]
  change _ + alt r (ap _ (ap (G).q _)) = _
  by_cases ek : k=r
  · subst k
    erw [Reel.slot_q _ _ (r-1) r (by omega), (bd t).1, (h j t).1, D_col,
      (h j t).2 _ (by omega),(g t).2 _ (by omega)]
    simp
  erw [(bd t).2 _ ek,zero_add]
  by_cases sk : k=s
  · subst k
    erw [Reel.slot_q _ _ _ _ hr,(g t).1,(h j t).2 _ ek,
      (h j t).1,F.d_col W (F.suppC _),alt_step hr]
    simp
  erw [Reel.slot_q _ _ (k-1) k (by omega),(h j t).2 _ ek,
    (h j t).2 _ (by omega),(g t).2 _ sk]
  simp

structure Realizes (r : ℤ) (f : X ⟶ V r) (L : (P).Piece S W.X r X) : Prop where
  z (x i) : F.Loads W i (F.c i) r (ap f x) (L.tab x i)
  Treal (x) : ap L.T x = run (ι := S.index a r) (κ := S.index b r) W (T.tensor r) (ap f x)
  h (x i) : ap (L.h i) x = run (ι := S.index a r) (κ := S.index b i) W (F.hom r i) (ap f x)

/-- Construct a piece at each term of the smart truncation (or a map into it). -/
lemma realize (r : ℤ) (f : X ⟶ V r)
    (high : m < r → ∀ x, ap f x = 0)
    (top : r=m → ∀ x, ap (∂ r (r+1)) (ap f x) = 0) :
    ∃ L, F.Realizes W r f L := by
  choose g hg using fun i (t : S.index b i) =>
    (G).place_map r (f ≫ F.col W (F.c i) t r)
      (fun h x => by rw [ap_comp,high h,map_zero])
      (fun h x => by rw [ap_comp,F.d_col W (F.suppC _),top h,map_zero])
  refine ⟨⟨f ≫ eval W (T.mat r),fun i => biproduct.lift (g i),
    fun i => f ≫ eval W (F.hom r i)ᵀ⟩,?_,?_,?_⟩
  · intro x i t
    change (G).Spike r (ap (biproduct.π _ t) (ap (biproduct.lift (g i)) x)) _
    rw [← ap_comp,biproduct.lift_π,← ap_comp]
    exact hg i t x
  · exact fun x => ap_comp ..
  · exact fun x i => ap_comp ..

lemma step (hr : r+1=s)
    {f : X ⟶ V r} {g : Y ⟶ V s} {L M}
    (hf : F.Realizes W r f L)
    (hg : F.Realizes W s g M)
    (x y) (e : ap g y = ap (∂ r s) (ap f x)) :
    Period.Step A₀ (F.ev W) m L x M y where
  chain := by
    rw [hf.Treal,hg.Treal,e]
    refine (eval_mul W (T.mat s) (S.md a r s) (ap f x)).symm.trans ?_
    rw [← T.comm]
    exact eval_mul W _ _ _
  coev i j hi hj := F.load_coev W hr _ _ _ hi hj (hf.z x) (e ▸ hg.z y j)
  lift k hk low := by
    erw [F.load_ev W (hf.z x r),hf.h,hg.h,e,hf.Treal,F.lift _ _ _ hk hr low]
    refine (run_add W _ _ _).trans (congrArg _ ((run_add W _ _ _).trans ?_))
    exact congrArg₂ (· + ·) (run_post W _ _ _) (run_pre W _ _ _)

variable [Uncountable I] [S.Bond C]

include F in
lemma detect (tor : t.HasTorsion) (solid : t.Solid W.X)
    (good : ∀ i ≤ m, S.Exact t.e (S.co a A₀ i))
    (x : El (V m)) (hx : ap (∂ m (m+1)) x = 0) :
    ∃ u, ap (S.d b A₀ (m-1) m) u =
      run (ι := S.index a m) (κ := S.index b m) W (T.tensor m) x := by
  have ex := (G).exact_fold (fun i hi => F.fine W (good i hi))
  obtain ⟨N⟩ := (P).change tor ex (Act.valid_full ..) solid (F.evv W) (F.boundary W)
  obtain ⟨U⟩ := Period.push N
  have cyc v : ap (∂ m (m+1)) (ap (Cy).arrow v) = 0 :=
    (mem_kernelSubobject ..).mp (arrow_mem (Cy) v)
  obtain ⟨K,hk⟩ := F.realize W (m-1) (𝟙 _) (by omega) (by omega)
  obtain ⟨M,hm⟩ := F.realize W m (Cy).arrow (by omega) (fun _ => cyc)
  obtain ⟨Z,hz⟩ := F.realize W (m+1) (0 : W.X ⟶ _) (fun _ => ap_zero) (by omega)
  obtain ⟨x,rfl⟩ := mem_iff.mp (show x ∈ Cy from (mem_kernelSubobject ..).mpr hx)
  rw [← hm.Treal]
  let ρ := (S.bd a A₀ m).gradeπ (Cy)
  refine Period.last U ex (by omega) K M Z ρ (good m le_rfl).fin ?_
    (fun v => F.step W rfl hm hz _ _ (by rw [cyc,map_zero])) x
  intro y hy
  obtain ⟨w,hw⟩ := (mem_imageSubobject ..).mp ((grade_zero ..).mp hy)
  exact ⟨w,F.step W (by omega) hk hm w y (by rw [ap_id]; exact hw.symm)⟩

end Frame

end Factor

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
