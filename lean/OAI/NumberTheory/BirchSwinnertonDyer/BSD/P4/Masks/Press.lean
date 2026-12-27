module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.LocalComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# From nearly-full-rank polynomial witnesses to Laurent statements

A Press turns columnwise witnesses from an extension field into
Laurent images. Single-pencil and pair-of-pencil boxes are both
needed (latter for the moving-tables argument).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 P3.Jets Filter Count SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : Type} [NormedField K]

structure Press (A : Program ι) (u : Factorial) (F : Level) (z : Place F)
    (e : Qbar →+* K) (J : ℕ → Type) where
  incl : z.Completion →+* K
  compat (x : F) : incl (algebraMap _ _ x) = e x
  retract : Linear.Retraction incl
  addr (n) : (A.coords u F) n ≃ J n

namespace Press
variable {A : Program ι} {u : Factorial} {F : Level} {z : Place F}
variable {e : Qbar →+* K} {J : ℕ → Type}

lemma exists_addr [CompleteSpace K] (addr : ∀ n, (A.coords u F) n ≃ J n)
    (x : AbsPlace) (hx : x.res F = z) (he : ∀ y, ‖e y‖ = x.abs y) :
    ∃ p : Press A u F z e J, p.addr = addr := by
  obtain ⟨i,hi,hj⟩ := exists_extend_norm _ z.dense
    (e.comp (algebraMap F Qbar)) (fun y => (he _).trans (by subst z; exact x.abs_coe y))
  suffices Nonempty (Linear.Retraction i) from ⟨⟨i,hj,this.some,addr⟩,rfl⟩
  cases z with
  | finite v => exact Linear.retraction_na (K := v.Completion) i hi
  | infinite v =>
    let := v.rclike
    exact Linear.retraction_arch (K := v.Completion) i hi

variable (p : Press A u F z e J)

/-- Families of columns, indexed by the canvas coordinates. -/
abbrev Batch (_p : Press A u F z e J) := ∀ n, (A.coords u F) n → J n → K

def mat (x : p.Batch) : Mat (A.coords u F) (A.coords u F) z.Completion :=
  fun n => Matrix.of fun i j => p.retract.r (x n j (p.addr n i))

lemma mat_col (x : p.Batch) (n j) :
    (p.mat x n).col j = p.retract.res (p.addr n) (x n j) := rfl

lemma mat_sub (x y : p.Batch) : p.mat (x-y) = p.mat x - p.mat y := by
  ext; exact map_sub p.retract.r _ _

def Fee (x : p.Batch) (c : ℝ) : Prop :=
  LocalMatBound ((A.canvas u F).scale ι) c (p.mat x)

/-- Image at target h allowing fee c. -/
def Im (x : p.Batch) (h : ℝ) (c : ℝ := 0) : Subobject ((A.run u F z).L h) :=
  imageSubobject (laur (A.coords u F) (A.coords u F) F z (h-c) h (p.mat x))

variable {p} {x y : p.Batch} {c : ℝ}

lemma Im_def (x : p.Batch) (h c : ℝ) : p.Im x h c =
    imageSubobject (laur (A.coords u F) (A.coords u F) F z (h-c) h (p.mat x)) := rfl

lemma Fee.bound (hx : p.Fee x c) (h) :
    LocalMatBound ((A.canvas u F).scale ι) (h-(h-c)) (p.mat x) := by
  rwa [sub_sub_cancel]

lemma Fee.mono (hx : p.Fee x c) {c'} (le : c ≤ c') : p.Fee x c' :=
  LocalMatBound.mono hx le

lemma Fee.sub (hx : p.Fee x c) (hy : p.Fee y c) : p.Fee (x-y) c := by
  rw [Fee, mat_sub]
  exact LocalMatBound.sub hx hy

lemma Im_small {d} (hd : 0 ≤ d) (hx : p.Fee x (-d)) (h) :
    p.Im x h ≤ (A.run u F z).tail h d := by
  apply laur_tail hd
  rw [show h-d-(h-0)= -d by ring]
  exact hx

/-- Arrow at target h allowing fee c. -/
def action (x : p.Batch) (h c : ℝ) :=
  laur (A.coords u F) (A.coords u F) F z (h-c) h (p.mat x)

lemma push_split (hx : p.Fee x c) (hy : p.Fee y c) (h)
    (B : Subobject ((A.run u F z).L (h-c))) :
    B.push (p.action x h c) ≤ B.push (p.action (x-y) h c) ⊔ B.push (p.action y h c) := by
  have eq : p.mat x = p.mat (x-y) + p.mat y := by rw [mat_sub, sub_add_cancel]
  rw [action, eq, laur_add ((hx.sub hy).bound h) (hy.bound h)]
  exact Subobject.push_add_le ..

lemma Im_split (hx : p.Fee x c) (hy : p.Fee y c) (h) :
    p.Im x h c ≤ p.Im (x-y) h c ⊔ p.Im y h c := by
  simpa only [Im_def, action, Subobject.push_top] using push_split hx hy h ⊤

end Press

lemma kernel_iff {L : Type} [Field L] {g : Qbar → L} (hg : g 0 = 0)
    (P : ι → Pencil) (a : ι → ℚ) (i : ι) (b : (P i).Point)
    (n m : ℕ) (x : Canvas.Box P a n → L) :
    ((Canvas.matrix P a i b n 0 m).map g).mulVec x = 0 ↔
      ∀ d, (((P i).taylor b (Canvas.degrees P a n i) m).map g).mulVec
        (fun r => x ((Canvas.split P a i n).symm (r,d))) = 0 := by
  rw [Canvas.matrix, Canvas.strip_zero, Canvas.map_block _ _ _ hg, Canvas.block_mulVec_zero]

namespace Press
variable {A : Program ι} {u : Factorial} {F : Level} {z : Place F}
variable {e : Qbar →+* K} {J : ℕ → Type} {p : Press A u F z e J} {x : p.Batch}

lemma Im_jet {c} (hx : p.Fee x c) {i : ι} {b : (A.P i).Point}
    (hb : (A.P i).GoodPoint b F) (h : ℝ) {s}
    (he : ∀ᶠ n in u.f, ∀ j d, JetZero (A.P i) (A.a i) e n.factorial b s
      (fun r => x n j (p.addr n ((Canvas.split A.P A.a i n).symm (r,d))))) :
    p.Im x h c ≤ (A.localJet u F z i b hb).van h s := by
  refine (A.canvas u F).laur_le_jet A.P A.a z i b A.pos hb (hx.bound h) ?_
  refine he.mono fun n hn j => ?_
  rw [mat_col, Canvas.mem_localKer]
  let M := Canvas.matrix A.P A.a i b n 0 (Canvas.rows s n)
  have hm : (M.map (localize F z)).map p.incl = M.map e := by
    ext j r
    simp only [Matrix.map_apply]
    let a : F := ⟨M j r, Canvas.matrix_mem A.P A.a F i b hb _ _ _ _ _⟩
    change p.incl (localize F z a) = e a
    rw [localize_coe, p.compat]
  have hv : (M.map e).mulVec (x n j ∘ p.addr n) = 0 := (kernel_iff (map_zero e) ..).mpr (hn j)
  funext k
  refine (p.retract.mulVec_res_apply (p.addr n) (M.map (localize F z)) (x n j) k).trans ?_
  rw [hm, hv, Pi.zero_apply, map_zero]
  rfl

variable [∀ n, Fintype (J n)]

lemma fee_of_bound {c}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ Real.exp (n.factorial*(c+ε))) :
    p.Fee x c := by
  exact fun ε he => (h ε he).mono fun _ hn ⟨_,j⟩ =>
    (p.retract.norm_le _).trans ((norm_le_pi_norm _ _).trans (hn j))

lemma fee_of_exp {δ} (hd : Tendsto δ u.f (nhds 0)) {c}
    (h : ∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ Real.exp (n.factorial*(c+δ n))) :
    p.Fee x c :=
  fee_of_bound fun _ he => (h.and (hd.eventually_le_const he)).mono fun _ ⟨hn,hd⟩ j =>
    (hn j).trans (by gcongr)

lemma fee_of_unit (h : ∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ 1) :
    p.Fee x 0 :=
  fee_of_bound fun _ he => h.mono fun _ hn j => (hn j).trans (Real.one_le_exp (by positivity))

def descent {L I J : Type} [NormedField L] {e : L →+* K}
    (r : Linear.Retraction e) (σ : I ≃ J) (x : I → J → K) : Matrix I I L :=
  .of fun i j => r.r (x j (σ i))

lemma columns {L : Type} [NormedField L] {i : L →+* K} (r : Linear.Retraction i)
    {I : ℕ → Type} [∀ n, Fintype (I n)] (σ : ∀ n, I n ≃ J n) (q : ℝ)
    (W : ∀ n, ℝ → (J n → K) → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u.f,
      ∃ U : Submodule K (J n → K), DimGE U (q-ε) ∧ ∀ z ∈ U, ‖z‖ ≤ 1 → W n ε z) :
    ∃ (x : ∀ n, I n → J n → K) (δ : ℕ → ℝ),
      Tendsto δ u.f (nhds 0) ∧
      (∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ 1 ∧ W n (δ n) (x n j)) ∧
      (∀ n, descent r (σ n) (x n) * descent r (σ n) (x n) = descent r (σ n) (x n)) ∧
      (∀ᶠ n in u.f, (q-δ n) * Fintype.card (I n) ≤ (descent r (σ n) (x n)).rank) := by
  obtain ⟨δ,-,hd,h⟩ := diagonal_seq u.toFilter_le _ h
  choose! U hU using fun n (h : ∃ U : Submodule K (J n → K), DimGE U (q-δ n) ∧
    ∀ z ∈ U, ‖z‖ ≤ 1 → W n (δ n) z) => h
  choose X hX hX' using fun n => r.exists_frame (U n) (σ n)
  choose x hx using fun n => (hX' n).2.2
  have hm n : descent r (σ n) (x n) = X n := by ext i j; exact congrFun (hx n j).2.2.symm i
  refine ⟨x,δ,hd,h.mono ?_,fun n => by rw [hm,hX],h.mono ?_⟩
  · exact fun n hn j => ⟨(hx n j).2.1,(hU n hn).2 _ (hx n j).1 (hx n j).2.1⟩
  intro n hn
  rw [hm, Fintype.card_congr (σ n)]
  exact le_trans (hU n hn).1 (Nat.cast_le.mpr (hX' n).1)

lemma frame (p : Press A u F z e J) (q : ℝ)
    (W : ∀ n, ℝ → (J n → K) → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u.f,
      ∃ U : Submodule K (J n → K), DimGE U (q-ε) ∧ ∀ z ∈ U, ‖z‖ ≤ 1 → W n ε z) :
    ∃ (x : p.Batch) (δ : ℕ → ℝ),
      Tendsto δ u.f (nhds 0) ∧
      (∀ᶠ n in u.f, ∀ j, ‖x n j‖ ≤ 1 ∧ W n (δ n) (x n j)) ∧
      p.Fee x 0 ∧
      ∀ h d, q * len ((A.run u F z).slot h d) ≤
        size ((A.run u F z).image d (p.Im x h)) := by
  obtain ⟨x,δ,hd,hx,idem,rank⟩ := columns p.retract p.addr q W h
  have hf : p.Fee x 0 := fee_of_unit (hx.mono fun n hn j => (hn j).1)
  refine ⟨x,δ,hd,hx,hf,?_⟩
  intro h₀ d
  rw [Im_def, sub_zero]
  have he := hf.bound h₀
  rw [sub_zero] at he
  exact size_laur he (.of_forall idem) (by simpa using! hd.const_sub q) rank d

end Press

lemma pull_choices {J K : ℕ → Type} [∀ n, Nonempty (K n)]
    {W : ∀ n, J n → K n → Prop} {l : Filter ℕ}
    (h : ∀ᶠ n in l, ∀ j, ∃ x, W n j x) :
    ∃ x : ∀ n, J n → K n, ∀ᶠ n in l, ∀ j, W n j (x n j) := by
  choose! x hx using fun n (h : ∀ j, ∃ x, W n j x) => h
  exact ⟨x,h.mono hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
