module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Rich
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Transport
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.End
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UPLinkTen
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Basic

/-!
# Word grid construction

At each finite stage, use a stack indexed by a finite power of a torsion
grid. For words, use the tensor stack. Approximate the shift action by
rounding off-grid coordinates to zero; the relations are exact for shifts
in the grid, so hold generally in the limit.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GridRich
open Sheet Sheet.Arr C11EC Filter Word
open scoped Topology
universe u

structure Stage (N : Sheet) (α : Type) where
  n : ℕ
  X : N.Ob

variable {N : Sheet} {α : Type}
local instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩

namespace Stage
variable (s : Stage N α) {I J K : Type}

abbrev G := α → Γ.grid s.n.factorial

def base (x : I → s.G) : GridBase (I × α) (I → Unit) :=
  (fun _ => (), fun p => x p.1 p.2)

open scoped Classical in
def pt (a : I × α → Γ) : I → s.G :=
  fun i c => if h : a (i,c) ∈ Γ.grid s.n.factorial then ⟨_,h⟩ else 0

def Good (a : I × α → Γ) : Prop :=
  ∀ p, a p ∈ Γ.grid s.n.factorial

theorem val_pt {a : I × α → Γ} (h : s.Good a) (i c) :
    (s.pt a i c : Γ) = a (i,c) := by simp [pt,h _]

variable [Finite α]
def W := s.X.cols s.G

variable [N.Tensor] [Fintype I] [Fintype J] [Fintype K]

abbrev S (I : Type) [Fintype I] := (s.X.colsStack s.G).word I

def σ (a : I × α → Γ) : (s.W.word I).End :=
  ⟨(s.S I).desc _ (fun x => (s.S I).inc (x + s.pt a)), ⟨rfl,rfl⟩⟩

theorem σ_inc (a : I × α → Γ) (x) :
    (s.σ a).arr ⊚ (s.S I).inc x = (s.S I).inc (x + s.pt a) :=
  (s.S I).desc_inc (f := fun x => (s.S I).inc (x + s.pt a))
    (fun _ => (s.S I).inc_on _) x

theorem σ_zero : s.σ (0 : I × α → Γ) = 1 := by
  have h : s.pt (0 : I × α → Γ) = 0 := by
    funext i c; apply Subtype.ext; exact s.val_pt (by intro p; simp) _ _
  apply Ob.Hom.ext
  refine (s.S I).inc_ext (Ob.Hom.on _) (Ob.Hom.on _) fun x => ?_
  rw [σ_inc,h,add_zero]
  exact (id_comp ((s.S I).inc_on x).tgt).symm

theorem σ_add {a b : I × α → Γ} (ha : s.Good a) (hb : s.Good b) :
    s.σ (a+b) = s.σ a * s.σ b := by
  have h : s.pt (a+b) = s.pt b + s.pt a := by
    funext i c; apply Subtype.ext
    change _ = (s.pt b i c : Γ) + (s.pt a i c : Γ)
    rw [s.val_pt hb, s.val_pt ha, s.val_pt (a := a+b) (fun p => add_mem (ha p) (hb p)),add_comm (b _)]
    rfl
  apply Ob.Hom.ext
  refine (s.S I).inc_ext (Ob.Hom.on _) (Ob.Hom.on _) fun x => ?_
  rw [Ob.Hom.arr_mul,comp_assoc,σ_inc,σ_inc,σ_inc,h,add_assoc]

theorem rename_inc (e : J ≃ I) (x) :
    s.W.wordRename e ⊚ (s.S I).inc x =
    (s.S J).inc (fun j => x (e j)) ⊚ s.X.wordRename e :=
  Ob.reTen_nat_on e fun i => (s.X.colsStack s.G).inc_on (x i)

theorem split_inc (e : J ⊕ K ≃ I) (x) :
    s.W.wordSplit e ⊚ (s.S I).inc x =
    ((s.S J).inc (fun j => x (e (.inl j))) * (s.S K).inc (fun k => x (e (.inr k))))
      ⊚ s.X.wordSplit e :=
  Ob.splitTen_nat_on e fun i => (s.X.colsStack s.G).inc_on (x i)

theorem rename_σ (e : J ≃ I) (a) :
    s.W.wordRename e ⊚ (s.σ a).arr =
    (s.σ (fun i => a (renameCoord e α i))).arr ⊚ s.W.wordRename e := by
  refine (s.S I).inc_ext ((s.W.wordRename_on e).comp (Ob.Hom.on _))
    ((Ob.Hom.on _).comp (s.W.wordRename_on e)) fun x => ?_
  rw [comp_assoc,σ_inc,rename_inc,comp_assoc,rename_inc,← comp_assoc,σ_inc]
  rfl

theorem split_σ (e : J ⊕ K ≃ I) (a) :
    s.W.wordSplit e ⊚ (s.σ a).arr =
    ((s.σ (fun i => a (splitCoord e α (.inl i)))).arr *
      (s.σ (fun i => a (splitCoord e α (.inr i)))).arr) ⊚ s.W.wordSplit e := by
  refine (s.S I).inc_ext ((s.W.wordSplit_on e).comp (Ob.Hom.on _))
    (((Ob.Hom.on _).mul (Ob.Hom.on _)).comp (s.W.wordSplit_on e)) fun x => ?_
  rw [comp_assoc,σ_inc,split_inc,comp_assoc,split_inc,
    ← comp_assoc,← comp_mul_comp,σ_inc,σ_inc]
  · rfl
  · exact ((s.S J).inc_on _).tgt.trans (Ob.Hom.on _).src.symm
  · exact ((s.S K).inc_on _).tgt.trans (Ob.Hom.on _).src.symm

abbrev Func (I α : Type) := GridBase (I × α) (I → Unit) → KB

variable [N.Linear KB]

def B : Func I α →ₐ[KB] (s.W.word I).End :=
  ((s.S I).diagAlg KB).comp (AlgHom.pi fun x =>
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (s.base x)))

theorem B_inc (u : Func I α) (x) :
    (s.B u).arr ⊚ (s.S I).inc x = u (s.base x) • (s.S I).inc x := by
  refine ((s.S I).diagHom_inc _ (fun y => algebraMap KB _ (u (s.base y))) x).trans ?_
  exact comp_sca _ ((s.S I).inc_on x).src

theorem σ_mul_B {a : I × α → Γ} (ha : s.Good a) (u : Func I α) :
    s.σ a * s.B u = s.B (fun w => u (w.1, w.2 - a)) * s.σ a := by
  apply Ob.Hom.ext
  refine (s.S I).inc_ext (Ob.Hom.on _) (Ob.Hom.on _) fun x => ?_
  rw [Ob.Hom.arr_mul,Ob.Hom.arr_mul,comp_assoc,B_inc,comp_smul,σ_inc,
      comp_assoc,σ_inc,B_inc]
  have h : (s.base (x + s.pt a)).2 - a = (s.base x).2 := by
    funext ⟨i,c⟩
    change (_ + (s.pt a i c : Γ)) - _ = _
    rw [s.val_pt ha,add_sub_cancel_right]
    rfl
  rw [h]
  rfl

theorem rename_B (e : J ≃ I) (u : Func J α) :
    s.W.wordRename e ⊚
      (s.B (fun w => u (renameLabel e Unit w.1, fun i => w.2 (renameCoord e α i)))).arr =
    (s.B u).arr ⊚ s.W.wordRename e := by
  refine (s.S I).inc_ext ((s.W.wordRename_on e).comp (Ob.Hom.on _))
    ((Ob.Hom.on _).comp (s.W.wordRename_on e)) fun x => ?_
  rw [comp_assoc,B_inc,comp_smul,rename_inc,comp_assoc,rename_inc,
      ← comp_assoc,B_inc,smul_comp]
  rfl

theorem split_B [N.Compatible KB] (e : J ⊕ K ≃ I) (u : Func J α) (v : Func K α) :
    s.W.wordSplit e ⊚
      (s.B (fun w =>
        u ((splitLabel e Unit w.1).1, fun i => w.2 (splitCoord e α (.inl i))) *
        v ((splitLabel e Unit w.1).2, fun i => w.2 (splitCoord e α (.inr i))))).arr =
    ((s.B u).arr * (s.B v).arr) ⊚ s.W.wordSplit e := by
  refine (s.S I).inc_ext ((s.W.wordSplit_on e).comp (Ob.Hom.on _))
    (((Ob.Hom.on _).mul (Ob.Hom.on _)).comp (s.W.wordSplit_on e)) fun x => ?_
  rw [comp_assoc,B_inc,comp_smul,split_inc,comp_assoc,split_inc,
      ← comp_assoc,← comp_mul_comp,B_inc,B_inc,smul_mul_arr,mul_smul_arr,← mul_smul,
      smul_comp]
  · rfl
  · exact ((s.S J).inc_on _).tgt.trans (Ob.Hom.on _).src.symm
  · exact ((s.S K).inc_on _).tgt.trans (Ob.Hom.on _).src.symm

end Stage

variable {ι : Type u} [Small.{1} ι] [UPTheory] [Finite α]
variable [N.Tensor] [N.Rectangle] [N.Length] [N.ProductLength] [N.Reg]
variable [N.Linear KB] [N.Compatible KB]

structure Model (N : Sheet) [N.Length] (α : Type) [Finite α] (U : Ultrafilter ι) where
  s : ι → Stage N α
  tendsto : Tendsto (fun i => (s i).n) U atTop
  fits : UP.Fits U (fun i => (s i).W)

namespace Model
open Map.UPLink Stage
variable {U : Ultrafilter ι} (m : Model N α U)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

set_option linter.unusedSectionVars false

theorem good (a : I × α → Γ) :
    ∀ᶠ i in (U : Filter ι), (m.s i).Good a := by
  rw [show (fun i => (m.s i).Good a) =
           fun i => ∀ p, a p ∈ Γ.grid (m.s i).n.factorial from rfl]
  apply eventually_all.mpr
  intro p
  obtain ⟨n,hn,h⟩ := Γ.exists_grid (a p)
  exact (m.tendsto.eventually (eventually_ge_atTop n)).mono fun _ hle =>
    Γ.grid_mono (Nat.dvd_factorial hn hle) h

def W : (UP U (fun _ => N)).Ob := UP.ob U (fun i => (m.s i).W)

def letter : (UP U (fun _ => N)).idMap.UPLink :=
  ⟨_, m.W, m.fits, trivial, m.W.id, ⟨rfl,rfl⟩, by simp⟩

def L (I : Type) [Fintype I] : (UP U (fun _ => N)).idMap.UPLink :=
  Finset.univ.ten fun _ : I => m.letter

theorem L_src : (m.L I).src = fun i => (m.s i).W.word I :=
  src_ten Finset.univ (fun _ : I => m.letter)
theorem L_tgt : (m.L I).tgt = m.W.word I :=
  tgt_ten ..

abbrev Family (I : Type) [Fintype I] := ∀ i, ((m.s i).W.word I).End

theorem limit_spec' (f : m.Family I) :
    let a := fun i => (f i).arr
    (m.L I).Arr (m.L I) a ((m.L I).arr (m.L I) a) :=
  ⟨.of_forall (fun i => by rw [L_src]; exact (f i).on),rfl⟩

def limit' (f : m.Family I) : (m.W.word I).End :=
  ⟨_, by rw [← L_tgt]; exact (m.limit_spec' f).on⟩

theorem spec (f : m.Family I) :
    (m.L I).Arr (m.L I) (fun i => (f i).arr) (m.limit' f).arr :=
  m.limit_spec' f

def limitAlg : m.Family I →ₐ[KB] (m.W.word I).End where
  toFun := m.limit'
  map_zero' := Ob.Hom.ext ((m.spec _).unique (by
    have e := Arr.zero (m.L I) (m.L I)
    rw [L_src,L_tgt] at e; exact e))
  map_one' := Ob.Hom.ext ((m.spec _).unique (by
    have e := Arr.id (m.L I)
    rw [L_src,L_tgt] at e; exact e))
  map_add' f g := Ob.Hom.ext ((m.spec _).unique ((m.spec f).add (m.spec g)))
  map_mul' f g := Ob.Hom.ext ((m.spec _).unique ((m.spec f).comp (m.spec g)))
  commutes' c := Ob.Hom.ext ((m.spec _).unique (by
    have e := Arr.sca (m.L I) c
    rw [L_src,L_tgt] at e; exact e))

theorem limit_congr {f g : m.Family I} (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    m.limitAlg f = m.limitAlg g :=
  Ob.Hom.ext ((m.spec f).unique_of (m.spec g) (h.mono fun _ hi => congrArg _ hi))

def grid (I : Type) [Fintype I] : Grid (m.W.word I) (I × α) (I → Unit) where
  B := m.limitAlg.comp (AlgHom.pi fun i => (m.s i).B)
  σ a := m.limitAlg (fun i => (m.s i).σ a)
  σ_zero := by
    rw [← map_one (m.limitAlg (I := I))]
    exact m.limit_congr (.of_forall fun i => (m.s i).σ_zero)
  σ_add a b := by
    rw [← map_mul]
    exact m.limit_congr (((m.good a).and (m.good b)).mono fun i h => (m.s i).σ_add h.1 h.2)
  σ_mul_B a u := by
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← map_mul,← map_mul]
    exact m.limit_congr ((m.good a).mono fun i h => (m.s i).σ_mul_B h u)

theorem B (I : Type) [Fintype I] (u : Func I α) :
    (m.L I).Arr (m.L I) (fun i => ((m.s i).B u).arr) ((m.grid I).B u).arr :=
  m.spec (fun i => (m.s i).B u)

theorem σ (I : Type) [Fintype I] (a : I × α → Γ) :
    (m.L I).Arr (m.L I) (fun i => ((m.s i).σ a).arr) ((m.grid I).σ a).arr :=
  m.spec (fun i => (m.s i).σ a)

theorem inv_square {C : Sheet} {X Y : C.Ob} {f a b : C.Arr}
    (tf : f :ₒ X ⟶ Y) (hf : f.Iso)
    (ta : a :ₒ X ⟶ X) (tb : b :ₒ Y ⟶ Y)
    (h : f ⊚ a = b ⊚ f) : a ⊚ f.inv = f.inv ⊚ b := by
  apply hf.mono.cancel (by wt) (by wt)
  rwₒ [← comp_assoc,h,comp_assoc,hf.comp_inv,comp_id,
       ← comp_assoc,hf.comp_inv,id_comp]

theorem rename (e : J ≃ I) :
    (m.grid I).Reindex (m.grid J)
      (renameCoord e α) (renameLabel e Unit) (m.W.wordRename e).inv := by
  have t := m.W.wordRename_on e
  have h : (m.W.wordRename e).Iso := Ob.iso_reTen ..
  have r : (m.L I).Arr (m.L J)
      (fun i => (m.s i).W.wordRename e) (m.W.wordRename e) :=
    Arr.reTen (fun _ => m.letter) e
  refine ⟨?_, h.inv, fun a => ?_, fun u => ?_⟩
  · wt
  · apply inv_square t h (Ob.Hom.on _) (Ob.Hom.on _)
    exact (r.comp (m.σ I _)).unique_of ((m.σ J _).comp r)
      (.of_forall fun i => (m.s i).rename_σ e a)
  · apply inv_square t h (Ob.Hom.on _) (Ob.Hom.on _)
    exact (r.comp (m.B I _)).unique_of ((m.B J _).comp r)
      (.of_forall fun i => (m.s i).rename_B e u)

theorem split (e : J ⊕ K ≃ I) :
    (m.grid I).IsProd (m.grid J) (m.grid K)
      (splitCoord e α) (splitLabel e Unit) (m.W.wordSplit e).inv := by
  have t := m.W.wordSplit_on e
  have h : (m.W.wordSplit e).Iso := Ob.iso_splitTen ..
  have r : (m.L I).Arr (m.L J * m.L K)
      (fun i => (m.s i).W.wordSplit e) (m.W.wordSplit e) :=
    Arr.splitTen (fun _ => m.letter) e
  refine ⟨?_, h.inv, fun a => ?_, fun u v => ?_⟩
  · wt
  · apply inv_square t h (Ob.Hom.on _) ((Ob.Hom.on _).mul (Ob.Hom.on _))
    exact (r.comp (m.σ I _)).unique_of (((m.σ J _).mul (m.σ K _)).comp r)
      (.of_forall fun i => (m.s i).split_σ e a)
  · apply inv_square t h (Ob.Hom.on _) ((Ob.Hom.on _).mul (Ob.Hom.on _))
    exact (r.comp (m.B I _)).unique_of (((m.B J _).mul (m.B K _)).comp r)
      (.of_forall fun i => (m.s i).split_B e u v)

theorem exists_valid : ∃ g : WordGrid m.W α Unit, g.Valid := by
  have t : m.W.id :ₒ m.W.word Unit ⟶ m.W := by rw [Ob.word_unary]; exact ⟨rfl,rfl⟩
  have h := (m.grid Unit).reindex_transport (unaryCoord α) (unaryLabel Unit) t (by simp)
  rw [show m.W.id.inv = m.W.id from m.W.iso_id.inv_eq_of_left rfl (comp_id rfl)] at h
  exact ⟨⟨_,fun I => m.grid I⟩, h, m.rename, m.split⟩

end Model

omit [UPTheory] [N.Reg] [N.Linear KB] [N.Compatible KB] in
theorem stage (α : Type) [Finite α] (h : ∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1)
    (n : ℕ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ s : Stage N α, s.n = n ∧ r - ε ≤ s.W.rk ∧ s.W.rk ≤ r := by
  let G := α → Γ.grid n.factorial
  let c : ℝ := ↑(Nat.card G)
  have hc : 0 < c := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨X,hX,hX'⟩ := h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos he hc) hX'
  let t := X.rk ^ k * c
  have ht : 0 < t := mul_pos (pow_pos hX _) hc
  have hsmall : t < ε := (lt_div_iff₀ hc).mp hk
  let l := ⌊r/t⌋₊
  let s : Stage N α := ⟨n,(X^k).cols (Fin l)⟩
  refine ⟨s,rfl,?_⟩
  have pow (j : ℕ) : (X^j).rk = X.rk ^ j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,Ob.rk_one]
    | succ j ih => rw [pow_succ,pow_succ,Ob.rk_mul,ih]
  have er : s.W.rk = l * t := by
    change (((X^k).cols (Fin l)).cols G).rk = _
    rw [Ob.rk_cols,Ob.rk_cols,Nat.card_fin,pow,mul_comm, mul_assoc]
  rw [er]
  refine ⟨sub_le_iff_le_add.mpr ?_, (le_div_iff₀ ht).mp (Nat.floor_le (div_pos hr ht).le)⟩
  have H : r < ((l : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  rw [add_mul,one_mul] at H
  exact (H.trans (by gcongr)).le

theorem rich (U : Ultrafilter ι) [FreeUl U]
    (h : ∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1) :
    GridRich (UP U (fun _ => N)) := by
  intro α _ r hr
  obtain ⟨n,hn⟩ := FreeUl.exists_tendsto (U := U)
  choose s hs hlo hhi using fun i => stage α h (n i) hr (ε := 1 / (↑(n i) + 1)) (by positivity)
  have hrk : Tendsto (fun i => (s i).W.rk) U (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo hhi
    simpa [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn).const_sub r
  let m : Model N α U := ⟨s,hn.congr (fun i => (hs i).symm), UP.Fits.of_tendsto hrk⟩
  obtain ⟨g,hg⟩ := m.exists_valid
  exact ⟨m.W,g,tendsto_nhds_unique (UP.ob_rk m.fits) hrk,hg⟩

public theorem gridRich_service : Service.{u} where
  rich := by
    intro ι _ U _ N _ _ _ _ _ _ _ h
    exact rich U h

end OAI.NumberTheory.BSD.RADCOM.C11.GridRich
