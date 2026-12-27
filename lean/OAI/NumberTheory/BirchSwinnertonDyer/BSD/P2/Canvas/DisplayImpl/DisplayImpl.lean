module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Carry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Canvas.DisplayImpl

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology

variable {F L : Level}

/-- Relative basis, as a block of Qbar coefficients. -/
public structure Deck (F L : Level) where
  d : ℕ
  degree : F.degree * d = L.degree
  le : F ≤ L
  r : Fin d → Qbar
  mem (i) : r i ∈ L.toIntermediateField
  ind : LinearIndependent F r

public theorem Deck.nonempty (h : F ≤ L) : Nonempty (Deck F L) := by
  let : Algebra F L := (Level.incl h).toAlgebra
  have : IsScalarTower F L Qbar := .of_algebraMap_eq fun _ => rfl
  let b := Module.finBasis F L
  let g := IsScalarTower.toAlgHom F L Qbar
  exact ⟨⟨_,Module.finrank_mul_finrank ..,h,fun i => b i,fun i => (b i).2,
    b.linearIndependent.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩⟩

theorem Deck.inj (D : Deck F L) {x y : Fin D.d → Qbar}
    (hx : ∀ i, x i ∈ F.toIntermediateField) (hy : ∀ i, y i ∈ F.toIntermediateField)
    (h : ∑ i, x i * D.r i = ∑ i, y i * D.r i) (i) : x i = y i := by
  let g (i) : F := ⟨_,sub_mem (hx i) (hy i)⟩
  have hz : ∑ j, g j • D.r j = 0 := by
    change ∑ j, (x j - y j) * D.r j = 0
    simp only [sub_mul,Finset.sum_sub_distrib,h,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (Fintype.linearIndependent_iff.mp D.ind g hz i))

theorem bound_const {r : Qbar} (σ : Scale) (I : ℕ → Type)
    (hr : r ∈ L.toIntermediateField) :
    Bound σ L 0 (fun n (_ : I n) => r) where
  mem := Eventually.of_forall fun _ _ => hr
  point v ε hε := (σ.le_rad hε (v.abs r)).mono fun n hn _ => by simpa
  outside := by
    let p := (Pole.growth r)⁺
    refine ⟨p.finite_baseSupport.toFinset,Eventually.of_forall fun _ _ v hv => ?_⟩
    have h : p (.inl v) = 0 := by
      by_contra h'
      exact hv ((Set.Finite.mem_toFinset _).mpr (Pole.mem_baseSupport h'))
    exact (Pole.fits_posPart_growth r v).trans (by rw [h,Real.exp_zero])

theorem bound_sum {σ : Scale} {I : ℕ → Type} {J : Type} [Fintype J] {p : Pole}
    {x : J → ∀ n, I n → Qbar} (h : ∀ j, Bound σ L p (x j)) :
    Bound σ L p (fun n i => ∑ j, x j n i) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Bound.zero (σ := σ) (F := L) (p := p) (I := I))
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _).add ih

/-- Target canvas. -/
public abbrev target (C : Canvas) (L : Level) : Canvas := ⟨C.u, L, 1, zero_lt_one⟩

variable {C : Canvas} {ι : Type}

@[instance_reducible, expose] public def Deck.copies (D : Deck C.F L) (ι : Type) :
    Copies (C.scale ι) ((target C L).scale ι) where
  blocks := ⟨fun _ => Fin D.d⟩
  factor := C.c
  pos := C.c_pos
  same := rfl
  k := rfl
  limit := by
    apply tendsto_const_nhds.congr
    intro n
    rw [eq_div_iff (((target C L).scale ι).s_pos n).ne',scale_s,scale_s]
    change C.c * (_ * ((L.degree : ℝ) * 1)) = _ * (Fintype.card (Fin D.d) : ℝ)
    rw [Fintype.card_fin,← D.degree,Nat.cast_mul]
    ring

namespace Deck
variable {p s : Pole} (D : Deck C.F L) (A : ℕ → Qbar) (J : ℕ → Type)

/-- Assemble d blocks with the relative basis and a balancing factor. -/
def assemble (n) : (Fin D.d → J n → Qbar) →+ (J n → Qbar) where
  toFun x j := (∑ b, x b j * D.r b) * A n
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [add_mul,Finset.sum_add_distrib]

theorem faithful (n) (hA : A n ≠ 0) :
    Set.InjOn (D.assemble A J n) {x | ∀ b j, x b j ∈ C.F.toIntermediateField} := by
  intro x hx y hy h
  funext b j
  exact D.inj (fun b => hx b j) (fun b => hy b j)
    (mul_right_cancel₀ hA (congrFun h j)) b

theorem safe (hA : ScalarBound ((target C L).scale ι) L s A)
    {I : Index} {x : ∀ n, I n → Fin D.d → J n → Qbar}
    (hx : BB (C.scale ι) C.F p ((D.copies ι).flat x)) :
    BB ((target C L).scale ι) L (p+s) (fun n i => D.assemble A J n (x n i)) := by
  let y (b : Fin D.d) (n) (i : I n × J n) := x n i.1 b i.2 * D.r b
  have hy (b) : Bound ((target C L).scale ι) L p (y b) := by
    have ht := ((D.copies ι).resize_bound hx).extend D.le
    rw [← add_zero p]
    exact (ht.reindex (fun n (i : I n × J n) => ((i.1,b),i.2))).mul (bound_const _ _ (D.mem b))
  exact (bound_sum hy).mul (Bound.reindex hA (fun _ _ => ()))

theorem square [∀ n, Fintype (J n)] (K : ℕ → Type) (n)
    (M : Matrix (K n) (J n) Qbar) (x) :
    D.assemble A K n (fun b => M.mulVec (x b)) = M.mulVec (D.assemble A J n x) := by
  funext k
  change (∑ b, (∑ j, M k j * x b j) * D.r b) * A n =
      ∑ j, M k j * ((∑ b, x b j * D.r b) * A n)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

public def carry [Fintype ι] [DecidableEq ι] (P : ι → Pencil) (a : ι → ℚ)
    (hs : s.Valid L) (hw : s.width = 0) :
    Carry (D.copies ι) s id P a a := by
  let A := fun n => balance L s (((target C L).scale ι).k n)
  have hA := (balance_spec hs hw).scalarBound ((target C L).scale ι)
  have ha (n) : A n ≠ 0 := (balance_spec hs hw).nonzero _
  refine ⟨D.le,hs,hw,?_,D.assemble A (Box P a),?_,?_,?_⟩
  · change volume a⁺ / C.c * C.c = volume a⁺ / 1
    rw [div_mul_cancel₀ _ C.c_pos.ne', div_one]
  · exact fun hp => ⟨hp,(hp.mono D.le).add hs,D.safe _ _ hA⟩
  · exact Eventually.of_forall fun n => D.faithful _ _ _ (ha n)
  · intro i t
    refine ⟨D.assemble A (C.slice P a i t),?_,?_,?_⟩
    · exact fun hp => ⟨hp,(hp.mono D.le).add hs,D.safe _ _ hA⟩
    · exact Eventually.of_forall fun n => D.faithful _ _ _ (ha n)
    · exact fun x n z => D.square A (C.coords P a) (C.slice P a i t) n (C.blade P a i t x n) z

public lemma natural [Fintype ι] [DecidableEq ι] (P : ι → Pencil) (a b : ι → ℚ)
    (hs : s.Valid L) (hw : s.width = 0) (n)
    (M : Matrix (C.coords P b n) (C.coords P a n) Qbar) (z) :
    (D.carry P b hs hw).move n (fun j => M.mulVec (z j)) =
      M.mulVec ((D.carry P a hs hw).move n z) :=
  D.square _ (C.coords P a) (C.coords P b) n M z

end Deck

variable [Fintype ι] [DecidableEq ι] {P : ι → Pencil}
  [∀ i, (P i).IsArith] {p q : Pole} {e : Term (Marker P)}

theorem rise (h : C.F ≤ L) (hp : p.Valid C.F) (hq : q.Valid L) (hw : q.width = p.width)
    (a : ι → ℚ) (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t : ℝ) :
    (target C L).levelLength P a q e t =
      size ((e.eval (C.mark P a p)).level t) * C.c := by
  have het : ∀ m ∈ e.vars, m.AtLevel L := by
    intro m hm
    specialize he m hm
    cases m with
    | pin => exact fun hd => Pole.AtLevel.mono (he hd) h
    | jet => exact Pencil.GoodPoint.mono he h
  obtain ⟨D⟩ := Deck.nonempty h
  let A := D.carry P a (hq.sub (hp.mono h)) (by rw [Pole.width_sub,hw,sub_self])
  rw [levelLength_eq (C := target C L) hq het]
  have ht := A.size_eval hp e he t
  rw [Term.eval_rename, add_sub_cancel] at ht
  have hid : Marker.map (P := P ∘ id) (Q := P) id (fun _ => rfl) = id := by
    funext m; cases m <;> rfl
  rw [hid] at ht
  exact ht

public theorem size_eval (a : ι → ℚ) (hp : p.Valid C.F) (he : ∀ m ∈ e.vars, m.AtLevel C.F)
    (t : ℝ) :
    size ((e.eval (C.mark P a p)).level t) =
      volume a / C.c * reference C.u P a p.width e t := by
  by_cases hv : volume a = 0
  · have : ¬ ∀ i, 0 < a i := fun h => (volume_pos h).ne' hv
    push Not at this
    obtain ⟨i,hi⟩ := this
    rw [hv,zero_div,zero_mul,eq_bot_of_nonpos (U := (e.eval (C.mark P a p)).level t) hi,size_bot]
  have ht : Tendsto
      (fun L => (target C L).levelLength P a (p.width • Pole.H) e t)
      atTop (𝓝 (size ((e.eval (C.mark P a p)).level t) * C.c)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop C.F] with L h
    exact (rise h hp (Pole.Valid.H.smul _) (by simp) a he t).symm
  rw [reference,ht.limUnder_eq]
  have := C.c_pos.ne'
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.DisplayImpl
