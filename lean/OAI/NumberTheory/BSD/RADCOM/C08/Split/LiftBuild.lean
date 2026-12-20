module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Lift
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Fitting
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Placed
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Label
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Finset

/-!
# Lift an operator (and hence finite measurement) after amplification
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Map Filter

namespace Lift

variable {C : Sheet}

section regular
open Sheet.Arr

theorem retract {i p s : C.Arr} (h : Exact i p) (m : i.Mono)
    (t : s :ₒ p.tgt ⟶ p.src) (e : p ⊚ s = p.tgt.id) :
    ∃ g : C.Arr, (g :ₒ i.tgt ⟶ i.src) ∧ g ⊚ i = i.src.id := by
  have mid := h.mid
  let d := p.src.id + (-s) ⊚ p
  have a : d.im ≤ i.im := by
    rwₒ [h.eq, ← comp_eq_zero_iff]
    unfold d
    rwₒ [comp_add, ← comp_assoc, comp_neg, e]
    simp [add_neg_arr]
  refine ⟨d.into i, by wt, ?_⟩
  apply m.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, comp_into m (by wt) a]
  unfold d
  rwₒ [add_comp, comp_assoc, (comp_eq_zero_iff mid).mpr h.eq.le,
    comp_zero, add_zero_arr, id_comp]
  simp


variable [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Complete] [C.Biexact]

set_option linter.unusedSectionVars false

theorem ampMono (h : EpiLift C) (f : C.Arr) (m : f.Mono) :
    ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ (g :ₒ f.tgt * S ⟶ f.src * S) ∧
      g ⊚ (f * S.id) = (f.src * S).id := by
  let p := f.tgt.proj f.im
  have hp : Exact f p := ⟨by wt,(Ob.ker_proj (by wt)).symm⟩
  obtain ⟨S,s,hS,t,e⟩ := h p (by wt)
  obtain ⟨g,on,c⟩ := retract (s := s) (hp.mul_id S) (by wt) (by simpa using t)
    (by simpa using e)
  exact ⟨S,g,hS,by simpa using on,by simpa using c⟩

theorem regular (h : EpiLift C) (f : C.Arr) :
    ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ (g :ₒ f.tgt * S ⟶ f.src * S) ∧
      (f * S.id) ⊚ g ⊚ (f * S.id) = f * S.id := by
  obtain ⟨p,i,mid,e,m,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨S,s,hS,t,a⟩ := h p e
  obtain ⟨T,u,hT,o,b⟩ := ampMono h (i * S.id) (by wt)
  have a' : (p * S.id * T.id) ⊚ (s * T.id) = (p.tgt * S * T).id := by
    rwₒ [← comp_mul_id, a, ← Ob.id_mul]
  have c : (i ⊚ p) * (S*T).id = (i * S.id * T.id) ⊚ (p * S.id * T.id) := by
    rwₒ [← comp_mul_id, ← comp_mul_id, mul_assoc, ← Ob.id_mul]
  refine ⟨S*T, (s * T.id) ⊚ u, by rw [Ob.rk_mul, hS,hT,one_mul], by wt, ?_⟩
  rwₒ [c, comp_assoc, comp_assoc, ← comp_assoc (g := s * T.id), a', id_comp,
    ← comp_assoc (g := i * S.id * T.id), b, id_comp]


end regular

variable [UPTheory]
  [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
  {F : (UP U (fun _ => C)).Map D} [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]

open UPLink
set_option linter.unusedSectionVars false

theorem liftMono (x : F.UPLink) {f : D.Arr} (t : f.tgt = x.tgt) (m : f.Mono) :
    ∃ (l : F.UPLink) (a : ι → C.Arr), (∀ i, a i :ₒ l.src i ⟶ x.src i) ∧ l.Arr x a f := by
  obtain ⟨A,h,r⟩ := x.cut_surj_all (t ▸ f.im_le_full)
  let a := fun i => (x.src i).incl (A i)
  obtain ⟨l,e,_,z⟩ := x.exists_mono (f := a) (X := fun i => (a i).src)
    (.of_forall fun i => by wt) ⟨rfl,t⟩ (.of_forall fun i => by wt) m
    ((x.cut_congr (.of_forall fun i => Ob.im_incl (h i))).trans r.eq)
  exact ⟨l,a,fun i => by rw [e]; wt, z⟩

/-- If a family represents the identity between two links, lift an inverse
family (also representing the identity) after amplification. -/
theorem liftInverse (h : EpiLift C) (x y : F.UPLink) {a : ι → C.Arr}
    (t : ∀ i, a i :ₒ x.src i ⟶ y.src i)
    (z : x.Arr y a y.tgt.id) :
    ∃ (s : F.UPLink), (∀ i, (s.src i).rk = 1) ∧
      ∃ b : ι → C.Arr, (∀ i, b i :ₒ (y*s).src i ⟶ (x*s).src i) ∧
        (y*s).Arr (x*s) b (y*s).tgt.id := by
  have : C.Biexact := ProductLength.biexact
  choose S b hS hb e using fun i => regular h (a i)
  let s := F.upLink (X := S) ⟨1, .of_forall fun i => (hS i).le⟩
  have w (i) : b i :ₒ (y*s).src i ⟶ (x*s).src i := by
    simpa only [(t i).src, (t i).tgt] using! hb i
  have r := (y*s).arr_self (x*s) (.of_forall w)
  have f := z.mul (Arr.id s)
  rw [← Ob.id_mul] at f
  have d := (f.comp (r.comp f)).unique_of f (.of_forall e)
  have hx : y.tgt = x.tgt := z.src
  have on := r.on
  rwₒ [Arr.comp_id, Arr.id_comp] at d
  rw [d] at r
  exact ⟨s,hS,b,w,r⟩

theorem liftRight (h : EpiLift C) (x : F.UPLink) (d : x.tgt.End) :
    ∃ s : F.UPLink, (∀ i, (s.src i).rk = 1) ∧
      ∃ a, Tracks (x*s) a ((Slot.right x.tgt s.tgt).op d) := by
  obtain ⟨l,a,t,z⟩ := liftMono (x.plus x) (f := x.tgt.id.pair d.arr)
    (by wt) (x.tgt.mono_id.pair_left _)
  have p := (Arr.fst x x).comp z
  have q := (Arr.snd x x).comp z
  rwₒ [Arr.fst_comp_pair] at p
  rwₒ [Arr.snd_comp_pair] at q
  obtain ⟨s,hS,b,w,r⟩ := liftInverse h l x (fun i => by have := t i; wt) p
  have e := (q.mul (Arr.id s)).comp r
  rwₒ [Arr.comp_id] at e
  exact ⟨s,hS, fun i => ⟨((x.src i).snd _ ⊚ a i) * (s.src i).id ⊚ b i,
    by have := w i; wt⟩, e⟩

theorem liftAmp (h : EpiLift C) (x : F.UPLink) (d : (x*x).tgt.End) :
    ∃ s : F.UPLink, (∀ i, (s.src i).rk = 1) ∧
      ∃ a, Tracks (x*s*(x*s)) a ((Slot.amp x.tgt s.tgt).op d) := by
  obtain ⟨s,hS,a,t⟩ := liftRight h _ d
  have sw : (x*x*s).Arr (x*s*x) (fun i => (x.src i).id * (x.src i).swap (s.src i))
      (x.tgt.id * x.tgt.swap s.tgt) := by
    rw [mul_assoc, mul_assoc]
    exact (Arr.id x).mul (.swap x s)
  have e := (Placed.ofIso sw (fun _ => by wt) (fun _ => by wt)).op t
  exact ⟨s,hS,_,(Placed.ofEq (mul_assoc (x*s) x s)).op ((Placed.right _ s).op e)⟩


variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {Y Z : D.Ob}

def code (n : I ↪ ℕ) (P : Label Y.End I) : Y.End :=
  ∑ i, ↑(n i) * P.event {i}

theorem op_code (n : I ↪ ℕ) (P : Label Y.End I) (s : Slot Y Z) :
    s.op (code n P) = code n (s.lab P) := by
  simp [code]

theorem le_ker (n : I ↪ ℕ) (P : Label Y.End I) (j : I) :
    P.cut {j} ≤ (code n P - ↑(n j)).arr.ker := by
  have h : (code n P - ↑(n j)) * P.event {j} = 0 := by
    rw [code, sub_mul, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_assoc, (P.event_idem _).eq, sub_self]
    · intro i _ hij
      rw [mul_assoc, P.event_ortho (by simpa), mul_zero]
    · simp
  exact (Arr.comp_eq_zero_iff (by wt)).mp (by simpa using congrArg Ob.Hom.arr h)


theorem decode [FittingTask] [Nonempty I]
    (char : ℚ →+* (1 : C.Ob).End)
    (x : F.UPLink) (n : I ↪ ℕ) (P : Label x.tgt.End I)
    {a} (t : Tracks x a (code n P)) :
    ∃ Q : ∀ i, Label (x.src i).End I,
      ∀ A, x.Arr x (fun i => (Q i).proj A) (P.proj A) := by
  classical
  choose Q hQ _ using fun i => FittingTask.decode char (a i) n
  have le (A : Set I) {u} (h : x.Cut (fun i => (Q i).cut A) u) :
      P.cut A ≤ u := by
    rw [← A.coe_toFinset, P.cut_finset]
    refine Finset.sup_le fun j hj => (le_ker n P j).trans ?_
    exact (t.sub (Tracks.natCast x (n j))).arr.ker.mono h (.of_forall fun i =>
      (hQ i j).trans ((Q i).cut_mono .of_discrete (Set.singleton_subset_iff.mpr (by simpa using hj))))
  refine ⟨Q, fun A => ?_⟩
  obtain ⟨q,r⟩ := Tracks.exists_op x (fun i => (Q i).event A)
  have m : MeasurableSet A := .of_discrete
  have id : IsIdempotentElem q :=
    Ob.Hom.ext ((r.mul r).arr.unique_of r.arr (.of_forall fun i =>
      congrArg Ob.Hom.arr ((Q i).event_idem A).eq))
  have e := (Ob.Hom.proj id).uniq (P.isProj A) (le A r.arr.im)
    ((P.ker_proj m).le.trans (le Aᶜ (r.arr.ker.congr (.of_forall fun i => (Q i).ker_proj m))))
  rw [← e]
  exact r.arr

end Lift

public theorem liftTask [UPTheory] [FittingTask] : LiftTask where
  lift := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ _ char h X I _ _ _ _ P
    let n : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans (Fin.valEmbedding)
    obtain ⟨S,hS,a,t⟩ := Lift.liftAmp h X (Lift.code n P)
    erw [Lift.op_code] at t
    exact ⟨S,hS,Lift.decode char _ n _ t⟩

end OAI.NumberTheory.BSD.RADCOM.Split
