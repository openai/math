module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Reduction
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
Product block resolutions. A pair of blocks with different parent
has zero joint projection by central zones.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Sheet Ob Arr Coh

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma sum_prod {C : Sheet} (A : C.Ob) (f : ι × κ → C.Arr) :
    A.sumAll A f = A.sumAll A (fun i => A.sumAll A (fun j => f (i,j))) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [sumAll_apply', Fintype.sum_prod_type, sumAll_apply]
  · simp_rw [sumAll_apply']
  · exact fun _ => ⟨rfl,rfl⟩

public lemma Resolves.mul {C : Sheet} [C.Tensor] {A A' : C.Ob}
    {f : ι → C.Arr} {g : κ → C.Arr} (hf : Resolves A f) (hg : Resolves A' g) :
    Resolves (A*A') (fun p : ι × κ => f p.1 * g p.2) where
  typed p := (hf.typed p.1).mul (hg.typed p.2)
  idem p := by
    have := hf.typed p.1
    have := hg.typed p.2
    rwₒ [← comp_mul_comp, hf.idem, hg.idem]
  orth {p q} h := by
    have := hf.typed p.1
    have := hf.typed q.1
    have := hg.typed p.2
    have := hg.typed q.2
    rwₒ [← comp_mul_comp]
    by_cases e : p.1 = q.1
    · rwₒ [hg.orth (show p.2 ≠ q.2 from fun e' => h (Prod.ext e e')), mul_zero_arr]
      congr 1 <;> wt
    · rwₒ [hf.orth e, zero_mul_arr]
      congr 1 <;> wt
  sum := by
    rw [sum_prod,id_mul,← hf.sum, ← hg.sum, sumAll_mul hf.typed ⟨rfl,rfl⟩]
    exact sumAll_congr _ _ fun i => (mul_sumAll (hf.typed i) hg.typed).symm

variable [BackAPI] {W : Coh} [W.Zonal]

public lemma red_mul (A B : W.C.Ob) : red W (A * B) = red W A * red W B := by
  unfold red Place.bred
  rw [← Place.red_mul_red, Ob.back_mul]

public lemma redArr_mul (f g : W.C.Back.Arr) :
    redArr W (f * g) = redArr W f * redArr W g := by
  unfold redArr Place.bredArr
  rw [Arr.front_mul, ← Place.redArr_mul_redArr, Arr.back_mul]

public lemma redArr_on {f : W.C.Back.Arr} {A B : W.C.Ob} (hf : f :ₒ A.back ⟶ B.back) :
    redArr W f :ₒ red W A ⟶ red W B := (W.place none).bredArr_on 2 hf

private def zone (s : Zone none) (A : W.C.Ob) : W.C.Back.Arr :=
  (W.project s (red W A).front).back

private lemma zone_on (s : Zone none) (A : W.C.Ob) :
    zone s A :ₒ red W A ⟶ red W A := by
  unfold zone; have := W.project_on s (red W A).front; wt

omit [BackAPI] in
private lemma red_local (A : W.C.Ob) : (W.place none).Local (red W A).front := by
  rw [red, Place.front_bred]
  exact Place.local_red _ (by norm_num) _

private lemma zone_left (s : Zone none) (A B : W.C.Ob) :
    zone s (A*B) = zone s A * (red W B).id := by
  unfold zone
  rw [red_mul, Ob.front_mul, W.project_left s (red_local A),
    Arr.back_mul, back_id, Ob.back_front]

private lemma zone_right (s : Zone none) (A B : W.C.Ob) :
    zone s (A*B) = (red W A).id * zone s B := by
  unfold zone
  rw [red_mul, Ob.front_mul, W.project_right s (red_local B),
    Arr.back_mul, back_id, Ob.back_front]

private lemma zone_disjoint {s t : Zone none} (A : W.C.Ob) (d : Disjoint s t) :
    zone s A ⊚ zone t A = (red W A).zero (red W A) := by
  unfold zone
  have := W.project_on t (red W A).front
  have := W.project_on s (red W A).front
  rwₒ [← back_comp, ← W.project_inf (red_local A), d.symm.eq_bot,
    W.project_bot (red_local A), back_zero_arr, Ob.back_front]

namespace Blocks
variable {σ : Type} {Z : σ → Zone none} {A A' : W.C.Ob}
  (B : Blocks W Z A ι) (B' : Blocks W Z A' κ)

public def times : Blocks W Z (A*A') (ι × κ) where
  op p := B.op p.1 * B'.op p.2
  parent p := B.parent p.1
  resolves := by
    rw [red_mul]
    exact B.resolves.mul B'.resolves
  sub p := by
    have := zone_on (Z (B.parent p.1)) A
    have := B.resolves.typed p.1
    have := B'.resolves.typed p.2
    change zone _ _ ⊚ _ = _
    rwₒ [zone_left, ← comp_mul_comp, id_comp, zone, B.sub]

public lemma times_op (p) : (times B B').op p = B.op p.1 * B'.op p.2 := by rfl

public lemma times_parent (p) : (times B B').parent p = B.parent p.1 := by rfl

public lemma times_zero (p : ι × κ) (orth : Pairwise (Function.onFun Disjoint Z))
    (hne : B.parent p.1 ≠ B'.parent p.2) :
    (times B B').op p = (red W (A*A')).zero (red W (A*A')) := by
  let s := Z (B.parent p.1)
  let t := Z (B'.parent p.2)
  let f := (times B B').op p
  have hs : zone s (A*A') ⊚ f = f := (times B B').sub p
  have ht : zone t (A*A') ⊚ f = f := by
    have := zone_on t A'
    have := B.resolves.typed p.1
    have := B'.resolves.typed p.2
    unfold f t
    rwₒ [zone_right,times_op,← comp_mul_comp,id_comp,zone,B'.sub]
  have := zone_on s (A*A')
  have := zone_on t (A*A')
  have hf : f :ₒ red W (A*A') ⟶ red W (A*A') := (times B B').resolves.typed p
  change f = _
  have hd : Disjoint s t := orth hne
  rwₒ [← hs, ← ht, ← comp_assoc, zone_disjoint _ hd, zero_comp, hf.src]

end Blocks
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
