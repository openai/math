module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Program

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX

namespace Runs
variable {I P : NSA.Obj.{0}} {V : (C z).Obj}

/-- Compiling a lattice schematic onto clamped inputs. -/
theorem compile [tp : Testable P] {f : P → (I → V.Sub) → V.Sub}
    (h : HX.Obj.Schematic f) :
    Runs (fun p x => (f p (fun i => V.hull (x i))).zone) := by
  induction h generalizing tp with
  | read h =>
    exact ((read h).inf (const (u := fun _ => V.num) (by legal))).sup
      (const (u := fun _ => V.den) (by legal))
  | const h => exact const (by legal)
  | inf _ _ a b => exact a.inf b
  | sup _ _ a b => exact a.sup b
  | @join P J _ f h ih =>
    have lf := h.legal
    refine output (((many (fun p i x => (f p i (fun j => V.hull (x j))).zone) ih).image
      (codiag J V.wire)).sup (const (u := fun _ => V.den) (by legal))) ?_
    intro p x hx
    have k : Legal (fun i => f p i (fun j => V.hull (x j))) := by
      let g := fun y : P ×ᵢ J => f (ifst y) (isnd y)
      have : Legal g := lf
      have : Legal (fun i => g (ipair p i) (fun j => V.hull (x j))) := by legal
      simpa [g] using this
    beta_reduce
    rw [HX.Obj.Sub.join_eq k,Hom.codiag, Descends.zone_image,HX.Obj.Sub.zone_pi]

private theorem trace_stamps (N : ℕˢ) {T : NSA.Obj}
    (k : (HFin (N+1) ×ᵢ I) ⟶ᵢ ((I ⟶ᵢ T) ⟶ᵢ T)) (s : I ⟶ᵢ T) :
    ∃ t : ℕˢ ⟶ᵢ (I ⟶ᵢ T), t 0 = s ∧
      ∀ (n : HFin (N+1)), hval n < N → ∀ i,
        t (hval n+1) i = k (ipair n i) (t (hval n)) := by
  standardize
  refine ⟨Nat.rec s (fun n t => if h : n < N+1 then fun i => k (⟨n,h⟩,i) t else t),rfl,?_⟩
  intro n _ i
  have succ (t : I → T) : (if h : n.val < N+1 then fun j => k (⟨n,h⟩,j) t else t) i =
      k (n,i) t := by rw [dite_eq_left n.isLt]
  exact succ (@Nat.rec (fun _ => I → T) s _ n.val)

private theorem hull_eq (W : V.Sub) : V.hull W.zone = W := by
  apply HX.Obj.Sub.zone_injective
  exact Eq.trans (congrArg (· ⊔ V.den) (inf_eq_left.mpr W.hi)) (sup_eq_left.mpr W.lo)

@[internal] private def cap (N : ℕˢ) (c k : ℝˢ) (t : ℕˢ) : ℝˢ :=
  c + (min t N : ℕˢ) * k

end Runs
open Runs

/-- Iterate by internal recursion on stamps. Internal induction checks
validity following depth schedule (not checking semantic values internally). -/
theorem idc (V : (C z).Obj) (N : ℕˢ) (lt : (N:ℝˢ) ≼ z.A) : V.IDC N := by
  intro I tp x hx f hf
  have : z.G.Small (HFin (N+1)) :=
    ⟨by standardize; infer_instance,
     by rw [show (hcard (HFin (N+1)) : ℝˢ) = (N:ℝˢ)+1 from by standardize; simp]; trop⟩
  have a : HX.Obj.Schematic (fun p : HFin (N+1) ×ᵢ I => f (hval (ifst p)) (isnd p)) := by
    simpa using hf.reindex (a:= fun p => ipair (hval (ifst p)) (isnd p)) (by legal)
  obtain ⟨m,k,r,hm,hk,run⟩ := compile a
  obtain ⟨M,s,hs,y⟩ := Stamp.present (U := fun i => (x i).zone) (by legal) (by legal)
  obtain ⟨t,z0,step⟩ := trace_stamps N r (opack s)
  let c := max m (z.A * M)
  let d := cap N c k
  have bounds (n) : m ≤ d n ∧ d n ≼ z.A := by
    unfold d cap c
    have : 0 ≤ (min n N : ℕˢ) ∧ ((min n N : ℕˢ) : ℝˢ) ≤ (N:ℝˢ) := by standardize; simp
    have : 0 ≤ ((min n N : ℕˢ) : ℝˢ) := by standardize; positivity
    exact ⟨(le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg this hk.1)),
      by trop [std_nat M]⟩
  have init (i) : Stamp.Calls (t 0 i) (d 0) (x i).zone := by
    rw [z0, opack_apply hs,show d 0 = c from by unfold d; generalize c = v; standardize; simp]
    exact (y i).mono (le_max_right ..)
  have fallback (n i) := (Stamp.valid_ensure (hm.1.trans (bounds n).1) (t n i)).ready (bounds n).2
  let U := fun n i => (Stamp.ensure (d n) (t n i)).batch.zone (fallback n i)
  let w := fun n i => V.hull (U n i)
  have calls {n i} (h : Stamp.Valid (d n) (t n i)) : Stamp.Calls (t n i) (d n) (U n i) :=
    ⟨h.ready (bounds n).2,h.2, by simp [U,Stamp.ensure,h]⟩
  have agrees {n i} {W : V.Sub} (h : Stamp.Calls (t n i) (d n) W.zone) :
      w n i = W :=
    (congrArg V.hull ((calls h.valid).eq.symm.trans h.eq)).trans (hull_eq W)
  have nxt (n) (hn : n < N) (h : ∀ i, Stamp.Valid (d n) (t n i)) (i) :
      Stamp.Calls (t (n+1) i) (d (n+1)) (f n i (w n)).zone := by
    have : d (n+1) = d n + k := by
      unfold d; generalize c = v; standardize with hn
      rw [min_eq_left hn, min_eq_left hn.le, Nat.cast_add,Nat.cast_one]; ring
    rw [this]
    obtain ⟨j,rfl⟩ : ∃ j : HFin (N+1), n = hval j := by
      standardize with hn; exact ⟨⟨_,Nat.lt_succ_of_lt hn⟩,rfl⟩
    rw [step j hn]
    simpa only [ifst_ipair,isnd_ipair] using!
      run (ipair j i) (t (hval j)) _ (U (hval j)) (bounds _).1 (fun i => calls (h i))
  have valid : ∀ n ≤ N, ∀ i, Stamp.Valid (d n) (t n i) := by
    have start := fun i => (init i).valid
    have succ := fun n hn h i => (nxt n hn h i).valid
    standardize with start succ
    intro n h
    induction n with
    | zero => exact start
    | succ n ih => exact succ n h (ih (Nat.le_of_lt h))
  exact ⟨w,by unfold w U d; legal,funext (fun i => agrees (init i)),
    fun n h i => agrees (nxt n h (valid _ h.le) i)⟩
