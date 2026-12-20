module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Local
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.H

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open Lookup

namespace Local
open Equiv
variable {I U : Type} {n : ℕ}

def row (e : Fin n × I ↪ U) (j : Fin n) : I ↪ U :=
  ⟨fun i => e (j,i),fun _ _ h => congrArg Prod.snd (e.injective h)⟩

def echo (e : Fin n × I ↪ U) (g : Op I) : Op U :=
  word (fun j => localize (row e j) g)

theorem quiet {u : U} (w : Fin n → Op U) (h : ∀ j x, w j x u = x u) (x) :
    word w x u = x u := by
  induction n with
  | zero => rw [word_zero]; rfl
  | succ _ ih => rw [word_succ,Perm.mul_apply,h]; exact ih _ (fun j => h _)

theorem echo_off (e : Fin n × I ↪ U) (g : Op I) (x) (u)
    (h : ∀ j i, u ≠ e (j,i)) : echo e g x u = x u :=
  quiet _ (fun j y => off g y (by rintro ⟨i,rfl⟩; exact h j i rfl)) _

theorem echo_at (e : Fin n × I ↪ U) (g : Op I) (x) (j i) :
    echo e g x (e (j,i)) = g (peek (row e j) x) i := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    let f : Fin n × I ↪ U := ⟨fun ji => e (ji.1.succ, ji.2),by
      rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using e.injective h⟩
    rw [echo,word_succ,Perm.mul_apply]
    induction j using Fin.cases with
    | zero =>
      change localize (row e 0) g (echo f g x) (row e 0 i) = _
      rw [at_bit]
      have q : peek (row e 0) (echo f g x) = peek (row e 0) x :=
        funext fun _ => echo_off _ _ _ _ (fun a b h => by simpa using e.injective h.symm)
      rw [q]
    | succ k =>
      rw [off]
      · exact ih f k
      rintro ⟨a,h⟩; simpa using e.injective h.symm

end Local

open NSA

/-- Bit embedding. -/
@[internal] def Patch (I U : Obj.{0}) : Obj := ★(I ↪ U)

variable {I U : Obj.{0}} {n : ℕˢ}

@[internal] def Patch.eval (e : Patch I U) (i : I) : U := ★(e i)

instance : CoeFun (Patch I U) (fun _ => I → U) := ⟨Patch.eval⟩

theorem patch_injective (e : Patch I U) : Function.Injective e := by
  unfold Function.Injective; standardize; exact e.injective

/-- Recoder acting within patch. -/
@[internal] def implant (e : Patch I U) (g : HPerm (Packet I)) : HPerm (Packet U) :=
  ★(Local.localize e g)

theorem implant_off (e : Patch I U) (g) (x u) (h : ∀ i, u ≠ e i) :
    implant e g x u = x u := by
  standardize with h; exact Local.off _ _ (by rintro ⟨i,rfl⟩; exact h i rfl)

/-- Many-copy patch. -/
abbrev FieldPatch (n : ℕˢ) (I U : Obj.{0}) := Patch (HFin n ×ᵢ I) U

@[internal] def slotAt (e : FieldPatch n I U) (j : HFin n) : Patch I U := ★(Local.row e j)

@[simp] theorem slotAt_apply (e : FieldPatch n I U) (j i) :
    slotAt e j i = e (ipair j i) := by standardize; rfl

@[internal] def echo (e : FieldPatch n I U) (g : HPerm (Packet I)) : HPerm (Packet U) :=
  ★(Local.echo e g)

@[internal] def echo_path (e : FieldPatch n I U) (g : HPerm (Packet I)) :
    HFin n ⟶ᵢ HPerm (Packet U) := ★(fun j => Local.localize (Local.row e j) g)

theorem echo_step (e : FieldPatch n I U) (g j) :
    echo_path e g j = implant (slotAt e j) g := by standardize; rfl

theorem echo_word (e : FieldPatch n I U) (g) : echo e g = hword (echo_path e g) := by
  standardize; rfl

theorem echo_off (e : FieldPatch n I U) (g x u) (h : ∀ j i, u ≠ slotAt e j i) :
    echo e g x u = x u := by standardize with h; exact Local.echo_off _ _ _ _ h

theorem echo_at (e : FieldPatch n I U) (g x j) (z : Packet I)
    (h : ∀ i, x (slotAt e j i) = z i) (i) :
    echo e g x (slotAt e j i) = g z i := by
  standardize with h
  have k : Local.peek (Local.row e j) x = z := funext h
  exact k ▸ Local.echo_at ..

/-- For a target menu element implanted in a patch and preserving the read partition
there, jointly permute data and (large) reading to allow implementing that transformation
on the reading via pure gates from the short menu. -/
@[mk_iff] structure Scripts (source : Menu I) (menu : Menu U) (m : ℕˢ) : Prop where
  size : HFinset.card menu ≤ hlength m (hcard I) + 1
  event {g} (req : g ∈ source) (e : Patch I U) (r : HFinset U) (s : HFinset I)
      (matchRead : ∀ i, e i ∈ r ↔ i ∈ s)
      (large : m*(m+1) + hcard I ≤ HFinset.card r)
      (pres : Preserves g s) :
    ∃ (σ : HPerm U) (w : HFin (hlength m (hcard I)) ⟶ᵢ HPerm (Packet U)),
      (∀ j, w j ∈ menu ∧ Pure (w j) (himage σ r)) ∧
      ∀ x u, u ∈ r → hword w (sew σ x) (σ u) = implant e g x u

theorem scripts [i : HFinite I] [u : HFinite U] (source : Menu I) (m : ℕˢ)
    (adm : HFinset.card source * 2^(hcard I) ≤ 2^m)
    (room : m*(m+1) + hcard I ≤ hcard U) :
    ∃ menu : Menu U, Scripts source menu m := by
  simp only [scripts_iff,Pure,Preserves]
  standardize with i u adm room
  obtain ⟨menu,a,b⟩ := Local.small_menu (U:=U) source m adm room
  refine ⟨menu,a,fun {g} req e r s eq n p => ?_⟩
  obtain ⟨σ,w,h,k⟩ := b g req e r s eq n p
  exact ⟨σ,w, fun j => ⟨(h j).1, (h j).2.1, .inr (h j).2.2⟩,k⟩

end OAI.NumberTheory.RankCircuits.XTR
