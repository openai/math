module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Net
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.SimOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Inserting a point

Given a trivalent circuit certificate with at least one witness, we can
expose a selected accepting witness as an extra branch of weight 1.
Thus we may add a point tensor cheaply. In the empty case this is easier.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {α β : Type} [View α] [View β] [Fintype β] {c b d : ℕ}

namespace Easy

lemma bit {t : ℚ} (h : |t| = 1) :
    Easy 2 (fun s : Bool => if s then t else 1) := by
  rcases (abs_eq (by decide)).mp h with rfl|rfl
  · simpa using Easy.bool.mono (show 1 ≤ 2 by decide)
  · exact Easy.bool.mulSign Wired.id

lemma anchor_point {y : β → ℚ} (hy : Easy c y) (t : β) (ht : |y t| = 1)
    (p : β → α) (wp : Wired p) (a : α) (bα : Thin b α) (bβ : Thin d β)
    [DecidableEq α] :
    Easy (2+c+(2*d+1)+3*b)
      (fun i => (∑ z, if p z = i then y z else 0) + if a = i then 1 else 0) := by
  classical
  let allow (v : Bool × β) := v.1 = true → v.2 = t
  have chk : Runs (2*d+1) (fun v => decide (allow v)) := by
    have h : Reads (2*d) id (fun v : Bool × β => decide (v.2 = t)) :=
      ((Reads.wired id (Wired.id.snd.pair (.const t))).trans
        (Honors.eq (bβ.fits _)).reads).mono (by omega)
    have k := (((Reads.wired id Wired.id.fst).pair h).trans
      (Honors.binary (fun v => !v.1 || v.2) _).reads).mono
        (show _ ≤ 2*d+1 by omega)
    simpa [Runs, allow] using k
  have m : Runs (3*b) (fun v : Bool × β => if v.1 then a else p v.2) :=
    ((Reads.wired id (Wired.id.fst.pair ((Wired.const a).pair (wp.comp Wired.id.snd)))).trans
      (Honors.ite _ (bα.fits _)).reads).mono (by omega)
  convert (((bit ht).tensor hy).filter_runs chk).map_runs m using 1
  funext i
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have sq : y t * y t = 1 := by
    rcases (abs_eq (by decide)).mp ht with h|h <;> simp [h]
  congr 1
  · rw [Finset.sum_eq_single t]
    · simp [allow, sq]
    · intro z _ h; simp [allow,h]
    · simp
  · simp [allow]

open Cir

public lemma add_point [Fintype α] [DecidableEq α] {x : α → ℚ}
    (h : Easy c x) (sm : Thin b α) (a : α) :
    Easy (16*(c+b+1)) (fun i => x i + if a = i then 1 else 0) := by
  classical
  obtain ⟨W,_,r,v,T,rfl⟩ := easy_frame.mp h
  cases isEmpty_or_nonempty W with
  | inl _ => simpa [mass] using (point a).mono (Nat.zero_le (16*(c+b+1)))
  | inr nw =>
    obtain ⟨ω₀⟩ := nw
    have e0 := Frame.abs T ω₀
    obtain ⟨n,F,l,hv,p⟩ := T
    let key (ω : W) (i : F.ports) := i.val ω ()
    let y ω := (r ω,key ω)
    have E : Trace c y v := by
      refine ⟨n,F,l,hv,?_⟩
      rintro _ (⟨s,k,rfl⟩|⟨_,⟨i,_,rfl,rfl⟩,rfl⟩)
      · exact p s k
      · exact i.property
    have inj : Function.Injective y :=
      fun ω w he => F.unique _ _ (fun i hi =>
        funext (fun _ => congrFun (Prod.mk.inj he).2 ⟨i,hi⟩))
    have hz : |mass y v (y ω₀)| = 1 := by
      rw [mass,Finset.sum_eq_single ω₀]
      · simpa using e0
      · intro ω _ ne; exact _root_.ite_eq_right (inj.ne ne)
      · simp
    have s : Thin (Fintype.card F.ports * 1) (F.ports → Bool) := Thin.pi (fun _ => .bool)
    have bnd := F.size_ports l n
    convert (anchor_point E.easy _ hz Prod.fst Wired.id.fst a sm (sm.prod s)).mono
      (show _ ≤ 16*(c+b+1) by omega) using 1
    funext i
    exact congrArg (· + _) (congrFun (mass_map y v Prod.fst) i).symm

end Easy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
