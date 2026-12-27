module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.NoethPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Glue

/-!
Embedding in finite pushforward of a constant sheaf.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

set_option autoImplicit false

public section

namespace BSD.Moon.Box.Noeth

open Land

variable {X Y Z : Land} {A : Box X} {T : Type} [AddCommGroup T]

/-- Compactness for joint detection. Decreasing family of
subcomplexes meeting in zero pointwise: already zero at one index. -/
theorem detects {I : Type*} [Nonempty I] (n : Noeth A)
    (fin : ∀ x, Finite (A.stalk x))
    (S : I → A.Sub) (d : Directed (· ≥ ·) S)
    (sep : ∀ x t, (∀ i, t ∈ S i x) → t = 0) : ∃ i, S i = ⊥ := by
  suffices ∃ i, ∀ x, S i x ≤ ⊥ by
    exact this.imp fun _ h => bot_unique h
  refine Patch.bound _ ?_ ?_
  · intro i j; obtain ⟨k,h,g⟩ := d i j
    exact ⟨k,fun x => le_trans (h x),fun x => le_trans (g x)⟩
  · intro x
    let NE := {t : A.stalk x // t ≠ 0}
    have (t : NE) : ∃ i, t.val ∉ S i x :=
      not_forall.mp (fun h => t.2 (sep x _ h))
    choose g e using this
    have := fin x
    obtain ⟨i,h⟩ := d.finite_le g
    have k (t : (S i).sub.stalk x) : t.val = 0 :=
      by_contra fun c => e ⟨t.val,c⟩ (h ⟨_,c⟩ x t.2)
    refine ⟨_,i,(n.sub (S i)).zero_locus,
      ⟨fun a b => Subtype.ext ((k a).trans (k b).symm)⟩,
      fun y m t ht => ?_⟩
    exact congrArg Subtype.val ((show Subsingleton _ from m).elim ⟨t,ht⟩ 0)

private def Witness (T : Type) [AddCommGroup T] (f : Y ⟶ X) (S : A.Sub) :=
  ∃ (u : (pull f A).raw (constant Y T)) (c : u.Closed 0),
    ((cartPush f _).closed_lift c).ker = S

/-- Kernel increases under restriction of the witness. -/
private theorem ker_le {f : Y ⟶ X} (g : Z ⟶ Y)
    {u : (pull f A).raw (constant Y T)} (c : u.Closed 0) :
    ((cartPush f _).closed_lift c).ker ≤
      ((cartPush (g ≫ f) (constant Z T)).closed_lift (c.rp g)).ker := by
  let k := cartPush (g ≫ f) (constant Z T)
  let h := cartPush f (constant Y T)
  have e : k.lift (rp g u) = (k.lift (rp g (revPush f (constant Y T)))).comp (h.lift u) := by
    rw [← k.lift_comp]
    exact congrArg (k.lift) (congrArg (rp g) (h.fac u).symm)
  intro x t m
  change k.lift _ x t = 0
  rw [e,raw.comp_apply, Plate.DG.iHom.comp_apply,
    (show h.lift u x t = 0 from m), map_zero]

private def Good (T : Type) [AddCommGroup T] (S : A.Sub) :=
  ∃ (Y : Land) (f : Y ⟶ X), FinMap f ∧ Witness T f S

open sum in
private theorem combine {j : Y.sum Z ⟶ X} {S R : A.Sub}
    (hj : FinMap j) (a : Witness T (inl ≫ j) S) (b : Witness T (inr ≫ j) R) :
    ∃ K : {S : A.Sub // Good T S}, K.1 ≤ S ∧ K.1 ≤ R := by
  obtain ⟨u,c,rfl⟩ := a; obtain ⟨v,d,rfl⟩ := b
  obtain ⟨w,rfl,rfl⟩ := glue_raw (pull j A) (constant (sum Y Z) T) u v
  have z : w.Closed 0 := by
    refine ⟨raw.deg_iff.mpr (fun x => ?_),raw.cycle_iff.mpr (fun x => ?_)⟩
    · rcases either x with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact raw.deg_iff.mp c.deg _
      · exact raw.deg_iff.mp d.deg _
    · rcases either x with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact raw.cycle_iff.mp c.cyc _
      · exact raw.cycle_iff.mp d.cyc _
  exact ⟨⟨_,_,_,hj,_,z,rfl⟩,ker_le inl z,ker_le inr z⟩

/-- Embed in a finite pushforward of constant T if maps to T
detect the stalks. -/
theorem embed_of_detect (n : Noeth A) (a : A.RawSingle 0)
    (fin : ∀ x, Finite (A.stalk x))
    (detect : ∀ x (t : A.stalk x), t ≠ 0 → ∃ l : A.stalk x →+ T, l t ≠ 0) :
    ∃ (Y : Land) (f : Y ⟶ X), FinMap f ∧
      ∃ v : A.raw (push f (constant Y T)), v.Closed 0 ∧ v.Monic := by
  let I := {S : A.Sub // Good T S}
  have : Nonempty I := ⟨⟨_,_,_,.id X,_,.zero _,rfl⟩⟩
  have dir : Directed (· ≥ ·) (fun i : I => i.1) := by
    rintro ⟨S,_,f,hf,u⟩ ⟨R,_,g,hg,v⟩
    exact combine (sum.finMap_desc hf hg) (by simpa) (by simpa)
  have sep (x) (t : A.stalk x) (m : ∀ i : I, t ∈ i.1 x) : t = 0 := by
    by_contra e
    obtain ⟨l,d⟩ := detect x t e
    obtain ⟨_,f,y,rfl,hf,u,c,h⟩ := n.virtual a l
    have z : (cartPush f _).lift u (f y) t = 0 := m ⟨_,_,_,hf,_,c,rfl⟩
    apply d
    calc
      l t = u y t := (h t).symm
      _ = revPush f _ y ((cartPush f _).lift u (f y) t) :=
        DFunLike.congr_fun (raw.ext_iff.mp ((cartPush f _).fac u).symm y) t
      _ = 0 := by rw [z,map_zero]
  obtain ⟨⟨_,_,f,hf,u,c,rfl⟩,k⟩ := n.detects fin _ dir sep
  exact ⟨_,_,hf,_,(cartPush f _).closed_lift c, fun x =>
    (injective_iff_map_eq_zero _).mpr fun _ h => le_of_eq k x h⟩

/-- **Embedding theorem** into a finite pushforward of a
constant finite cyclic sheaf. -/
theorem embed (n : Noeth A) {p : Nat.Primes} (h : RawPrimary p A)
    (a : A.RawSingle 0) :
    ∃ (Y : Land) (f : Y ⟶ X), FinMap f ∧ ∃ m : ℕ, 0 < m ∧
      ∃ v : A.raw (push f (constant Y (ZMod (p.val ^ m)))), v.Closed 0 ∧ v.Monic := by
  obtain ⟨m,pos,k⟩ := n.killed h
  obtain ⟨_,_,hf,d⟩ := n.embed_of_detect a (n.finite h)
    (fun x _ => detect_cyclic (k x))
  exact ⟨_,_,hf,_,pos,d⟩

end BSD.Moon.Box.Noeth

end
end OAI.NumberTheory.BirchSwinnertonDyer
