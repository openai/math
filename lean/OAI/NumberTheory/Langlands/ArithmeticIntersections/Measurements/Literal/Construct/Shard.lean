module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Read

/-!
# Plain wire pieces and their price

One color's projector at times t < u factors through a wire on the
color fiber. Conversely the projector restricts to that wire; all these
pre- and post-processing maps are instantaneous and free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter
open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)

abbrev shard (X : Space s) {J : Type} (c : ∀ n, X.basis n → J) (j : J) : Space s where
  grade := X.grade
  basis n := {x // c n x = j}
  bound := by
    obtain ⟨b,h⟩ := X.bound
    exact ⟨b, h.mono fun _ hn => (Fintype.card_subtype_le _).trans hn⟩

abbrev logmass (h x : ℝ) : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(h * Real.log x)

namespace Env

open Analysis.Langlands

lemma sandwich {W X Y Z : Slots s} {i} (hi : e.Free W X i)
    {f : Mor (e.port X).obj (e.port Y).obj} (hf : Directed.Runs (e.port X) (e.port Y) f)
    {k} (hk : e.Free Y Z k) :
    e.q.cost (e.port W) (e.port Z) (e.send W X i ≫ₐ f ≫ₐ e.send Y Z k) ≤
      e.q.cost (e.port X) (e.port Y) f := by
  let r : Runnable g (e.port X) (e.port Y) (fun _ : Unit => f) :=
    ⟨e.good _,e.good _,fun _ => hf⟩
  have h := Probe.price_mono (calc
    _ ≤ _ := e.q.arrow_seq hi.runnable (r.seq hk.runnable)
    _ ≤ _ := mul_le_mul' hi.cheap
      ((e.q.arrow_seq r hk.runnable).trans (mul_le_mul' le_rfl hk.cheap)))
  rw [one_mul, mul_one, e.q.price_arrow (hi.runnable.seq (r.seq hk.runnable)), e.q.price_arrow r,
    wExtend_le] at h
  simpa [finsum_eq_sum_of_fintype] using h

abbrev endpt (X : Space s) (t : ℝ) := e.port (.leaf X t)

variable (X : Space s) {t u : ℝ}

lemma toRight (h : t < u) {f} :
    Directed.Runs (e.endpt X t) (e.endpt X u) f :=
  .forward (fun _ _ => h.le)

lemma goRight (h : t < u) (f) (d : ℝ) :
    Directed.Allowed g (e.endpt X t) (e.endpt X u) (S := Book N) .triv
      (fun _ : Unit => d) (fun _ => f) :=
  ⟨e.good _, e.good _, .const _, fun _ => e.toRight X h⟩

lemma budgetWire (h : t < u) :
    e.q.cost (e.endpt X t) (e.endpt X u) (aid (e.I.atom X)) = logmass (u-t) X.rank := by
  rw [logmass, ← e.compat.wire X _ (sub_pos.mpr h)]
  have w := e.book.translate (e.goRight X (sub_pos.mpr h) (aid _) 0) t
  rw [show Tensor.Format.map _ _ = .triv by exact Subsingleton.elim _ _] at w
  change e.q.cost (e.endpt X (0+t)) (e.endpt X (u-t+t)) (aid _) = _ at w
  rw [zero_add,sub_add_cancel] at w
  exact w

variable {J : Type} (c : ∀ n, X.basis n → J) (j : J)

abbrev mask : Mor (e.I.atom X) (e.I.atom X) :=
  e.send (.leaf X 0) (.leaf X 0)
    (fun n y x => if c n x = j ∧ y = x then 1 else 0)

theorem projector (h : t < u) :
    e.q.cost (e.endpt X t) (e.endpt X u) (e.mask X c j) =
      logmass (u-t) (shard X c j).rank := by
  let Y := shard X c j
  let i (n) (x : X.basis n) (y : Y.basis n) : F := if y.val = x then 1 else 0
  let k n y x := i n x y
  have b n x y : i n x y = 0 ∨ i n x y = 1 := by unfold i; split <;> simp
  have a (Z : Space s) v : (ofSlots (.leaf Z v)).At v := fun _ => rfl
  have I v : e.Free (.leaf Y v) (.leaf X v) i :=
    e.free_instant rfl (a _ _) (a _ _) b
  have K v : e.Free (.leaf X v) (.leaf Y v) k :=
    e.free_instant rfl (a _ _) (a _ _) (fun n y x => b n x y)
  let α : Mor (e.I.atom Y) (e.I.atom X) := e.send (.leaf Y 0) (.leaf X 0) i
  let β : Mor (e.I.atom X) (e.I.atom Y) := e.send (.leaf X 0) (.leaf Y 0) k
  have split : α ≫ₐ β = aid _ := by
    rw [show α ≫ₐ β = _ from (e.send_seq (I 0).allow (K 0).allow).symm]
    refine Eq.trans (congrArg (e.send _ _) ?_) (e.compat.incarnation.id _)
    funext n y x
    change (∑ᶠ z, i n z y * i n z x) = Mat.id Y n y x
    have h : y.val = x.val ↔ x = y :=
      ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
    simp [i, Mat.id, Mat.ofFn,finsum_eq_sum_of_fintype,h]
  have collapse : β ≫ₐ α = e.mask X c j := by
    refine (e.send_seq (K 0).allow (I 0).allow).symm.trans (congrArg (e.send _ _) ?_)
    funext n y x
    change (∑ᶠ z, i n y z * i n x z) = _
    by_cases hx : c n x = j
    · rw [finsum_eq_single _ (⟨x,hx⟩ : Y.basis n)]
      · simp [i,hx,eq_comm]
      · intro z nz
        simp [i,show z.val ≠ x from fun e => nz (Subtype.ext e)]
    · have v (z : Y.basis n) : z.val ≠ x := fun e => hx (e ▸ z.property)
      simp [i,hx,v]
  rw [← e.budgetWire Y h]
  apply le_antisymm
  · rw [← collapse,show β ≫ₐ α = β ≫ₐ aid _ ≫ₐ α by simp]
    exact e.sandwich (K _) (e.toRight Y h) (I _)
  · have w : α ≫ₐ e.mask X c j ≫ₐ β = aid _ := by
      simp [← collapse,split]
    rw [← w]
    exact e.sandwich (I _) (e.toRight X h) (K _)

lemma pad {f : Entries F Unit A B T} {z} (hf : Valid e.p A B T f) (hz : Valid e.p A B U z)
    (i : T.Val → U.Val) (r : U.Val → T.Val) (ri : ∀ t, r (i t) = t)
    (fmt : ∀ x t t', U.fmt.eqAt x (i t) (i t') ↔ T.fmt.eqAt x t t')
    (fee : ∀ t, U.score (i t) = T.score t)
    (hits : ∀ t n y x, z () (i t) n y x = f () t n y x)
    (live : ∀ u n y x, z () u n y x ≠ 0 → i (r u) = u) :
    e.bare A B U z = e.bare A B T f := by
  apply le_antisymm
  · rw [← Probe.shift_zero (e.bare A B T f)]
    refine e.erase hf (fun t => some (i t)) (fun _ => True) ⟨by simp,?_⟩ (by simp) 0 ?_ ?_
    · rintro t s _ _ _ _ h k
      cases h; cases k; exact fun _ => (fmt ..).2
    · simp [fee]
    · rintro ⟨⟩ u n y x
      simp only [Option.some.injEq]
      rw [finsum_eq_single _ (r u)]
      · rw [← hits]
        split
        · rename_i h; rw [h]
        · rename_i h; exact of_not_not fun a => h (live _ _ _ _ a)
      · intro t nt
        exact ite_eq_right (fun e => nt (by rw [← e,ri]))
  · rw [← Probe.shift_zero (e.bare A B U z)]
    refine e.erase hz (fun u => some (r u)) (fun u => i (r u) = u) ⟨by simp,?_⟩
      (fun _ _ => .of_forall (live _)) 0 ?_ ?_
    · rintro t s ht hs _ _ h k
      cases h; cases k
      intro x
      rw [← fmt,ht,hs]
      exact id
    · rintro ⟨⟩ u _ h
      cases h
      exact .of_forall fun _ _ _ h => by rw [← fee, live _ _ _ _ h, add_zero]
    · rintro ⟨⟩ t n y x
      simp only [Option.some.injEq]
      rw [finsum_eq_single _ (i t),ri,ite_eq_left rfl,hits]
      intro u hu
      split
      · subst t; exact of_not_not fun h => hu (live _ _ _ _ h).symm
      · rfl

variable (t u) (v w : Scores X)

abbrev delta (F N : Type) [CommRing F] :
    Entries F Unit (.leaf X t v) (.leaf X u w) (.one : Tag N) :=
  fun _ _ _ y x => if y = x then 1 else 0

lemma delta_ok (h : t < u) :
    Valid e.p (.leaf X t v) (.leaf X u w) .one (delta X t u v w F N) :=
  ⟨rfl,fun _ _ => .forward (.of_bool rfl (by intros; unfold delta; split <;> simp))
    (fun _ _ => h.le)⟩

variable [Finite J]

abbrev varnish (N : Type) (l : J → ℝ) : Ink N (.leaf X t v) :=
  Ink.slot _ () l c

open Tensor (Format soft)

lemma glaze (h : t < u) (l r : J → ℝ) :
    (e.swatch (varnish X t c v N l) (varnish X u c w N r) .one (delta X t u v w F N)).price =
    wExtend (soft (u-t) (fun j => logmass (u-t) (shard X c j).rank + ↑(l j + r j))) := by
  let W : Finset (Book N) := {(0,t),(0,u)}
  have tw : (0,t) ∈ W := by simp [W]
  have uw : (0,u) ∈ W := by simp [W]
  let G (_ : J) : Format (Book N) Unit := .triv
  have on j : (G j).On W := fun _ _ _ _ => trivial
  let d j := l j + r j
  let S : Tag N := {
    Val := Σ _ : J, Unit
    fmt := .direct W ⟨_,tw⟩ G on
    score := fun j => d j.1
    ok := .site (0,t) (fun _ _ h => by obtain ⟨_,_,_,rfl,rfl,_⟩ := h tw; rfl) }
  let A := Bundle.leaf X t v
  let B := Bundle.leaf X u w
  let f : Entries F Unit A B S := fun _ j n y x => if c n x = j.1 ∧ y = x then 1 else 0
  have hf : Valid e.p A B S f :=
    ⟨rfl,fun _ _ => .forward (.of_bool rfl (by intros; unfold f; split <;> simp)) (fun _ _ => h.le)⟩
  have pad : e.swatch (varnish X t c v N l) (varnish X u c w N r) .one (delta X t u v w F N) =
      e.bare A B S f := by
    refine e.pad hf (e.valid (e.delta_ok X t u v w h)
      (Ink.slot_permit ..) (Ink.slot_permit ..)) (fun j => (j.1,(),j.1)) (fun i => ⟨i.1,()⟩)
      (fun _ => rfl) ?_ ?_ ?_ ?_
    · rintro a ⟨i,_⟩ ⟨j,_⟩
      change ((a ∈ ({(0,t)} : Finset _) → i = j) ∧ True ∧ (a ∈ ({(0,u)} : Finset _) → i = j)) ↔ _
      simp only [Finset.mem_singleton,true_and]
      constructor
      · rintro ⟨a,b⟩ h
        have : i = j := (show _ ∨ _ from by simpa [W] using h).elim a b
        subst j; exact ⟨_,_,_,rfl,rfl,trivial⟩
      · intro k
        have e (h : a ∈ W) : i = j := by
          obtain ⟨_,_,_,f,g,_⟩ := k h
          cases f; cases g; rfl
        exact ⟨fun h => e (h ▸ tw), fun h => e (h ▸ uw)⟩
    · exact fun _ => show _ + (0+_) = _ by rw [zero_add]
    · intro j n y x
      change (if c n x = j.1 ∧ c n y = j.1 then _ else _) = _
      by_cases h : y = x
      · subst y; simp [delta,f]
      · simp [delta,f,h]
    · rintro ⟨i,_,j⟩ n y x k
      obtain ⟨a,b,h⟩ := spot_ne k
      change c n x = i at a
      change c n y = j at b
      subst i; subst j
      unfold delta at h
      split at h
      · subst y; rfl
      · contradiction
  have z := e.book.direct W ⟨_,tw⟩ on
    (e.good _) (e.good _) (fun _ => tw) (fun _ => uw)
    (fun j => e.goRight X h (e.mask X c j) (d j))
  rw [pad, e.price hf (.leaf X t v) (.leaf X u w)]
  refine congrArg _ (z.trans ?_)
  have width : e.q.width W = u-t := by
    unfold W
    rw [e.book.width_pair]
    simp [Book.distE,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr h)]
  rw [width]
  refine congrArg _ (funext fun j => ?_)
  have q := e.book.shift (e.goRight X h (e.mask X c j) 0) (d j)
  simp only [zero_add] at q
  rw [← e.projector X c j h]
  exact q

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
