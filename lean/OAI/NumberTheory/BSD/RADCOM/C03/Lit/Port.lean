module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CTwist
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Sheet.Ob Sheet.Arr Mold Mold.Mat Budget Filter

variable {W : Coh}

public lemma Integral.split_idem {A f} (h : W.Integral A A f) (e : f ⊚ f = f) :
    ∃ B i p, W.Integral B A i ∧ W.Integral A B p ∧
      p ⊚ i = (W.η.ob B).id ∧ i ⊚ p = f := by
  have k := h.lift_comp h
  rw [e] at k
  obtain ⟨u,v,uv,ep,m,fact⟩ := exists_epi_mono_fact (W.lift A A f)
  have l := W.lift_on A A f
  have i : v :ₒ v.src ⟶ A := by chase
  have p : u :ₒ A ⟶ v.src := by chase
  have b := h.left.of_mono i m
  exact ⟨_,_,_, W.integral_eta b h.left i, W.integral_eta h.left b p,
    by rwₒ [← W.η.arr_compT, show u ⊚ v = v.src.id by chase, W.η.arr_idT],
    by rwₒ [← W.η.arr_compT, fact, h.eta_lift]⟩

public lemma Neutral.of_split {A B i p} (n : W.Neutral A)
    (hi : i :ₒ B ⟶ A) (hp : p :ₒ A ⟶ B) (e : p ⊚ i = B.id) : W.Neutral B := by
  have t : i ⊚ p :ₒ A ⟶ A := by wt
  have u := (Cut.narrow_im (P := W.Neutral) (i ⊚ p)
    (by rwa [t.src]) (by rwa [t.tgt])).sub n
  exact u.of_iso (f := p ⊚ A.incl (i ⊚ p).im) (by wt) (by chase)

public lemma Neutral.of_integral_split {A B i p} (n : W.Neutral A)
    (hi : W.Integral B A i) (hp : W.Integral A B p)
    (e : p ⊚ i = (W.η.ob B).id) : W.Neutral B :=
  n.of_split (W.lift_on B A i) (W.lift_on A B p)
    (by rw [← hp.lift_comp hi, e, W.lift_id hi.left])

/-! ## Arithmetic retract -/

namespace RawLit
variable {g : Ground} {X Y : Mold}

private lemma room_base (k : ℕ) :
    ∃ H : Mold, H.Basic ∧ H.grade = k ∧
      ∀ D, Fintype.card (H.ix D) = (D^2)^k := by
  induction k with
  | zero => exact ⟨1,basic_one,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨H,h,g,c⟩ := ih
    exact ⟨H * block, h.mul basic_block, by simp [g], by simp [c, pow_succ]⟩

private lemma room (k m : ℕ) :
    ∃ H : Mold, H.Basic ∧ H.grade = k ∧
      ∀ D, m*(D^2)^k ≤ Fintype.card (H.ix D) := by
  obtain ⟨H,h,g,c⟩ := room_base k
  induction m with
  | zero => exact ⟨H,h,g,by simp⟩
  | succ m ih =>
    obtain ⟨J,j,t,b⟩ := ih
    exact ⟨J+H, j.add h (t.trans g.symm), t, fun D => by
      rw [Nat.succ_mul, card_add, c]
      exact Nat.add_le_add_right (b D) _⟩

private lemma buffers (x : X.Good g) :
    ∃ (H : Mold) (i : X.Mat H) (p : H.Mat X), H.Basic ∧
      i.Global g ∧ p.Global g ∧ Pays 0 (entries i) ∧ Pays 0 (entries p) ∧ p ⊚ₘ i ≈ₘ X.id := by
  obtain ⟨m,b⟩ := x.fits
  obtain ⟨H,h,t,c⟩ := room X.grade m
  have j : ∀ᶠ D in divFilter, Nonempty (X.ix D ↪ H.ix D) :=
    b.mono fun D e => Function.Embedding.nonempty_of_card_le (e.trans (c D))

  classical
  let i : X.Mat H := fun D => if e : Nonempty (X.ix D ↪ H.ix D)
    then (H.id D).submatrix _root_.id (Classical.choice e : _ ↪ _) else 0
  let p : H.Mat X := fun D => if e : Nonempty (X.ix D ↪ H.ix D)
    then (H.id D).submatrix (Classical.choice e : _ ↪ _) _root_.id else 0
  have si : ∀ᶠ D in divFilter, ∀ k l, i D k l ∈ entries H.id D := by
    filter_upwards [j] with D e k l
    simp only [i,dite_eq_left e]
    exact entry_mem H.id k ((Classical.choice e) l)
  have sp : ∀ᶠ D in divFilter, ∀ k l, p D k l ∈ entries H.id D := by
    filter_upwards [j] with D e k l
    simp only [p,dite_eq_left e]
    exact entry_mem H.id ((Classical.choice e) k) l
  have y := h.good g
  have bi := ent_of y.based si
  have bp := ent_of y.based sp
  have pi := ent_of y.pays si
  have pp := ent_of y.pays sp
  refine ⟨H,i.sandwich,p.sandwich,h,global_sandwich x y t.symm bi pi.paid,
    global_sandwich y x t bp pp.paid,pays_sandwich x y pi,pays_sandwich y x pp, ?_⟩
  filter_upwards [j,x.idem] with D e idem
  simp only [Mat.comp_apply, sandwich, i, p, dite_eq_left e, h.id_eq_one, Pi.one_apply,
    Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.submatrix 1 _ _),
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul,
    Matrix.submatrix_one _ (Classical.choice e).injective, Matrix.one_mul]
  exact idem

/-! ## Ports -/

variable (L : W.RawLit g)

public structure Port (X : Mold) where
  H : Mold
  i : X.Mat H
  p : H.Mat X
  obj : W.C.Ob
  up : W.G.Arr
  dn : W.G.Arr
  up_on : up :ₒ W.η.ob obj ⟶ W.η.ob (L.obj H)
  dn_on : dn :ₒ W.η.ob (L.obj H) ⟶ W.η.ob obj

namespace Port
variable {L} (a : L.Port X)

public structure Valid : Prop where
  basic : a.H.Basic
  i : a.i.Global g
  p : a.p.Global g
  i0 : Pays 0 (entries a.i)
  p0 : Pays 0 (entries a.p)
  pi : a.p ⊚ₘ a.i ≈ₘ X.id
  up : W.Integral a.obj (L.obj a.H) a.up
  dn : W.Integral (L.obj a.H) a.obj a.dn
  du : a.dn ⊚ a.up = (W.η.ob a.obj).id
  ud : a.up ⊚ a.dn = L.map (a.i ⊚ₘ a.p)

variable {a}

public lemma Valid.idem (va : a.Valid) : (a.i ⊚ₘ a.p).Raw g :=
  ⟨va.basic, va.basic, va.i.comp va.p⟩

public lemma Valid.neutral (va : a.Valid) : W.Neutral a.obj :=
  (L.neutral va.basic).of_integral_split va.up va.dn va.du

variable (L)

@[expose] public def self (X : Mold) : L.Port X where
  H := X
  i := X.id
  p := X.id
  obj := L.obj X
  up := (W.η.ob (L.obj X)).id
  dn := (W.η.ob (L.obj X)).id
  up_on := by wt
  dn_on := by wt

private lemma valid_self (x : X.Basic) : (self L X).Valid := by
  have y := x.good g
  have e := (prim_id (g := g) x).raw
  have i := W.integral_id (L.bundle x)
  unfold self
  refine ⟨x, global_id y, global_id y, y.pays, y.pays, y.idem, i,i,?_,?_⟩
  · dsimp; rwₒ [Arr.id_comp]
  · dsimp; rwₒ [L.map_comp e e, L.map_id x]

private lemma make (X : Mold) : ∃ a : L.Port X, X.Good g → a.Valid := by
  by_cases h : X.Good g; swap
  · exact ⟨self L X, fun x => (h x).elim⟩
  obtain ⟨H,i,p,b,gi,gp,c,d,k⟩ := buffers h
  have r : (i ⊚ₘ p).Raw g := ⟨b,b,gi.comp gp⟩
  have pay : Pays 0 (entries (i ⊚ₘ p)) := by simpa using ent_comp c d h
  have int := L.integral r Bill.over_zero pay
  rw [L.line_zero, one_mul] at int

  have idem : L.map (i ⊚ₘ p) ⊚ L.map (i ⊚ₘ p) = L.map (i ⊚ₘ p) := by
    rw [← L.map_comp r r]
    symm
    apply L.map_congr r
    rw [Mat.comp_assoc, ← Mat.comp_assoc p]
    exact (((k.whiskerRight p).trans gp.toGood.id_comp).whiskerLeft i).symm
  obtain ⟨A,u,v,iu,iv,r,t⟩ := int.split_idem idem
  exact ⟨⟨H,i,p,A,u,v,iu.on,iv.on⟩,fun _ => ⟨b,gi,gp,c,d,k,iu,iv,r,t⟩⟩

variable {L} [W.Strict]

@[expose] public def add (a : L.Port X) (b : L.Port Y) : L.Port (X+Y) where
  H := a.H + b.H
  i := a.i.both b.i
  p := a.p.both b.p
  obj := a.obj ⊞ b.obj
  up := a.up ⊞ b.up
  dn := a.dn ⊞ b.dn
  up_on := by
    have := a.up_on; have := b.up_on; wt
  dn_on := by
    have := a.dn_on; have := b.dn_on; wt

@[expose] public def mul (a : L.Port X) (b : L.Port Y) : L.Port (X*Y) where
  H := a.H * b.H
  i := a.i.ten b.i
  p := a.p.ten b.p
  obj := a.obj * b.obj
  up := a.up * b.up
  dn := a.dn * b.dn
  up_on := by
    have := a.up_on; have := b.up_on; wt
  dn_on := by
    have := a.dn_on; have := b.dn_on; wt

variable {b : L.Port Y}

public lemma Valid.add (ha : a.Valid) (hb : b.Valid) (d : X.grade = Y.grade) :
    (a.add b).Valid := by
  have e := ha.p.grade.trans (d.trans hb.p.grade.symm)
  have := a.up_on; have := b.up_on
  have := a.dn_on; have := b.dn_on
  unfold Port.add
  refine ⟨ha.basic.add hb.basic e, ha.i.both hb.i d, ha.p.both hb.p e,
    ent_both ha.i0 hb.i0, ent_both ha.p0 hb.p0, ?_,?_,?_,?_,?_⟩ <;> dsimp
  · rw [both_comp_both]; exact ha.pi.both hb.pi
  · rw [L.obj_add]; exact ha.up.plus hb.up
  · rw [L.obj_add]; exact ha.dn.plus hb.dn
  · rwₒ [plus_comp_plus, ha.du, hb.du, W.η.ob_plusT, id_plus_id]
  · rwₒ [plus_comp_plus, ha.ud, hb.ud, both_comp_both, L.map_both ha.idem hb.idem e]

public lemma Valid.mul (ha : a.Valid) (hb : b.Valid) : (a.mul b).Valid := by
  have := a.up_on; have := b.up_on
  have := a.dn_on; have := b.dn_on
  unfold Port.mul
  refine ⟨ha.basic.mul hb.basic, ha.i.ten hb.i, ha.p.ten hb.p, ?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp
  · simpa using ent_ten ha.i0 hb.i0
  · simpa using ent_ten ha.p0 hb.p0
  · rw [ten_comp_ten]; exact ha.pi.ten hb.pi
  · rw [L.obj_mul]; exact ha.up.mul hb.up
  · rw [L.obj_mul]; exact ha.dn.mul hb.dn
  · rwₒ [← comp_mul_comp, ha.du, hb.du, W.η.ob_mul, Ob.id_mul]
  · rwₒ [← comp_mul_comp, ha.ud, hb.ud, ten_comp_ten, L.map_ten ha.idem hb.idem]

end Port

variable [W.Strict]

public lemma ports :
    ∃ a : (X : Mold) → L.Port X,
      a 1 = Port.self L 1 ∧
      (∀ X Y, a (X+Y) = (a X).add (a Y)) ∧
      (∀ X Y, a (X*Y) = (a X).mul (a Y)) ∧
      ∀ {X}, X.Good g → (a X).Valid := by
  choose k hk using Port.make L
  let a : (X : Mold) → L.Port X := Mold.rec (Port.self L 1) (k block)
    (fun _ _ _ => k _) (fun _ _ => Port.add) (fun _ _ => Port.mul)
  refine ⟨a,rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro X h
  induction X with
  | one => exact Port.valid_self L basic_one
  | block => exact hk _ h
  | atom => exact hk _ h
  | add X Y i j => exact (i h.1).add (j h.2.1) h.2.2
  | mul X Y i j => exact (i h.1).mul (j h.2)

end RawLit
end OAI.NumberTheory.BSD.RADCOM.Coh
