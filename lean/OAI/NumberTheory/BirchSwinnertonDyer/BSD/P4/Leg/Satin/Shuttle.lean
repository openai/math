module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
Positive Tate-pair insertion and promotion.

This file packages the combinatorial part of leg-offset transition maps.
A shuttle is any preorder of controlled words and coordinate bijections,
extending the weaves and permitting insertion of a Tate pair at equal or
increasing cutoff (removal at equal).

If `s,t` present two ordered legs, pad the first word by interval
increments and both words by cancelling pairs. The resulting words differ
by weave, giving the desired transition. We state this on any family
with fixed plans; for general families a finite cover by such suffices.
-/

namespace Satin

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound WW
variable {α I : Type}

/-- Attach a satin to a word. -/
@[instance_reducible]
def layer (w : Wrd I) (s : Satin I) : Wrd I := w * s.word

/-- Forgetting projection. -/
def strip (w : Wrd I) (s : Satin I) : (s.layer w).ι ≃ w.ι where
  toFun x := x.1
  invFun x := (x,default)
  left_inv _ := Prod.ext rfl (Subsingleton.elim ..)
  right_inv _ := rfl

/-- Relabel satin. -/
def switch (w : Wrd I) (s t : Satin I) : (s.layer w).ι ≃ (t.layer w).ι :=
  (s.strip w).trans (t.strip w).symm

theorem switch_apply (w : Wrd I) (s t : Satin I) (x : (s.layer w).ι) :
    switch w s t x = (x.1, (default : t.word.ι)) := rfl


def weave_of_perm (s t : Satin I) (h : s.word.atoms.Perm t.word.atoms) :
    Weave s.word t.word where
  e := Equiv.ofUnique _ _
  perm := h
  act D _ _ := (act_eq _ _ D h ..).symm

@[instance_reducible] def coat (w : α → Wrd I) (S : α → Satin I) : α → Wrd I :=
  fun i => layer (w i) (S i)

/-- A class of allowed words closed under layering, and a notion of
reachability along coordinate bijections. -/
structure Shuttle (B : Budget α) (I : Type) where
  valid : (α → Wrd I) → Prop
  add {w S} : valid w → Good B S → valid (coat w S)
  rel (v w : α → Wrd I) : ((i : α) → (v i).ι ≃ (w i).ι) → Prop
  trans {u v w f g} : rel u v f → rel v w g → rel u w (fun i => (f i).trans (g i))
  weave {v w} : valid v → valid w → (f : (i : α) → Weave (v i) (w i)) →
    rel v w (fun i => (f i).e)
  grow (hb : B.Light) {w} (hw : valid w) (x : I) {a b : α → ℝ} :
    Lin B.u a → Lin B.u b → (∀ i, a i ≤ b i) →
      rel w (coat w (fun i => pair x (a i) (b i)))
        (fun i => (strip (w i) (pair x (a i) (b i))).symm)
  erase (hb : B.Light) {w} (hw : valid w) (x : I) {a : α → ℝ} : Lin B.u a →
    rel (coat w (fun i => pair x (a i) (a i))) w
      (fun i => strip (w i) (pair x (a i) (a i)))

def Fixed (S : α → Satin I) : Prop :=
  ∃ p, ∀ i, (S i).plan = p

variable {B : Budget α} {S T : α → Satin I}

theorem Fixed.pad (h : Fixed S) : Fixed (fun i => (S i).pad) := by simpa [Fixed] using h

theorem Fixed.mul (h : Fixed S) (k : Fixed T) : Fixed (fun i => mul (S i) (T i)) :=
  ⟨Satin.mul h.choose k.choose, fun i => by rw [plan_mul, h.choose_spec, k.choose_spec]⟩

theorem Good.light_pair {x : I} {a b : α → ℝ}
    (h : Good B (fun i => Satin.pair x (a i) (b i))) : B.Light := by
  cases isEmpty_or_nonempty α
  · exact B.light_finite
  · exact ((Good.pair_iff ..).mp h).1 inferInstance

namespace Shuttle

variable (C : Shuttle B I) {w : α → Wrd I}

theorem congr {v w f g} (h : C.rel v w f) (e : ∀ i x, f i x = g i x) : C.rel v w g :=
  (funext (fun i => Equiv.ext (e i))) ▸ h

theorem congr_coat {v f g} (h : C.rel v (coat w S) f)
    (e : ∀ i x, (f i x).1 = (g i x).1) :
    C.rel v (coat w S) g :=
  C.congr h fun i x => (strip _ _).injective (e i x)

theorem assoc (hw : C.valid w) (h : Good B S) (k : Good B T) :
    C.rel (coat (coat w S) T) (coat w (fun i => mul (S i) (T i)))
      (fun _ => Equiv.prodAssoc ..) :=
  C.weave (C.add (C.add hw h) k) (C.add hw (h.mul k)) (fun _ => .assoc ..)

theorem assoc' (hw : C.valid w) (h : Good B S) (k : Good B T) :
    C.rel (coat w (fun i => mul (S i) (T i))) (coat (coat w S) T)
      (fun _ => (Equiv.prodAssoc ..).symm) :=
  C.weave (C.add hw (h.mul k)) (C.add (C.add hw h) k)
    (fun _ => (Weave.assoc ..).symm)

def Positive (S : α → Satin I) : Prop :=
  ∀ i, (S i).All (fun _ a b => a ≤ b)

def Degenerate (S : α → Satin I) : Prop :=
  ∀ i, (S i).All (fun _ a b => a = b)

theorem insert (hw : C.valid w) (h : Good B S) (hp : Fixed S) (hpos : Positive S) :
    C.rel w (coat w S) (fun i => (strip (w i) (S i)).symm) := by
  let P (S : α → Satin I) := ∀ w, C.valid w → Good B S → Positive S →
    C.rel w (coat w S) (fun i => (strip (w i) (S i)).symm)
  refine induction_plan P ?_ ?_ ?_ _ hp.choose_spec _ hw h hpos
  · intro w hw hg hpos
    exact C.congr_coat (C.weave hw (C.add hw hg) (fun i => (Weave.rUnit _).symm)) (fun _ _ => rfl)
  · intro x a b w hw hg hpos
    obtain ⟨-,ha,hb⟩ := (Good.pair_iff ..).mp hg
    exact C.grow hg.light_pair hw x ha hb hpos
  · intro S T ihS ihT w hw hg hpos
    obtain ⟨hs,ht⟩ := Good.mul_iff.mp hg
    exact C.congr_coat (C.trans
      (C.trans (ihS _ hw hs (fun i => (hpos i).1))
        (ihT _ (C.add hw hs) ht (fun i => (hpos i).2)))
      (C.assoc hw hs ht)) (fun _ _ => rfl)

theorem remove (hw : C.valid w) (h : Good B S) (hp : Fixed S) (hd : Degenerate S) :
    C.rel (coat w S) w (fun i => strip (w i) (S i)) := by
  let P (S : α → Satin I) := ∀ w, C.valid w → Good B S → Degenerate S →
    C.rel (coat w S) w (fun i => strip (w i) (S i))
  refine induction_plan P ?_ ?_ ?_ _ hp.choose_spec _ hw h hd
  · intro w hw hg hd
    exact C.congr (C.weave (C.add hw hg) hw (fun _ => Weave.rUnit _)) (fun _ _ => rfl)
  · intro x a b w hw hg hd
    have e : a = b := funext hd
    subst b
    obtain ⟨-,ha,-⟩ := (Good.pair_iff ..).mp hg
    exact C.erase hg.light_pair hw x ha
  · intro S T ihS ihT w hw hg hd
    obtain ⟨hs,ht⟩ := Good.mul_iff.mp hg
    exact C.congr (C.trans (C.assoc' hw hs ht)
      (C.trans (ihT _ (C.add hw hs) ht (fun i => (hd i).2))
        (ihS _ hw hs (fun i => (hd i).1)))) (fun _ _ => rfl)

theorem pair_pad_pos (S : α → Satin I) : Positive (fun i => (S i).pad) := by
  intro i
  dsimp only
  induction S i <;> simp_all

theorem rel_switch_of_perm (hw : C.valid w) (h : Good B S) (k : Good B T)
    (e : ∀ i, (S i).word.atoms.Perm (T i).word.atoms) :
    C.rel (coat w S) (coat w T) (fun i => switch (w i) (S i) (T i)) :=
  C.congr_coat (C.weave (C.add hw h) (C.add hw k)
    (fun i => (Weave.refl _).prod (weave_of_perm _ _ (e i)))) (fun _ _ => rfl)

theorem rel_switch (hw : C.valid w) (h : Good B S) (k : Good B T)
    (hp : Fixed S) (kp : Fixed T) (e : ∀ i, (S i).legs = (T i).legs) :
    C.rel (coat w S) (coat w T) (fun i => switch (w i) (S i) (T i)) := by
  have h1 := C.insert (C.add hw h) k.pad kp.pad (pair_pad_pos _)
  have h2 := C.assoc hw h k.pad
  have h3 := C.rel_switch_of_perm hw (h.mul k.pad) (k.mul h.pad) (fun i => balance _ _ (e i))
  have h4 := C.assoc' hw k h.pad
  have h5 := C.remove (C.add hw k) h.pad hp.pad (fun i => diag_pad (S i))
  exact C.congr_coat (C.trans (C.trans h1 h2) (C.trans h3 (C.trans h4 h5))) (fun _ _ => rfl)

theorem promote {U : α → Satin I} (hw : C.valid w)
    (h : Good B S) (k : Good B T) (l : Good B U)
    (hp : Fixed S) (kp : Fixed T) (lp : Fixed U)
    (e : ∀ i, (S i).legs + (U i).legs = (T i).legs) (hU : Positive U) :
    C.rel (coat w S) (coat w T) (fun i => switch (w i) (S i) (T i)) := by
  have h1 := C.insert (C.add hw h) l lp hU
  have h2 := C.assoc hw h l
  have h3 := C.rel_switch hw (h.mul l) k (hp.mul lp) kp e
  exact C.congr_coat (C.trans (C.trans h1 h2) h3) (fun _ _ => rfl)

end Shuttle

/-! ### Syntax: permuting coefficient coordinates -/

open P2

section

variable (R : Type*) [Semiring R]
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- Forward permutation matrix. -/
def perm (e : m ≃ n) : Matrix n m R :=
  (MIso.perm R e.symm).val

theorem perm_apply (e : m ≃ n) (i : n) (j : m) :
    perm R e i j = if i = e j then 1 else 0 := by
  rw [perm, MIso.val_perm, Matrix.submatrix_apply, Matrix.one_apply]
  simp only [id_eq, Equiv.symm_apply_eq]

@[simp] theorem perm_refl :
    perm R (Equiv.refl m) = 1 := rfl

variable {R} {q : Type*}

theorem perm_mul (e : m ≃ n) (M : Matrix m q R) :
    perm R e * M = M.submatrix e.symm id := MIso.val_perm_mul ..

theorem mul_perm (M : Matrix q n R) (e : m ≃ n) :
    M * perm R e = M.submatrix id e := by
  rw [perm, ← MIso.symm_perm, MIso.val_symm, MIso.mul_inv_perm]

variable (R)

@[simp] theorem perm_mul_perm (f : n ≃ p) (e : m ≃ n) :
    perm R f * perm R e = perm R (e.trans f) := by
  rw [perm_mul]
  rfl


open scoped Kronecker

@[simp] theorem perm_kronecker_perm {q : Type} [Fintype q] [DecidableEq q]
    (e : m ≃ n) (f : p ≃ q) :
    perm R e ⊗ₖ perm R f = perm R (e.prodCongr f) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [perm_apply]
  split_ifs <;> simp_all

end

theorem cast_perm (R : Type*) [Ring R] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    (perm ℤ e).castInt R = perm R e := by
  ext
  simp [Matrix.castInt,perm_apply]

variable {x y : Wrd I}

/-- Permuting atoms at zero fee. -/
@[simps]
def relabel (x y : Wrd I) (e : x.ι ≃ y.ι) : WAtom x y where
  key := .glob
  fee := []
  mat _ _ := perm _ e

@[simp] theorem cost_relabel (e : x.ι ≃ y.ι) : (relabel x y e).cost = 0 := rfl
@[simp] theorem wf_relabel (e : x.ι ≃ y.ι) : (relabel x y e).WF := by simp [WAtom.WF]

/-! ### Syntax: coat and uncoat -/

/-- Fee list expressing `s.legs`. -/
def toll : Satin I → List (I × Pole × Leg)
  | one => []
  | pair i a b => [(i,0,band a b)]
  | mul s t => s.toll ++ t.toll

def toll' (s : Satin I) : List (I × Pole × Leg) :=
  s.toll.map fun t => (t.1,0,-t.2.2)


/-- Uncoat via leg fee (`x * s → x`). -/
@[simps]
def uncoat (x : Wrd I) (s : Satin I) : WAtom (layer x s) x where
  key := .glob
  fee := s.toll
  mat _ _ := perm _ (strip x s)

/-- Add a coat (`x → x * s`). -/
@[simps]
def encoat (x : Wrd I) (s : Satin I) : WAtom x (layer x s) where
  key := .glob
  fee := s.toll'
  mat _ _ := perm _ (strip x s).symm

variable (s : Satin I) (w : Wrd I)

theorem toll_zero : ∀ c ∈ s.toll, c.2.1 = 0 := by
  induction s <;> simp_all [toll]
  intro _ _ _ h
  rcases h with h | h <;> solve_by_elim

theorem cost_toll : wCost s.toll = LegTwist.legs s.legs := by
  induction s <;> simp_all [toll]
  refine LegTwist.ext rfl ?_
  funext i; simp [Pi.single_apply]

theorem cost_toll' : wCost s.toll' = -LegTwist.legs s.legs := by
  induction s <;> simp_all [toll',toll]
  · rw [← neg_band, map_neg]
    congr 1
    refine LegTwist.ext rfl ?_
    funext i; simp [Pi.single_apply]
  · exact add_comm ..

@[simp] theorem cost_uncoat : (uncoat w s).cost = LegTwist.legs s.legs :=
  cost_toll _

@[simp] theorem cost_encoat : (encoat w s).cost = -LegTwist.legs s.legs :=
  cost_toll' _

@[simp] theorem wf_uncoat : (uncoat w s).WF := by
  refine ⟨trivial, fun c h => ?_⟩
  rw [s.toll_zero c h]
  exact ⟨le_rfl, fun _ => rfl⟩

@[simp] theorem wf_encoat : (encoat w s).WF := by
  refine ⟨trivial, fun c h => ?_⟩
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp h
  exact ⟨le_rfl, fun _ => rfl⟩


/-- Satellite reversal formula: an operation between coated words becomes an
operation on the underlying words. At sensors, apply these encoat/uncoat
reversals to identify assembled slices with the underlying sensor word on each
offset. -/
def core (x y : Wrd I) (s t : Satin I)
    (f : WOp (layer x s) (layer y t)) : WOp x y :=
  .comp (.atom (encoat x s)) (.comp f (.atom (uncoat y t)))

section
variable (x y : Wrd I) (s t : Satin I) (f : WOp (layer x s) (layer y t))

@[simp] theorem cuts_core : (core x y s t f).cuts = f.cuts := by simp [core]

@[simp] theorem single_core (k : WKey I) : (core x y s t f).Single k ↔ f.Single k := by
  simp [core]

@[simp] theorem cost_core :
    (core x y s t f).cost = f.cost + LegTwist.legs (t.legs - s.legs) := by
  simp [core]; abel

theorem mat_core (p : Nat.Primes) (g : I → GQ) :
    (core x y s t f).mat p g =
    (f.mat p g).submatrix (strip y t).symm (strip x s).symm := by
  simp [core, mul_perm, perm_mul]

end
end Satin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
