module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local

/-!
# Drum API: basic algebra
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Ob Arr Cut Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (D : Drum W)

theorem extend_extend (A B) : (D.extend A).extend B = D.extend (A * B) := by
  suffices (D.Y.right A).right B = D.Y.right (A * B) by
    cases D
    simp_all [extend]
  refine Table.ext ?_ ?_ <;> funext i
  · simp only [Table.obj_right, mul_assoc]
  · simp only [Table.arr_right, Tensor.id_mul, mul_assoc]

theorem extend_one : D.extend 1 = D := by
  suffices D.Y.right 1 = D.Y by simp [extend, this]
  refine Table.ext ?_ ?_ <;> funext i <;> simp [Tensor.id_one]

section Extend
variable [BackAPI] (X : W.C.Ob)

omit [BackAPI] in
theorem ρ_extend [W.Strict] :
    (D.extend X).ρ = D.ρ * W.r X := by
  change W.r (D.T 1 * X) = _
  rw [W.r_mul]
  rfl

attribute [wt] S_extend T_extend primes_extend p_extend q_extend

theorem bev_extend (B w) :
    (D.extend X).bev B w = D.bev B w * X.back.id := by
  rw [← back_id, bev, bev, ← Arr.back_mul]; rfl

theorem ev_extend [W.Strict] (B w) :
    (D.extend X).ev B w = D.ev B w * (W.H X).id := by
  rw [ev, ev, bev_extend, W.Harr_mul, W.Harr_id]

theorem bup_extend (A B w) :
    (D.extend X).bup A B w = D.bup A B w * X.back.id := by
  rw [← back_id, bup, bup, ← Arr.back_mul]; rfl

theorem up_extend [W.Strict] (A B w) :
    (D.extend X).up A B w = D.up A B w * (W.H X).id := by
  rw [up, up, bup_extend, W.Harr_mul, W.Harr_id]

theorem bdel_extend (p B w u) :
    (D.extend X).bdel p B w u = D.bdel p B w u * X.back.id := by
  rw [← back_id, bdel, bdel, ← Arr.back_mul]; rfl

theorem del_extend [W.Strict] (p B w u) :
    (D.extend X).del p B w u = D.del p B w u * (W.H X).id := by
  rw [del, del, bdel_extend, W.Harr_mul, W.Harr_id]

theorem btrim_extend (p w u) :
    (D.extend X).btrim p w u = D.btrim p w u * X.back.id := by
  rw [← back_id, btrim, btrim, ← Arr.back_mul]; rfl

theorem trim_extend [W.Strict] (p w u) :
    (D.extend X).trim p w u = D.trim p w u * (W.H X).id := by
  rw [trim, trim, btrim_extend, W.Harr_mul, W.Harr_id]

end Extend

variable [W.Here]

theorem normal (p : Nat.Primes) : (W.place p).Normal :=
  ⟨W.extended _, W.place_weight _⟩

theorem cross_on [BackAPI] (p h A B w) :
    D.cross p h A B w :ₒ (W.place p).bred h (D.S A w) ⟶ (W.place p).bred h (D.S B w) :=
  (D.Y.cross_on ..).back

@[wt] theorem src_cross [BackAPI] (p h A B w) :
    (D.cross p h A B w).src = (W.place p).bred h (D.S A w) :=
  (D.cross_on ..).src

@[wt] theorem tgt_cross [BackAPI] (p h A B w) :
    (D.cross p h A B w).tgt = (W.place p).bred h (D.S B w) :=
  (D.cross_on ..).tgt

@[wt] theorem bar_eq (p h B w X) :
    D.bar p h B w X = (W.place p).bar h (D.S B w) X := rfl

@[wt] theorem v_eq : D.v = W.place D.p := rfl

namespace Good
variable {D} (h : D.Good)
include h

@[wt] theorem bundle_S (B w) : W.Bundle (D.S B w) :=
  h.rf.bundle_S ..

@[wt] theorem bundle_T (w) : W.Bundle (D.T w) :=
  h.rf.bundle_T ..

@[wt] theorem neutral (w) : W.Neutral (D.T w) :=
  h.rf.tape.neutral ..

theorem rank_S (B w) : W.r (D.S B w) = D.ρ * B.mass :=
  h.rf.rank_S ..

theorem rank_T' (w) : W.r (D.T w) = D.ρ * max w 0 :=
  h.rf.rank_T ..

theorem rank_T {w} (hw : 0 ≤ w) : W.r (D.T w) = D.ρ * w := by
  rw [h.rank_T', max_eq_left hw]

theorem register {w} (hw : 0 < w) : W.Register (D.T w) :=
  ⟨h.neutral _, (h.rank_T hw.le).symm ▸ mul_pos h.pos hw⟩

attribute [wt] p_mem q_mem

variable [BackAPI]

theorem bev_on (B w) :
    D.bev B w :ₒ (D.S B w).back ⟶ (D.T w).back :=
  (h.rf.valid.eval ..).back

theorem ev_on (B w) :
    D.ev B w :ₒ W.H (D.S B w) ⟶ W.H (D.T w) :=
  W.Harr_on (h.bev_on ..)

@[wt] theorem src_bev (B w) :
    (D.bev B w).src = (D.S B w).back := (h.bev_on ..).src

@[wt] theorem tgt_bev (B w) :
    (D.bev B w).tgt = (D.T w).back := (h.bev_on ..).tgt

@[wt] theorem src_ev (B w) :
    (D.ev B w).src = W.H (D.S B w) := (h.ev_on ..).src

@[wt] theorem tgt_ev (B w) :
    (D.ev B w).tgt = W.H (D.T w) := (h.ev_on ..).tgt

theorem bup_on (A B w) :
    D.bup A B w :ₒ (D.S A w).back ⟶ (D.S B w).back :=
  (h.rf.valid.res ..).back

theorem up_on (A B w) :
    D.up A B w :ₒ W.H (D.S A w) ⟶ W.H (D.S B w) :=
  W.Harr_on (h.bup_on ..)

@[wt] theorem src_bup (A B w) :
    (D.bup A B w).src = (D.S A w).back := (h.bup_on ..).src

@[wt] theorem tgt_bup (A B w) :
    (D.bup A B w).tgt = (D.S B w).back := (h.bup_on ..).tgt

@[wt] theorem src_up (A B w) :
    (D.up A B w).src = W.H (D.S A w) := (h.up_on ..).src

@[wt] theorem tgt_up (A B w) :
    (D.up A B w).tgt = W.H (D.S B w) := (h.up_on ..).tgt

theorem bdel_on (p B w u) :
    D.bdel p B w u :ₒ (D.S B w).back ⟶ (D.S B u).back :=
  ((h.rf.valid.slot B).rad ..).back

theorem del_on (p B w u) :
    D.del p B w u :ₒ W.H (D.S B w) ⟶ W.H (D.S B u) :=
  W.Harr_on (h.bdel_on ..)

@[wt] theorem src_bdel (p B w u) :
    (D.bdel p B w u).src = (D.S B w).back := (h.bdel_on ..).src

@[wt] theorem tgt_bdel (p B w u) :
    (D.bdel p B w u).tgt = (D.S B u).back := (h.bdel_on ..).tgt

@[wt] theorem src_del (p B w u) :
    (D.del p B w u).src = W.H (D.S B w) := (h.del_on ..).src

@[wt] theorem tgt_del (p B w u) :
    (D.del p B w u).tgt = W.H (D.S B u) := (h.del_on ..).tgt

theorem btrim_on (p w u) :
    D.btrim p w u :ₒ (D.T w).back ⟶ (D.T u).back :=
  (h.rf.valid.tape.rad ..).back

theorem trim_on (p w u) :
    D.trim p w u :ₒ W.H (D.T w) ⟶ W.H (D.T u) :=
  W.Harr_on (h.btrim_on ..)

@[wt] theorem src_btrim (p w u) :
    (D.btrim p w u).src = (D.T w).back := (h.btrim_on ..).src

@[wt] theorem tgt_btrim (p w u) :
    (D.btrim p w u).tgt = (D.T u).back := (h.btrim_on ..).tgt

@[wt] theorem src_trim (p w u) :
    (D.trim p w u).src = W.H (D.T w) := (h.trim_on ..).src

@[wt] theorem tgt_trim (p w u) :
    (D.trim p w u).tgt = W.H (D.T u) := (h.trim_on ..).tgt

theorem bdel_self {p} (hp : p ∈ D.primes) (B) (w) :
    D.bdel p B w w = (D.S B w).back.id := by
  simpa only [back_id] using! congrArg Arr.back ((h.rf.slot_laws B).rad_self hp w)

theorem del_self {p} (hp : p ∈ D.primes) (B) (w) :
    D.del p B w w = (W.H (D.S B w)).id := by
  have e' := congrArg W.Harr (h.bdel_self hp B w)
  rwₒ [W.Harr_id] at e'
  exact e'

theorem bdel_comp (p B) {u v w} (hu : u ≤ v) (hv : v ≤ w) :
    D.bdel p B v u ⊚ D.bdel p B w v = D.bdel p B w u := by
  simpa only [back_comp] using! congrArg Arr.back ((h.rf.slot_laws B).rad_comp p hu hv)

theorem del_comp (p B) {u v w} (hu : u ≤ v) (hv : v ≤ w) :
    D.del p B v u ⊚ D.del p B w v = D.del p B w u := by
  have e' := congrArg W.Harr (h.bdel_comp p B hu hv)
  rwₒ [W.Harr_comp] at e'
  exact e'

theorem bdel_comm (p q B) {u v w v'} (e : v-u = w-v') :
    D.bdel p B v u ⊚ D.bdel q B w v = D.bdel q B v' u ⊚ D.bdel p B w v' := by
  simpa only [back_comp] using! congrArg Arr.back ((h.rf.slot_laws B).rad_comm p q e)

theorem del_comm (p q B) {u v w v'} (e : v-u = w-v') :
    D.del p B v u ⊚ D.del q B w v = D.del q B v' u ⊚ D.del p B w v' := by
  have e' := congrArg W.Harr (h.bdel_comm p q B e)
  rwₒ [W.Harr_comp, W.Harr_comp] at e'
  exact e'

theorem btrim_self {p} (hp : p ∈ D.primes) (w) :
    D.btrim p w w = (D.T w).back.id := by
  simpa only [back_id] using! congrArg Arr.back (h.rf.tape_laws.rad_self hp w)

theorem trim_self {p} (hp : p ∈ D.primes) (w) :
    D.trim p w w = (W.H (D.T w)).id := by
  have e' := congrArg W.Harr (h.btrim_self hp w)
  rwₒ [W.Harr_id] at e'
  exact e'

theorem btrim_comp (p) {u v w} (hu : u ≤ v) (hv : v ≤ w) :
    D.btrim p v u ⊚ D.btrim p w v = D.btrim p w u := by
  simpa only [back_comp] using! congrArg Arr.back (h.rf.tape_laws.rad_comp p hu hv)

theorem trim_comp (p) {u v w} (hu : u ≤ v) (hv : v ≤ w) :
    D.trim p v u ⊚ D.trim p w v = D.trim p w u := by
  have e' := congrArg W.Harr (h.btrim_comp p hu hv)
  rwₒ [W.Harr_comp] at e'
  exact e'

theorem btrim_comm (p q) {u v w v'} (e : v-u = w-v') :
    D.btrim p v u ⊚ D.btrim q w v = D.btrim q v' u ⊚ D.btrim p w v' := by
  simpa only [back_comp] using! congrArg Arr.back (h.rf.tape_laws.rad_comm p q e)

theorem trim_comm (p q) {u v w v'} (e : v-u = w-v') :
    D.trim p v u ⊚ D.trim q w v = D.trim q v' u ⊚ D.trim p w v' := by
  have e' := congrArg W.Harr (h.btrim_comm p q e)
  rwₒ [W.Harr_comp, W.Harr_comp] at e'
  exact e'

theorem bup_self (A w) :
    D.bup A A w = (D.S A w).back.id := by
  simpa only [back_id] using! congrArg Arr.back (h.rf.res_self A w)

theorem up_self (A w) :
    D.up A A w = (W.H (D.S A w)).id := by
  have e' := congrArg W.Harr (h.bup_self A w)
  rwₒ [W.Harr_id] at e'
  exact e'

theorem bup_comp {A B C} (hb : B ≤ C) (ha : A ≤ B) (w) :
    D.bup B C w ⊚ D.bup A B w = D.bup A C w := by
  simpa only [back_comp] using! congrArg Arr.back (h.rf.res_comp hb ha w)

theorem up_comp {A B C} (hb : B ≤ C) (ha : A ≤ B) (w) :
    D.up B C w ⊚ D.up A B w = D.up A C w := by
  have e' := congrArg W.Harr (h.bup_comp hb ha w)
  rwₒ [W.Harr_comp] at e'
  exact e'

theorem bev_bup {A B} (ha : A ≤ B) (w) :
    D.bev B w ⊚ D.bup A B w = D.bev A w := by
  simpa only [back_comp] using! congrArg Arr.back (h.rf.res_eval ha w)

theorem ev_up {A B} (ha : A ≤ B) (w) :
    D.ev B w ⊚ D.up A B w = D.ev A w := by
  have e' := congrArg W.Harr (h.bev_bup ha w)
  rwₒ [W.Harr_comp] at e'
  exact e'

theorem btrim_bev (p B w u) :
    D.btrim p w u ⊚ D.bev B w = D.bev B u ⊚ D.bdel p B w u := by
  simpa only [back_comp] using! congrArg Arr.back ((h.rf.eval_hom B).rad p u w)

theorem trim_ev (p B w u) :
    D.trim p w u ⊚ D.ev B w = D.ev B u ⊚ D.del p B w u := by
  have e' := congrArg W.Harr (h.btrim_bev p B w u)
  rwₒ [W.Harr_comp, W.Harr_comp] at e'
  exact e'

theorem bdel_bup (p A B w u) :
    D.bdel p B w u ⊚ D.bup A B w = D.bup A B u ⊚ D.bdel p A w u := by
  simpa only [back_comp] using! congrArg Arr.back ((h.rf.res_hom B A).rad p u w)

theorem del_up (p A B w u) :
    D.del p B w u ⊚ D.up A B w = D.up A B u ⊚ D.del p A w u := by
  have e' := congrArg W.Harr (h.bdel_bup p A B w u)
  rwₒ [W.Harr_comp, W.Harr_comp] at e'
  exact e'

@[wt] theorem iso_del {p} (hp : p ∈ D.primes) (B) {w u} (hu : u ≤ w) :
    (D.del p B w u).Iso := by
  rw [del, bdel, W.Harr_back, iso_back]
  exact (h.rf.sharp B hp hu).generic

theorem iso_del_other {p q} (hp : p ∈ D.primes) (hq : q ∈ D.primes)
    (ne : p ≠ q) {d} (hd : 0 ≤ d) (B) {w u} (hu : u ≤ w) :
    ((W.place p).bredArr d (D.bdel q B w u)).Iso := by
  rw [bdel, Place.bredArr_back, iso_back]
  exact h.rf.other B hp hq ne hu d hd

@[wt] theorem iso_q {d} (hd : 0 ≤ d) (B) {w u} (hu : u ≤ w) :
    ((W.place D.p).bredArr d (D.bdel D.q B w u)).Iso :=
  h.iso_del_other h.p_mem h.q_mem h.ne hd B hu

theorem two {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((D.btrim D.q (u+v) u).pair (D.btrim D.p (u+v) v)).Iso := by
  rw [btrim, btrim, ← back_copair, iso_back]
  exact h.rf.tape.two h.q_mem h.p_mem h.ne.symm hu hv

end Good

attribute [wt_fwd] Pinned.regular Stable.toPinned
  Stitched.stable Coherent.toStitched

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
