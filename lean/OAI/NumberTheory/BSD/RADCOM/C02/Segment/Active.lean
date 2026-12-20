module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Face

/-!
# Active slots and repeated displacement

Slots in product form. A point x on d×i has **active** d and
background i. Displacement is tested on repetitions, which enlarge
the active factor.

* act: mix active
* bp: back pack (stack in background)
* ap: active repetition
* cross: turn a single factor into active, repeating in background
* flip: swap a repetition/background index with active

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA

variable {i j k d : Slots} (H : Hall)

abbrev act (d : Slots) {i} (g : d.GLQ) (x : H.Pt (d.prod i)) : H.Pt (d.prod i) :=
  H.mix (extendGL d i g) x

abbrev swapOut (i j k : Type) : i × (j × k) ≃ j × (i × k) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev bp (j : Slots) (x : j → H.Pt (d.prod i)) : H.Pt (d.prod (j.prod i)) :=
  H.perm (swapOut ..) (H.pack j _ x)

abbrev ap (k : Slots) (x : H.Pt (d.prod i)) : H.Pt ((k.prod d).prod i) :=
  H.perm (Equiv.prodAssoc ..).symm (H.rep k x)

abbrev cross (i : Slots) (x : H.Pt d) : H.Pt (d.prod i) :=
  H.perm (Equiv.prodComm ..) (H.rep i x)

abbrev flip (x : H.Pt (k.prod (d.prod i))) : H.Pt (d.prod (k.prod i)) :=
  H.perm (swapOut ..) x

lemma dp_eq (k d i : Slots) (g : (k.prod d).GLQ) (x : H.Pt (d.prod i)) :
    H.dp k d i g x = dist (H.ap k x) (H.act _ g (H.ap k x)) := rfl

lemma actRow (d : Slots) (g : d.GLQ) : RowMap (H.act (i := i) d g) :=
  H.mixRow _

lemma apRow (k : Slots) : RowMap (H.ap (i := i) (d := d) k) :=
  (H.permRow _).comp (H.repRow _)

lemma crossRow (i : Slots) : RowMap (H.cross (d := d) i) :=
  (H.permRow _).comp (H.repRow _)

lemma flipRow : RowMap (H.flip (k := k) (d := d) (i := i)) :=
  H.permRow _

lemma act_trans (d : Slots) (g h : d.GLQ) (x : H.Pt (d.prod i)) :
    H.act d (g.trans h) x = H.act d h (H.act d g x) :=
  H.mix_trans (extendGL d i g) (extendGL d i h) _

lemma act_refl (x : H.Pt (d.prod i)) :
    H.act d (LinearEquiv.refl ..) x = x :=
  H.mix_refl x

lemma act_symm (d : Slots) (g : d.GLQ) (x : H.Pt (d.prod i)) :
    H.act d g.symm (H.act d g x) = x :=
  H.mix_symm (extendGL d i g) x

section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

abbrev rack (d : Slots) (B : Submodule ℚ (i → U)) : Submodule ℚ (d.prod i → U) :=
  striped U (fun _ => B)

lemma expand_extendGL (d i : Slots) (g : d.GLQ)
    (u : d.prod i → U) (a : d) (b : i) :
    expand U (extendGL d i g).toLinearMap u (a, b) =
      expand U g.toLinearMap (fun c => u (c, b)) a := by
  refine dual_ext fun φ => ?_
  rw [eval_expand, eval_expand]
  rfl

lemma expand_row (d i : Slots) (g : d.GLQ)
    (u : d.prod i → U) (a : d) :
    (fun b => expand U (extendGL d i g).toLinearMap u (a, b)) =
      expand (i → U) g.toLinearMap (fun c b => u (c, b)) a := by
  funext b
  rw [expand_extendGL]
  exact (map_expand (LinearMap.proj b : (i → U) →ₗ[ℚ] U) _ (fun c b => u (c, b)) a).symm

lemma rack_le (d : Slots) (B : Submodule ℚ (i → U)) (g : d.GLQ)
    {u} (hu : u ∈ rack d B) :
    expand U (extendGL d i g).toLinearMap u ∈ rack d B := by
  classical
  intro a
  rw [expand_row, expand_apply]
  exact B.sum_mem fun c _ => B.smul_mem _ (hu c)

lemma mem_rack_expand (d : Slots) (B : Submodule ℚ (i → U)) (g : d.GLQ)
    (u) : expand U (extendGL d i g).toLinearMap u ∈ rack d B ↔ u ∈ rack d B := by
  refine ⟨fun h => ?_, rack_le d B g⟩
  rw [← expand_symm_apply (extendGL d i g) u]
  exact rack_le d B g.symm h

end

/-- Repetition at the window level. -/
def Passive (x : H.Pt (d.prod i)) : Prop :=
  ∃ B : H.Shapes i, H.Face x (fun n => rack d (B n))

lemma passive_rep (d : Slots) (x : H.Pt i) : H.Passive (H.rep d x) :=
  ⟨_, (H.faces _).rep d⟩

namespace Passive
variable {H} {x : H.Pt (d.prod i)}

lemma act (hx : H.Passive x) (g) : H.act d g x = x := by
  obtain ⟨B, h⟩ := hx
  exact (h.mix (extendGL d i g)).ext h fun _ _ => mem_rack_expand _ _ g.symm _

lemma ap (hx : H.Passive x) (k : Slots) : H.Passive (H.ap k x) := by
  obtain ⟨B, h⟩ := hx
  refine ⟨B, ?_⟩
  have f := (h.rep k).perm (j := (k.prod d).prod i) (Equiv.prodAssoc ..).symm
  convert f using 1
  funext n
  exact Submodule.ext fun _ => Prod.forall

lemma flip_rep (hx : H.Passive x) :
    H.flip (H.rep d x) = H.rep d x := by
  obtain ⟨B, h⟩ := hx
  apply ((h.rep d).perm _).ext (h.rep d)
  exact fun _ _ => forall_comm

lemma dp (hx : H.Passive x) (k g) : H.dp k d i g x = 0 := by
  rw [dp_eq, (hx.ap k).act, dist_self]

end Passive

lemma ap_cross (k i : Slots) (x : H.Pt d) :
    H.ap k (H.cross i x) = H.cross i (H.rep k x) := by
  apply ((((H.faces _).rep i).perm _).rep k |>.perm _).ext
    (((H.faces _).rep k).rep i |>.perm _)
  exact fun _ _ => forall_comm

lemma act_cross (i : Slots) (g : d.GLQ) (x : H.Pt d) :
    H.act d g (H.cross i x) = H.cross i (H.mix g x) := by
  apply ((((H.faces _).rep i).perm _).mix _).ext ((((H.faces _).mix _).rep i).perm _)
  intro n u
  change (∀ b, (fun a => expand _ (extendGL d i g.symm).toLinearMap u (a, b)) ∈
    H.shape x n) ↔ _
  simp_rw [expand_extendGL d i g.symm u]
  rfl

lemma ap_bp (k j : Slots) (x : j → H.Pt (d.prod i)) :
    H.ap k (H.bp j x) = H.bp j (fun a => H.ap k (x a)) := by
  apply ((((Face.pack _ _ (fun _ => H.faces _)).perm _).rep k).perm _).ext
    ((Face.pack _ _ (fun _ => ((H.faces _).rep k).perm _)).perm _)
  exact fun _ _ => forall_comm

lemma act_bp (j : Slots) (g : d.GLQ) (x : j → H.Pt (d.prod i)) :
    H.act d g (H.bp j x) = H.bp j (fun a => H.act d g (x a)) := by
  apply (((Face.pack _ _ (fun _ => H.faces _)).perm _).mix _).ext
    ((Face.pack _ _ (fun _ => (H.faces _).mix _)).perm _)
  intro n u
  let v (a : j) (p : d.prod i) := u (p.1, a, p.2)
  have eq (a) :
      (fun p : d.prod i => expand _ (extendGL _ _ g.symm).toLinearMap u (p.1, a, p.2)) =
      expand _ (extendGL d i g.symm).toLinearMap (v a) := by
    funext ⟨b, c⟩
    rw [expand_extendGL, expand_extendGL]
  change (∀ a, _ ∈ H.shape (x a) n) ↔ (∀ a, _ ∈ H.shape (x a) n)
  exact forall_congr' fun a => Iff.of_eq (congrArg (· ∈ H.shape (x a) n) (eq a))

lemma dp_bp (k j : Slots) (g : (k.prod d).GLQ) (x : j → H.Pt (d.prod i)) :
    H.dp k d _ g (H.bp j x) ^ 2 =
      (∑ a, H.dp k d _ g (x a)^2) / Fintype.card j := by
  rw [dp_eq, ap_bp, act_bp]
  unfold bp
  rw [(H.permRow _).dist_eq]
  exact H.dist_stack ..

lemma dp_bp_const (k j : Slots) (g : (k.prod d).GLQ) (x : H.Pt (d.prod i)) :
    H.dp k d _ g (H.bp j (fun _ => x)) = H.dp k d _ g x := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dp_bp]
  simp

lemma dp_sub_le (k : Slots) (g : (k.prod d).GLQ) (x y : H.Pt (d.prod i)) :
    H.dp k d _ g x - H.dp k d _ g y ≤ 2 * dist x y := by
  rw [dp_eq, dp_eq, sub_le_iff_le_add]
  refine (dist_triangle4 _ (H.ap k y) (H.act _ g (H.ap k y)) _).trans ?_
  rw [(H.actRow _ _).dist_eq, (H.apRow _).dist_eq, (H.apRow _).dist_eq, dist_comm y x]
  exact le_of_eq (by ring)

lemma dp_swap (D : ℕ) [NeZero D] (x : H.Pt ((fins D).prod i)) :
    H.dp (fins D) (fins D) i (transpose D) x =
      dist (H.rep (fins D) x) (H.flip (H.rep (fins D) x)) := by
  let d := fins D
  let e : ((d.prod d).prod i) ≃ ((d.prod d).prod i) := Equiv.prodCongr
    (Equiv.prodComm d d) (Equiv.refl i)
  have he : extendGL (d.prod d) i (transpose D) = relabel ℚ e :=
    LinearEquiv.ext fun _ => rfl
  rw [dp_eq, act, he, mix_relabel]
  let f := ((Equiv.prodAssoc d d i).symm :
    (d.prod (d.prod i)) ≃ ((d.prod d).prod i))
  have h : H.perm e (H.ap (fins D) x) = H.perm (j := ((d.prod d).prod i)) f
      (H.flip (H.rep (fins D) x)) := by
    let t := H.rep d x
    exact (((H.faces t).perm _).perm _).eq
      (((H.faces t).perm _).perm _) (fun _ => rfl)
  rw [h]
  exact (H.permRow _).dist_eq ..

lemma flip_rep_map (k : Slots) (g : d.GLQ) (x : H.Pt (d.prod i)) :
    H.act d g (H.flip (H.rep k x)) =
      H.flip (H.rep k (H.act d g x)) :=
  H.act_bp k g (fun _ => x)

lemma dist_act_le (D : ℕ) [NeZero D] (g : (fins D).GLQ)
    (x : H.Pt ((fins D).prod i)) :
    dist x (H.act (fins D) g x) ≤ 2 * H.dp (fins D) (fins D) i (transpose D) x := by
  rw [dp_swap, ← (H.repRow (fins D)).dist_eq x, ← H.flipRow.dist_eq, ← flip_rep_map]
  let y := H.rep (fins D) x
  refine (dist_triangle _ y _).trans ?_
  simp only [two_mul]
  refine add_le_add (dist_comm ..).le ?_
  exact le_of_eq (((congrArg (fun u => dist u _) ((H.passive_rep _ x).act g)).symm.trans
    ((H.actRow _ g).dist_eq _ _)))

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {H} in
lemma Passive.dp_chord {x : H.Pt (d.prod i)} (hx : H.Passive x)
    (k : Slots) (g : (k.prod d).GLQ) (y) (t) :
    H.dp k d i g (chord x y t) ≤ t * H.dp k d i g y := by
  rw [dp_eq, (H.apRow k).chord_eq, (H.actRow _ g).chord_eq, (hx.ap k).act]
  exact dist_chord_tip ..

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
