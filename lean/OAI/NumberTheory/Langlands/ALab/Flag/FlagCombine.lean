module

public import OAI.NumberTheory.Langlands.FlagGrade

/-!
# Combining states along a flag

Auxiliary results, e.g. for paddings in `Wflag:prop:EN3-tag`. The
translation between the two group structures can often be controlled
exactly via the carry.
-/

public section

namespace OAI.NumberTheory.Langlands.ALab.Flag

open Langlands

open Langlands.Lab Langlands.EN

variable {K : LabelKit} {G : Geo K} {A L Q : ALab K} (f : Flag A L Q)
  (q q' : State G Q.lab) (a a' : State G A.lab) {l t u : ℝ}

/-- Tensor in flag coordinates. -/
@[expose]
noncomputable def combine (f : Flag A L Q) (q : State G Q.lab) (a : State G A.lab) :
    State G L.lab :=
  push f.coord.symm (q ⊗ₑ a)

@[simp] lemma push_combine : push f.coord (f.combine q a) = q ⊗ₑ a :=
  push_push_symm ..

@[simp] lemma quot_combine : f.quot (f.combine q a) = q := by rw [quot, push_combine, grade_tens]

@[simp] lemma ker_combine : f.ker (f.combine q a) = a := by rw [ker, push_combine, grade_tens]

@[simp] lemma combine_anchor (t : ℝ) :
    f.combine (anchor G _ t) (anchor G _ t) = anchor G _ t := by
  rw [combine, ← anchor_prod, push_anchor]

@[simp] lemma combine_zero : f.combine (0 : State G _) 0 = 0 := by
  rw [combine, zero_tens_zero, push_zero]

lemma lon_combine : lon (f.combine q a) = lon q + lon a := by
  rw [combine, lon_push, lon_tens]

lemma entropy_combine : entropy f.piece (f.combine q a) = -lon q := by
  rw [← neg_neg (entropy _ _), ← lon_quot, quot_combine]

lemma dist_combine_sq :
    dist (f.combine q a) (f.combine q' a') ^ 2 = dist q q' ^ 2 + dist a a' ^ 2 := by
  rw [combine, combine, dist_push, dist_tens_sq]

lemma dist_combine_left : dist (f.combine q a) (f.combine q' a) = dist q q' := by
  rw [combine, combine, dist_push]; simp

lemma dist_combine_right : dist (f.combine q a) (f.combine q a') = dist a a' := by
  rw [combine, combine, dist_push]; simp

lemma pairing_combine :
    pairing (f.combine q a) (f.combine q' a') = pairing q q' + pairing a a' := by
  rw [combine, combine, pairing_push, pairing_tens]

@[fun_prop] lemma continuous_combine {ι : Type*} [TopologicalSpace ι]
    {q : ι → State G Q.lab} {a : ι → State G A.lab} (hq : Continuous q) (ha : Continuous a) :
    Continuous (fun i => f.combine (q i) (a i)) :=
  (hq.tens ha).pushState f.coord.symm

lemma interp_combine (t : ℝ) :
    interp (f.combine q a) (f.combine q' a') t = f.combine (interp q q' t) (interp a a' t) := by
  unfold combine
  rw [← push_interp, interp_tens]

lemma warm_combine (t : ℝ) :
    warm (f.combine q a) t = f.combine (warm q t) (warm a t) := by
  rw [combine, ← push_warm, warm_tens, combine]

lemma dilate_combine [IsCone G] (t : ℝ) :
    dilate t (f.combine q a) = f.combine (dilate t q) (dilate t a) := by
  rw [combine, ← push_dilate, dilate_tens, combine]

lemma coneAdd_combine [IsCone G] :
    coneAdd (f.combine q a) (f.combine q' a') = f.combine (coneAdd q q') (coneAdd a a') := by
  unfold combine
  rw [← push_coneAdd, coneAdd_tens]

lemma heat_combine (ht : 0 ≤ t) :
    heat f.piece (f.combine q a) t = f.combine (warm q t) a := by
  apply push_injective f.coord
  rw [push_coord_heat, push_combine, heat_fst _ _ ht, push_combine]

lemma readLine_eq (t : ℝ) : readLine G f.piece t = f.combine (anchor G _ t) 0 := rfl

lemma tag_eq : tag G f.piece = f.combine (anchor G _ 1) 0 := rfl

variable {a q}

lemma ready_combine (hq : Low Q (.id _) q t) (ha : High (.reg A) a t) :
    f.Ready (f.combine q a) t := by
  rw [ready_coord_iff, push_combine]
  exact ⟨hq.fst a, ha.onSnd q⟩

variable [Control G]

lemma combine_eq (g : Flag A L Q) (hi : f.i = g.i) (hp : f.p = g.p)
    (hq : Low Q (.id _) q t) (ha : High (.reg A) a t) :
    f.combine q a = g.combine q a := by
  have h := f.coord_push g (.refl _) (.refl _) (.refl _)
    (fun _ => by rw [hp]; rfl) (fun _ _ => by rw [hi]; rfl) (f.ready_combine hq ha)
  apply push_injective g.coord
  rw [push_combine]
  rwa [push_refl, push_combine, push_prod, push_refl, push_refl] at h

variable {S : Lab K} {x : State G S} {y : State G L.lab}

/-- Translation through flag coordinates; the carry is absorbed into the
state. -/
lemma push_shear_coord (v : Map S L.lab) (hx : Low Q (f.p.toMap.comp v) x t)
    (hy : f.Ready y t) :
    push ((Gate.refl _).prod f.coord) (push (shear L v) (x ⊗ₑ y)) =
      push (shear (Q.prod A) (f.coord.toMap.comp v)) (x ⊗ₑ push f.coord y) := by
  let d := f.carry.comp ((f.p.toMap.comp (.snd ..)).pair
    ((f.p.toMap.comp v).comp (.fst S L.lab)))
  let s := f.action.onSnd S
  have hd : ∀ z b, d (s z b) = d z := by
    rintro ⟨i,a⟩ b
    change f.carry (f.p ((a : L) + f.i b), f.p (v i)) = _
    rw [map_add, p_i, add_zero]
    rfl
  have hl : Low A d (x ⊗ₑ y) t := ((hy.low.snd x).pair (hx.fst y)).comp A f.carry
  have he := hl.shift (hy.high.onSnd x) hd
  let r := (Gate.refl S).prod f.coord
  have hr : (shear L v).trans r =
      (s.byMap d hd).trans (r.trans (shear (Q.prod A) (f.coord.toMap.comp v))) := Gate.ext (by
    rintro ⟨i,a⟩
    refine Prod.ext rfl ?_
    change f.coord ((a : L) + (v i : L)) =
      @Add.add (Q × A) _ (f.coord ((a : L) + f.i (f.carry (f.p a, f.p (v i))))) (f.coord (v i))
    rw [coord_add_i]
    have ad := f.coord_add (f.coord a).1 (f.coord (v i)).1 (f.coord a).2 (f.coord (v i)).2
    simp only [Prod.mk.eta, Gate.symm_apply_apply] at ad
    rw [ad]; refine Prod.ext ?_ ?_
    · exact congrArg (fun z : Q => z + (f.coord (v i)).1) (f.coord_fst a)
    · simp only [coord_fst]
      exact add_right_comm ..)
  change push r _ = _
  rw [← push_trans, hr, push_trans, he, push_trans, push_prod, push_refl]

lemma emit_coord_iff (v : Map S L.lab) (hx : Low Q (f.p.toMap.comp v) x t)
    (hy : f.Ready y t) :
    Emit L v x y ↔ Emit (Q.prod A) (f.coord.toMap.comp v) x (push f.coord y) := by
  rw [Emit, ← (push_injective ((Gate.refl _).prod f.coord)).eq_iff,
    push_shear_coord f v hx hy, push_prod, push_refl]
  rfl

lemma emit_combine (v : Map S L.lab) (hx : Low Q (f.p.toMap.comp v) x t)
    (hq : Low Q (.id _) q t) (ha : High (.reg A) a t)
    (eq : Emit Q (f.p.toMap.comp v) x q)
    (ea : Emit A ((Map.snd ..).comp (f.coord.toMap.comp v)) x a) :
    Emit L v x (f.combine q a) := by
  have hv : f.coord.toMap.comp v =
      (f.p.toMap.comp v).pair ((Map.snd ..).comp (f.coord.toMap.comp v)) :=
    Map.ext fun _ => Prod.ext (f.coord_fst _) rfl
  rw [emit_coord_iff _ _ hx (f.ready_combine hq ha), push_combine, hv]
  exact eq.column ea

omit [Control G] in
lemma low_p_combine (hq : Low Q (.id _) q t) (a : State G A.lab) :
    Low Q f.p.toMap (f.combine q a) t := by
  have he : (Map.fst ..).comp f.coord.toMap = f.p.toMap := Map.ext f.coord_fst
  rw [← he, ← low_push_iff, push_combine]
  exact hq.fst a

lemma emits_coord_iff {z : State G L.lab} (hz : Low Q f.p.toMap z t)
    (hy : f.Ready y t) :
    Emits L z y ↔ Emits (Q.prod A) (push f.coord z) (push f.coord y) := by
  unfold Emits
  rw [f.emit_coord_iff (.id _) hz hy, emit_push_iff]
  rfl

lemma emits_combine_iff {q' : State G Q.lab} {a' : State G A.lab}
    (hq : Low Q (.id _) q t) (hq' : Low Q (.id _) q' t) (ha' : High (.reg A) a' t) :
    Emits L (f.combine q a) (f.combine q' a') ↔ Emits Q q q' ∧ Emits A a a' := by
  rw [f.emits_coord_iff (f.low_p_combine hq a) (f.ready_combine hq' ha'),
    push_combine, push_combine]
  exact emit_prod_iff Q A (.id _) (.id _) q q' a a'

lemma low_combine (hq : Low Q (.id _) q l) (ha : Low A (.id _) a l) :
    Low L (.id _) (f.combine q a) l := by
  change Emits L _ _
  rw [← f.combine_anchor, f.emits_combine_iff hq
    (caps_anchor _ _ _).low (caps_anchor _ _ _).high]
  exact ⟨hq,ha⟩

lemma high_coord_iff (hy : f.Ready y t) (hu : t ≤ u) :
    High (.reg L) y u ↔ High (.reg (Q.prod A)) (push f.coord y) u := by
  have h := f.emits_coord_iff (low_anchor G Q _ hu) hy
  rw [push_anchor] at h
  exact h

lemma high_combine (hq : Caps Q q t u) (ha : High (.reg A) a t) :
    High (.reg L) (f.combine q a) u := by
  change Emits L (anchor G _ u) _
  rw [← f.combine_anchor, f.emits_combine_iff (low_anchor _ _ _ hq.le) hq.low ha]
  exact ⟨hq.high,ha.mono hq.le⟩

lemma caps_combine (hq : Caps Q q t u) (ha : Caps A a l t) :
    Caps L (f.combine q a) l u :=
  ⟨ha.le.trans hq.le, f.low_combine (hq.low.mono ha.le) ha.low, f.high_combine hq ha.high⟩

omit [Control G] in
lemma combine_emit {T : ALab K} {z : State G T.lab}
    (v : Map L.lab T.lab) (w : Map Q.lab T.lab) (k : Map A.lab T.lab)
    (hv : ∀ s b, v (f.σ s + f.i b) = (w s : T) + (k b : T))
    (hq : Emit T w q z) (ha : Emit T k a z) :
    Emit T v (f.combine q a) z := by
  have h : v.comp f.coord.symm.toMap = valueRow T w k := Map.ext fun _ => hv _ _
  rw [combine, emit_push_iff, h]
  exact hq.row ha

/-- Emission into a padded quotient. -/
lemma emit_pad_quot (v : Map S L.lab) (hx : Low L v x t) (hq : Low Q (.id _) q t)
    (h : Emit Q (f.p.toMap.comp v) x q) :
    Emit L v x (f.combine q (anchor G _ t)) :=
  f.emit_combine v (hx.comp_hom f.p) hq (caps_anchor _ _ _).high h
    (hx.comp A ((Map.snd ..).comp f.coord.toMap))

lemma emits_pad_quot (hy : Low L (.id _) y t) (hq : Low Q (.id _) q t)
    (h : Emit Q f.p.toMap y q) :
    Emits L y (f.combine q (anchor G _ t)) :=
  f.emit_pad_quot _ hy hq h

/-- Emission from a padded kernel (quotient can have lower cap instead of
being exactly an anchor). -/
lemma emits_from_combine (hq : Low Q (.id _) q t) (hy : High (.reg L) y t)
    (h : Emit L f.i.toMap a y) :
    Emits L (f.combine q a) y :=
  f.combine_emit (.id _) f.σ _ (fun _ _ => rfl) ((hq.all L f.σ).emit_of hy le_rfl) h

lemma combine_push (hq : Low Q (.id _) q t) (ha : High (.reg A) a t)
    {A' L' Q' : ALab K} (g : Flag A' L' Q')
    (e : Gate L.lab L'.lab) (eQ : Gate Q.lab Q'.lab) (eA : Gate A.lab A'.lab)
    (hp : ∀ z, g.p (e z) = eQ (f.p z))
    (hi : ∀ z : L, ∀ b : A, e (z + f.i b) = (e z : L') + g.i (eA b)) :
    push e (f.combine q a) = g.combine (push eQ q) (push eA a) := by
  apply push_injective g.coord
  rw [f.coord_push g e eQ eA hp hi (f.ready_combine hq ha), push_combine,
    push_combine, push_prod]

lemma isEven_combine (hq : Low Q (.id _) q t) (ha : High (.reg A) a t)
    (eq : IsEven Q q) (ea : IsEven A a) :
    IsEven L (f.combine q a) := by
  rw [IsEven, f.combine_push hq ha f (negGate _) (negGate _) (negGate _)
    (fun _ => map_neg f.p _) (fun _ _ => by
      rw [negGate_apply, negGate_apply, negGate_apply, map_neg, neg_add]),
    eq.eq, ea.eq]

lemma low_coord_iff (t : ℝ) : Low L (.id _) y t ↔
    Low (Q.prod A) (.id _) (push f.coord y) t := by
  rw [low_push_iff]
  refine ⟨fun h => h.all _ _, fun h => ?_⟩
  have e : f.coord.symm.toMap.comp ((Map.id _).comp f.coord.toMap) = .id _ :=
    Map.ext f.coord.symm_apply_apply
  rw [← e]
  exact h.comp L _

lemma caps_coord_iff (hy : f.Ready y t) (hu : t ≤ u) :
    Caps L y l u ↔ Caps (Q.prod A) (push f.coord y) l u :=
  ⟨fun h => ⟨h.le, (f.low_coord_iff _).mp h.low, (f.high_coord_iff hy hu).mp h.high⟩,
   fun h => ⟨h.le, (f.low_coord_iff _).mpr h.low, (f.high_coord_iff hy hu).mpr h.high⟩⟩

lemma caps_coord_heat (hy : Caps L y l u) (ht : u-l ≤ t) :
    Caps (Q.prod A) (push f.coord (heat f.piece y t)) l (u+t) :=
  have ht' := (sub_nonneg.mpr hy.le).trans ht
  (f.caps_coord_iff (f.ready_heat hy ht) (le_add_of_nonneg_right ht')).mp
    (hy.heat_cap f.piece f.isQuotient ht')

lemma high_piece_heat (hy : Caps L y l u) (ht : u-l ≤ t) :
    High (f.piece.shift Q) (heat f.piece y t) (u+t) := by
  rw [Piece.shift, ← high_push_iff]
  refine (f.caps_coord_heat hy ht).high.of_map _
    ((Map.id _).pair (.const _ A.lab (0 : A))) ?_
  exact fun z b => Prod.ext rfl (add_zero (z.2 : A))

end OAI.NumberTheory.Langlands.ALab.Flag
