module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Lens

/-!
# Wiring action in the conditioning lens

Intervals on H*A as a carpet. Arrow action is via whiskering on
the left, with image enlarged by the lower endpoint. Cylinders by
right tensoring, as usual.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Lens

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P} {T : Trial σ} {H : S.Obj}
variable (L : Lens T H) {A B C : S.Obj}

section Arrow

variable (f : S.Hom A B)

def push (x : L.Cut A) : L.Cut B where
  val := T.Q.right L.a B ⊔ T.Q.map (S.whisker H f) x.val
  lower := le_sup_left
  upper := sup_le (L.bounds B) ((T.Q.monotone_map _ x.upper).trans
    (T.Q.map_whisker_right_le L.b f))

def pull (y : L.Cut B) : L.Cut A where
  val := T.Q.right L.b A ⊓ T.Q.comap (S.whisker H f) y.val
  lower := le_inf (L.bounds A) ((T.Q.gc ..).mp
    ((T.Q.map_whisker_right_le L.a f).trans y.lower))
  upper := inf_le_left

lemma val_push (x) :
    (L.push f x).val = T.Q.right L.a B ⊔ T.Q.map (S.whisker H f) x.val := rfl

lemma val_pull (y) :
    (L.pull f y).val = T.Q.right L.b A ⊓ T.Q.comap (S.whisker H f) y.val := rfl

lemma gap_push (x y) : gap x (L.pull f y) = gap (L.push f x) y := by
  rw [Cut.gap_val, Cut.gap_val, L.val_pull, L.val_push]
  congr 1
  calc
    _ = gap x.val (T.Q.comap (S.whisker H f) y.val) := by
      rw [gap, ← inf_assoc, inf_of_le_left x.upper]; rfl
    _ = gap (T.Q.map (S.whisker H f) x.val) y.val := T.Q.rank_nullity ..
    _ = _ := by
      rw [gap_eq_sup, gap_eq_sup, sup_assoc, sup_of_le_right (y.lower.trans le_sup_right)]

variable {f}

lemma val_push_iso (hf : S.IsIso f) (x) :
    (L.push f x).val = T.Q.map (S.whisker H f) x.val := by
  rw [L.val_push, ← T.Q.map_whisker_right hf L.a]
  exact sup_of_le_right (T.Q.monotone_map _ x.lower)

lemma val_push_transport (h : A = B) (x) :
    (L.push (S.transport h) x).val =
      T.Q.map (S.transport (congrArg (H * ·) h)) x.val := by
  rw [L.val_push_iso (S.transport_iso h), S.whisker_transport]

end Arrow

def seed : Builder.Seed S.toPreadd L.Cut where
  map := L.push
  comap := L.pull
  gc f x y := by rw [← gap_eq_zero, ← gap_eq_zero, L.gap_push]
  map_id x := Cut.inj (by rw [L.val_push_iso (S.id_iso _), S.whisker_id, T.Q.map_id])
  map_comp f g x := Cut.inj (by
    rw [L.val_push, L.val_push, L.val_push, S.whisker_comp, T.Q.map_comp,
      T.Q.map_sup, ← sup_assoc (T.Q.right L.a _), sup_of_le_left (T.Q.map_whisker_right_le _ _)])
  map_zero A B x := Cut.inj (by
    rw [L.val_push, S.whisker_zero, T.Q.map_zero, sup_bot_eq, Cut.val_bot])
  map_sub f g x := Cut.val_le.mp (by
    rw [L.val_push, Cut.val_sup, L.val_push, L.val_push, S.whisker_sub,
      sup_sup_sup_comm (T.Q.right L.a _), sup_idem]
    exact sup_le_sup le_rfl (T.Q.map_sub ..))

def cylinder (x : L.Cut A) (B : S.Obj) : L.Cut (A*B) where
  val := T.Q.map (S.transport (mul_assoc H A B)) (T.Q.right x.val B)
  lower := by
    rw [← T.Q.right_mul]
    exact T.Q.monotone_map _ (T.Q.monotone_right _ _ x.lower)
  upper := by
    rw [← T.Q.right_mul L.b A B]
    exact T.Q.monotone_map _ (T.Q.monotone_right _ _ x.upper)

lemma val_cylinder (x : L.Cut A) (B) :
    (L.cylinder x B).val =
      T.Q.map (S.transport (mul_assoc H A B)) (T.Q.right x.val B) := rfl

lemma len_cylinder (x : L.Cut A) (B) :
    len (L.cylinder x B) = len x * T.Q.rk B := by
  rw [Cut.length, L.val_cylinder, ← T.Q.right_mul L.a, T.Q.len_map_transport,
    T.Q.len_map_transport, T.Q.len_right, T.Q.len_right, ← sub_mul, mul_div_right_comm,
    Cut.length]

lemma cylinder_mul (x : L.Cut A) (B C) :
    L.push (S.transport (mul_assoc A B C)) (L.cylinder (L.cylinder x B) C)
      = L.cylinder x (B*C) := by
  apply Cut.inj
  rw [L.val_push_transport, L.val_cylinder, L.val_cylinder, L.val_cylinder,
    T.Q.right_map, ← S.transport_refl (rfl : C = C), S.tensor_transport_transport,
    ← T.Q.right_mul x.val B C]
  simp only [T.Q.map_transport_map_transport]

lemma cylinder_push (f : S.Hom A B) (x) (C) :
    L.cylinder (L.push f x) C =
      L.push (S.tensor f (S.id C)) (L.cylinder x C) := by
  apply Cut.inj
  rw [L.val_cylinder, L.val_push, T.Q.right_sup, T.Q.right_map, T.Q.map_sup, T.Q.right_mul,
    L.val_push, L.val_cylinder, ← T.Q.map_comp, ← T.Q.map_comp,
    Studio.whisker, S.tensor_assoc]
  rfl

lemma push_cylinder_le (x : L.Cut A) (g : S.Hom B C) :
    L.push (S.whisker A g) (L.cylinder x B) ≤ L.cylinder x C := by
  apply Cut.val_le.mp
  rw [L.val_push]
  refine sup_le (L.cylinder x C).lower ?_
  rw [L.val_cylinder, L.val_cylinder, ← T.Q.map_comp, ← S.whisker_assoc, T.Q.map_comp]
  exact T.Q.monotone_map _ (T.Q.map_whisker_right_le _ _)

abbrev Q : Carpet S where
  Cut := L.Cut
  toSeed := L.seed
  right := L.cylinder
  D := L.D
  full := L.full
  rank_nullity := L.gap_push
  rk_one := (L.len_top _).trans T.Q.rk_one
  len_right x B := by rw [L.len_cylinder, L.len_top]
  right_top A B := Cut.inj (T.Q.right_mul L.b A B)
  right_sup x y B := Cut.inj (by
    simp only [L.val_cylinder, Cut.val_sup, T.Q.right_sup, T.Q.map_sup])
  right_one x := Cut.inj (by
    change (L.push _ _).val = _
    rw [L.val_push_transport, L.val_cylinder, T.Q.map_transport_map_transport]
    exact T.Q.right_one _)
  right_mul := L.cylinder_mul
  right_map := L.cylinder_push
  map_whisker_right_le := L.push_cylinder_le

lemma val_map (f : S.Hom A B) (x) :
    (L.Q.map f x).val = T.Q.right L.a B ⊔ T.Q.map (S.whisker H f) x.val :=
  L.val_push ..

lemma val_map_iso {f : S.Hom A B} (hf : S.IsIso f) (x) :
    (L.Q.map f x).val = T.Q.map (S.whisker H f) x.val :=
  L.val_push_iso hf x

lemma val_comap (f : S.Hom A B) (y) :
    (L.Q.comap f y).val = T.Q.right L.b A ⊓ T.Q.comap (S.whisker H f) y.val :=
  L.val_pull ..

lemma val_right (x : L.Q.Cut A) (B) :
    (L.Q.right x B).val =
      T.Q.map (S.transport (mul_assoc H A B)) (T.Q.right x.val B) :=
  L.val_cylinder ..

lemma reg_iff (x : L.Q.Cut A) : L.Q.Reg x ↔ T.Q.Reg x.val := Iff.rfl

lemma deg_eq (x : L.Q.Cut A) :
    L.Q.deg x =
      ((L.raw A).deg x.val - (L.raw A).deg (T.Q.right L.a A)) / L.width :=
  L.deg x

lemma dot_right (x : T.Q.Cut A) (B) :
    L.dot (T.Q.right x B) = L.Q.right (L.dot x) B := by
  apply Cut.inj
  rw [L.val_right, L.val_dot, L.val_dot, strip, strip, box, box, T.Q.right_sup,
    T.Q.right_inf, T.Q.map_sup, T.Q.map_transport_inf, T.Q.right_mul, T.Q.right_mul,
    T.Q.right_left]

lemma dot_map_iso {f : S.Hom A B} (hf : S.IsIso f) (x) :
    L.dot (T.Q.map f x) = L.Q.map f (L.dot x) := by
  apply Cut.inj
  rw [L.val_dot, L.val_map_iso hf, L.val_dot, T.Q.map_whisker_strip hf]

lemma dot_left (A) (y : T.Q.Cut B) :
    L.dot (T.Q.left A y) = L.Q.left A (L.dot y) := by
  rw [left, L.dot_map_iso (S.braid_iso ..), L.dot_right]
  rfl

lemma val_map_dot (f : S.Hom A B) (x) :
    (L.Q.map f (L.dot x)).val =
      T.Q.right L.a B ⊔ T.Q.map (S.whisker H f) (T.Q.box L.b x) := by
  rw [L.val_map, L.val_dot, strip, T.Q.map_sup, ← sup_assoc,
    sup_of_le_left (T.Q.map_whisker_right_le L.a f)]

lemma map_dot_le (f : S.Hom A B) (x) :
    L.Q.map f (L.dot x) ≤ L.dot (T.Q.map f x) := by
  apply Cut.val_le.mp
  rw [L.val_map_dot, L.val_dot]
  exact sup_le_sup le_rfl (T.Q.map_whisker_box_le ..)

lemma dot_comap_le (f : S.Hom A B) (y) :
    L.dot (T.Q.comap f y) ≤ L.Q.comap f (L.dot y) :=
  (L.Q.gc ..).mp ((L.map_dot_le f _).trans
    (L.dot_monotone B ((T.Q.gc ..).mpr le_rfl)))

lemma val_box_dot (x : L.Q.Cut A) (y : T.Q.Cut B) :
    (L.Q.box x (L.dot y)).val =
      T.Q.right L.a (A * B) ⊔
      T.Q.map (S.transport (mul_assoc H A B)) (T.Q.box x.val y) := by
  rw [box, Cut.val_inf, ← L.dot_left, L.val_dot, strip, box, box,
    inf_comm, sup_inf_assoc_of_le _ (L.Q.right x B).lower]
  have h := (L.Q.right x B).upper
  rw [inf_right_comm, inf_of_le_right h, L.val_right, T.Q.map_transport_inf, T.Q.mul_left]

lemma val_strip_dot (x x' : L.Q.Cut A) (y : T.Q.Cut B) :
    (L.Q.strip x x' (L.dot y)).val =
      T.Q.map (S.transport (mul_assoc H A B)) (T.Q.strip x.val x'.val y) := by
  rw [strip, Cut.val_sup, L.val_box_dot, ← sup_assoc,
    sup_of_le_left (L.Q.right x B).lower, L.val_right, strip, T.Q.map_sup]

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Carpet.Trial.map_box (T : Trial σ) (x : T.Q.Cut H) (f : S.Hom A B)
    (y : P.Cut A) :
    T.Q.map (S.whisker H f) (T.Q.box x (T.e.cut y)) =
      T.Q.box x (T.e.cut (P.map f y)) := by
  rw [T.e.map]
  refine T.Q.map_whisker_box_of_orth f (T.orth ..) ?_ ?_
  · rw [← T.e.bot, ← T.e.comap, ← T.e.inf]
    exact T.orth ..
  · rw [← T.e.map]
    exact T.orth ..

def e : P.Emb L.Q where
  cut x := L.dot (T.e.cut x)
  top A := by rw [T.e.top]; exact L.dot_top A
  sup x y := (L.scales_dot_comp T.e.cut T.e.len_cut T.e.inf (T.orth _) (T.orth _)).sup x y
  len_cut x := (L.len_dot_of_orth (T.orth _ x) (T.orth _ x)).trans (T.e.len_cut x)
  map f x := Cut.inj (by rw [L.val_dot, L.val_map_dot, T.map_box]; rfl)
  right x B := by rw [T.e.right, L.dot_right]

lemma cut (x : P.Cut A) : L.e.cut x = L.dot (T.e.cut x) := rfl

lemma val_strip (x x' : L.Q.Cut A) (y : P.Cut B) :
    (L.Q.strip x x' (L.e.cut y)).val =
      T.Q.map (S.transport (mul_assoc H A B)) (T.Q.strip x.val x'.val (T.e.cut y)) :=
  L.val_strip_dot ..

lemma orth (x : L.Q.Cut A) (y : P.Cut B) :
    L.Q.Orth x (L.e.cut y) := by
  rw [Orth, L.e.len_cut, ← L.Q.bot_strip, Cut.length, L.val_strip,
    Cut.val_bot, T.Q.len_map_transport,
    T.Q.len_strip x.lower (T.orth ..) (T.orth ..), T.e.len_cut]
  have h : len (T.Q.right L.a A) * T.Q.rk B = len (T.Q.right L.a (A * B)) := by
    rw [← T.Q.right_mul, T.Q.len_map_transport, T.Q.len_right (T.Q.right L.a A)]
  rw [h, add_sub_cancel_left, mul_div_right_comm, ← Cut.length]

end OAI.NumberTheory.BSD.RADCOM.Carpet.Lens
