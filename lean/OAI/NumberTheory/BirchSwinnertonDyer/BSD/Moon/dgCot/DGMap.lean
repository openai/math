module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.DGOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.IHom

/-!
# Action of dgCot on internal Homs

Koszul signs on `whiskerLeft` (right factor varies). Interchange.
Naturality of structural maps.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot

open Plate DG

variable {p : Nat.Primes} {n : ℕ} {i j k : ℤ}
  {A B C A' A'' B' B'' C' : DG} {x : A} {y : B}

section Right

variable (p B) in
private theorem wr_d (u : A.iHom A') (z : dgCot p A B) :
    (dgCot p A' B).d (Cot.map p u.val (.id _) z) =
      Cot.map p ((A.iHom A').d u).val (.id _) z +
      Cot.map p ((A.iHom A').odd u).val (.id _) ((dgCot p A B).d z) := by
  induction z using Cot.induction with
  | sym n x y hx hy =>
    rw [Cot.map_sym _ _ hx hy, AddMonoidHom.id_apply, iHom.val_apply,
      d_sym (hx.map u) hy, Cot.map_sym _ _ hx hy, d_sym hx hy, map_add,
      Cot.map_sym _ _ (hx.map A.d) hy, Cot.map_sym _ _ (hx.map A.odd) (hy.map _)]
    simp only [AddMonoidHom.id_apply, iHom.val_apply]
    rw [iHom.d_map u x, Cot.sym_add_left (hx.map _) ((hx.map A.d).map _), add_assoc,
      iHom.odd_apply u (A.odd x), odd_odd]
  | add _ _ h k =>
    rw [map_add, map_add, h, k, add_add_add_comm]
    simp

variable (p B) in
/-- Act in left factor. -/
def whiskerRight :
    (A.iHom A').Hom ((dgCot p A B).iHom (dgCot p A' B)) := by
  refine Pair.curry (.mk' (fun u z => Cot.map p u.val (.id _) z)
    (fun u v z => Cot.map_add_left p u.val _ v.val z) (fun _ => map_add _) ?_ (wr_d p B))
  intro i j u z du dz
  rw [add_comm]
  refine Cot.ofDeg _ ?_ dz
  intro n k l x y hx hy dx dy
  erw [Cot.map_sym u.val (.id B) hx hy]
  exact (deg_sym (du.ofDeg dx) dy).cast (by omega)

theorem whiskerRight_apply (u : A.iHom A') (z) :
    whiskerRight p B u z = Cot.map p u.val (.id _) z := by rfl

theorem whiskerRight_sym (u : A.iHom A') (hx : Killed p n x) (hy : Killed p n y) :
    whiskerRight p B u (Cot.sym p n x y) = Cot.sym p n (u x) y :=
  (whiskerRight_apply _ _).trans (Cot.map_sym _ _ hx hy)

@[simp] theorem whiskerRight_id :
    whiskerRight p B (iHom.id A) = iHom.id _ :=
  iHom.ext fun z => (whiskerRight_apply _ _).trans (Cot.map_id p z)

theorem whiskerRight_comp (u : A'.iHom A'') (v : A.iHom A') :
    whiskerRight p B (iHom.comp u v) =
      iHom.comp (whiskerRight p B u) (whiskerRight p B v) := by
  refine iHom.ext fun z => ?_
  rw [whiskerRight_apply, iHom.comp_apply, whiskerRight_apply, whiskerRight_apply, Cot.map_map]
  rfl

end Right

section Left

variable (p A) in
/-- Act in right factor, with Koszul sign. -/
def whiskerLeft :
    (B.iHom B').Hom ((dgCot p A B).iHom (dgCot p A B')) :=
  (((whiskerRight p A).uncurry.comp (B.iHom B').id (flip p A B)).post (flip p B' A)).curry

theorem whiskerLeft_flip_flip (v : B.iHom B') (z) :
    whiskerLeft p A v z = flip p B' A (whiskerRight p A v (flip p A B z)) := by rfl

theorem flip_whiskerLeft (v : B.iHom B') (z) :
    flip p A B' (whiskerLeft p A v z) = whiskerRight p A v (flip p A B z) := by
  rw [whiskerLeft_flip_flip, flip_flip]

theorem flip_whiskerRight (u : A.iHom A') (z) :
    flip p A' B (whiskerRight p B u z) = whiskerLeft p B u (flip p A B z) := by
  rw [whiskerLeft_flip_flip, flip_flip]

@[simp] theorem whiskerLeft_id :
    whiskerLeft p A (iHom.id B) = iHom.id _ :=
  iHom.ext fun z => by simp [whiskerLeft_flip_flip]

theorem whiskerLeft_comp (v : B'.iHom B'') (w : B.iHom B') :
    whiskerLeft p A (iHom.comp v w) =
      iHom.comp (whiskerLeft p A v) (whiskerLeft p A w) :=
  iHom.ext fun z => by simp [whiskerLeft_flip_flip, whiskerRight_comp]

variable {u : A.iHom A'} {v : B.iHom B'}

theorem whiskerLeft_apply (dv : (B.iHom B').Deg k v) (z) :
    whiskerLeft p A v z = Cot.map p (A.par k) v.val z := by
  induction z using Cot.induction_deg with
  | sym n i j x y hx hy dx dy =>
    rw [whiskerLeft_flip_flip, flip_sym dx dy, map_tw, map_tw,
      whiskerRight_sym _ hy hx, flip_sym (dv.ofDeg dy) dx,
      Cot.map_sym _ _ hx hy, iHom.val_apply, dx.par, Cot.sym_tw_left,
      add_mul, tw_add_apply, mul_comm i j, tw_tw]
  | add _ _ ih ih' => simp [ih, ih']

theorem whiskerLeft_sym (dv : (B.iHom B').Deg k v)
    (hx : Killed p n x) (hy : Killed p n y) :
    whiskerLeft p A v (Cot.sym p n x y) = Cot.sym p n (A.par k x) (v y) :=
  (whiskerLeft_apply dv _).trans (Cot.map_sym _ _ hx hy)

theorem whiskerLeft_sym_deg (dv : (B.iHom B').Deg k v)
    (hx : Killed p n x) (hy : Killed p n y) (dx : A.Deg i x) :
    whiskerLeft p A v (Cot.sym p n x y) = tw (k*i) (Cot.sym p n x (v y)) := by
  rw [whiskerLeft_sym dv hx hy, dx.par, Cot.sym_tw_left]

/-- Koszul interchange, pointwise. -/
theorem exchange (du : (A.iHom A').Deg i u) (dv : (B.iHom B').Deg j v) (z) :
    whiskerLeft p A' v (whiskerRight p B u z) =
      tw (i*j) (whiskerRight p B' u (whiskerLeft p A v z)) := by
  induction z using Cot.induction with
  | sym n x y hx hy =>
    rw [whiskerRight_sym _ hx hy, whiskerLeft_sym dv hx hy,
      whiskerLeft_sym dv (hx.map _) hy, whiskerRight_sym _ (hx.map _) (hy.map _),
      du.ofDeg.par, Cot.sym_tw_left, mul_comm]
  | add _ _ ih ih' => simp [ih, ih']

end Left

section Natural

theorem unit_whiskerLeft (u : A.iHom A') (z) :
    unit p A' (whiskerLeft p (Udg p) u z) = u (unit p A z) := by
  induction u using DG.induction with
  | deg i u du =>
    have e : (Udg p).par i = AddMonoidHom.id _ := by ext; simp [Udg]
    rw [whiskerLeft_apply du, e, unit_apply, unit_apply]
    exact Cot.unit_map u.val _
  | add _ _ ih ih' => simp [ih, ih']

theorem assoc_natural_left (u : A.iHom A') (z) :
    assoc p A' B C (whiskerRight p C (whiskerRight p B u) z) =
      whiskerRight p (dgCot p B C) u (assoc p A B C z) := by
  induction z using Cot.induction3 with
  | sym n x y t hx hy ht =>
    rw [whiskerRight_sym _ Cot.killed_sym ht, whiskerRight_sym _ hx hy, assoc_sym,
      assoc_sym, whiskerRight_sym _ hx Cot.killed_sym]
  | add _ _ ih ih' => simp [ih, ih']

theorem assoc_natural_middle (v : B.iHom B') (z) :
    assoc p A B' C (whiskerRight p C (whiskerLeft p A v) z) =
      whiskerLeft p A (whiskerRight p C v) (assoc p A B C z) := by
  induction v using DG.induction with
  | deg i v dv =>
    induction z using Cot.induction3 with
    | sym n x y t hx hy ht =>
      rw [whiskerRight_sym _ Cot.killed_sym ht, whiskerLeft_sym dv hx hy,
        assoc_sym, assoc_sym,
        whiskerLeft_sym ((whiskerRight p C).deg₀ dv) hx Cot.killed_sym,
        whiskerRight_sym _ hy ht]
    | add _ _ ih ih' => simp [ih, ih']
  | add _ _ ih ih' => simp [ih, ih']

theorem assoc_natural_right (w : C.iHom C') (z) :
    assoc p A B C' (whiskerLeft p (dgCot p A B) w z) =
      whiskerLeft p A (whiskerLeft p B w) (assoc p A B C z) := by
  induction w using DG.induction with
  | deg l w dw =>
    induction z using Cot.induction3_deg with
    | sym n i j k x y t hx hy ht dx dy dt =>
      rw [whiskerLeft_sym_deg dw Cot.killed_sym ht (deg_sym dx dy), map_tw,
        assoc_sym, assoc_sym,
        whiskerLeft_sym_deg ((whiskerLeft p B).deg₀ dw) hx Cot.killed_sym dx,
        whiskerLeft_sym_deg dw hy ht dy, Cot.sym_tw_right, mul_add, tw_add_apply]
    | add _ _ ih ih' => simp [ih, ih']
  | add _ _ ih ih' => simp [ih, ih']

end Natural

section Hom

variable (p B) in
/-- Act on a homogeneous chain map in the left factor. -/
def whiskerRightHom (f : A.Hom A' k) : (dgCot p A B).Hom (dgCot p A' B) k :=
  iHom.toHom _ ((whiskerRight p B).deg₀ (iHom.deg_ofHom f))
    ((whiskerRight p B).cycle (iHom.cycle_ofHom f))

variable (p A) in
/-- Act on a homogeneous chain map in the right factor. -/
def whiskerLeftHom (g : B.Hom B' k) : (dgCot p A B).Hom (dgCot p A B') k :=
  iHom.toHom _ ((whiskerLeft p A).deg₀ (iHom.deg_ofHom g))
    ((whiskerLeft p A).cycle (iHom.cycle_ofHom g))

theorem whiskerRightHom_apply (f : A.Hom A' k) (z) :
    whiskerRightHom p B f z = whiskerRight p B (iHom.ofHom f) z := by rfl

theorem whiskerLeftHom_apply (g : B.Hom B' k) (z) :
    whiskerLeftHom p A g z = whiskerLeft p A (iHom.ofHom g) z := by rfl

@[simp] theorem ofHom_whiskerRightHom (f : A.Hom A' k) :
    iHom.ofHom (whiskerRightHom p B f) = whiskerRight p B (iHom.ofHom f) :=
  iHom.ext fun _ => whiskerRightHom_apply ..

@[simp] theorem ofHom_whiskerLeftHom (g : B.Hom B' k) :
    iHom.ofHom (whiskerLeftHom p A g) = whiskerLeft p A (iHom.ofHom g) :=
  iHom.ext fun _ => whiskerLeftHom_apply ..

variable (p) in
/-- Act on degree-zero maps. -/
def map (f : A.Hom A') (g : B.Hom B') : (dgCot p A B).Hom (dgCot p A' B') :=
  (whiskerRightHom p B' f).comp (whiskerLeftHom p A g)

theorem map_whisker (f : A.Hom A') (g : B.Hom B') (z) :
    map p f g z =
      whiskerRight p B' (iHom.ofHom f) (whiskerLeft p A (iHom.ofHom g) z) := by rfl

theorem map_apply (f : A.Hom A') (g : B.Hom B') (z) :
    map p f g z = Cot.map p f.toAddMonoidHom g.toAddMonoidHom z := by
  rw [map_whisker, whiskerRight_apply, whiskerLeft_apply (iHom.deg_ofHom _), Cot.map_map]
  rfl

theorem map_sym (f : A.Hom A') (g : B.Hom B') (hx : Killed p n x) (hy : Killed p n y) :
    map p f g (Cot.sym p n x y) = Cot.sym p n (f x) (g y) :=
  (map_apply _ _ _).trans (Cot.map_sym _ _ hx hy)

@[simp] theorem map_id (z) : map p A.id B.id z = z :=
  (map_apply _ _ _).trans (Cot.map_id p z)

theorem map_map (f : A.Hom A') (g : B.Hom B')
    (f' : A'.Hom A'') (g' : B'.Hom B'') (z) :
    map p f' g' (map p f g z) = map p (f'.comp f) (g'.comp g) z := by
  rw [map_apply, map_apply, map_apply, Cot.map_map]
  rfl

theorem unit_map (g : B.Hom B') (z) :
    unit p B' (map p (Udg p).id g z) = g (unit p B z) := by
  rw [unit_apply, unit_apply, map_apply]
  exact Cot.unit_map _ _

theorem flip_map (f : A.Hom A') (g : B.Hom B') (z) :
    flip p A' B' (map p f g z) = map p g f (flip p A B z) := by
  rw [map_whisker, flip_whiskerRight, flip_whiskerLeft, map_whisker,
    exchange (iHom.deg_ofHom _) (iHom.deg_ofHom _)]
  simp

theorem assoc_map (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') (z) :
    assoc p A' B' C' (map p (map p f g) h z) = map p f (map p g h) (assoc p A B C z) := by
  induction z using Cot.induction3 with
  | sym n x y t hx hy ht =>
    rw [map_sym _ _ Cot.killed_sym ht, map_sym _ _ hx hy,
      assoc_sym, assoc_sym, map_sym _ _ hx Cot.killed_sym, map_sym _ _ hy ht]
  | add _ _ ih ih' => simp [ih, ih']

end Hom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot
