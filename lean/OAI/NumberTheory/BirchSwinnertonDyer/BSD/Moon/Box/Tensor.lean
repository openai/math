module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Quasi

/-!
# Derived tensor

The right-derived cotensor. Its unit (on the primary part) is the
universal primary divisible group in degree zero. Both variables
covariant. We use the explicitly divisible resolutions rather than
injective resolutions as representatives, to keep compatibility with
pullback strict.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate

variable {X Y : Land} {p : Nat.Primes}
variable {A A' A'' B B' B'' : Box X} {i j : ℤ}

section Object

/-- Derived tensor product. -/
@[instance_reducible, expose]
def tensor (p : Nat.Primes) (A B : Box X) : Box X :=
  boxdot p A.inflate B.inflate

scoped notation:84 A:85 " ⊙[" p "] " B:84 => tensor p A B

variable (p A B)

theorem pull_tensor (f : Y ⟶ X) :
    pull f (A ⊙[p] B) = pull f A ⊙[p] pull f B :=
  rfl

theorem stalk_tensor (x) :
    (A ⊙[p] B).stalk x = dgCot p (expand (A.stalk x)) (expand (B.stalk x)) :=
  rfl

@[simp] theorem rawPrimary_tensor : RawPrimary p (A ⊙[p] B) :=
  rawPrimary_boxdot p _ _

@[simp] theorem primary_tensor : Primary p (A ⊙[p] B) :=
  primary_boxdot p _ _

@[simp] theorem divisible_tensor : (A ⊙[p] B).IsDivisible :=
  IsDivisible.boxdot _ A.divisible_inflate B.divisible_inflate

variable {A B} in
theorem RawGE.tensor (ha : A.RawGE i) (hb : B.RawGE j) :
    (A ⊙[p] B).RawGE (i+j) :=
  RawGE.boxdot p ha.inflate hb.inflate

end Object

section Inflation

@[simp] theorem deg_infIn (A : Box X) : Deg 0 (dcl A.infIn) :=
  A.closed_infIn.deg_dcl

@[simp] theorem pb_infIn (A : Box X) (f : Y ⟶ X) :
    pb f (dcl A.infIn) = dcl (pull f A).infIn := by
  rw [pb_dcl _ A.closed_infIn.cyc,rp_infIn]

/-- Conjugation to the inflated representatives. -/
def infMap : (A ⟶ A') →+ (A.inflate ⟶ A'.inflate) :=
  (Box.pre (inv (dcl A.infIn))).comp (post (dcl A'.infIn))

variable (s : A ⟶ A')

theorem infMap_apply : infMap s = inv (dcl A.infIn) ≫ s ≫ dcl A'.infIn := by rfl

@[reassoc] theorem infIn_infMap :
    dcl A.infIn ≫ infMap s = s ≫ dcl A'.infIn := by simp [infMap_apply]

theorem infMap_comp (s' : A' ⟶ A'') :
    infMap (s ≫ s') = infMap s ≫ infMap s' := by simp [infMap_apply]

@[simp] theorem infMap_id (A : Box X) :
    infMap (𝟙 A) = 𝟙 A.inflate := by simp [infMap_apply]

theorem pb_infMap (f : Y ⟶ X) :
    pb f (infMap s) = infMap (pb f s) := by simp [infMap_apply]

variable {s} in
theorem Deg.infMap (ds : Deg i s) : Deg i (infMap s) :=
  (deg_infIn _).inv₀.compL (ds.compR (deg_infIn _))

end Inflation

open boxdot (qR qL)

variable (p B) in
/-- Right whiskering: arrow in left argument. -/
def whiskerRight : (A ⟶ A') →+ (A ⊙[p] B ⟶ A' ⊙[p] B) :=
  (qR p B.inflate).comp infMap

variable (p A) in
/-- Left whiskering: arrow in right argument. -/
def whiskerLeft : (B ⟶ B') →+ (A ⊙[p] B ⟶ A ⊙[p] B') :=
  (qL p A.inflate).comp infMap

scoped notation:81 s:81 " ▷[" p "] " B:82 => whiskerRight p B s
scoped notation:81 A:82 " ◁[" p "] " t:81 => whiskerLeft p A t

variable (p) (s : A ⟶ A') (t : B ⟶ B')

theorem tensorR (B : Box X) : s ▷[p] B = qR p B.inflate (infMap s) := by rfl
theorem tensorL (A : Box X) : A ◁[p] t = qL p A.inflate (infMap t) := by rfl

variable {s t}

theorem Deg.whiskerRight (ds : Deg i s) (B : Box X) : Deg i (s ▷[p] B) :=
  boxdot.deg_qR ds.infMap
theorem Deg.whiskerLeft (dt : Deg j t) (A : Box X) : Deg j (A ◁[p] t) :=
  boxdot.deg_qL dt.infMap

variable (s t)

def whiskerRightHom (B : Box X) :
    (A.D A').Hom ((A ⊙[p] B).D (A' ⊙[p] B)) :=
  .mkZero (whiskerRight p B) (fun _ _ h => Deg.whiskerRight p h B) (by simp)

def whiskerLeftHom (A : Box X) :
    (B.D B').Hom ((A ⊙[p] B).D (A ⊙[p] B')) :=
  .mkZero (whiskerLeft p A) (fun _ _ h => Deg.whiskerLeft p h A) (by simp)

@[simp] theorem whiskerRightHom_apply (B : Box X) :
    whiskerRightHom p B s = s ▷[p] B := by rfl
@[simp] theorem whiskerLeftHom_apply (A : Box X) :
    whiskerLeftHom p A t = A ◁[p] t := by rfl

@[simp] theorem part_whiskerRight (i) :
    part i (s ▷[p] B) = part i s ▷[p] B :=
  (whiskerRightHom p B).graded.part i s
@[simp] theorem part_whiskerLeft (i) :
    part i (A ◁[p] t) = A ◁[p] part i t :=
  (whiskerLeftHom p A).graded.part i t
@[simp] theorem par_whiskerRight (i) :
    par i (s ▷[p] B) = par i s ▷[p] B :=
  (whiskerRightHom p B).graded.par i s
@[simp] theorem par_whiskerLeft (i) :
    par i (A ◁[p] t) = A ◁[p] par i t :=
  (whiskerLeftHom p A).graded.par i t

@[simp] theorem odd_whiskerRight : odd (s ▷[p] B) = odd s ▷[p] B :=
  par_whiskerRight p s 1
@[simp] theorem odd_whiskerLeft : odd (A ◁[p] t) = A ◁[p] odd t :=
  par_whiskerLeft p t 1

variable {p s t}

@[simp] theorem whiskerRight_id : (𝟙 A) ▷[p] B = 𝟙 _ := by
  rw [tensorR, infMap_id, boxdot.qR_id A.divisible_inflate]
  rfl
@[simp] theorem whiskerLeft_id : A ◁[p] (𝟙 B) = 𝟙 _ := by
  rw [tensorL, infMap_id, boxdot.qL_id B.divisible_inflate]
  rfl

@[reassoc, simp] theorem whiskerRight_comp (s : A ⟶ A') (s' : A' ⟶ A'') :
    (s ≫ s') ▷[p] B = s ▷[p] B ≫ s' ▷[p] B := by
  simp only [tensorR,infMap_comp]
  exact boxdot.qR_comp (divisible_inflate _) (divisible_inflate _) _ _

@[reassoc, simp] theorem whiskerLeft_comp (t : B ⟶ B') (t' : B' ⟶ B'') :
    A ◁[p] (t ≫ t') = A ◁[p] t ≫ A ◁[p] t' := by
  simp only [tensorL,infMap_comp]
  exact boxdot.qL_comp (divisible_inflate _) (divisible_inflate _) _ _

instance [IsIso s] : IsIso (s ▷[p] B) :=
  ⟨inv s ▷[p] B, by rw [← whiskerRight_comp]; simp, by rw [← whiskerRight_comp]; simp⟩
instance [IsIso t] : IsIso (A ◁[p] t) :=
  ⟨A ◁[p] inv t, by rw [← whiskerLeft_comp]; simp, by rw [← whiskerLeft_comp]; simp⟩

@[simp] theorem whiskerRight_inv [IsIso s] :
    inv s ▷[p] B = inv (s ▷[p] B) := by
  rw [← cancel_mono (s ▷[p] B), ← whiskerRight_comp]
  simp
@[simp] theorem whiskerLeft_inv [IsIso t] :
    A ◁[p] inv t = inv (A ◁[p] t) := by
  rw [← cancel_mono (A ◁[p] t), ← whiskerLeft_comp]
  simp

@[simp] theorem pb_whiskerRight (f : Y ⟶ X) (s : A ⟶ A') :
    pb f (s ▷[p] B) = (pb f s) ▷[p] pull f B := by
  simp only [tensorR]
  erw [boxdot.pb_qR _ (divisible_inflate _), pb_infMap]
  rfl

@[simp] theorem pb_whiskerLeft (f : Y ⟶ X) (t : B ⟶ B') :
    pb f (A ◁[p] t) = pull f A ◁[p] pb f t := by
  simp only [tensorL]
  erw [boxdot.pb_qL _ (divisible_inflate _), pb_infMap]
  rfl

@[reassoc] theorem exchange (ds : Deg i s) (dt : Deg j t) :
    s ▷[p] B ≫ A' ◁[p] t = tw (i*j) (A ◁[p] t ≫ s ▷[p] B') :=
  boxdot.q_exchange (divisible_inflate _) (divisible_inflate _) ds.infMap dt.infMap

@[reassoc] theorem exchange_par_left (ds : Deg i s) (t : B ⟶ B') :
    s ▷[p] B ≫ A' ◁[p] t = A ◁[p] par i t ≫ s ▷[p] B' := by
  induction t using hom_induction with
  | deg _ _ dt => rw [exchange ds dt, dt.par, map_tw, tw_comp]
  | add => simp [*]

@[reassoc] theorem exchange_par_right (s : A ⟶ A') (dt : Deg j t) :
    s ▷[p] B ≫ A' ◁[p] t = A ◁[p] t ≫ par j s ▷[p] B' := by
  induction s using hom_induction with
  | deg _ _ ds => rw [exchange ds dt, ds.par, map_tw, comp_tw, mul_comm]
  | add => simp [*]

@[reassoc] theorem exchange_left (ds : Deg 0 s) (t : B ⟶ B') :
    s ▷[p] B ≫ A' ◁[p] t = A ◁[p] t ≫ s ▷[p] B' := by
  rw [exchange_par_left ds, par_zero]

@[reassoc] theorem exchange_right (s : A ⟶ A') (dt : Deg 0 t) :
    s ▷[p] B ≫ A' ◁[p] t = A ◁[p] t ≫ s ▷[p] B' := by
  rw [exchange_par_right _ dt, par_zero]

/-- Tensor of arrows; right input acts first. -/
@[expose] def tensorHom (p : Nat.Primes) (s : A ⟶ A') (t : B ⟶ B') :
    A ⊙[p] B ⟶ A' ⊙[p] B' :=
  A ◁[p] t ≫ s ▷[p] B'

theorem Deg.tensorHom (ds : Deg i s) (dt : Deg j t) :
    Deg (i+j) (tensorHom p s t) :=
  ((dt.whiskerLeft p _).comp (ds.whiskerRight p _)).cast (add_comm ..)

@[simp] theorem tensorHom_id (s : A ⟶ A') :
    tensorHom p s (𝟙 B) = s ▷[p] B := by simp [tensorHom]

@[simp] theorem id_tensorHom (t : B ⟶ B') :
    tensorHom p (𝟙 A) t = A ◁[p] t := by simp [tensorHom]

instance [IsIso s] [IsIso t] : IsIso (tensorHom p s t) := by
  unfold tensorHom; infer_instance

@[simp] theorem pb_tensorHom (f : Y ⟶ X) (s : A ⟶ A') (t : B ⟶ B') :
    pb f (tensorHom p s t) = tensorHom p (pb f s) (pb f t) := by
  simp [tensorHom]

variable {t' : B' ⟶ B''}

@[reassoc] theorem tensorHom_comp
    (ds : Deg i s) (s' : A' ⟶ A'') (t : B ⟶ B') (dt' : Deg j t') :
    tensorHom p s t ≫ tensorHom p s' t' = tw (i*j) (tensorHom p (s ≫ s') (t ≫ t')) := by
  simp only [tensorHom, Category.assoc, exchange_assoc ds dt', tw_comp, comp_tw,
    whiskerLeft_comp, whiskerRight_comp]

@[reassoc] theorem tensorHom_comp_left
    (ds : Deg 0 s) (s' : A' ⟶ A'') (t : B ⟶ B') (t' : B' ⟶ B'') :
    tensorHom p s t ≫ tensorHom p s' t' = tensorHom p (s ≫ s') (t ≫ t') := by
  simp [tensorHom, exchange_left_assoc ds]

@[reassoc] theorem tensorHom_comp_right
    (s : A ⟶ A') (s' : A' ⟶ A'') (t : B ⟶ B') (dt' : Deg 0 t') :
    tensorHom p s t ≫ tensorHom p s' t' = tensorHom p (s ≫ s') (t ≫ t') := by
  simp [tensorHom, exchange_right_assoc _ dt']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
