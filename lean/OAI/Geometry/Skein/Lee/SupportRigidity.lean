import OAI.Geometry.Skein.Lee.BasedEquivalence

/-!
A minimal filtered amplitude is determined up to scalar by its support. Based equivalences transport
this rigidity through compositions with crossingless tangles.
-/

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching Contraction
  BasedComplex
open scoped Matrix Classical

variable {I J K D I' J' : BasedBoundary}

abbrev atBoth {M N : BasedComplex I J} (f : M.complex.Matrices N.complex)
    (s : M.CompatiblePairs N) :=
  f s.val.2.val s.val.1.val

structure SupportTransport (M N : BasedComplex I J) (X Y : BasedComplex K D) where
  pairs : M.CompatiblePairs N → X.CompatiblePairs Y
  bijective : Function.Bijective pairs
  map_basePair : pairs (M.basePair N) = X.basePair Y
  nand (a b : M.CompatiblePairs N) : pairs (M.nandPair N a b) = X.nandPair Y (pairs a) (pairs b)
  map : M.complex.Matrices N.complex → X.complex.Matrices Y.complex
  hom {q f} : f ∈ M.complex.Hom N.complex 0 q → map f ∈ X.complex.Hom Y.complex 0 q
  transfers {q f} : f ∈ M.complex.Hom N.complex 0 q →
      ∀ x, atBoth f x = 0 ↔ atBoth (map f) (pairs x) = 0
  reflects {q f} : f ∈ M.complex.Hom N.complex 0 q →
      X.complex.Homotopic Y.complex 0 q (map f) 0 → M.complex.Homotopic N.complex 0 q f 0

namespace SupportTransport
variable {M N H T : BasedComplex I J} {X Y : BasedComplex K D}
  {U : BasedComplex J K} {V : BasedComplex K J}

def trans {P Q : BasedComplex I' J'} (m : SupportTransport M N X Y) (n : SupportTransport X Y P Q) :
    SupportTransport M N P Q where
  pairs := n.pairs ∘ m.pairs
  bijective := n.bijective.comp m.bijective

  map_basePair := by simp [m.map_basePair,n.map_basePair]
  nand := by simp [m.nand,n.nand]
  map := n.map ∘ m.map
  hom t := n.hom (m.hom t)
  transfers h x := (m.transfers h x).trans (n.transfers (m.hom h) (m.pairs x))
  reflects t k := m.reflects t (n.reflects (m.hom t) k)

def mapPair (h : BasedEquiv M H) (n : BasedEquiv N T) (x : M.CompatiblePairs N) :
    H.CompatiblePairs T :=
  ⟨(h.equiv x.val.1, n.equiv x.val.2),
    ⟨(h.compatible_image _).1.symm.trans (x.prop.1.trans (n.compatible_image _).1),
     (h.compatible_image _).2.symm.trans (x.prop.2.trans (n.compatible_image _).2)⟩⟩

def forward (n : BasedEquiv N T) : SupportTransport M N M T where
  pairs := mapPair (BasedEquiv.refl M) n
  bijective := Function.bijective_iff_has_inverse.mpr
    ⟨mapPair (BasedEquiv.refl M) n.symm, fun x => Subtype.ext (Prod.ext rfl (by simp [mapPair, BasedEquiv.symm])),
      fun x=>Subtype.ext (Prod.ext rfl (by simp [mapPair,BasedEquiv.symm]))⟩
  map_basePair := Subtype.ext (Prod.ext rfl n.map_baseState)
  nand x y := Subtype.ext (Prod.ext rfl (n.map_nand ..))
  map f := n.homotopyEquiv.forward * f
  hom u:= by simpa only [zero_add] using mul_mem_hom n.homotopyEquiv.forward_mem u
  transfers {q f} u x := by
    change _ ↔ (n.homotopyEquiv.forward*f) (n.equiv x.val.2).val x.val.1.val = 0
    rw [BasedEquiv.mul_left_entry f u n]
    exact (mul_eq_zero_iff_left (n.nonzero _)).symm
  reflects h v := by
    let w := n.homotopyEquiv
    apply (ChainComplex.homotopic_comp_iff w.forward w.inverse w.left_inv w.forward_mem
        w.inverse_mem h (zero_mem _)).mp
    simpa only [w, zero_add, Matrix.mul_zero] using v

def backward (h : BasedEquiv H M) : SupportTransport M N H N where
  pairs := mapPair h.symm (BasedEquiv.refl N)
  bijective := Function.bijective_iff_has_inverse.mpr
    ⟨mapPair h (BasedEquiv.refl N), fun x => Subtype.ext (Prod.ext (by simp [mapPair, BasedEquiv.symm]) rfl),
     fun x=>Subtype.ext (Prod.ext (by simp [mapPair,BasedEquiv.symm]) rfl)⟩
  map_basePair := Subtype.ext (Prod.ext h.symm.map_baseState rfl)
  nand x y := Subtype.ext (Prod.ext (h.symm.map_nand ..) rfl)
  map f := f*h.homotopyEquiv.forward
  hom u:= by simpa only [add_zero] using mul_mem_hom u h.homotopyEquiv.forward_mem
  transfers {q f} u x := by
    change f _ _ = 0 ↔ (f*h.homotopyEquiv.forward) x.val.2.val (h.equiv.symm x.val.1).val = 0
    rw [BasedEquiv.mul_right_entry h u, mul_eq_zero_iff_right (h.nonzero _),
      h.equiv.apply_symm_apply]
  reflects u t := by
    apply h.homotopyEquiv.cancel_precomp u (zero_mem _)
    simpa only [add_zero, Matrix.zero_mul] using t

def through (h : BasedEquiv M H) (n : BasedEquiv N T) : SupportTransport M N H T :=
  (forward n).trans (backward h.symm)

end SupportTransport

structure BijectiveEnds (M : BasedComplex I J) : Prop where
  left : Function.Bijective (M.leftColors)
  right : Function.Bijective (M.rightColors)

namespace SupportTransport
variable {M N : BasedComplex I J} {U : BasedComplex J K} {V : BasedComplex K J}
 {X : BasedComplex K I} {Y : BasedComplex I K}

def peelR {M N : BasedComplex I J} (c : BijectiveEnds U)
  (x : (M⋆U).CompatiblePairs (N⋆U)) : M.CompatiblePairs N := by
  let a := x.val.1; let b := x.val.2
  have l : BasedTangle.leftColors a.val = BasedTangle.leftColors b.val := x.prop.1
  have r : BasedTangle.rightColors a.val = BasedTangle.rightColors b.val := x.prop.2
  have e : M.snd U a = N.snd U b :=
     c.right.1 ((colors_comp a.val).2.symm.trans (r.trans (colors_comp b.val).2))
  exact ⟨(M.fst U a, N.fst U b),
    (colors_comp a.val).1.symm.trans (l.trans (colors_comp b.val).1),
    (M.middle_colors_eq U a).trans ((congrArg U.leftColors e).trans (N.middle_colors_eq U b).symm)⟩

lemma commonR (c : BijectiveEnds U) (x : (M⋆U).CompatiblePairs (N⋆U)) :
  M.snd U x.val.1 = N.snd U x.val.2 :=
  c.right.1 ((colors_comp x.val.1.val).2.symm.trans (x.prop.2.trans (colors_comp x.val.2.val).2))

def extendR (c : BijectiveEnds U) (v : M.CompatiblePairs N) : (M⋆U).CompatiblePairs (N⋆U) := by
  let y := (c.left.2 (M.rightColors v.val.1)).choose
  have d : M.rightColors v.val.1 = U.leftColors y := (c.left.2 _).choose_spec.symm
  refine ⟨(M.glueState U v.val.1 y d, N.glueState U v.val.2 y (v.prop.2.symm.trans d)), ?_, ?_⟩
  · exact (colors_comp _).1.trans
     ((congrArg M.leftColors (M.fst_glue ..)).trans (v.prop.1.trans
         (((colors_comp _).1.trans (congrArg N.leftColors (N.fst_glue ..))).symm)))
  · exact ((colors_comp _).2.trans (congrArg U.rightColors (M.snd_glue ..))).trans
         (((colors_comp _).2.trans (congrArg U.rightColors (N.snd_glue ..))).symm)

lemma peel_extend_right (c : BijectiveEnds U) (x : M.CompatiblePairs N) :
    peelR c (extendR c x) = x :=
  Subtype.ext (Prod.ext (M.fst_glue ..) (N.fst_glue ..))

lemma injective_peelRight (c : BijectiveEnds U) :
    Function.Injective (peelR (M := M) (N := N) c) := by
  have each (M : BasedComplex I J) : Function.Injective (M.fst U) := by
    intro x y h
    exact M.composedState_ext U h (c.left.1 ((M.middle_colors_eq U x).symm.trans
          ((congrArg M.rightColors h).trans (M.middle_colors_eq U y))))
  exact fun x y h => Subtype.ext (Prod.ext (each M (congrArg (fun z => z.val.1) h))
    (each N (congrArg (fun z => z.val.2) h)))

def alongR (c : BijectiveEnds U)
    (i : HomotopyEquiv (U.complex◇V.complex) (identityComplex J.toBoundary) 0 0) :
      SupportTransport M N (M⋆U) (N⋆U) where
  pairs := extendR c
  bijective := have l := peel_extend_right (M := M) (N := N) c; Function.bijective_iff_has_inverse.mpr
    ⟨_, l, fun x => injective_peelRight c (l _)⟩
  map_basePair := injective_peelRight c ((peel_extend_right c _).trans (Subtype.ext (Prod.ext (fst_glue ..) (fst_glue ..))).symm)
  nand x y := injective_peelRight c (by
    rw [peel_extend_right]; apply Subtype.ext; apply Prod.ext <;>
    simp [peelR, BasedComplex.nandPair, comp, nandComp, extendR])
  map := appendHom U.complex
  hom h := attaches _ h
  transfers {q f} _ x := by
    let k := extendR c x
    have b : (Tangle.components k.val.2.val).2 = (Tangle.components k.val.1.val).2 :=
       congrArg Subtype.val (commonR c k).symm
    change _ ↔ appendHom U.complex f k.val.2.val k.val.1.val = 0
    erw [appendHom, tensorMap_at, Matrix.one_apply, b, ite_eq_left rfl, mul_one, zero_mul, χ_zero,
        one_mul]
    change _ ↔ atBoth f (peelR c k) = 0
    rw [peel_extend_right]
  reflects {q f} h v := reflects_homotopy i h (zero_mem _) (by
    rw [show appendHom U.complex (0 : M.complex.Matrices N.complex) = 0 from map_zero
        ((attach U.complex).map M.complex N.complex 0)]
    exact v)

def peelL (c : BijectiveEnds X)
  (x : (X⋆M).CompatiblePairs (X⋆N)) : M.CompatiblePairs N := by
  let a := x.val.1; let b := x.val.2
  have l : BasedTangle.leftColors a.val = BasedTangle.leftColors b.val := x.prop.1
  have r : BasedTangle.rightColors a.val = BasedTangle.rightColors b.val := x.prop.2
  have e : X.fst M a = X.fst N b :=
     c.left.1 ((colors_comp a.val).1.symm.trans (l.trans (colors_comp b.val).1))
  exact ⟨(X.snd M a, X.snd N b),
    (X.middle_colors_eq M a).symm.trans ((congrArg X.rightColors e).trans (X.middle_colors_eq N b)),
    (colors_comp a.val).2.symm.trans (r.trans (colors_comp b.val).2)⟩

lemma commonL (c : BijectiveEnds X) (x : (X⋆M).CompatiblePairs (X⋆N)) :
  X.fst M x.val.1 = X.fst N x.val.2 :=
  c.left.1 ((colors_comp x.val.1.val).1.symm.trans (x.prop.1.trans (colors_comp x.val.2.val).1))

def extendL (c : BijectiveEnds X) (v : M.CompatiblePairs N) : (X⋆M).CompatiblePairs (X⋆N) := by
  let y := (c.right.2 (M.leftColors v.val.1)).choose
  have d : X.rightColors y = M.leftColors v.val.1 := (c.right.2 _).choose_spec
  refine ⟨(X.glueState M y v.val.1 d, X.glueState N y v.val.2 (d.trans v.prop.1)), ?_, ?_⟩
  · exact ((colors_comp _).1.trans (congrArg X.leftColors (X.fst_glue ..))).trans
         (((colors_comp _).1.trans (congrArg X.leftColors (X.fst_glue ..))).symm)
  · exact (colors_comp _).2.trans
     ((congrArg M.rightColors (X.snd_glue ..)).trans (v.prop.2.trans
         (((colors_comp _).2.trans (congrArg N.rightColors (X.snd_glue ..))).symm)))

lemma peel_extend_left (c : BijectiveEnds X) (x : M.CompatiblePairs N) :
    peelL c (extendL c x) = x :=
  Subtype.ext (Prod.ext (X.snd_glue ..) (X.snd_glue ..))

lemma injective_peelLeft (c : BijectiveEnds X) :
    Function.Injective (peelL (M := M) (N := N) c) := by
  have each (M : BasedComplex I J) : Function.Injective (X.snd M) := by
    intro x y h
    exact X.composedState_ext M (c.right.1 ((X.middle_colors_eq M x).trans
          ((congrArg M.leftColors h).trans (X.middle_colors_eq M y).symm))) h
  exact fun x y h => Subtype.ext (Prod.ext (each M (congrArg (fun z => z.val.1) h))
    (each N (congrArg (fun z => z.val.2) h)))

def alongL (c : BijectiveEnds X)
    (i : HomotopyEquiv (Y.complex◇X.complex) (identityComplex I.toBoundary) 0 0) :
      SupportTransport M N (X⋆M) (X⋆N) where
  pairs := extendL c
  bijective := have l := peel_extend_left (M := M) (N := N) c; Function.bijective_iff_has_inverse.mpr
    ⟨_, l, fun x => injective_peelLeft c (l _)⟩
  map_basePair := injective_peelLeft c ((peel_extend_left c _).trans (Subtype.ext (Prod.ext (snd_glue ..) (snd_glue ..))).symm)
  nand x y := injective_peelLeft c (by
    rw [peel_extend_left]; apply Subtype.ext; apply Prod.ext <;>
    simp [peelL, BasedComplex.nandPair, comp, nandComp, extendL])
  map := Prepend.prepend 0 X.complex
  hom h := Prepend.attaches _ h
  transfers {q f} _ x := by
    let k := extendL c x
    have b : (Tangle.components k.val.2.val).1 = (Tangle.components k.val.1.val).1 :=
       congrArg Subtype.val (commonL c k).symm
    change _ ↔ Prepend.prepend 0 X.complex f k.val.2.val k.val.1.val = 0
    erw [Prepend.prepend, tensorMap_at, Matrix.one_apply, b, ite_eq_left rfl, one_mul, zero_mul,
        χ_zero, one_mul]
    change _ ↔ atBoth f (peelL c k) = 0
    rw [peel_extend_left]
  reflects {q f} h v := Prepend.reflects_homotopy i h (zero_mem _) (by
    rw [show Prepend.prepend 0 X.complex (0 : M.complex.Matrices N.complex) =
        0 from map_zero ((Prepend.attach X.complex).map M.complex N.complex 0)]
    exact v)

end SupportTransport

end

end OAI.Geometry.Skein.Lee.BasedTangle

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open Complexes Complexes.Matching Tangle Tangle.Boundary Complexes.ChainComplex Contraction
  BasedComplex Fintype
open scoped Matrix Classical

variable {I J K D : BasedBoundary}

structure SupportDegree (M N : BasedComplex I J) (m q : ℤ) (A : M.CompatiblePairs N → Prop) :
    Prop where
  basePair : A (M.basePair N)
  nand {x y} : A x → A y → A (M.nandPair N x y)
  card_degree : ∃ c k : ℕ, card (M.CompatiblePairs N) = 2^c ∧
                    card {x // A x} = 2^k ∧ q = m + c - 2*(k : ℤ)

structure SupportRigidity (M N : BasedComplex I J) (m : ℤ) : Prop where
  exists_map {q A} : SupportDegree M N m q A →
    ∃ f ∈ M.complex.Hom N.complex 0 q, ∀ x, (atBoth f x ≠ 0 ↔ A x)
  homotopic_zero {q A f} : SupportDegree M N m q A → f ∈ M.complex.Hom N.complex 0 q →
    (∀ x, atBoth f x ≠ 0 → A x ∧ x ≠ M.basePair N) → M.complex.Homotopic N.complex 0 q f 0

namespace SupportRigidity
variable {M N : BasedComplex I J} {m : ℤ}

lemma exists_normalized_map (r : SupportRigidity M N m) {q A} (a : SupportDegree M N m q A) :
    ∃ f ∈ M.complex.Hom N.complex 0 q, atBoth f (M.basePair N) = 1 ∧
      ∀ x, (atBoth f x ≠ 0 ↔ A x) := by
  obtain ⟨f, u, w⟩ := r.exists_map a
  have v := (w _).mpr a.basePair
  refine ⟨_, (M.complex.Hom N.complex 0 q).smul_mem (atBoth f (M.basePair N))⁻¹ u,
      inv_mul_cancel₀ v, fun x => ?_⟩
  change (atBoth f (M.basePair N))⁻¹ * atBoth f x ≠ 0 ↔ _
  rw [Ne, mul_eq_zero_iff_left (inv_ne_zero v)]
  exact w x

lemma unique (r : SupportRigidity M N m) {q A} (a : SupportDegree M N m q A)
    {f g} (hf : f ∈ M.complex.Hom N.complex 0 q) (hg : g ∈ M.complex.Hom N.complex 0 q)
    (p : (atBoth f (M.basePair N) = atBoth g (M.basePair N)))
    (t : ∀ x, (atBoth f x ≠ 0 ∨ atBoth g x ≠ 0) → A x) : M.complex.Homotopic N.complex 0 q f g := by
  have u : ∀ x, atBoth (f-g) x ≠ 0 → A x ∧ x ≠ M.basePair N := by
    intro x y; change atBoth f x - atBoth g x ≠ 0 at y
    refine ⟨t _ ?_, fun h => y (sub_eq_zero.mpr (h.symm ▸ p))⟩
    contrapose! y; simp [y]
  obtain ⟨x, y, z⟩ := r.homotopic_zero a ((M.complex.Hom N.complex 0 q).sub_mem hf hg) u
  rw [sub_zero] at z
  exact ⟨x, y, z⟩

variable {X Y : BasedComplex K D}

private lemma pullback {q A} (p : SupportTransport X Y M N) (a : SupportDegree M N m q A) :
    SupportDegree X Y m q (A ∘ p.pairs) where
  basePair:=by simpa [p.map_basePair] using a.basePair
  nand h k:=by simpa [p.nand] using a.nand h k
  card_degree := by
    let e := Equiv.ofBijective _ p.bijective
    erw [card_congr e, card_congr (e.subtypeEquiv (q := A) (p := A∘p.pairs) (fun _ => Iff.rfl))]
    exact a.card_degree

lemma transport (p : SupportTransport X Y M N) (q : SupportTransport M N X Y)
    (r : SupportRigidity X Y m) :
    SupportRigidity M N m where
  exists_map a := by
    obtain ⟨f, u, v⟩ := r.exists_map (SupportRigidity.pullback p a)
    refine ⟨_, p.hom u, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := p.bijective.2 y
    exact (not_congr (p.transfers u x).symm).trans (v x)
  homotopic_zero {c A f} a u v := by
    let i := Equiv.ofBijective _ q.bijective
    let B := A ∘ i.symm
    have t : ∀ x, B (q.pairs x) ↔ A x := fun x => iff_of_eq (congrArg A (i.symm_apply_apply _))
    have e : SupportDegree X Y m c B := by
      refine ⟨q.map_basePair ▸ (t _).mpr a.basePair, ?_, ?_⟩
      · intro x y
        obtain ⟨k, rfl⟩ := q.bijective.2 x;obtain ⟨l, rfl⟩ := q.bijective.2 y

        rw [←q.nand, t, t, t]; exact fun h k => a.nand h k
      · erw [←card_congr i, ←card_congr (i.subtypeEquiv (q := B) (p := A) (fun x => (t _).symm))]
        exact a.card_degree
    exact q.reflects u (r.homotopic_zero e (q.hom u) (by
      intro x d; obtain ⟨k, rfl⟩ := q.bijective.2 x
      obtain ⟨b, h⟩ := v k ((not_congr (q.transfers u k)).mpr d)
      exact ⟨(t _).mpr b, mt (fun g => q.bijective.1 (g.trans q.map_basePair.symm)) h⟩))

structure Mutual (M N : BasedComplex I J) (X Y : BasedComplex K D) : Prop where
  forward : Nonempty (SupportTransport M N X Y)
  backward : Nonempty (SupportTransport X Y M N)

lemma of_mutual (e : Mutual M N X Y) (r : SupportRigidity X Y m) : SupportRigidity M N m :=
  transport e.backward.some e.forward.some r

lemma Mutual.via {V W : BasedComplex I J} (s : Equivalent M V) (t : Equivalent N W) :
    Mutual M N V W :=
  ⟨s.map2 SupportTransport.through t, s.symm.map2 SupportTransport.through t.symm⟩

variable {A B : BasedBoundary} {L R : BasedComplex A B}

lemma Mutual.trans (e : Mutual M N X Y) (d : Mutual X Y L R) : Mutual M N L R :=
  ⟨e.forward.map2 SupportTransport.trans d.forward, d.backward.map2 SupportTransport.trans
      e.backward⟩

end SupportRigidity

end

end OAI.Geometry.Skein.Lee.BasedTangle

/-! ## Bare cells -/

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching ColoringSystem
  Contraction BasedComplex
open scoped Matrix Classical

section
variable {A B U V W E : Type} {m : Matching A B}

def zipColorings (f : U→V→W) (x : m.Coloring U) (y : m.Coloring V) : m.Coloring W where
  L i := f (x.L i) (y.L i)
  R i := f (x.R i) (y.R i)
  inside i := f (x.inside i) (y.inside i)
  agrees := by
    intro i;have a := x.agrees i;have b := y.agrees i
    generalize m.strands i = u at *
    cases i <;> cases u
    all_goals exact congrArg₂ f a b

def nandColoring (x y z : m.Coloring Bool) :=
  zipColorings (fun f i => f i) (zipColorings basedNand x y) z

end

variable {I J : BasedBoundary}

structure BasedResolution (I J : BasedBoundary) where
  resolution : Resolution I.toBoundary J.toBoundary
  baseState : resolution.State
  pre : Boundary.sourceColors baseState = I.base
  post : Boundary.targetColors baseState = J.base

namespace BasedResolution
variable (d n : BasedResolution I J)

def state (x : d.resolution.State) : BasedTangle.IsolatedState (unshifted d.resolution) :=
  ⟨stateEquiv d.resolution x, Contraction.zero _⟩

abbrev coloring (x : BasedTangle.IsolatedState (unshifted d.resolution)) :
    d.resolution.State := x.val.snd

def basedComplex : BasedComplex I J where
  complex := unshifted d.resolution
  baseState := d.state d.baseState
  hasMatching := ⟨fun _ => False, fun _ _ w => (w (zero _)).elim, fun _ _ w => (w (zero _)).elim⟩
  nand x y := d.state (nandColoring d.baseState x.val.snd y.val.snd)
  left := d.pre
  right := d.post
  nandL x y := funext (by rw [←d.pre];rintro (i|i)<;>rfl)
  nandR x y := funext (by rw [←d.post];rintro (i|i)<;>rfl)

abbrev PairedColorings (U) := d.resolution.CompatiblePair n.resolution U

def correspondence :
    BasedResolution.PairedColorings d n Bool ≃ d.basedComplex.CompatiblePairs n.basedComplex where
 toFun t := ⟨(d.state t.source, n.state t.target), (sameEnds_iff ..).mp ⟨t.left_eq, t.right_eq⟩⟩
 invFun t := ⟨_, _, (sameEnds_iff ..).mpr t.prop|>.1, (sameEnds_iff ..).mpr t.prop|>.2⟩
 left_inv _ := rfl
 right_inv _ := rfl

variable {d n}
variable {V : Type} (p : (d.resolution.pairSystem n.resolution).Coordinates V)

def label :
    Colors V ≃ d.basedComplex.CompatiblePairs n.basedComplex := (p.equiv Bool).trans
      (correspondence _ _)

abbrev baseColoring := (label p).symm (d.basedComplex.basePair n.basedComplex)

variable (x y : Colors V)

lemma recolor_pair (x : Colors V) :
    (p.equiv Bool x).source = (p.equiv V id).source.recolor x ∧
    (p.equiv Bool x).target = (p.equiv V id).target.recolor x :=
  ⟨congrArg CompatiblePair.source (ColoringSystem.NaturalEquiv.natural p x id),
   congrArg CompatiblePair.target (ColoringSystem.NaturalEquiv.natural p x id)⟩

lemma nand :
    label p (pointwiseNand (baseColoring p) x y) = d.basedComplex.nandPair n.basedComplex
      (label p x) (label p y) := by
  have a : (p.equiv Bool (baseColoring p)).source = d.baseState :=
      congrArg (fun q => (d.coloring q.val.1)) ((label p).apply_symm_apply _)
  have b : (p.equiv Bool (baseColoring p)).target = n.baseState :=
      congrArg (fun q => n.coloring q.val.2) ((label p).apply_symm_apply _)
  apply Subtype.ext; apply Prod.ext
  · change d.state _ = d.state _
    congr 1; change (p.equiv _ _).source = nandColoring d.baseState (p.equiv _ x).source (p.equiv _ y).source
    simp_rw [←a, show ∀ z : Colors V, _ from fun z => (recolor_pair p z).1]; rfl
  · change n.state _ = n.state _
    congr 1; change (p.equiv _ _).target = nandColoring n.baseState (p.equiv _ x).target (p.equiv _ y).target
    simp_rw [←b, show ∀ z : Colors V, _ from fun z => (recolor_pair p z).2]; rfl

lemma normalize_ne_zero_iff {g : d.resolution.StateMatrix n.resolution} (z : Colors V) :
   p.pull (normalizedEntry g) z ≠ 0 ↔ atBoth (singletonMap g) (label p z) ≠ 0 :=
     div_ne_zero_iff.trans
      (and_iff_left (boundaryFactor_ne_zero _))

variable [Fintype V]

omit [Fintype V] in
def ofAmplitude (f : Amplitude (Colors V)) : d.resolution.StateMatrix n.resolution :=
   d.resolution.extendByZero n.resolution (fun x => boundaryFactor x.source.L *
       f ((p.equiv Bool).symm x))

omit [Fintype V] in
lemma normalize_ofAmplitude (f : Amplitude (Colors V)) :
    p.pull (normalizedEntry (ofAmplitude p f)) = f := by
    funext z; change ofAmplitude p f _ _ / boundaryFactor _ = _
    rw [ofAmplitude, extendByZero_apply (by constructor; exact (p.equiv _ z).left_eq;exact (p.equiv _ z).right_eq)]
    rw (transparency := .default) [(p.equiv Bool).symm_apply_apply]
    field_simp

abbrev boundaryCard (I J : BasedBoundary) : ℤ := Fintype.card (I.incoming ⊕ J.outgoing)

private lemma exists_support_dimension {A q} (h : SupportDegree d.basedComplex n.basedComplex
      (boundaryCard I J) q A) :
  ∃ k : ℕ, Fintype.card {z//A (label p z)} = 2^k ∧ q-boundaryCard I J =
    Fintype.card V-2*(k : ℤ) := by
  obtain ⟨c, k, u, v, w⟩ := h.card_degree
  rw [←Fintype.card_congr (label p)] at u
  replace u : Fintype.card V = c := Nat.pow_right_injective (by decide : 1 < 2)
    (by simpa [Colors] using u)
  exact ⟨k, by erw [Fintype.card_congr ((label p).subtypeEquiv (q := A) (fun _ => Iff.rfl))]; exact v, by omega⟩

include p in
private theorem rigid_of_coordinates :
    SupportRigidity d.basedComplex n.basedComplex (boundaryCard I J) where
  exists_map {q A} h := by
    obtain ⟨k, u, v⟩ := exists_support_dimension p h
    obtain ⟨f, lot, qf⟩ := exists_exact_support (a := baseColoring p)
       (fun x y a b => nand p x y ▸ h.nand a b)
       ((label p).apply_symm_apply _ ▸ h.basePair : A _) u
    refine ⟨singletonMap (ofAmplitude p f), singletonMap_mem_hom _ _
        (mem_filteredMaps_iff.mpr ⟨supported_extendByZero _, ?_⟩), fun z => ?_⟩
    · erw [knownFiltration p, p.filtration_eq_pullback, normalize_ofAmplitude p, v];exact lot
    · obtain ⟨z, rfl⟩ := (label p).surjective z
      rw [←normalize_ne_zero_iff, normalize_ofAmplitude]; exact qf z
  homotopic_zero {q A _} h u l := by
    obtain ⟨k, m, v⟩ := exists_support_dimension p h
    obtain ⟨g, a, rfl⟩ := (mem_unshifted_hom_iff ..).mp u
    obtain ⟨a, b⟩ := mem_filteredMaps_iff.mp a
    erw [knownFiltration p, p.filtration_eq_pullback, v] at b
    have f :=
      eq_zero_of_small_support ((label p).apply_symm_apply _ ▸ h.basePair :
          A (label p (baseColoring p))) m
      b (fun x e => ⟨(l _ ((normalize_ne_zero_iff p x).mp e)).1,
        fun w => (l _ ((normalize_ne_zero_iff p x).mp e)).2
         (w.symm ▸ (label p).apply_symm_apply _)⟩)
    apply (homotopic_iff_of_zero_d ..).mpr
    have r : d.resolution.StateMatrix n.resolution := g
    suffices g = 0 from by rw[this]; rfl
    ext i j
    by_cases e : SameEnds j i
    · let z : BasedResolution.PairedColorings d n Bool := ⟨j, i, e.1, e.2⟩
      have l := congrFun f ((p.equiv Bool).symm z)
      unfold Coordinates.pull at l
      erw [(p.equiv Bool).apply_symm_apply z] at l
      exact (div_eq_zero_iff.mp l).resolve_right (boundaryFactor_ne_zero _)
    exact a j i e

theorem supportRigidity (d n : BasedResolution I J) :
    SupportRigidity d.basedComplex n.basedComplex (boundaryCard I J) :=
    rigid_of_coordinates (orbitCoordinates d.resolution n.resolution)

end BasedResolution

end

end OAI.Geometry.Skein.Lee.BasedTangle

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching ColoringSystem
  Contraction BasedComplex BasedResolution
open scoped Matrix Classical
variable {I J W T : BasedBoundary}
variable (A : BasedComplex I J) (B : BasedComplex J W) (C : BasedComplex W T)

def basedEquivOf {N : BasedComplex I J} (f : HomotopyEquiv A.complex N.complex 0 0)
    (g : A.IsolatedState ≃ N.IsolatedState)
   (nd : ∀ x y, g (A.nand x y) = N.nand (g x) (g y))
   (t : g A.baseState = N.baseState) (s : ∀ x y, f.forward y.val x.val ≠ 0→g x = y)
   : BasedEquiv A N :=
   ⟨f, g, s _ _, t, nd⟩

abbrev identityResolution (I : BasedBoundary) : BasedResolution I I :=
  ⟨trivialResolution _, identityColoring _ I.base, source_identityColoring _,
      (Tangle.identity_coloring_colors _).symm.trans (source_identityColoring _)⟩

abbrev unit (I : BasedBoundary) := (identityResolution I).basedComplex

lemma bijectiveEnds_unit (I : BasedBoundary) : BijectiveEnds (unit I) := by
  have a : Function.Bijective ((unit I).leftColors) := ⟨
    fun _ _ h => Subtype.ext (identity_state_eq_iff.mpr h), fun f =>
    ⟨(identityResolution I).state (identityColoring _ f), source_identityColoring _⟩⟩
  exact ⟨a, (show (unit I).rightColors = (unit I).leftColors from funext
        fun x => (identity_state_colors x.val).symm) ▸ a⟩

lemma bijective_first (c : BijectiveEnds B) : Function.Bijective (A.fst B) :=
  ⟨fun _ _ h => A.composedState_ext B h (c.left.1 ((A.middle_colors_eq ..).symm.trans
          ((congrArg A.rightColors h).trans (A.middle_colors_eq ..)))),
    fun x => let ⟨y, w⟩ := c.left.2 (A.rightColors x)
            ⟨_, A.fst_glue B x y w.symm⟩⟩

lemma bijective_second (c : BijectiveEnds A) : Function.Bijective (A.snd B) :=
  ⟨fun _ _ h => A.composedState_ext B (c.right.1 ((A.middle_colors_eq ..).trans
          ((congrArg B.leftColors h).trans (A.middle_colors_eq ..).symm))) h,
    fun y => let ⟨x, w⟩ := c.right.2 (B.leftColors y)
            ⟨_, A.snd_glue B x y w⟩⟩

def rightUnitor : BasedEquiv (A⋆unit J) A :=
  basedEquivOf _ (Tangle.rightUnitor A.complex)
   (Equiv.ofBijective _ (bijective_first A _ (bijectiveEnds_unit _))) (fun _ _ => fst_glue ..)
     (fst_glue ..)
   (fun _ _ h => Subtype.ext (of_not_not fun e => h (GradedEquiv.forward_eq_zero _ _ _
           (Ne.symm e))))

def leftUnitor : BasedEquiv (unit I⋆A) A :=
  basedEquivOf _ (Tangle.leftUnitor A.complex)
   (Equiv.ofBijective _ (bijective_second _ A (bijectiveEnds_unit _))) (fun _ _ => snd_glue ..)
     (snd_glue ..)
   (fun _ _ h => Subtype.ext (of_not_not fun e => h (GradedEquiv.forward_eq_zero _ _ _
           (Ne.symm e))))

def rebracket :
   ((A⋆B)⋆C).IsolatedState ≃ (A⋆B⋆C).IsolatedState :=
  (gradedAssoc A.complex B.complex C.complex).stateEquiv.subtypeEquiv (by
    intro x
    change Isolated ((A.complex◇B.complex)◇C.complex).d _ ↔ Isolated
      (A.complex◇B.complex◇C.complex).d _
    rw [isolated_comp_iff, isolated_comp_iff, isolated_comp_iff, isolated_comp_iff, and_assoc]
    let v := gradedAssoc_apply x
    exact iff_of_eq (congrArg (fun g => Isolated A.complex.d g.1 ∧ Isolated B.complex.d g.2.1 ∧
          Isolated C.complex.d g.2.2) v.symm)
  )

theorem associator_components (x) :
  A.fst (B⋆C) (rebracket A B C x) = A.fst B ((A⋆B).fst C x) ∧
  B.fst C (A.snd (B⋆C) (rebracket A B C x)) = A.snd B ((A⋆B).fst C x) ∧
  B.snd C (A.snd (B⋆C) (rebracket A B C x)) = (A⋆B).snd C x :=
  ⟨Subtype.ext (congrArg Prod.fst (gradedAssoc_apply x.val)),
   Subtype.ext (congrArg (fun t => t.2.1) (gradedAssoc_apply x.val)), Subtype.ext (congrArg (fun t => t.2.2) (gradedAssoc_apply x.val))⟩

@[simp] theorem first_nand (x y : (A⋆B).IsolatedState) :
  A.fst B ((A⋆B).nand x y) = A.nand (A.fst B x) (A.fst B y) := fst_glue ..

@[simp] theorem second_nand (x y : (A⋆B).IsolatedState) :
  A.snd B ((A⋆B).nand x y) = B.nand (A.snd B x) (A.snd B y) := snd_glue ..

def associator : BasedEquiv ((A⋆B)⋆C) (A⋆B⋆C) := by
  apply basedEquivOf _ (Tangle.associator A.complex B.complex C.complex) (rebracket A B C)
  · intro x y
    apply A.composedState_ext (B⋆C)
    · simp [(associator_components A B C _).1]
    apply B.composedState_ext C
    <;> simp <;>
    simp [(associator_components A B C _).2]
  · apply A.composedState_ext (B⋆C)
    · rw [(associator_components A B C _).1]; simp [BasedComplex.comp]
    apply B.composedState_ext C
    · rw [(associator_components A B C _).2.1]; simp [BasedComplex.comp]
    rw [(associator_components A B C _).2.2]; simp [BasedComplex.comp]
  intro x y h
  exact Subtype.ext (of_not_not fun e => h (GradedEquiv.forward_eq_zero _ _ _ (Ne.symm e)))

lemma bijectiveEnds_comp (m : BijectiveEnds A) (n : BijectiveEnds B) : BijectiveEnds (A⋆B) := by
  constructor
  · rw [show BasedComplex.leftColors (A⋆B) = (BasedComplex.leftColors A)∘A.fst B from funext
        fun _ => (colors_comp _).1]
    exact m.left.comp (bijective_first A B n)
  rw [show BasedComplex.rightColors (A⋆B) = (BasedComplex.rightColors B)∘A.snd B from funext
      fun _ => (colors_comp _).2]
  exact n.right.comp (bijective_second A B m)

def composeResolutions (m : BasedResolution I J) (n : BasedResolution J W) :
    BasedResolution I W where
  resolution := m.resolution◆n.resolution
  baseState := glueColorings m.baseState n.baseState (m.post.trans n.pre.symm)
  pre := (colors_components _).1.trans (by rw [components_glue];exact m.pre)
  post := (colors_components _).2.trans (by rw [components_glue];exact n.post)

private def identityRenaming {A B : Type} (m : Matching A B) : m.ColoringEquiv m := {
  key := {equiv := fun _ => Equiv.refl _, natural := fun _ _ => rfl}
  align := fun _ => ⟨rfl, rfl⟩ }

def compositionEquiv (m : BasedResolution I J) (n : BasedResolution J W) :
    GradedEquiv (m.basedComplex.complex◇n.basedComplex.complex).gradedSum
      (composeResolutions m n).basedComplex.complex.gradedSum 0 0 where
 vertexEquiv := Equiv.punitProd Unit
 localEquiv _ := identityRenaming _
 degree _ := rfl
 quantumDegree _ := rfl

private lemma compositionEquiv_mem_hom (m : BasedResolution I J) (n : BasedResolution J W) :
    (compositionEquiv m n).forwardMap ∈ Hom (m.basedComplex.complex◇n.basedComplex.complex)
      (composeResolutions m n).basedComplex.complex 0 0 := (compositionEquiv m n).forward_mem_hom
      (by
      intros i j
      change 0*_ = χ 0 * (1*(tensorMap 0 0 1 + tensorMap 1 1 0 :
            Matrices (m.basedComplex.complex◇n.basedComplex.complex)
            (m.basedComplex.complex◇n.basedComplex.complex)) i j)
      erw [Matrix.add_apply, tensorMap_at, tensorMap_at]; simp)

def compositionStateEquiv (m : BasedResolution I J) (n : BasedResolution J W) :
  (m.basedComplex⋆n.basedComplex).IsolatedState ≃
    (composeResolutions m n).basedComplex.IsolatedState :=
 (compositionEquiv m n).stateEquiv.subtypeEquiv (by
    intro x
    exact iff_of_true (isolated_comp_iff.mpr ⟨zero _, zero _⟩) (zero _))

private lemma components_nandColoring {x : Resolution I.toBoundary J.toBoundary}
    {y : Resolution J.toBoundary W.toBoundary}
   (a b c : (x◆y).State) :
    Boundary.components (nandColoring a b c) = (nandColoring (Boundary.components a).1
        (Boundary.components b).1 (Boundary.components c).1, nandColoring (Boundary.components a).2
        (Boundary.components b).2 (Boundary.components c).2) := by
    ext i <;> first | rfl | cases i <;>rfl

def composeBasedEquiv (m : BasedResolution I J) (n : BasedResolution J W) :
  BasedEquiv (m.basedComplex⋆n.basedComplex) (composeResolutions m n).basedComplex := by
  apply basedEquivOf _ ((compositionEquiv m n).homotopyEquiv (compositionEquiv_mem_hom m n))
    (compositionStateEquiv m n)
  · intro x y
    change (composeResolutions m n).state _ = (composeResolutions m n).state _
    congr 1
    change glueColorings (nandColoring m.baseState _ _) (nandColoring n.baseState _ _) _ =
      nandColoring (glueColorings m.baseState n.baseState _) x.val.snd y.val.snd
    apply Tangle.state_ext
    erw [components_nandColoring, components_glue, components_glue]; rfl
  · exact rfl
  intro x y h
  exact Subtype.ext (of_not_not fun e => h (GradedEquiv.forward_eq_zero _ _ _ (Ne.symm e)))

end

end OAI.Geometry.Skein.Lee.BasedTangle

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open BasedResolution SupportRigidity
variable {I J K D : BasedBoundary}

structure InvertibleTangle (m : BasedComplex I J) : Prop where
  bijectiveEnds : BijectiveEnds m
  exists_inverse : ∃ u : BasedComplex J I, BijectiveEnds u ∧
            Equivalent (m⋆u) (unit I) ∧ Equivalent (u⋆m) (unit J)

abbrev EquivalentToResolution (m : BasedComplex I J) :=
  ∃ n : BasedResolution I J, Equivalent m n.basedComplex

lemma EquivalentToResolution.row {m : BasedComplex I J} {n : BasedComplex J K}
    (u : EquivalentToResolution m) (v : EquivalentToResolution n) :
    EquivalentToResolution (m⋆n) := by
  obtain ⟨d, t⟩ := u; obtain ⟨g, e⟩ := v
  exact ⟨_, (t.comp e).trans ⟨composeBasedEquiv ..⟩⟩

variable (m n : BasedComplex I J)

lemma transport_right (u : BasedComplex J K) (h : InvertibleTangle u) :
    Mutual m n (m⋆u) (n⋆u) := by
  obtain ⟨f, w, ⟨e⟩, ⟨s⟩⟩ := h.exists_inverse
  exact ⟨⟨SupportTransport.alongR h.bijectiveEnds e.homotopyEquiv⟩,
      ⟨(SupportTransport.alongR w s.homotopyEquiv).trans
    (SupportTransport.through
     (((associator m u f).trans ((BasedEquiv.refl _).horizontalComp e)).trans (rightUnitor _))
     (((associator n u f).trans ((BasedEquiv.refl _).horizontalComp e)).trans (rightUnitor _)))⟩⟩

lemma transport_left (u : BasedComplex K I) (h : InvertibleTangle u) :
    Mutual m n (u⋆m) (u⋆n) := by
  obtain ⟨f, w, ⟨e⟩, ⟨s⟩⟩ := h.exists_inverse
  exact ⟨⟨SupportTransport.alongL h.bijectiveEnds s.homotopyEquiv⟩,
      ⟨(SupportTransport.alongL w e.homotopyEquiv).trans
    (SupportTransport.through
     (((associator f u m).symm.trans (s.horizontalComp (BasedEquiv.refl _))).trans (leftUnitor _))
     (((associator f u n).symm.trans (s.horizontalComp (BasedEquiv.refl _))).trans (leftUnitor _)))⟩⟩

theorem supportRigidity (u : BasedComplex K I) (v : BasedComplex J D)
    (b : InvertibleTangle u) (c : InvertibleTangle v)
    (e : EquivalentToResolution (u⋆m⋆v)) (f : EquivalentToResolution (u⋆n⋆v)) :
    SupportRigidity m n (BasedResolution.boundaryCard K D) := by
  obtain ⟨d, x⟩ := e; obtain ⟨g, y⟩ := f
  exact SupportRigidity.of_mutual ((((transport_right _ _ _ c).trans
                (transport_left _ _ _ b)).trans (Mutual.via x y))) (BasedResolution.supportRigidity d g)

end

end OAI.Geometry.Skein.Lee.BasedTangle
