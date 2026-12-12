import OAI.Geometry.Skein.SignedDisk.WebSector.MatrixOperations

/-!
Canonical relabelings give the associators and unitors for the two web products.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

/-! Stack and side coherence in raw matrices. -/

variable {a b c d e f : BoundaryDegree} {X : Type}

open scoped ColorSimp

section X

def stackLeftUnitor (x : Web a b) : WebIso ((WebSector.through a).stack x) x :=
  .ofRelabeling (resolutionRightUnitor (x := x.diagram))

def stackRightUnitor (x : Web a b) : WebIso (x.stack (WebSector.through b)) x :=
  .ofRelabeling (resolutionLeftUnitor (x := x.diagram))

def stackAssoc (x : Web a b) (y : Web b c) (z : Web c d) :
    WebIso ((x.stack y).stack z) (x.stack (y.stack z)) :=
  .ofRelabeling (resolutionAssoc (x := x.diagram) (y := y.diagram) (z := z.diagram))

variable {x : Web a b}

theorem stackLeftUnitor_go (s : ((WebSector.through a).stack x).Coloring X) :
    (stackLeftUnitor x).colorEquiv s = WebSector.rightColors s := rfl

theorem stackRightUnitor_go (s : (x.stack (WebSector.through b)).Coloring X) :
    (stackRightUnitor x).colorEquiv s = WebSector.leftColors s := rfl

theorem rightColors_stackLeftUnitor (s : x.Coloring X) :
    WebSector.rightColors ((stackLeftUnitor x).symm.colorEquiv s) = s :=
      (stackLeftUnitor x).colorEquiv_symm_colorEquiv s

theorem leftColors_stackRightUnitor (s : x.Coloring X) :
    WebSector.leftColors ((stackRightUnitor x).symm.colorEquiv s) = s :=
      (stackRightUnitor x).colorEquiv_symm_colorEquiv s

theorem leftColors_stackLeftUnitor (s : x.Coloring X) :
    WebSector.leftColors ((stackLeftUnitor x).symm.colorEquiv s) = throughColors a (leftBoundary s)
      (leftBoundary_length s) :=
  through_ext ((stackLeftUnitor x).symm.leftBoundary s |>.trans
      (leftBoundary_throughColors ..).symm)

theorem rightColors_stackRightUnitor (s : x.Coloring X) :
    WebSector.rightColors ((stackRightUnitor x).symm.colorEquiv s) = throughColors b
      (rightBoundary s) (rightBoundary_length s) := by
  apply through_ext
  rw [leftBoundary_throughColors, ← through_RightBoundary, ← rightBoundary_stack,
      WebIso.rightBoundary]

variable {y : Web b c} {z : Web c d}

theorem stackAssoc_aa (s : ((x.stack y).stack z).Coloring X) :
    WebSector.leftColors ((stackAssoc x y z).colorEquiv s) = WebSector.leftColors
      (WebSector.leftColors s) :=
  congrArg Prod.fst
    (resolutionAssoc_apply (x := x.diagram) (y := y.diagram) (z := z.diagram) X s)

theorem stackAssoc_rev_aa (s : (x.stack (y.stack z)).Coloring X) :
    WebSector.leftColors (WebSector.leftColors ((stackAssoc x y z).symm.colorEquiv s)) =
      WebSector.leftColors s := by
  rw [← stackAssoc_aa]
  rw [WebIso.colorEquiv_symm_colorEquiv]

theorem stackAssoc_ba (s : ((x.stack y).stack z).Coloring X) :
    WebSector.leftColors (WebSector.rightColors ((stackAssoc x y z).colorEquiv s)) =
      WebSector.rightColors (WebSector.leftColors s) :=
  congrArg (fun v => v.2.1)
    (resolutionAssoc_apply (x := x.diagram) (y := y.diagram) (z := z.diagram) X s)

theorem stackAssoc_rev_ba (s : (x.stack (y.stack z)).Coloring X) :
    WebSector.rightColors (WebSector.leftColors ((stackAssoc x y z).symm.colorEquiv s)) =
      WebSector.leftColors (WebSector.rightColors s) := by
  rw [← stackAssoc_ba]
  rw [WebIso.colorEquiv_symm_colorEquiv]

theorem stackAssoc_b (s : ((x.stack y).stack z).Coloring X) :
    WebSector.rightColors (WebSector.rightColors ((stackAssoc x y z).colorEquiv s)) =
      WebSector.rightColors s :=
  congrArg (fun v => v.2.2)
    (resolutionAssoc_apply (x := x.diagram) (y := y.diagram) (z := z.diagram) X s)

theorem stackAssoc_rev_b (s : (x.stack (y.stack z)).Coloring X) :
    WebSector.rightColors ((stackAssoc x y z).symm.colorEquiv s) = WebSector.rightColors
      (WebSector.rightColors s) := by
  rw [← stackAssoc_b]
  rw [WebIso.colorEquiv_symm_colorEquiv]

end X

namespace ColorSimp
attribute [scoped simp]
  stackLeftUnitor_go stackRightUnitor_go rightColors_stackLeftUnitor leftColors_stackLeftUnitor leftColors_stackRightUnitor rightColors_stackRightUnitor
  stackAssoc_aa stackAssoc_rev_aa stackAssoc_ba stackAssoc_rev_ba stackAssoc_b stackAssoc_rev_b
end ColorSimp

theorem stackLeftUnitor_nat {x x' : Web a b} {p} {F : x.Matrix x'} (h : IsPolynomialAt p F) :
    (stackLeftUnitor x').mat * stackMatrix 1 F = F * (stackLeftUnitor x).mat := by
  rw [WebIso.tensorMatrix_iff]
  intro t s
  rw [stackLeftUnitor_go, stackLeftUnitor_go, stackMatrix_entry, Matrix.one_apply]
  split
  · rw [one_mul]
  · rename_i ne
    rw [zero_mul]
    symm
    apply h.1
    rw [WebSector.aligned_iff, ← seam, ← seam, through_RightBoundary, through_RightBoundary]
    exact fun k => ne (through_ext k.1.symm)

theorem stackRightUnitor_nat {x x' : Web a b} {p} {F : x.Matrix x'} (h : IsPolynomialAt p F) :
    (stackRightUnitor x').mat * stackMatrix F 1 = F * (stackRightUnitor x).mat := by
  rw [WebIso.tensorMatrix_iff]
  intro t s
  rw [stackRightUnitor_go, stackRightUnitor_go, stackMatrix_entry, Matrix.one_apply]
  split
  · rw [mul_one]
  · rename_i ne
    rw [mul_zero]
    symm
    apply h.1
    rw [WebSector.aligned_iff, seam, seam]
    exact fun k => ne (through_ext k.2.symm)

theorem stackAssoc_nat {x x' : Web a b} {y y' : Web b c} {z z' : Web c d}
    (F : x.Matrix x') (G : y.Matrix y') (H : z.Matrix z') :
    (stackAssoc x' y' z').mat * stackMatrix (stackMatrix F G) H =
      stackMatrix F (stackMatrix G H) * (stackAssoc x y z).mat := by
  rw [WebIso.tensorMatrix_iff]
  intro t s
  simp [stackMatrix_entry, mul_assoc]

section YUnit

def emptyThroughColors : (WebSector.through 0).Coloring X := throughColors 0 [] rfl

theorem emptyThroughColors_LeftBoundary (s : (WebSector.through 0).Coloring X) :
    leftBoundary s = [] :=
  List.length_eq_zero_iff.mp (leftBoundary_length s)

theorem eq_emptyPass (s : (WebSector.through 0).Coloring X) : s = emptyThroughColors :=
  through_ext ((emptyThroughColors_LeftBoundary s).trans
      (emptyThroughColors_LeftBoundary emptyThroughColors).symm)

abbrev zeroAddSymm (a : BoundaryDegree) : a = 0+a := (zero_add a).symm

abbrev addZeroSymm (a : BoundaryDegree) : a = a+0 := (add_zero a).symm

def sideLeftUnitor (x : Web a b) :
    WebIso ((WebSector.through 0).side x (zeroAddSymm _) (zeroAddSymm _)) x := by
  refine .form hi (pairColors _ _ emptyThroughColors) ?_ ?_ ?_ ?_ ?_
  · intro X s
    exact side_ext (by rw [lo_pairColors, eq_emptyPass (lo s)]) (by simp)
  all_goals simp [emptyThroughColors_LeftBoundary]

def sideRightUnitor (x : Web a b) :
    WebIso (x.side (WebSector.through 0) (addZeroSymm _) (addZeroSymm _)) x := by
  refine .form lo (fun s => pairColors _ _ s emptyThroughColors) ?_ ?_ ?_ ?_ ?_
  · intro X s
    exact side_ext (by simp) (by rw [hi_pairColors, eq_emptyPass (hi s)])
  all_goals simp [emptyThroughColors_LeftBoundary]

variable {x x' : Web a b}

theorem sideLeftUnitor_go (s : ((WebSector.through 0).side x (zeroAddSymm _)
        (zeroAddSymm _)).Coloring X) :
    (sideLeftUnitor x).colorEquiv s = hi s := rfl

theorem sideLeftUnitor_symm (s : x.Coloring X) :
    (sideLeftUnitor x).symm.colorEquiv s = pairColors (zeroAddSymm _)
      (zeroAddSymm _) emptyThroughColors s := rfl

theorem sideRightUnitor_go (s : (x.side (WebSector.through 0) (addZeroSymm _)
        (addZeroSymm _)).Coloring X) :
    (sideRightUnitor x).colorEquiv s = lo s := rfl

theorem sideRightUnitor_symm (s : x.Coloring X) :
    (sideRightUnitor x).symm.colorEquiv s = pairColors (addZeroSymm _)
      (addZeroSymm _) s emptyThroughColors := rfl

theorem sideLeftUnitor_nat (q) (F : x.Matrix x') :
    (sideLeftUnitor x').mat * sideMatrix (zeroAddSymm _) (zeroAddSymm _) q 1 F = F *
      (sideLeftUnitor x).mat := by
  rw [WebIso.tensorMatrix_iff]
  intro t s
  rw [sideLeftUnitor_go, sideLeftUnitor_go, sideMatrix_entry, show (0 : BoundaryDegree).charge =
      0 from rfl, phaseFactor_zero,
    Units.val_one, one_mul, eq_emptyPass (lo t), eq_emptyPass (lo s), Matrix.one_apply_eq, one_mul]

theorem sideRightUnitor_nat (F : x.Matrix x') :
    (sideRightUnitor x').mat * sideMatrix (addZeroSymm _) (addZeroSymm _) 0 F 1 = F *
      (sideRightUnitor x).mat := by
  rw [WebIso.tensorMatrix_iff]
  intro t s
  rw [sideRightUnitor_go, sideRightUnitor_go, sideMatrix_entry, phaseFactor_one, Units.val_one,
      one_mul,
    eq_emptyPass (hi t), eq_emptyPass (hi s), Matrix.one_apply_eq, mul_one]

end YUnit

structure TripleSum (a b c d : BoundaryDegree) where
  lo : BoundaryDegree
  hi : BoundaryDegree
  ab : lo = a+b
  bc : hi = b+c
  left : d = lo+c

theorem TripleSum.right (l : TripleSum a b c d) : d = a+l.hi :=
  l.left.trans (by rw [l.ab, l.bc, add_assoc])

theorem height_add (a b : BoundaryDegree) : (a+b).charge = a.charge+b.charge := rfl

theorem height_zero : (0 : BoundaryDegree).charge = 0 := rfl

section YAssoc
variable {g h : BoundaryDegree} (l : TripleSum a c e g) (r : TripleSum b d f h)

def sideAssoc (x : Web a b) (y : Web c d) (z : Web e f) :
    WebIso ((x.side y l.ab r.ab).side z l.left r.left)
      (x.side (y.side z l.bc r.bc) l.right r.right) := by
  refine .form
    (fun s => pairColors _ _ (lo (lo s)) (pairColors _ _ (hi (lo s)) (hi s)))
    (fun s => pairColors _ _ (pairColors _ _ (lo s) (lo (hi s))) (hi (hi s)))
    ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · refine side_ext (side_ext ?_ ?_) ?_ <;> simp
  · refine side_ext ?_ (side_ext ?_ ?_) <;> simp
  · simp
  · simp
  · refine side_ext ?_ (side_ext ?_ ?_) <;> simp

theorem sideAssoc_phaseProfile (x : Web a b) (y : Web c d) (z : Web e f) :
    ((x.side y l.ab r.ab).side z l.left r.left).phaseProfile =
      (x.side (y.side z l.bc r.bc) l.right r.right).phaseProfile := by
  have hk : l.lo.charge = a.charge+c.charge := congrArg BoundaryDegree.charge l.ab
  simp [phaseProfile_side, PhaseProfile.mul_lift, PhaseProfile.lift_lift, mul_assoc, hk]

variable {x x' : Web a b} {y y' : Web c d} {z z' : Web e f}

theorem sideAssoc_go (s) :
    (sideAssoc l r x y z).colorEquiv (X := X) s =
      pairColors l.right r.right (lo (lo s)) (pairColors l.bc r.bc (hi (lo s)) (hi s)) := rfl

theorem sideAssoc_symm (s) :
    (sideAssoc l r x y z).symm.colorEquiv (X := X) s =
      pairColors l.left r.left (pairColors l.ab r.ab (lo s) (lo (hi s))) (hi (hi s)) := rfl

theorem sideAssoc_nat (p q) (F : x.Matrix x') (G : y.Matrix y') (H : z.Matrix z') :
    (sideAssoc l r x' y' z').mat * sideMatrix l.left r.left q (sideMatrix l.ab r.ab p F G) H =
      sideMatrix l.right r.right (p+q) F (sideMatrix l.bc r.bc q G H) *
        (sideAssoc l r x y z).mat := by
  have hk : l.lo.charge = a.charge+c.charge := congrArg BoundaryDegree.charge l.ab
  rw [WebIso.tensorMatrix_iff]
  intro t s
  rw [← evalAt_zero (0+p+q) (sideMatrix l.left r.left q (sideMatrix l.ab r.ab p F G) H),
      ← evalAt_zero (0+(p+q)) (sideMatrix l.right r.right (p+q) F (sideMatrix l.bc r.bc q G H))]
  rw [evalAt_sideMatrix, evalAt_sideMatrix, evalAt_sideMatrix, evalAt_sideMatrix]
  simp only [sideAssoc_go, lo_pairColors, hi_pairColors, hk, add_assoc, mul_assoc]

end YAssoc

section Cross

variable {g k i : BoundaryDegree} (l : g = a+d) (m : k = b+e) (r : i = c+f)

private theorem splitSeam
    {x : Web a b} {y : Web b c} {z : Web d e} {w : Web e f}
    (s : ((x.side z l m).stack (y.side w m r)).Coloring X) :
    rightBoundary (lo (WebSector.leftColors s)) = leftBoundary (lo (WebSector.rightColors s)) ∧
      rightBoundary (hi (WebSector.leftColors s)) = leftBoundary
        (hi (WebSector.rightColors s)) := by
  have h := seam s
  rw [rightBoundary_side, leftBoundary_side] at h
  exact List.append_inj h (by simp)

def interchange (x : Web a b) (y : Web b c) (z : Web d e) (w : Web e f) :
    WebIso ((x.stack y).side (z.stack w) l r)
      ((x.side z l m).stack (y.side w m r)) := by
  refine .form
    (fun s => glueColors (pairColors _ _ (WebSector.leftColors (lo s)) (WebSector.leftColors (hi s)))
      (pairColors _ _ (WebSector.rightColors (lo s)) (WebSector.rightColors (hi s))) (by simp [seam]))
    (fun s => pairColors _ _ (glueColors _ _ (splitSeam l m r s).1) (glueColors _ _ (splitSeam l m r s).2))
    ?_ ?_ ?_ ?_ ?_
  all_goals intros
  · refine side_ext (stack_ext ?_ ?_) (stack_ext ?_ ?_) <;> simp
  · refine stack_ext (side_ext ?_ ?_) (side_ext ?_ ?_) <;> simp
  · simp
  · simp
  · refine stack_ext (side_ext ?_ ?_) (side_ext ?_ ?_) <;> simp

theorem interchange_phaseProfile (x : Web a b) (y : Web b c) (z : Web d e) (w : Web e f) :
    ((x.stack y).side (z.stack w) l r).phaseProfile =
      ((x.side z l m).stack (y.side w m r)).phaseProfile := by
  simp only [phaseProfile_side, phaseProfile_stack, PhaseProfile.mul_lift, x.balanced]
  exact mul_mul_mul_comm ..

variable {x x' : Web a b} {y y' : Web b c} {z z' : Web d e} {w w' : Web e f}

theorem interchange_go (s) :
    (interchange l m r x y z w).colorEquiv (X := X) s =
      glueColors (pairColors l m (WebSector.leftColors (lo s)) (WebSector.leftColors (hi s)))
        (pairColors m r (WebSector.rightColors (lo s)) (WebSector.rightColors (hi s)))
          (by simp [seam]) := rfl

theorem interchange_symm (s) :
    (interchange l m r x y z w).symm.colorEquiv (X := X) s =
      pairColors l r (glueColors (lo (WebSector.leftColors s)) (lo (WebSector.rightColors s))
          (splitSeam l m r s).1)
        (glueColors (hi (WebSector.leftColors s)) (hi (WebSector.rightColors s))
            (splitSeam l m r s).2) := rfl

theorem interchange_nat (p q) (A : x.Matrix x') (B : y.Matrix y') (C : z.Matrix z')
    (D : w.Matrix w') :
    (interchange l m r x' y' z' w').mat * sideMatrix l r (p+q) (stackMatrix A B) (stackMatrix C D) =
      stackMatrix (sideMatrix l m p A C) (sideMatrix m r q B D) *
        (interchange l m r x y z w).mat := by
  rw [WebIso.tensorMatrix_iff]
  intro t s
  simp [stackMatrix_entry, sideMatrix_entry, interchange_go, phaseProfile_stack, phaseFactor_mul,
      x.balanced]
  ring

end Cross

namespace ColorSimp
attribute [scoped simp]
  sideLeftUnitor_go sideRightUnitor_go sideLeftUnitor_symm sideRightUnitor_symm
  sideAssoc_go sideAssoc_symm interchange_go interchange_symm
end ColorSimp

/-! Thin webs (no free circles). -/

private theorem exists_underlying_matching (x : Web a b) :
    ∃ q : WebSector.Matching a b, ∃ (V : Type), Finite V ∧ Nonempty
      (Components x.diagram q.arc V) := by
  obtain ⟨V, i, q, j⟩ := Matching.resolve x
  exact ⟨q, V, i, j⟩

def Web.underlyingMatching (x : Web a b) : WebSector.Matching a b :=
  (exists_underlying_matching x).choose

theorem Web.hasUnderlyingMatching (x : Web a b) :
    ∃ (V : Type), Finite V ∧ Nonempty (Components x.diagram x.underlyingMatching.arc V) :=
  (exists_underlying_matching x).choose_spec

def ExtendsColors (x y : Web a b) := ∀ s : x.BinaryColoring, ∃ t : y.BinaryColoring, SameEnds s t

def CircleFree (x : Web a b) := ∀ ⦃s t : x.BinaryColoring⦄, SameEnds s t → s = t

section
variable {x y : Web a b}

theorem ExtendsColors.arc {p q} {V W} (h : ExtendsColors x y)
    (u : Components x.diagram p V) (v : Components y.diagram q W) : p = q := by
  have key (i j : BoundaryEnds a b) (e : p i = q j) : i = j := by
    let s := u.coloringEquiv Bool (fun k => decide (i = k), fun _ => false)
    obtain ⟨t, l, r⟩ := h s

    have : s.L i = s.L j := by rw [u.across, e, r, ← v.across, l]
    simpa [s, u.left_extend] using this
  ext i
  exact (congrArg p (key (p.symm (q i)) i (p.apply_symm_apply _)).symm).trans (p.apply_symm_apply _)

theorem ExtendsColors.root (h : ExtendsColors x y) :
    x.underlyingMatching = y.underlyingMatching := by
  obtain ⟨_, _, ⟨u⟩⟩ := x.hasUnderlyingMatching
  obtain ⟨_, _, ⟨v⟩⟩ := y.hasUnderlyingMatching
  exact Matching.ext (h.arc u v)

theorem Matching.root_web (q : WebSector.Matching a b) : q.web.underlyingMatching = q := by
  obtain ⟨_, _, ⟨u⟩⟩ := q.web.hasUnderlyingMatching
  exact Matching.ext (ExtendsColors.arc (fun s => ⟨s, rfl, rfl⟩) u q.pairingEquiv)

theorem extendsColors_iff : ExtendsColors x y ↔ x.underlyingMatching = y.underlyingMatching := by
  refine ⟨ExtendsColors.root, ?_⟩
  intro h s
  obtain ⟨_, _, ⟨u⟩⟩ := x.hasUnderlyingMatching
  obtain ⟨_, _, ⟨v⟩⟩ := y.hasUnderlyingMatching
  rw [h] at u
  exact ⟨v.coloringEquiv Bool (s.L, fun _ => false), (u.aligned v).mpr (v.left_extend ..).symm⟩

theorem circleFree_iff {V q} (u : Components x.diagram q V) : CircleFree x ↔ IsEmpty V := by
  constructor
  · intro h
    have e := h (s := u.coloringEquiv Bool (fun _ => false, fun _ => false))
      (t := u.coloringEquiv Bool (fun _ => false, fun _ => true)) ((u.aligned u).mpr (by rw [u.left_extend, u.left_extend]))
    have f := (Prod.mk.inj ((u.coloringEquiv Bool).injective e)).2
    exact ⟨fun i => by simpa using congrFun f i⟩
  · intro i s t h
    exact u.coloring_ext h.1 (funext fun v => isEmptyElim v)

theorem Matching.circleFree (q : WebSector.Matching a b) : CircleFree q.web :=
  (circleFree_iff q.pairingEquiv).mpr inferInstance

private theorem CircleFree.hasPairingEquiv (h : CircleFree x) :
    Nonempty (ThroughMatching x.diagram x.underlyingMatching.arc) := by
  obtain ⟨V, _, ⟨u⟩⟩ := x.hasUnderlyingMatching
  have := (circleFree_iff u).mp h
  let f := x.underlyingMatching.pairingEquiv.ofLoopEquiv u (Equiv.equivOfIsEmpty Empty V)
  exact ⟨Components.copy f x.underlyingMatching.pairingEquiv⟩

def CircleFree.pairingEquiv (h : CircleFree x) := h.hasPairingEquiv.some

def circleFreeWebIso (hx : CircleFree x) (hy : CircleFree y) (r : ExtendsColors x y) : WebIso x y :=
  let v : ThroughMatching y.diagram x.underlyingMatching.arc := r.root.symm ▸ hy.pairingEquiv
  .ofRelabeling (hx.pairingEquiv.ofLoopEquiv v (.refl _))

theorem WebIso.circleFree (v : WebIso x y) (h : CircleFree x) : CircleFree y := by
  intro s t i
  apply v.symm.colorEquiv.injective
  apply h
  rw [WebSector.aligned_iff, v.symm.leftBoundary, v.symm.rightBoundary, v.symm.leftBoundary,
      v.symm.rightBoundary]
  exact (WebSector.aligned_iff ..).mp i

end

theorem through_circleFree (a : BoundaryDegree) : CircleFree (WebSector.through a) :=
  fun _ _ h => through_ext ((WebSector.aligned_iff ..).mp h).1

theorem CircleFree.side {x : Web a b} {y : Web c d} (hx : CircleFree x) (hy : CircleFree y)
    (l : e = a+c) (r : f = b+d) : CircleFree (x.side y l r) := by
  intro s t h
  have i := (aligned_side ..).mp h
  exact side_ext (hx i.1) (hy i.2)

def intoThrough {x : Web a a} (hx : CircleFree x) (w : ∀ s : x.BinaryColoring, rightBoundary s =
      leftBoundary s) :
    WebIso x (WebSector.through a) :=
  circleFreeWebIso hx (through_circleFree _) fun s =>
    ⟨throughColors _ _ (leftBoundary_length s), by rw [WebSector.aligned_iff, w, through_RightBoundary, leftBoundary_throughColors]; exact ⟨rfl, rfl⟩⟩

def throughY (l : c = a+b) :
    WebIso ((WebSector.through a).side (WebSector.through b) l l) (WebSector.through c) :=
  intoThrough ((through_circleFree _).side (through_circleFree _) l l) (by simp)

end

end OAI.Geometry.Skein.SignedDisk.WebSector
