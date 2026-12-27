module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Harbor

/-!
# Positive loads

Convert the positive data, coupling ambient finite arrows and
rapid operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open SharedCat Motion

variable {s t : Scope} {k : ℤ}

section

variable {b : PBase W Unit} {X Y Z : PCat b} {a c d : Slope}

abbrev mooring (X : PCat b) (a : Slope) : Port :=
  ⟨X.l (), a⟩

/-- Coupled arrow realizing an actual positive map. -/
def Loaded (f : X ⟶ Y) (F : Cargo W (mooring X a) (mooring Y c)) : Prop :=
  F.raw = pointMat f

variable {f g : X ⟶ Y}
  {F G : Cargo W (mooring X a) (mooring Y c)}

def loadForward (hf : Forward f) (h : a ≤ c) :
    Cargo W (mooring X a) (mooring Y c) :=
  Cargo.ofForwardBound _ _ _ (pointMat_gap hf) h

def loadStrong (hf : Del 10 f) (a c : Slope) :
    Cargo W (mooring X a) (mooring Y c) :=
  Cargo.ofStrong _ _ _ (pointMat_strong hf)

namespace Loaded

lemma raw (h : Loaded f F) : F.raw = pointMat f := h

lemma fin (h : Loaded f F) : F.fin.Represents (compress (pointMat f)) := by
  rw [← h.raw]
  exact F.repr

lemma actual (h : Loaded f F) :
    F.actual.mat = (pointMat f).tilt (mooring X a).level (mooring Y c).level := by
  rw [← h.raw, F.tilt]

lemma unique (hf : Loaded f F) (hg : Loaded g G) (e : f = g) : F = G :=
  Cargo.actual_injective (RM.mat_injective (by rw [hf.actual,hg.actual,e]))

lemma forward (hf : Forward f) (h : a ≤ c) : Loaded f (loadForward hf h) :=
  Cargo.ofForwardBound_raw ..

lemma deep (hf : Del 10 f) (a c) : Loaded f (loadStrong hf a c) :=
  Cargo.ofStrong_raw ..

lemma strong (h : Loaded f F) (hf : Del 10 f) : F.Strong := by
  rw [Cargo.Strong,h.raw]
  exact pointMat_strong hf

lemma zero : Loaded (a := a) (c := c) (0 : X ⟶ Y) 0 :=
  Cargo.zero_raw

lemma add (hf : Loaded f F) (hg : Loaded g G) :
    Loaded (f+g) (F+G) := by
  rw [Loaded, Cargo.add_raw, hf.raw, hg.raw]; rfl

lemma sub (hf : Loaded f F) (hg : Loaded g G) :
    Loaded (f-g) (F-G) := by
  rw [Loaded, Cargo.sub_raw, hf.raw, hg.raw]; rfl

lemma comp {g : Y ⟶ Z} {G : Cargo W (mooring Y c) (mooring Z d)}
    (hf : Loaded f F) (hg : Loaded g G) :
    Loaded (f ≫ g) (G*F) := by
  rw [Loaded, Cargo.mul_raw, hf.raw, hg.raw]; rfl

end Loaded
end

lemma Nail.mul {R : Type*} [Semigroup R] {p x q y : R} (hp : Nail p x) (hq : Nail q y)
    (h : Commute x q) (h' : Commute y p) : Nail (p*q) (x*y) :=
  ⟨by rw [mul_assoc, h.symm.left_comm, hq.left, ← mul_assoc, hp.left],
    by rw [mul_assoc, h'.left_comm, hq.right, ← mul_assoc, hp.right]⟩

lemma Nailed.extend {I : Type*} {u : I → ℝ} {D : Chamber W u}
    {X : PCat (D.base s)} (hx : Nailed (D.p s) X) (h : s ⊆ t) :
    Nailed (D.p t) ((D.extend h).obj X) := by
  intro i y z
  have q := D.idem (t \ s) i
  have e : D.p s i * D.p (t \ s) i = D.p t i := by
    rw [← D.union, Finset.union_sdiff_of_subset h]
  rw [← e]
  exact (hx i y z).mul ⟨q,q⟩ (D.comm Finset.disjoint_sdiff
    (X.supported i y z) (D.mem ..)) (D.commute ..)

section
variable {D : Local W} {X Y : PCat (D.base s)} {a c : Slope}
  {f : X ⟶ Y} {F : Cargo W (mooring X a) (mooring Y c)}


lemma Loaded.screen_raw (hf : Loaded f F) (u : Scope) :
    (F * screen D u (mooring X a)).raw =
      (fun i j => f.mat.rightConst (D.p u) () i j) := by
  classical
  rw [Cargo.mul_raw, hf.raw, screen, Cargo.diag_raw]
  funext i j
  simp [RMat.mul_apply, RMat.diag_apply, mul_ite]
  rfl

lemma pins (hx : Nailed (D.p s) X) (a : Slope) :
    let p := screen D s (mooring X a)
    let g := loadForward (Forward.id X) (le_refl a)
    p * g = g ∧ g * p = g := by
  classical
  have lo := Loaded.forward (Forward.id X) (le_refl a)
  constructor
  · apply Loaded.unique _ lo rfl
    rw [Loaded, Cargo.mul_raw, lo.raw, screen, Cargo.diag_raw]
    funext i j
    simp [RMat.mul_apply, RMat.diag_apply, ite_mul]
    exact (map_mul (Formal.constRingHom W) _ _).symm.trans (congrArg _ (hx _ i j).left)
  · apply Loaded.unique _ lo rfl
    rw [Loaded, lo.screen_raw]
    funext i j
    exact (map_mul (Formal.constRingHom W) _ _).symm.trans (congrArg _ (hx _ i j).right)

lemma Loaded.absorbL (hf : Loaded f F) (hy : Nailed (D.p s) Y) :
    screen D s (mooring Y c) * F = F := by
  rw [← (hf.comp (Loaded.forward (Forward.id Y) le_rfl)).unique hf (Category.comp_id f),
    ← Cargo.mul_assoc, (pins hy c).1]

lemma Loaded.absorbR (hf : Loaded f F) (hx : Nailed (D.p s) X) :
    F * screen D s (mooring X a) = F := by
  rw [← ((Loaded.forward (Forward.id X) le_rfl).comp hf).unique hf (Category.id_comp f),
    Cargo.mul_assoc, (pins hx a).2]

lemma Loaded.keeps (hf : Loaded f F) (hx : Nailed (D.p s) X) (hy : Nailed (D.p s) Y) :
    Keeps D s F := by
  apply Keeps.of_actual
  intro i j n
  refine Chamber.mem_rel_of_mask _ ?_ ?_ ?_
  · change Formal.coeff (F.actual.mat i j) n ∈ _
    rw [hf.actual]
    exact (D.S s).toSubmodule.smul_mem _ (pointMat_supported f i j n)
  · have e := congrArg (fun G => Cargo.actual G i j) (hf.absorbL hy)
    erw [Cargo.mul_actual, screen_actual, RM.diag_mul_apply] at e
    simpa only [sconst_mul_apply, mul_sconst_apply] using! congrFun e n
  · have e := congrArg (fun G => Cargo.actual G i j) (hf.absorbR hx)
    erw [Cargo.mul_actual, screen_actual, RM.mul_diag_apply] at e
    simpa only [sconst_mul_apply, mul_sconst_apply] using! congrFun e n

lemma Loaded.bigger_raw (hf : Loaded f F) (hx : Nailed (D.p s) X) (h : s ⊆ t) :
    (F * screen D t (mooring X a)).raw =
      (fun i j => f.mat.rightConst (D.p (t \ s)) () i j) := by
  have e := screen_mul (D := D) (s := s) (t := t \ s) (X := mooring X a)
  rw [Finset.union_sdiff_of_subset h] at e
  rw [← e, ← Cargo.mul_assoc, hf.absorbR hx, hf.screen_raw]

lemma Loaded.extendR (hf : Loaded f F) (hx : Nailed (D.p s) X) (h : s ⊆ t) :
    Loaded ((D.extend h).map f) (F * screen D t (mooring X a)) :=
  hf.bigger_raw hx h

lemma Loaded.extendL (hf : Loaded f F) (hx : Nailed (D.p s) X)
    (hy : Nailed (D.p s) Y) (h : s ⊆ t) :
    Loaded ((D.extend h).map f) (screen D t (mooring Y c) * F) := by
  rw [(hf.keeps hx hy).screen_comm]
  exact hf.extendR hx h

end

structure Keep (D : Local W) (w : PosLabel) where
  A : D.C (home w)
  go : Going A
  nailed (n) : Nailed (D.p (home w)) (A.X n)
  bright (n) : Bright (A.d n (n+1))
  bounded : RList.Bounded (fun n => (A.X n).l ())

section
variable {D : Local W} {w y z : PosLabel}
  {X : Keep D w} {Y : Keep D y} {Z : Keep D z}

namespace Keep

variable (X)

@[instance_reducible] def spire : Spire D w where
  l n := (X.A.X n).l ()
  d _ := loadForward (X.go ..) (w.rise (by omega)).le
  sq _ := ((Loaded.forward (X.go ..) (w.rise (by omega)).le).comp (.forward (X.go ..) (w.rise (by omega)).le)).unique
    .zero (X.A.d_comp_d ..)
  local_d _ := (Loaded.forward (X.go ..) (w.rise (by omega)).le).keeps (X.nailed _) (X.nailed _)
  shining_d n := (X.bright n).shining (X.go ..) (w.rise (by omega))
  bounded := X.bounded

lemma loaded_d (n) : Loaded (X.A.d n (n+1)) (X.spire.d n) :=
  .forward (X.go ..) (w.rise (by omega)).le

abbrev pin (n) : Cargo W (X.spire.port n) (X.spire.port n) :=
  loadForward (Forward.id _) le_rfl

lemma loaded_id (n) : Loaded (𝟙 (X.A.X n)) (X.pin n) :=
  .forward (Forward.id _) le_rfl

variable (h : home w ⊆ s)

abbrev out (h : home w ⊆ s) := D.send h X.A

lemma nailed_out (n) : Nailed (D.p s) ((X.out h).X n) :=
  (X.nailed _).extend h

lemma load_idL (n) : Loaded (𝟙 ((X.out h).X n)) (X.spire.mask s n * X.pin n) := by
  have := (X.loaded_id n).extendL (X.nailed _) (X.nailed _) h
  rw [(D.extend h).map_id] at this; exact this

lemma load_idR (n) : Loaded (𝟙 ((X.out h).X n)) (X.pin n * X.spire.mask s n) := by
  have := (X.loaded_id n).extendR (X.nailed _) h
  rw [(D.extend h).map_id] at this; exact this

lemma load_dL (n) :
    Loaded ((X.out h).d n (n+1)) (X.spire.mask s (n+1) * X.spire.d n) :=
  (X.loaded_d n).extendL (X.nailed _) (X.nailed _) h

lemma load_dR (n) :
    Loaded ((X.out h).d n (n+1)) (X.spire.d n * X.spire.mask s n) :=
  (X.loaded_d n).extendR (X.nailed _) h

end Keep

lemma Spire.mask_idem_at (A : Spire D w) (s n) :
    A.mask s n * A.mask s n = A.mask s n :=
  congrFun (A.mask_idem s) n

variable {hx : home w ⊆ s} {hy : home y ⊆ s} {hz : home z ⊆ s}
  {i j : ℤ}

namespace Loaded

variable {f : (X.out hx).X i ⟶ (Y.out hy).X j}
  {F : Cargo W (X.spire.port i) (Y.spire.port j)}

lemma maskL (hf : Loaded f F) : Y.spire.mask s j * F = F :=
  hf.absorbL (Y.nailed_out hy _)

lemma maskR (hf : Loaded f F) : F * X.spire.mask s i = F :=
  hf.absorbR (X.nailed_out hx _)

lemma post_d (hf : Loaded f F) :
    Loaded (f ≫ (Y.out hy).d j (j+1)) (Y.spire.d j * F) := by
  have h : Loaded (f ≫ (Y.out hy).d j (j+1)) (Y.spire.d j * Y.spire.mask s j * F) :=
    hf.comp (Y.load_dR hy j)
  rw [Cargo.mul_assoc, hf.maskL] at h
  exact h

lemma pre_d {f : (X.out hx).X (i+1) ⟶ (Y.out hy).X j}
    {F : Cargo W (X.spire.port (i+1)) (Y.spire.port j)} (hf : Loaded f F) :
    Loaded ((X.out hx).d i (i+1) ≫ f) (F * X.spire.d i) := by
  have h : Loaded ((X.out hx).d i (i+1) ≫ f) (F * (X.spire.mask s (i+1) * X.spire.d i)) :=
    (X.load_dL hx i).comp hf
  rw [← Cargo.mul_assoc, hf.maskR] at h
  exact h

end Loaded

/-- Beam carrying a partial map exactly. -/
def Carries (f : PMor k (X.out hx) (Y.out hy)) (F : Beam X.spire Y.spire) : Prop :=
  ∀ n, Loaded (f.f n) (F n)

variable {f g : PMor k (X.out hx) (Y.out hy)} {F G : Beam X.spire Y.spire}

def haul (hf : f.Delayed 10) : Beam X.spire Y.spire :=
  fun n => loadStrong (hf n) _ _

namespace Carries

lemma hauls (hf : f.Delayed 10) : Carries f (haul hf) :=
  fun n => .deep (hf n) _ _

lemma mask (hf : Carries f F) : Y.spire.mask s * F = F :=
  Beam.ext fun n => (hf n).maskL

lemma works (hf : Carries f F) : Works k s F where
  src := hx
  dst := hy
  support n := (hf n).keeps (X.nailed_out hx _) (Y.nailed_out hy _)
  chain n hn := (hf n).post_d.unique (hf _).pre_d (f.comm n _ hn)

lemma comp {g : PMor k (Y.out hy) (Z.out hz)} {G : Beam Y.spire Z.spire}
    (hf : Carries f F) (hg : Carries g G) :
    Carries (f.comp g) (G*F) := by
  intro n
  rw [PMor.comp_f]
  exact (hf n).comp (hg n)

lemma bounds (hf : Carries f F) (hg : Carries g G) (h : PMor.DelEq 10 f g) :
    Bounds True k s (F-G) := by
  obtain ⟨e,hd⟩ := h
  have lo (n) := Loaded.deep (hd (n+1) n (by omega)) (w.slope (n+1)) (y.slope n)
  refine Bounds.of_cargo _ (fun n => (lo n).keeps (X.nailed_out hx _) (Y.nailed_out hy _))
    (fun n => (lo n).strong (hd ..)) (fun n hn => ?_)
  exact ((hf _).sub (hg _)).unique ((lo n).post_d.add (lo _).pre_d)
    (e.comm _ _ _ _ _ hn).symm

lemma lend (hf : Carries f F) (h : s ⊆ t) :
    Carries (X := X) (Y := Y) (D.lend h f) (Y.spire.mask t * F) := by
  intro n
  erw [Beam.mul_apply, ((hf n).keeps (X.nailed_out hx _) (Y.nailed_out hy _)).screen_comm]
  unfold Loaded pointMat; erw [D.lend_mat]
  exact (hf n).bigger_raw (X.nailed_out hx _) h

end Carries
end

lemma Works.mask_mul {D : Local W} {w y z : PosLabel}
    {X : Spire D w} {Y : Spire D y} {Z : Spire D z}
    {g : Beam Y Z} (hg : Works k s g) (f : Beam X Y) :
    Z.mask s * g * (Y.mask s * f) = Z.mask s * (g * f) := by
  rw [← Beam.mul_assoc, Beam.mul_assoc (Z.mask s) g, ← hg.frame,
    ← Beam.mul_assoc (Z.mask s) (Z.mask s), Z.mask_idem, Beam.mul_assoc]

namespace Chamber.Fleet

variable {D : Chamber W Place.cost} (F : D.Fleet k) {X : D.PointX}
  {p : PMor k X X} (S : Seed X p)

/-- Keep on a fresh block. -/
abbrev island (i : Place) (q : Fresh) : Keep (D.atIndex i) (.made q) :=
  ⟨_, (F.go q).map (D.point i _),
    fun n _ => F.nailed q n i, F.bright q i, F.bounded q i⟩

/-- Keeps including target. -/
abbrev fort (i : Place) (q : PosLabel) : Keep (D.atIndex i) q where
  A := F.allPos X i q
  go := by cases q; exact S.forward; exact (F.island i _).go
  nailed := by
    cases q
    · intro n j y z; rw [(D.atIndex i).target]; exact ⟨one_mul _, mul_one _⟩
    · exact (F.island i _).nailed
  bright := by cases q; exact S.bright; exact (F.island i _).bright
  bounded := by cases q; exact S.bounded; exact (F.island i _).bounded

namespace Meet
variable {F} {i : Place} (M : F.Meet X p i)

def sail (a b : PosLabel) : Beam (F.fort S i a).spire (F.fort S i b).spire :=
  haul (M.delay a b)

lemma carries (a b) : Carries (X := F.fort S i a) (Y := F.fort S i b)
    (M.move a b) (M.sail S a b) :=
  Carries.hauls (X := F.fort S i a) (Y := F.fort S i b) (f := M.move a b) (M.delay a b)

@[instance_reducible]
def roster : Roster (D.atIndex i) k where
  pos a := (F.fort S i a).spire
  T := M.sail S
  works a b := (M.carries S a b).works
  strong a b n := (M.carries S a b n).strong (M.delay a b n)
  comp s a b c ha hb hc := by
    rw [Agree, Beam.mul_sub, ← ((M.carries S b c).works.grow (pair_sub hb hc)).mask_mul]
    exact (((M.carries S a b).lend _).comp ((M.carries S b c).lend _)).bounds
      ((M.carries S a c).lend _) (M.triangle s a b c ha hb hc)

lemma roster_d (n) :
    (((M.roster S).pos .x).d n).actual = S.d n := rfl

lemma target_pointMat (n) : pointMat ((M.move .x .x).f n) = pointMat (p.f n) := by
  have e : (D.atIndex i).p (pair .x .x \ home .x) () = 1 := by
    simpa [pair,home] using (D.atIndex i).empty ()
  rw [M.target]
  unfold pointMat
  erw [(D.atIndex i).appear_mat]
  funext j l
  change (p.f n).mat () j l * Formal.constRingHom W ((D.atIndex i).p _ ()) = _
  rw [e,map_one,mul_one]

lemma roster_P (n) :
    ((M.roster S).T .x .x n).actual = S.P n :=
  RM.mat_injective <| (M.carries S .x .x n).actual.trans (by
    erw [M.target_pointMat]; rfl)

lemma post (q r : Fresh) :
    Carries (X := F.island i q) (Y := F.island i r)
      (D.atMorl i (F.post q r)) ((M.roster S).T (.made q) (.made r)) := by
  have := M.carries S (.made q) (.made r)
  erw [M.pure] at this
  exact this

lemma post_lend (q r : Fresh) (hx : homeF q ⊆ s) (hy : homeF r ⊆ s) :
    Carries (X := F.island i q) (Y := F.island i r)
      (D.atMorl i (D.lend (pair_sub hx hy) (F.post q r)))
      ((F.island i r).spire.mask s * (M.roster S).T (.made q) (.made r)) := by
  erw [D.atMorl_lend]
  exact (M.post S q r).lend _

end Meet
end Chamber.Fleet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
