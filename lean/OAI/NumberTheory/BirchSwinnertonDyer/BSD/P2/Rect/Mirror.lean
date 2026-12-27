module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Curtain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Opposite

/-!
# Mirroring indices

To reflect all axes, take the representatives of the obstruction
coordinates of reflected points. These can be computed on the entire
twist (without specifying a window). This prescribes the exact objects
of a dual scalar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}
variable {e : Stage}
open Stage

variable {D E : Point A}

namespace Stage

inductive Flip : Stage → Stage → Prop
| neg : Flip neg pos
| rect : Flip rect rect

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
  [SeamFlip S] [Nulls S]

theorem Flip.ok (p : Flip d e) {s : SeamTuple A S} (h : e.Ok s) : d.Ok (-s) := by
  cases p
  · exact ⟨h.null.neg, neg_nonpos.mpr h.2⟩
  · exact (congrArg Neg.neg (show s = 0 from h)).trans neg_zero

def Flip.reflect (p : Flip d e) (s : e.Rows A S) : d.Rows A S :=
  ⟨-s.val,p.ok s.property⟩

theorem Flip.anti (p : Flip d e) : Antitone (p.reflect (A := A) (S := S)) :=
  fun s t h => neg_le_neg (show s.val ≤ t.val from h)

end Stage

/-- Twist representing simultaneous obstructions. -/
def τ (r : Pole) (D : Point A) : Point A where
  seam := -D.seam
  pole i := obsRep ((-D.seam).offset i) (center r - D.pole i)

@[simp] theorem τ_seam : (τ r D).seam = -D.seam := rfl

theorem τ_point {i : A} (a : D.pole i = E.pole i) (b : ∀ j, D.seam i j = E.seam i j) :
    (τ r D).pole i = (τ r E).pole i := by
  simp only [τ,a,SeamTuple.neg_apply,SeamTuple.offset,b]

section
variable (hr : 0 ≤ mass r)
include hr

theorem τ_base : τ r (Twist.base r : Point A) = Twist.base r := by
  apply Twist.ext
  · funext i; simp [τ,obsRep_center hr]
  · simp

theorem τ_live : (τ r D).live r ⊆ D.live r := by
  intro i; contrapose; rw [Twist.notMem_live,Twist.notMem_live]
  rintro ⟨h,b⟩
  constructor
  · have t := τ_point (r := r) (E := Twist.base r) h b
    rw [τ_base hr] at t; exact t
  · intro j; simp [b]

theorem τ_disj (h : Disjoint (D.live r) (E.live r)) :
    Disjoint ((τ r D).live r) ((τ r E).live r) := h.mono (τ_live hr) (τ_live hr)

theorem τ_sum (h : Disjoint (D.live r) (E.live r)) :
    τ r (D.boxplus r E) = (τ r D).boxplus r (τ r E) := by
  apply Twist.ext
  · funext i
    by_cases v : i ∈ D.live r
    · have w := Set.disjoint_left.mp h v
      have z : i ∉ (τ r E).live r := fun m => w (τ_live hr m)
      rw [Twist.boxplus_pole_of_notMem_right z]
      exact τ_point (Twist.boxplus_pole_of_notMem_right w) (Twist.boxplus_seam_of_notMem_right w)
    · have z : i ∉ (τ r D).live r := fun m => v (τ_live hr m)
      rw [Twist.boxplus_pole_of_notMem_left z]
      exact τ_point (Twist.boxplus_pole_of_notMem_left v) (Twist.boxplus_seam_of_notMem_left v)
  · simp [add_comm]

theorem τ_le : D ≤ τ r (τ r D) := by
  constructor
  · intro i
    dsimp only [τ]
    rw [SeamTuple.offset_neg]
    exact (sub_sub_cancel (center r) (D.pole i)).ge.trans
      (le_obsRep_double (mass_center hr) _ _)
  · simp

end

def peer (r : Pole) (s : SeamTuple I Seam) (x : I → Pole) : I → Pole :=
  fun i => obsRep (s.offset i) (center r - x i)

def vcenter (r : Pole) (b : Budget ι) : Ctrl b.u Pole :=
  Ctrl.const _ (center r)

def vpeer (r : Pole) (b : Budget ι)
    (s : SeamTuple I (Ctrl b.u Seam)) (x : I → Ctrl b.u Pole) :=
  reps (fun i => coptic.zoom (s.offset i)) (back (vcenter r b) x)

theorem vpeer_at (r : Pole) (s : SeamTuple I (Ctrl b.u Seam)) (x) (j) :
    atPole j (vpeer r b s x) = peer r (atSeam j s) (atPole j x) := by
  funext i; rw [peer,← offset_at]; rfl

theorem τ_key {I : Type} [Finite I] (hr : 0 ≤ mass r)
    (k : I ↪ A) (s : SeamTuple I Seam) (x) :
    τ r (winKey r k s x) = winKey r k (-s) (peer r (-s) x) := by
  apply Twist.ext
  · funext i
    by_cases h : i ∈ Set.range k
    · obtain ⟨i,rfl⟩ := h
      simp only [τ,winKey,Twist.pole_inflate,Twist.seam_inflate,← SeamTuple.extend_neg,SeamTuple.offset_extend]
      rfl
    · have v : i ∉ (winKey r k s x).live r := fun a => h (Twist.live_inflate_subset _ _ _ a)
      rw [Twist.pole_of_notMem_live (fun a => v (τ_live hr a))]
      exact (Twist.pole_inflate_outside _ _ _ h).symm
  · simp [winKey]

section
variable (hr : 0 ≤ mass r)
include hr

theorem mass_vcenter (b : Budget ι) : mass (vcenter r b) = 0 :=
  Ctrl.ext (funext fun _ => mass_center hr)

variable (p : d.Flip e)
include p

theorem τ_good (g : (e.page A r).Good D) : (d.page A r).Good (τ r D) := by
  obtain ⟨h,k⟩ := good_iff.mp g
  exact good_iff.mpr ⟨h.subset (τ_live hr),p.ok k⟩

theorem τ_on {S} (g : (e.page A r).On S D) : (d.page A r).On S (τ r D) :=
  ⟨τ_good hr p g.good,(τ_live hr).trans g.span⟩

theorem τ_keyV (k : ι → I ↪ A) (s : e.RowV I b) (x) :
    (fun i => τ r (keyV r k s x i)) =
      keyV r k (p.reflect s) (vpeer r b (p.reflect s).val x) := by
  funext i
  simp only [keyV,τ_key hr,vpeer_at]; rfl

variable {D : ι → Point A}

theorem τ_hard (h : Hard e r b D) : Hard d r b (fun i => τ r (D i)) := by
  obtain ⟨n,k,s,x,rfl⟩ := h.present_one
  rw [τ_keyV hr p]
  exact keyV_hard ..

theorem τ_fam (h : (e.page A r).Fam b D) :
    (d.page A r).Fam b (fun i => τ r (D i)) :=
  hard_iff.mpr ((hard_iff.mp h).mono fun _ => τ_hard hr p)

theorem τ_fits {Ω} (g : (e.page A r).Fits b Ω D) :
    (d.page A r).Fits b Ω (fun i => τ r (D i)) :=
  ⟨τ_fam hr p g.fam,fun i => (τ_live hr).trans (g.span i)⟩

end

variable {S : Type*} [Ring S] {K : Plot S} {N : Support A S}
variable {W : Scalar (d.page A r) L M}

/-- Data for a step of duality. -/
structure Mirror (d e : Stage) (W : Scalar (d.page A r) L M) (K : Plot S) (N : Support A S) where
  p : Flip d e
  pair : LogPair L M K N
  hr : 0 ≤ mass r
  H : Clear d W.toScalarCore

namespace Mirror

variable (m : Mirror d e W K N)

@[instance_reducible]
def supply : e.Supply r K N :=
  m.pair.bundle (W.toVPBundle.pull (τ r)
    ⟨fun _ => τ_good m.hr m.p,fun {_ _ _} => τ_fam m.hr m.p⟩
    (fun _ _ => M.mono (τ_live m.hr)))

theorem supply_raw (g : (e.page A r).Good D) :
    m.supply.raw g = m.pair.raw.obj (Opposite.op (W.raw (τ_good m.hr m.p g))) := rfl

theorem supply_obj {D Ω} (g : (e.page A r).Fits b Ω D) :
    m.supply.obj g = (m.pair.vp b Ω).obj (Opposite.op (W.obj (τ_fits m.hr m.p g))) := rfl

/-- Reverse a family of arc diagrams and restrict to sections. -/
@[instance_reducible]
def revFamily {P C U V : Type*}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Category* C]
    [Preorder U] [Preorder V] (k : P) (F : U ⥤ Net (I → Arc P) C)
    {a : V → U} (g : Antitone a) : V ⥤ Net (I → P) Cᵒᵖ where
  obj s := secsNet (dualNet k (F.obj (a s)))
  map f := secsNat (dualNat k (F.go (g f.le)))
  map_id _ := by rw [Functor.go_refl]; rfl
  map_comp f w := by rw [F.go_via _ (g w.le) (g f.le)]; rfl

@[instance_reducible]
def win (k : I ↪ A) : e.Row I ⥤ Net (I → Pole) (Raw S) :=
  revFamily (center r) (m.H.arc k) m.p.anti ⋙
    (Functor.whiskeringRight _ _ _).obj m.pair.raw

@[instance_reducible]
def vp (b : Budget ι) (k : ι → I ↪ A) :
    e.RowV I b ⥤ Net (I → Ctrl b.u Pole) (VP K b (fun i => N (Set.range (k i)))) :=
  revFamily (vcenter r b) (m.H.vpArc b k) m.p.anti ⋙
    (Functor.whiskeringRight _ _ _).obj (m.pair.vp b (fun i => Set.range (k i)))

theorem win_step (k : I ↪ A) {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    step ((m.win k).go h) u = m.pair.raw.map
      (step ((m.H.arc k).go (m.p.anti h)) (back_anti (center r) u)).op := by
  exact (step_post _ _ u).trans (congrArg _ (step_dual _ (sections_mono u)))

theorem vp_step (b : Budget ι) (k : ι → I ↪ A) {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    step ((m.vp b k).go h) u = (m.pair.vp b (fun i => Set.range (k i))).map
      (step ((m.H.vpArc b k).go (m.p.anti h)) (back_anti (vcenter r b) u)).op := by
  exact (step_post _ _ u).trans (congrArg _ (step_dual _ (sections_mono u)))

theorem obj (k : I ↪ A) (s) (x) :
    ((m.win k).obj s).obj x = m.supply.raw (e.keyGood r k s x) :=
  congrArg (α := (d.page A r).Point) (fun D => m.pair.raw.obj (Opposite.op (W.rawDiagram.obj D)))
    (a₁ := ⟨_,d.keyGood r k (m.p.reflect s) (peer r (-s.val) x)⟩)
    (a₂ := ⟨_,τ_good m.hr m.p (e.keyGood r k s x)⟩)
    (Subtype.ext (τ_key m.hr k s.val x).symm)

theorem obj_vp (b : Budget ι) (k : ι → I ↪ A) (s) (x) :
    ((m.vp b k).obj s).obj x = m.supply.obj (e.keyFits r k s x) :=
  congrArg (α := (d.page A r).Window b (fun i => Set.range (k i)))
    (fun D => (m.pair.vp b _).obj (Opposite.op ((W.diagram b _).obj D)))
    (a₁ := ⟨_,d.keyFits r k (m.p.reflect s) (vpeer r b (-s.val) x)⟩)
    (a₂ := ⟨_,τ_fits m.hr m.p (e.keyFits r k s x)⟩)
    (Subtype.ext (τ_keyV m.hr m.p k s x).symm)

theorem split (b : Budget ι) (k : ι → I ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    IsSplitMono (step ((m.vp b k).go h) u) := by
  have l := (m.H.vpBay b k (m.p.anti h)).toArch
  have w := ((m.H.softV k (m.p.anti h)).on l).dual_step l.right (mass_vcenter m.hr b) u
  change IsSplitMono (step (Functor.whiskerRight
    (secsNat (dualNat (vcenter r b) ((m.H.vpArc b k).go (m.p.anti h)))) _) u)
  rw [step_post]
  exact (show IsSplitMono ((m.pair.vp b _).map (step (secsNat
    (dualNat (vcenter r b) ((m.H.vpArc b k).go (m.p.anti h)))) u)) from inferInstance)

theorem eval (b : Budget ι) (k : ι → I ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) (j : ι) :
    Same ((step ((m.vp b k).go h) u).raw j)
      (step ((m.win (k j)).go (rowAt_mono j h))
        (show atPole j x ≤ atPole j y from fun i => u i j)) := by
  rw [m.vp_step, m.win_step]
  have e := (m.H.eval_arc k (m.p.anti h) j).stepped (back_anti (vcenter r b) u)
  rw [step_post] at e
  exact e.op.map m.pair.raw

end Mirror
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
