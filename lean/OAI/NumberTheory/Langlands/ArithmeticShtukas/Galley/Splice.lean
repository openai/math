module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna.Halyard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sheet

/-!
# The splice mark
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

theorem preIso {C : Type*} [Category* C] {X Y Z : C} (f : Y ⟶ Z) [IsIso f] {a b : X ⟶ Y} :
    a ≫ f = b ≫ f → a = b :=
  (cancel_mono _).mp

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}

variable {F : Face} {L : Layout S} {A : Dock z F L} {B : Dock w F L}
    {η : Enh A.D B.D}

variable {σ : Type} {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') (W : Wake H A B η) {m : S.Move}

variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {c' : Cover g Y Y'}
theorem Flight.exists_cross [CertLaw] (H : Flight z w b g) (X : x.Spool) :
    ∃ (X' : y.Spool) (c : Cover g X X') (p : Palm H.helm X.1 X'.1), H.Cert p c := by
  obtain ⟨T, rfl⟩ := Bark.exists_left X
  exact ⟨_, _, _, H.cert_std T⟩

variable [Db.Law]

theorem Wake.buys [WakeLaw] [U.CI] [V.CI]
     [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools] [S.Pulls]
    (v) (c : Cover g X X') (s : Cover g X Y') :
    W.start v s = W.start v c ≫ B.cost (W.echo v) c s := by
  have k := W.parcel v c s (Stored.supports_aid ..)
  rw [W.left.parcel_id, CategoryTheory.Functor.map_id, Category.id_comp] at k
  exact k

namespace Antenna

variable [Fintype σ]

variable (m)
abbrev Tail (η : Enh A.D B.D) (g : Gate x.W y.W)
    (a : Aperture z F d) (a' : Aperture w F d)
    (m : S.Move) (v : z.Y F L) (X : x.Spool) (t : Line ℚ d) :=
  g.pour.ob (wearing (X ⊗ₒ a.page v t)) ⟶
    (a'.snapshot B m t).obj (η.ob (A.cell v X))

def Knotted (v X t) (k : Tail η g a a' m v X t) : Prop :=
  ∀ {X'} (c : Cover g X X') {e}, r.Certified W v t e →
    k ≫ (a'.snapshot B m t).map (W.start v c) =
      (c.zip e).step.hom ≫ a'.ink B m (W.echo v) X' t

/-- Right lamp mark read across the horizontal. -/
def splice (v X t) : Tail η g a a' m v X t :=
  Classical.epsilon (r.Knotted W m v X t)

variable {m}
variable [WakeLaw] [CertLaw] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools]
    [S.Pulls] [U.CI] [V.CI]
    (i : a.Inked A m) (i' : a'.Inked B m) (hm : Bay L m)
include i i' hm

theorem knot {v t} (h : a.Sees v t) (X : x.Spool) :
    r.Knotted W m v X t (r.splice W m v X t) := by
  obtain ⟨e, he⟩ := r.exists_cert W i.opens i'.opens h
  obtain ⟨X', ⟨c⟩⟩ := H.k.exists_cover X
  apply Classical.epsilon_spec
  have := W.iso v c
  refine ⟨(c.zip e).step.hom ≫ a'.ink B m (W.echo v) X' t ≫
      inv ((a'.snapshot B m t).map (W.start v c)), ?_⟩
  intro Y' s j hj
  obtain rfl := Flight.Cert.unique he hj
  have d : g.Moves (U.std m) (V.std m) := H.carries (fun _ => m)
  have mfix : y.Ws.stored.move (V.std m) (c.pass s (aid _)) = c.pass s (aid _) := by
    rw [← c.pass_move s d, Stored.move_aid]
  have w := i'.parcel hm W.right.valid (W.echo v) ((c.free_pass s).mono bot_le) mfix
    t ((r.sees W _ _).mp h)
  rw [W.buys v c s, Functor.map_comp, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, Dock.cost, ← w, ← Category.assoc, ← c.pass_wr s e,
    Active.wr_aid, ← Cover.step_pass, dye_aid, CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem splice_iso (v X t) (h : a.Sees v t) :
    IsIso (r.splice W m v X t) := by
  obtain ⟨e, he⟩ := r.exists_cert W i.opens i'.opens h
  obtain ⟨X', ⟨c⟩⟩ := H.k.exists_cover X
  have := W.iso v c
  have := i'.iso _ X' _ ((r.sees W v t).mp h)
  have : IsIso (r.splice W m v X t ≫ (a'.snapshot B m t).map (W.start v c)) := by
    rw [r.knot W i i' hm h X c he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((a'.snapshot B m t).map (W.start v c))

theorem splice_tick (v X) {t u : Line ℚ d} (k : t ⟶ u)
    (h : a.Sees v t) (l : a.Sees v u) :
    g.pour.h.map (dye (x.Ws.F.map (X ◁ₐ a.tick v k))) ≫ r.splice W m v X u =
      r.splice W m v X t ≫
        (lines ((a'.lamp B m).ob (η.ob (A.cell v X)))).map k := by
  obtain ⟨e, he⟩ := r.exists_cert W i.opens i'.opens h
  obtain ⟨j, hj⟩ := r.exists_cert W i.opens i'.opens l
  obtain ⟨X', ⟨c⟩⟩ := H.k.exists_cover X
  have := W.iso v c
  have n : (lines ((a'.lamp B m).ob (η.ob (A.cell v X)))).map k ≫
        (a'.snapshot B m u).map (W.start v c) =
      (a'.snapshot B m t).map (W.start v c) ≫
        (lines ((a'.lamp B m).ob _)).map k :=
    ((panel ℚ d y.C).flip.map ((a'.lamp B m).h.map (W.start v c))).naturality k
  apply preIso ((a'.snapshot B m u).map (W.start v c))
  rw [Category.assoc, r.knot W i i' hm l X c hj, ← Category.assoc,
    (c.zip e).step_pass, r.pass_tick W i.opens i'.opens v c k h l he hj,
    Category.assoc, i'.tick _ X' k ((r.sees W v t).mp h) ((r.sees W v u).mp l)]
  symm
  erw [Category.assoc, n, ← Category.assoc,
    r.knot W i i' hm h X c he, Category.assoc]
  rfl

theorem splice_edge {u v} (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩)
    (t) (h : a.Sees u t) (l : a.Sees v t) :
    g.pour.h.map (dye (a.stroke m f t)) ≫ r.splice W m v Y t =
      r.splice W m u X t ≫ (a'.snapshot B m t).map (η.h.map (A.send f)) := by
  obtain ⟨e, he⟩ := r.exists_cert W i.opens i'.opens h
  obtain ⟨j, hj⟩ := r.exists_cert W i.opens i'.opens l
  obtain ⟨X', c, p, cp⟩ := H.exists_cross X
  obtain ⟨Y', c', q, cq⟩ := H.exists_cross Y
  obtain ⟨k, z⟩ := W.issues _ _ p q f
  have := W.iso v c'
  apply preIso ((a'.snapshot B m t).map (W.start v c'))
  rw [Category.assoc, r.knot W i i' hm l Y c' hj, ← Category.assoc,
    (c.zip e).step_pass, r.pass_stroke W i.opens i'.opens hm cp cq z h l he hj,
    Category.assoc, i'.send k t ((r.sees W u t).mp h) ((r.sees W v t).mp l)]
  symm
  rw [Category.assoc, ← Functor.map_comp, W.trades cp cq z, Functor.map_comp,
    ← Category.assoc, r.knot W i i' hm h X c he, Category.assoc]

end Antenna
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
