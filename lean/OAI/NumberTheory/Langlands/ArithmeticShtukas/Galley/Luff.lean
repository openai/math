module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Parcel

/-!
# Luffing

Feed coefficient wires into a cell of a dock, storing all arrows
via a given movement. The additive functor on wires extends through
Db because cells are mutually negative-Hom orthogonal.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

def Dock.Slight (A : Dock z F L) (w : F → ℂ) (d : ℝ) (v : z.Y F L) : Prop :=
  ∀ V, (A.price w).Ioc (-d) d (A.cell v V)

namespace Aperture.Inked

variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {m : S.Move} (h : a.Inked A m)
include h

theorem shines_cell (v : z.Y F L) :
    ∀ᶠ t in atTop, ∀ V, x.metal.ok (((a.light A m).eval t).obj (A.cell v V)) := by
  have p : ∀ᶠ t in atTop, a.Sees v (bundle d t) := h.opens.high v
  refine p.mono fun i hi V => ?_
  have := h.iso v V _ hi
  let e := asIso (a.ink A m v V (bundle d i))
  have g := Db.lands x.E (x.Ws.F (V ⊗ₒ a.page v (bundle d i)))
  exact ⟨Cuts.high_iso _ g.1 e, Cuts.low_iso _ g.2 e⟩

theorem slight [PricingAPI] (g : x.metal.Good)
    {J : Type} [Finite J] (v : J → z.Y F L) {e : ℝ} (he : 0 < e)
    {r} (hr : (Lab.orthant F).Pos r) :
    ∃ w, Lab.im w = r ∧ ∀ j, A.Slight w e (v j) := by
  obtain ⟨l, hl⟩ := eventually_atTop.mp (eventually_all.mpr fun j => h.shines_cell (v j))
  obtain ⟨w, hw, b, n⟩ := Light.narrow_height (a.light A m) g h.opens.cover hr l he
  exact ⟨_, b, fun j V => n (h.shines hw (show (Lab.orthant F).Pos _ from b.symm ▸ hr))
    _ (fun t p => hl t p j V)⟩

end Aperture.Inked

namespace Dock.Open

variable [Db.Law] [InkLaw] [U.CI] [S.Pulls] [PricingAPI] (o : A.Open)
include o

/-- Simultaneous concentration at any fixed height. -/
theorem slight {J : Type} [Finite J] (v : J → z.Y F L)
    {e : ℝ} (he : 0 < e) {r} (hr : (Lab.orthant F).Pos r) :
    ∃ w, Lab.im w = r ∧ ∀ j, A.Slight w e (v j) := by
  obtain ⟨_, _, _, _, q⟩ := o.watch
  exact (q.inked o.ready (bay_one L)).slight x.good v he hr

theorem slight₂ (v v' : z.Y F L) {e : ℝ} (he : 0 < e) {r} (hr : (Lab.orthant F).Pos r) :
    ∃ w, Lab.im w = r ∧ A.Slight w e v ∧ A.Slight w e v' := by
  obtain ⟨w, b, g⟩ := o.slight (fun q : Bool => cond q v v') he hr
  exact ⟨_, b, g true, g false⟩

theorem noNeg (v u : z.Y F L) (X Y : x.Spool) :
    A.D.NoNeg (A.cell v X) (A.cell u Y) := by
  obtain ⟨_, hr⟩ := (Lab.orthant F).exists_pos
  obtain ⟨w, _, p, q⟩ := o.slight₂ v u (show (0 : ℝ) < 1/2 by norm_num) hr
  refine (A.price w).noNeg_heart (p := -(1/2)) ⟨_, ?_⟩ ⟨_, ?_⟩
  · rw [show -(1/2 : ℝ)+1=1/2 by norm_num]; exact p X
  · rw [show -(1/2 : ℝ)+1=1/2 by norm_num]; exact q Y

end Dock.Open

set_option backward.isDefEq.respectTransparency.types false in
structure Luff (z : Bow x) (F : Face) (L : Layout S) where
  v : z.Y F L
  V : x.Spool
  μ : S.Move

namespace Luff

variable (l : Luff z F L) (A : Dock z F L) {X Y : x.Spool}

abbrev load (X : x.Spool) := A.cell l.v (l.V ⊗ₒ X)

def take (f : x.Ws.arr X Y) : x.Ws.arr (l.V ⊗ₒ X) (l.V ⊗ₒ Y) :=
  x.Ws.A.wl l.V (x.Ws.stored.move (U.std l.μ) f)

def Small := S.act l.μ ⊤ ≤ L.regionSeed

theorem Small.take {l : Luff z F L} (s : l.Small) (f : x.Ws.arr X Y) :
    StoredHere L (l.take f) :=
  ((x.Ws.stored.supports_move (U.std l.μ) f).wl l.V).mono (U.std_le.mpr s)

structure Raise where
  q : Enh x.C A.D
  line (X : x.Spool) : q.ob (wearing X) ⟶ l.load A X

instance : Nonempty (Raise l A) :=
  ⟨⟨(Classical.ofNonempty : x.C ⟶ A.D).rep, fun _ => 0⟩⟩

structure Works (r : Raise l A) : Prop where
  iso (X : x.Spool) : IsIso (r.line X)
  takes {X Y : x.Spool} (f : x.Ws.arr X Y) :
    r.q.h.map (dye f) ≫ r.line Y =
      r.line X ≫ A.parcel l.v (l.take f)

def raise : Raise l A := Classical.epsilon (l.Works A)

def send : Enh x.C A.D := (l.raise A).q

def line (X : x.Spool) : (l.send A).ob (wearing X) ⟶ l.load A X :=
  (l.raise A).line X

structure Tight : Prop where
  port : A.Open
  small : l.Small
  iso (X : x.Spool) : IsIso (l.line A X)
  takes {X Y : x.Spool} (f : x.Ws.arr X Y) :
    (l.send A).h.map (dye f) ≫ l.line A Y =
      l.line A X ≫ A.parcel l.v (l.take f)

variable {l A}

@[instance_reducible] def Tight.grip (h : l.Tight A) (X : x.Spool) :
    (l.send A).ob (wearing X) ≅ l.load A X :=
  have := h.iso X
  asIso (l.line A X)

theorem Tight.grip_hom (h : l.Tight A) (X) : (h.grip X).hom = l.line A X := rfl

variable [Db.Law] [InkLaw] [U.CI] [S.Pulls] [PricingAPI] [PrismLaw] [Rollout.Tools]

theorem Small.tight (s : l.Small) (o : A.Open) : l.Tight A := by
  let W := x.Ws
  let g : W.wired ⥤ A.D.Obj := {
    obj X := l.load A (W.off X)
    map f := A.parcel l.v (l.take f)
    map_id X := by
      change A.parcel l.v (l.take (aid (x.Ws.F (W.off X)))) = 𝟙 _
      erw [Luff.take, Stored.move_aid, Active.wl_aid, o.parcel_id]
    map_comp f k := by
      change A.parcel l.v (l.take (f ≫ₐ k)) = _
      rw [← o.parcel_seq l.v (s.take f) (s.take k)]
      erw [Luff.take, Stored.move_seq, Active.wl_seq]
      rfl }
  have : g.Additive := ⟨by
    intro _ _ f k
    change A.parcel l.v (l.take (f + k)) =
      A.parcel l.v (l.take f) + A.parcel l.v (l.take k)
    rw [← o.parcel_add l.v (s.take f) (s.take k)]
    erw [Luff.take, Stored.move_add, Active.wl_add]
    rfl⟩
  obtain ⟨q, ⟨i⟩⟩ := W.extend_wires g (fun _ _ => o.noNeg _ _ _ _)
  have h : l.Works A (l.raise A) := Classical.epsilon_spec (p := l.Works A)
    ⟨⟨q, fun X => i.hom.app (W.on X)⟩,
      fun X => show IsIso (i.hom.app (W.on X)) from inferInstance,
      fun {X Y} f => i.hom.naturality f⟩
  exact ⟨o, s, h.iso, h.takes⟩

end Luff

namespace Luff

variable {l : Luff z F L} [Db.Law]
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {m : S.Move} {X Y : x.Spool}

variable [S.Pulls] [Rollout.Tools]

theorem Tight.sticker (h : l.Tight A) (w : a.Inked A m) (hm : Bay L m)
    {f g : x.Ws.arr X Y}
    (e : x.Ws.stored.move (U.std m) g = x.Ws.stored.move (U.std l.μ) f) :
    a.Sticker A m l.v ((h.grip X).inv ≫ (l.send A).h.map (dye f) ≫ l.line A Y)
      (x.Ws.A.wl l.V g) := by
  rw [h.takes, ← h.grip_hom, Iso.inv_hom_id_assoc]
  exact w.parcel hm h.port.valid l.v (h.small.take f) (by rw [Stored.move_wl, e]; rfl)

end Luff
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
