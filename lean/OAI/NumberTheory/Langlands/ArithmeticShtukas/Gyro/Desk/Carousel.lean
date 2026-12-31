module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Desk.Serial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Slide.CellArrow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Rail

/-!
# Countable scrolls and static handles

Here we generate tickets, working at epic endpoints without
reindexing.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Timbral Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

namespace Desk

variable {d : Desk m} {w : Height} {z : d.End} {X Y Z E : d.N}

open Showroom

abbrev Rig (d : Desk m) := (d.t.slide d.band).rig d.cabin.V

abbrev Collection (d : Desk m) (X Y : d.N) :=
  ∀ j, d.A.B.Arr (d.atWire j X) (d.atWire j Y)

def submit (d : Desk m) (X Y : d.N) (g : d.Collection X Y) :
    d.Ep.B.Arr X Y :=
  sendMat m.A d.cabin.V X Y g

def collect (f : Mor X Y) : d.Collection X Y :=
  fun j => m.A.op.W.wire.map ((room m.A d.cabin.V j).map f)

-- Printing at a single endpoint, matching the active row family
-- (g) there.
def Copies (w : Height) (z : d.End) (X Y : d.N) (f : d.Act X Y) (g : d.Collection X Y) :=
  Echo w z X Y f (d.submit X Y g)

lemma Copies.seq {f g f' g'} (h : Copies w z X Y f g) (h' : Copies w z Y Z f' g') :
    Copies w z X Z (f ≫ₐ f') (fun j => g j ≫ₐ g' j) := by
  have u : d.submit X Z (fun j => g j ≫ₐ g' j) =
      d.submit X Y g ≫ₐ d.submit Y Z g' :=
    sendMat_seq m.A d.cabin.V X Y Z g g'
  rw [Copies, u]
  exact Echo.chain h h'

lemma Copies.wr {f g} (h : Copies w z X Y f g) (Z : d.N) :
    Copies w z (X ⊗ₒ Z) (Y ⊗ₒ Z) (d.D.B.A.wr f Z)
      (fun j => d.A.B.A.wr (g j) (d.atWire j Z)) := by
  have u : d.submit (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun j => d.A.B.A.wr (g j) (d.atWire j Z)) =
      d.Ep.B.A.wr (d.submit X Y g) Z :=
    sendMat_wr m.A d.cabin.V X Y Z g
  erw [Copies, u]
  exact (Arc.wr h Z).congr rfl ((d.ee w).map_wr _ _).symm

lemma copies_collect (w : Height) (z : d.End) (f : Mor X Y) :
    Copies w z X Y (live (enter f)) (collect f) := by
  have u : d.submit X Y (collect f) = d.Ep.B.F.map (enterEp f) :=
    sendMat_wire m.A d.cabin.V X Y f
  rw [Copies, u]
  exact (Arc.entered w z f).paired.echo

lemma Copies.wl {f g} (h : Copies w z X Y f g) (Z : d.N) :
    Copies w z (Z ⊗ₒ X) (Z ⊗ₒ Y) (d.D.B.A.wl Z f)
      (fun j => d.A.B.A.wl (d.atWire j Z) (g j)) :=
  (copies_collect w z (tBraid Z X).hom).seq
    ((h.wr Z).seq (copies_collect w z (tBraid Z Y).inv))

lemma Copies.twist {f g} (h : Copies w z X Y f g)
    {s u} (k : Copies w z E E s u) :
    Copies w z (X ⊗ₒ E) (Y ⊗ₒ E) (twist d.D.B.A s f)
      (fun j => twist d.A.B.A (u j) (g j)) :=
  (k.wl X).seq ((h.wr E).seq (k.wl Y))

def Moon (w : Height) {X Y : d.N} (f : d.Act X Y) (g : d.End → d.Collection X Y) :=
  ∀ z, (d.spree z).Rel w (outMap f w) (d.east.W.coeff (d.submit X Y (g z)) w)

lemma Moon.ok {f : d.Act X Y} {g} (h : Moon w f g) :
    (d.medium w).ok f :=
  fun z => (h z).print

lemma Moon.copies {f : d.Act X Y} {g} (h : Moon w f g) (z : d.End) :
    Copies w z X Y f (g z) :=
  Arc.of_ray (X := X) (Y := Y) h.ok (h z)

def Light (w : Height) {X Y : d.N} (f : d.Act X Y) :=
  ∀ z, (d.spree z).Covers w (outMap f w)

lemma Light.value {f : d.Act X Y} (h : Light w f) (ok : (d.medium w).ok f) (z : d.End) :
    value w z f = d.washed w z (score w f) := by
  apply (d.far w Y).injective
  rw [far_washed, out_score, far_value]
  exact (Arc.of_ok ok z).ray.covers_iff_range.mp (h z)

structure Star (J : d.Cut w X) where
  f : d.Act X X
  g : d.End → d.Collection X X
  moon : Moon w f g
  light : Light w f
  exact_score : score w f = J
  countable (j) : (Set.range (fun z => g z j)).Countable

open scoped WindowOp

omit [QLinear B.N] in
lemma phase (z : d.End) : (d.Rig.ep z).Scalar :=
  ((d.v.valid d.band).holds d.cabin.V).ep_scalar z

-- As in Showroom.Theater.Back.Generator, simply with epic (not reindexed epic) read.
lemma star (h : Material d.t) (J : d.Cut w X) : Nonempty (Star J) := by
  let q : Sb (d.Rig.actor.W.eval w X.unop).op := d.out w X J
  obtain ⟨a,ha,l,u,c,r⟩ :=
    (d.v.valid d.band).cell_cogenerator (h.sep d.band) q.unop
  have x : ∃ f : d.Act X X, outMap f w = a.op :=
    d.west.W.X_coeff_surj (X := X) (Y := X) a.op
  obtain ⟨f,hf⟩ := x
  refine ⟨⟨f, fun z j => m.A.W.mop (u j (z j)), ?_, ?_, ?_, ?_⟩⟩
  · intro z
    rw [hf]
    exact (r z).op (phase z)
  · intro z
    rw [hf]
    exact (Cloud.Spree.op_covers_op_iff (phase z)).mpr (l z)
  · apply (d.out w X).injective
    rw [out_score,hf]
    change a.op.range = q
    rw [← Sb.op_ker, ha]
    exact Sb.op_unop q
  · intro j
    exact ((c j).image m.A.W.mop).mono (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨_,rfl⟩,rfl⟩)

def still (g : d.Collection X Y) : d.Act X Y :=
  d.Rig.static.op.mat (d.submit X Y g)

lemma still_moon (g : d.Collection X Y) (w : Height) :
    Moon w (still g) (fun _ => g) := by
  let B := d.cabin.V.brew (fun _ => m.A)
  let f := B.W.munop (U := X) (V := Y) (d.submit X Y g)
  intro z
  have h := ((d.v.valid d.band).holds d.cabin.V).ep_static_arr z (B.W.coeff f w)
  rw [Cloud.Emb.arr_coeff] at h
  exact h.op (phase z)

-- As in Showroom.Theater.Back.Lift.
open Filter _root_.Topology in
lemma handle (d : Desk m) (r : d.cabin.J → m.A.S.Region) (hr : ∀ j, m.A.S.Tiny (r j)) :
    ∃ E : d.N, d.Battery E ∧ ∃ s : d.Collection E E,
      d.west.R.stored.IsHandle (E := E) (d.cabin.V.cls r) (still s) ∧
      ∀ j, m.A.op.R.stored.IsHandle (E := d.atWire j E) (r j) (s j) := by
  choose F rk s hs using fun j => m.A.handles _ (hr j)
  let G := d.cabin.V.feed (fun _ => m.A) F ⟨1,.of_forall fun j => (rk j).le⟩
  refine ⟨G.op, ⟨?_,rk⟩, fun j => m.A.W.mop (s j), ?_,
    fun j => m.A.R.isHandle_of_outOp (hs j).op⟩
  · exact tendsto_nhds_unique (d.cabin.V.tendsto_brew_rank (fun _ => m.A) G)
      (tendsto_const_nhds.congr (fun j => (rk j).symm))
  · exact d.Rig.actor.R.isHandle_of_outOp
      (static_handle ((d.v.valid d.band).holds d.cabin.V) r (X := G) s hs).op

lemma ready
    (r : d.Serial X Y) (ho : (d.medium w).ok (live r.raw))
    (h : ∀ z, Copies w z X Y (live r.raw) (fun j => d.A.B.F.map (r.row z j))) :
    r.Ready w :=
  ⟨ho, fun z => Arc.paired (h z)⟩

public theorem tickets (h : Material d.t) : Tickets d := by
  intro w X J
  obtain ⟨b⟩ := star h J
  obtain ⟨r,hr,sup,row⟩ :=
    rail_tiny (A := d.Rig) (X := X.unop) (Y := X.unop)
      b.f (fun j z => b.g z j) b.countable
  obtain ⟨E,he,s,hs,hj⟩ := d.handle r hr
  let t : d.Serial (X ⊗ₒ E) (X ⊗ₒ E) := {
    raw := d.west.R.stored.centerMk _ (hs.release_free sup)
    row := fun z j => m.A.op.R.stored.centerMk _ ((hj j).release_free (row j z))
  }
  have hs' := still_moon s w
  have hf : Freed w b.f t := ⟨still s, hs'.ok, hs.invol, rfl⟩
  refine ⟨⟨_, b.moon.ok, b.exact_score, fun z => ?_, E, he, t, hf, ?_⟩⟩
  · rw [b.light.value b.moon.ok, b.exact_score]
  · exact ready t (hf.ok b.moon.ok)
      (fun z => (b.moon.copies z).twist (hs'.copies z))

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
