module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TestFacts
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.FanTools
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid

/-!
# Transporting prices' underlying lattice expressions

A diagonal price uses a lattice expression in cylinder cuts for
prefixes, vertical packets and horizontal packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet Set

variable {E : Curve}

/-- Primitive cylinders. -/
structure Cylinders (E : Curve) (L : Type*) where
  res : ℝ → L
  packet : E.dyadic → ℝ → L
  jet : E.dyadic → ℝ → L

namespace Cylinders

variable {L M : Type*} [Lattice L] [Lattice M] {lo hi : L} {lo' hi' : M}
    {x : Cylinders E L} {y : Cylinders E M}

def expr (x : Cylinders E L) (r : DBTest E) : L :=
  fmeet (x.res r.u) r.tests (fun t => x.res t.h ⊔ x.packet t.g t.y ⊔ x.jet t.g t.z)

structure Typed (x : Cylinders E L) (lo hi : L) : Prop where
  res h : x.res h ∈ Icc lo hi
  packet g b : x.packet g b ∈ Icc lo hi
  jet g b : x.jet g b ∈ Icc lo hi

lemma map_expr {f : L → M} (lat : LatMapOn lo hi lo' hi' f) (t : x.Typed lo hi)
    (res : ∀ h, f (x.res h) = y.res h)
    (packet : ∀ g b, f (x.packet g b) = y.packet g b)
    (jet : ∀ g b, f (x.jet g b) = y.jet g b) (r : DBTest E) :
    f (x.expr r) = y.expr r := by
  rw [expr, lat.fmeet (t.res _) (fun _ _ =>
    sup_mem_Icc (sup_mem_Icc (t.res _) (t.packet ..)) (t.jet ..)), res]
  apply fmeet_congr
  intro i _
  rw [lat.sup (sup_mem_Icc (t.res _) (t.packet ..)) (t.jet ..),
    lat.sup (t.res _) (t.packet ..), res,packet,jet]

def prod (x : Cylinders E L) (y : Cylinders E M) : Cylinders E (L × M) where
  res h := (x.res h, y.res h)
  packet g b := (x.packet g b, y.packet g b)
  jet g b := (x.jet g b, y.jet g b)

private lemma mem {u : L} {v : M} (h : u ∈ Icc lo hi) (k : v ∈ Icc lo' hi') :
    (u,v) ∈ Icc (lo,lo') (hi,hi') :=
  ⟨⟨h.1, k.1⟩, ⟨h.2, k.2⟩⟩

lemma Typed.prod (t : x.Typed lo hi) (u : y.Typed lo' hi') :
    (x.prod y).Typed (lo,lo') (hi,hi') where
  res h := mem (t.res h) (u.res h)
  packet g b := mem (t.packet g b) (u.packet g b)
  jet g b := mem (t.jet g b) (u.jet g b)

lemma expr_prod (x : Cylinders E L) (y : Cylinders E M) (r) :
    (x.prod y).expr r = (x.expr r,y.expr r) := by
  rw [expr]
  apply Prod.ext
  · exact map_fmeet Prod.fst (fun _ _ => rfl) ..
  · exact map_fmeet Prod.snd (fun _ _ => rfl) ..

end Cylinders

variable {W U : Coh} [W.Coords] [U.Coords]
    {P : GoodSet} [W.RRegular P] [U.RRegular P]
    (q : PacketRF W P E) {q' : PacketRF U P E} {s : Finset ℕ}

abbrev vx (r : DBTest E) : W.G.Ob := q.gS r.A r.B r.w
abbrev hx (W : Coh) [W.Coords] (r : DBTest E) : W.G.Ob := W.η.ob (W.unary 0 r.c)
abbrev ambient (r : DBTest E) : W.G.Ob := q.vx r * hx W r

abbrev resKer (r : DBTest E) (h : ℝ) : W.G.Cut :=
  (W.η.arr ((q.rf r.A).res r.B (r.B.band.box h) r.w)).ker

abbrev vcut (r : DBTest E) := q.cut r.A r.B r.w r.v

abbrev jcut (W : Coh) [W.Coords] (r : DBTest E) (g : E.dyadic) := W.jet E 0 r.c g

def cylinders (r : DBTest E) : Cylinders E W.G.Cut where
  res h := q.resKer r h * (hx W r).full
  packet g b := q.vcut r g b * (hx W r).full
  jet g b := (q.vx r).full * jcut W r g b

lemma expr_eq (r : DBTest E) : (q.cylinders r).expr r = q.dbCut r := by
  apply fmeet_congr
  intro x _
  rw [Table.dbRect, Ob.cross, Cut.sup_mul_cut]
  rfl

lemma resKer_le (r : DBTest E) (h) : q.resKer r h ≤ (q.vx r).full := by
  refine Arr.ker_le_full _ |>.trans (le_of_eq ?_)
  exact congrArg Ob.full (W.η.arr_on ((q.rf_laws _).valid.res ..)).src

lemma jcut_le [JetLaw] (W : Coh) [W.Coords] (r : DBTest E) (g b) :
    jcut W r g b ≤ (hx W r).full :=
  (W.reg_jet ..).le

variable {q}

lemma Typed.vcut_le (t : q.Typed s) {r : DBTest E} (hr : r.Valid s) (g b) :
    q.vcut r g b ≤ (q.vx r).full :=
  t.le hr.valid hr.row ..

lemma Typed.cylinders [JetLaw] (t : q.Typed s) {r : DBTest E} (hr : r.Valid s) :
    (q.cylinders r).Typed ⊥ (q.ambient r).full where
  res _ := ⟨bot_le, Cut.mul_le_full (resKer_le ..) le_rfl⟩
  packet _ _ := ⟨bot_le, Cut.mul_le_full (t.vcut_le hr ..) le_rfl⟩
  jet _ _ := ⟨bot_le, Cut.mul_le_full le_rfl (jcut_le ..)⟩

lemma Typed.transport_dbCut [JetLaw] (t : q.Typed s) {r : DBTest E} (hr : r.Valid s)
    {f : W.G.Cut → U.G.Cut} (lat : LatMapOn ⊥ (q.ambient r).full ⊥ (q'.ambient r).full f)
    (v : W.G.Cut → U.G.Cut)
    (res : ∀ h, v (q.resKer r h) = q'.resKer r h)
    (cut : ∀ g b, v (q.vcut r g b) = q'.vcut r g b)
    (vert : ∀ z, z ≤ (q.vx r).full → f (z * (hx W r).full) = v z * (hx U r).full)
    (jet : ∀ g b, f ((q.vx r).full * jcut W r g b) = (q'.vx r).full * jcut U r g b) :
    f (q.dbCut r) = q'.dbCut r := by
  rw [← expr_eq, ← expr_eq]
  apply Cylinders.map_expr lat (t.cylinders hr)
  · intro h
    exact (vert _ (q.resKer_le ..)).trans (congrArg (· * (hx U r).full) (res h))
  · intro g b
    exact (vert _ (t.vcut_le hr ..)).trans (congrArg (· * (hx U r).full) (cut g b))
  · exact jet

variable {q₁ : PacketRF W P E}

abbrev gx (q : PacketRF W P E) (r : GridTest E) := q.gS r.A r.B r.B.mass
abbrev gcut (q : PacketRF W P E) (r : GridTest E) (i : ℕ) := q.cut r.A r.B r.B.mass (r.v i)

lemma Typed.transport_gridCut (t : q.Typed s) {r : GridTest E} (hr : r.Valid s)
    {f : W.G.Cut → U.G.Cut} (lat : LatMapOn ⊥ (q.gx r).full ⊥ (q'.gx r).full f)
    (cut : ∀ i ∈ r.I, ∀ g b, f (q.gcut r i g b) = q'.gcut r i g b) :
    f (q.gridCut s r) = q'.gridCut s r :=
  PacketGrid.map_ker lat bot_le
    (fun _ hi _ => ⟨bot_le, t.le hr.valid (hr.row _ hi) ..⟩)
    (fun _ hi _ => cut _ hi ..)

lemma Typed.transport_gridCut₂ (t : q.Typed s) (u : q₁.Typed s)
    {r : GridTest E} (hr : r.Valid s)
    {f : W.G.Cut × W.G.Cut → U.G.Cut}
    (lat : LatMapOn ⊥ ((q.gx r).full,(q₁.gx r).full) ⊥ (q'.gx r).full f)
    (cut : ∀ i ∈ r.I, ∀ g b, f (q.gcut r i g b, q₁.gcut r i g b) = q'.gcut r i g b) :
    f (q.gridCut s r, q₁.gridCut s r) = q'.gridCut s r := by
  let z := ((q.gx r).full,(q₁.gx r).full)
  let σ := fun i g b => (q.gcut r i g b, q₁.gcut r i g b)
  have h (i) (hi : i ∈ r.I) (g) :
      PacketGrid.single (r.a s i) (σ i) r.n g ∈ Icc ⊥ z :=
    ⟨bot_le, t.le hr.valid (hr.row _ hi) .., u.le hr.valid (hr.row _ hi) ..⟩
  have prod : PacketGrid.ker ⊥ z (r.a s) σ r.I r.n r.cells = (q.gridCut s r,q₁.gridCut s r) := by
    exact Prod.ext
      (PacketGrid.map_ker (.fst ..) bot_le h (fun _ _ _ => rfl))
      (PacketGrid.map_ker (.snd ..) bot_le h (fun _ _ _ => rfl))
  rw [← prod]
  exact PacketGrid.map_ker lat bot_le h (fun _ hi _ => cut _ hi ..)

lemma Typed.transport_dbCut₂ [JetLaw] (t : q.Typed s) (u : q₁.Typed s)
    {r : DBTest E} (hr : r.Valid s)
    {f : W.G.Cut × W.G.Cut → U.G.Cut}
    (lat : LatMapOn ⊥ ((q.ambient r).full,(q₁.ambient r).full) ⊥ (q'.ambient r).full f)
    (v : W.G.Cut → W.G.Cut → U.G.Cut)
    (res : ∀ h, v (q.resKer r h) (q₁.resKer r h) = q'.resKer r h)
    (cut : ∀ g b, v (q.vcut r g b) (q₁.vcut r g b) = q'.vcut r g b)
    (vert : ∀ z z₁, z ≤ (q.vx r).full → z₁ ≤ (q₁.vx r).full →
      f (z * (hx W r).full, z₁ * (hx W r).full) = v z z₁ * (hx U r).full)
    (jet : ∀ g b, f ((q.vx r).full * jcut W r g b, (q₁.vx r).full * jcut W r g b) =
      (q'.vx r).full * jcut U r g b) :
    f (q.dbCut r, q₁.dbCut r) = q'.dbCut r := by
  rw [← expr_eq, ← expr_eq, ← expr_eq, ← Cylinders.expr_prod]
  apply Cylinders.map_expr lat ((t.cylinders hr).prod (u.cylinders hr))
  · intro h
    exact (vert _ _ (q.resKer_le ..) (q₁.resKer_le ..)).trans
      (congrArg (· * (hx U r).full) (res h))
  · intro g b
    exact (vert _ _ (t.vcut_le hr ..) (u.vcut_le hr ..)).trans
      (congrArg (· * (hx U r).full) (cut g b))
  · exact jet

end OAI.NumberTheory.BSD.RADCOM.PacketRF
