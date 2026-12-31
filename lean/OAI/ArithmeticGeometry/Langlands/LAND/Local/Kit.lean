module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.LoadTray
public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Samples

/-! # Installation: loading the trays -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac
open Measurements Stage
open scoped NNRat

attribute [local instance] Seat.regular
variable [LMS.RevalueAPI.{0}] [Serre.Available.{0}]
    {I J : Type} {c : Clock I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    {s : Loom c.U V C e}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable (s E) in
structure Kit where
  K : Ribbon C
  hK : Tempered K
  L : Layout c
  Z : Samples e.system E L V s.σ

namespace Kit

variable (k : Kit s E) {t u : ℚ≥0} {j : J}
local notation "Ω" => bean c k.K k.hK
local notation "T" => tray k.K k.hK s k.L
local notation "D" => pair k.K k.hK s k.L

@[instance_reducible] def aux (j : J) :=
  strand k.K s k.hK (Real.log (k.Z.z j).A.dim)

@[instance_reducible] def back (j : J) := (k.Z.z j).A * k.aux j

def base (j : J) : e.system (k.back j) :=
  e.system.mul (k.Z.z j).center 0

@[instance_reducible] def bat (j : J) := Seat.seat (k.base j)

omit [Serre.Available] [TensorMeasured C] in
lemma bat_dim (j : J) : (k.bat j).dim = 1 := by
  have h := (k.Z.z j).A.dim_pos
  change (k.back j).dim = _
  rw [back, Row.dim_mul, aux, strand_dim, Real.exp_neg, Real.exp_log h, mul_inv_cancel₀ h.ne']

@[instance_reducible] def pack : Pack s where
  bat := Hall.rowOf k.bat (by simp [bat_dim, Live.one])
  dim := tendsto_nhds_unique (Hall.tendsto_dim _)
    (tendsto_const_nhds.congr fun j => (k.bat_dim j).symm)

section
omit [Serre.Available]

variable {a b : Bean c.U C}

def read (m : Mark k.pack a) (j : J) : e.system (k.back j * batch s j a) :=
  Seat.out (m j)

def write (f : ∀ j, e.system (k.back j * batch s j a)) : Mark k.pack a :=
  fun j => Seat.put (f j)

lemma read_write (f : ∀ j, e.system (k.back j * batch s j a)) (j : J) :
    k.read (k.write f) j = f j := rfl

lemma read_zero (a : Bean c.U C) (j : J) :
    k.read (a := a) (fun _ => 0) j = e.system.mul (k.base j) 0 := rfl

lemma dist_read (m n : Mark k.pack a) (j : J) :
    dist (m j) (n j) = dist (k.read m j) (k.read n j) := rfl

lemma read_cyl (m : Mark k.pack a) (b : Bean c.U C) (j : J) :
    k.read (m.cyl b) j = e.system.act (Tray.arch _ (joiner s j a b))
      (e.system.mul (k.read m j) 0) := rfl

@[instance_reducible] def view (s : Loom c.U V C e) (j : J)
    {a b : Bean c.U C} (f : IsoA (Spool.eval c.U C (s.σ j) a.X)
      (Spool.eval c.U C (s.σ j) b.X)) :
    (batch s j a).Iso (batch s j b) :=
  ⟨(see s).iso f, rfl⟩

lemma move (g : Switch s a b) (m : Mark k.pack a) (n : Mark k.pack b)
    (h : ∀ᶠ j in V.f, ∃ f, (Spool.eval c.U C (s.σ j)).map g.f = IsoA.hom f ∧
      e.system.act (.mul (.refl _) (view s j f)) (k.read m j) = k.read n j) :
    Mark.Move g m n := by
  refine h.mono fun j hj => ?_
  obtain ⟨f,hf,hg⟩ := hj
  exact ⟨s.demo.iso f, congrArg s.demo.map hf.symm, hg⟩

lemma read_lcyl (a : Bean c.U C) (m : Mark k.pack b) (j : J) :
    k.read (m.lcyl a) j =
      e.system.act (Tray.arch _ ((Row.Iso.mulComm ..).trans (joiner s j a b)))
        (e.system.mul (k.read m j) 0) := by
  let g : (batch s j (b*a)).Iso (batch s j (a*b)) :=
    ⟨(Seat.drop _).iso ((s.demoAt j).iso (tBraid b.X a.X)), rfl⟩
  have h : (joiner s j b a).hom ≫ₐ g.hom =
      (tBraid ..).hom ≫ₐ (joiner s j a b).hom :=
    congrArg (Seat.drop e.system).map ((s.demoAt j).braid b.X a.X)
  have eq : (Tray.arch (k.back j) (joiner s j b a)).trans (.mul (.refl _) g) =
      Tray.arch _ ((Row.Iso.mulComm ..).trans (joiner s j a b)) := by
    refine Row.Iso.ext ?_
    change ((tAssoc ..).hom ≫ₐ _ ◁ₐ (joiner s j b a).hom) ≫ₐ _ ◁ₐ g.hom = _
    rw [Mor.seq_assoc, ← wl_seq, h]
    rfl
  change e.system.act (.mul (.refl _) g) (k.read (m.cyl a) j) = _
  rw [k.read_cyl, ← e.system.act_trans, eq]

lemma read_radius (m : Mark k.pack a) (j : J) :
    dist (m j) 0 = dist (k.read m j) (e.system.mul (k.base j) 0) := rfl

lemma gap_read (m n : Mark k.pack a) (j : J) (r : ℝ) :
    gap (m j) (shift (n j) r) = gap (k.read m j) (shift (k.read n j) r) :=
  Seat.gap_eq _ _

end

/-! ### Three marks -/

open scoped Classical in
def x (t : ℚ≥0) (y : E) : Mark k.pack (Ω t) :=
  k.write fun j =>
    if h : k.L.Ok t (s.σ j) then (T j h).wrap (k.aux j) (k.Z.raw t y j) else 0

open scoped Classical in
def joined (t u : ℚ≥0) (y : E) : Mark k.pack (Ω t * Ω u) :=
  k.write fun j =>
    if h : k.L.Ready t u (s.σ j) then
      (D j h.left h.right).wrap (k.aux j) (k.Z.both t u y j) else 0

open scoped Classical in
def wheel (g : Layout.Gate c t) (y : E) : Mark k.pack (Ω t) :=
  k.write fun j =>
    if h : k.L.Ok t (s.σ j) then
      (T j h).wrap (k.aux j) (e.system.gate (k.L.gate h g) (k.Z.raw t y j)) else 0

lemma x_eq (h : k.L.Ok t (s.σ j)) (y : E) :
    k.read (k.x t y) j = (T j h).wrap (k.aux j) (k.Z.raw t y j) :=
  (k.read_write ..).trans (dite_eq_left h)

lemma joined_eq (h : k.L.Ready t u (s.σ j)) (y : E) :
    k.read (k.joined t u y) j = (D j h.left h.right).wrap (k.aux j) (k.Z.both t u y j) :=
  (k.read_write ..).trans (dite_eq_left h)

lemma wheel_eq (h : k.L.Ok t (s.σ j)) (g : Layout.Gate c t) (y : E) :
    k.read (k.wheel g y) j =
      (T j h).wrap (k.aux j) (e.system.gate (k.L.gate h g) (k.Z.raw t y j)) :=
  (k.read_write ..).trans (dite_eq_left h)

lemma left_eq (h : k.L.Ready t u (s.σ j)) (y : E) :
    k.read ((k.x t y).cyl (Ω u)) j =
      (D j h.left h.right).wrap (k.aux j) (k.Z.left t u y j) := by
  rw [read_cyl, k.x_eq h.left]
  exact ((T j h.left).pair_left (T j h.right) (k.aux j) (k.Z.raw t y j) _).symm

lemma right_eq (h : k.L.Ready t u (s.σ j)) (y : E) :
    k.read ((k.x u y).lcyl (Ω t)) j =
      (D j h.left h.right).wrap (k.aux j) (k.Z.right t u y j) := by
  rw [read_lcyl, k.x_eq h.right]
  exact ((T j h.left).pair_right (T j h.right) (k.aux j) (k.Z.raw u y j) _).symm

lemma ref_eq (h : k.L.Ok t (s.σ j)) :
    (T j h).wrap (k.aux j) (k.Z.root t j) = e.system.mul (k.base j) 0 :=
  (T j h).wrap_rep _ _


omit [Serre.Available] [TensorMeasured C] in
lemma ready (t u : ℚ≥0) : ∀ᶠ j in V.f, k.L.Ready t u (s.σ j) :=
  s.refines.eventually (k.L.ae_ready ..)

variable [QLinear C]

lemma join_move (t u : ℚ≥0) (y : E) :
    Mark.Move ((k.L.relay t u).join k.K k.hK s) (k.joined t u y) (k.x (t+u) y) := by
  apply k.move
  filter_upwards [k.ready t u] with j h
  refine ⟨_, (k.L.relay t u).join_eval k.K k.hK s h, ?_⟩
  rw [k.joined_eq h, k.x_eq h.both]
  refine ((D j h.left h.right).wrap_perm (T j h.both) _ _ (k.L.splice h) _
    (lock k.K k.hK s k.L j h) (fun (a,b) => lock_leg k.K k.hK s k.L j h a b)).symm.trans ?_
  exact congrArg _ (k.L.splice_both h _ _)

lemma gate_move (g : Layout.Gate c t) (y : E) :
    Mark.Move (g.wheel k.K k.hK s) (k.x t y) (k.wheel g y) := by
  apply k.move
  filter_upwards [k.Z.ok t] with j h
  refine ⟨_, g.wheel_eval k.K k.hK s trivial, ?_⟩
  rw [k.wheel_eq h, k.x_eq h]
  refine ((T j h).wrap_gate (T j h) _ _ _ _ (.refl _) ?_).symm
  intro a
  exact (gate_leg k.K k.hK s k.L j h g a).trans (Mor.aid_seq _).symm

/-- Fit the trays onto battery wires in both orders; load slot points. -/
def pulse : Pulse c k.K k.hK k.pack E where
  x := k.x
  radius_lim t y := by
    refine (k.Z.radius_lim t y).congr' ?_
    filter_upwards [k.Z.ok t] with j h
    rw [k.read_radius, k.x_eq h, ← k.ref_eq h, Tray.dist_wrap]
  horiz_lim t y z := by
    refine (k.Z.horiz t y z).congr' ?_
    filter_upwards [k.Z.ok t] with j h
    rw [k.dist_read, k.x_eq h, k.x_eq h, Tray.dist_wrap]
  orth_lim t u y z := by
    refine (k.Z.orth t u y z).congr' ?_
    filter_upwards [k.ready t u] with j h
    rw [k.dist_read, k.left_eq h, k.right_eq h, Tray.dist_wrap]
  call_lim t y r := by
    refine (k.Z.call t y r).congr' ?_
    filter_upwards [k.ready t t] with j h
    rw [k.gap_read, k.left_eq h, k.right_eq h, Tray.gap_wrap]
  join t u := (k.L.relay t u).join k.K k.hK s
  glowing t u := ⟨_, (k.L.relay t u).join_q k.K k.hK s⟩
  combine t u y := by
    obtain ⟨l, r⟩ := k.Z.combine t u y
    refine ⟨_, k.join_move .., l.congr' ?_, r.congr' ?_⟩
    · filter_upwards [k.ready t u] with j h
      rw [k.dist_read, k.left_eq h, k.joined_eq h, Tray.dist_wrap]
    · filter_upwards [k.ready t u] with j h
      rw [k.dist_read, k.right_eq h, k.joined_eq h, Tray.dist_wrap]
  gate t M hm := by
    let g := Relay.live hm
    refine ⟨g.wheel k.K k.hK s, (g.frameIso k.K k.hK).toIsoA.hom_isIso, rfl,
      fun y => ⟨_, k.gate_move g y, squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ k.Z.lim⟩⟩
    filter_upwards [k.Z.ok t, k.Z.blip t y g] with j h hj
    rw [k.dist_read, k.wheel_eq h, k.x_eq h, Tray.dist_wrap]
    exact hj h

end Kit
end OAI.ArithmeticGeometry.Langlands.LAND.Local
