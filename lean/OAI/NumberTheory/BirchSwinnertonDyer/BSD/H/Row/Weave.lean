module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Bind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Ceiling

/-!
# Weaving: additivity for doubly graded products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

variable {x y x' y' : Band m A} {z w : Band m B}
variable {p q : Plane m A} {u : Plane m B}

omit [Field K] in
theorem Lot.mul_comm (g l : Lot J) : g*l = l*g := Subtype.ext (_root_.mul_comm g.val l.val)

/-- Value tensor-additivity assertion. -/
def Weaves (e : Axis) (g l : Lot J) (x : Band m A) (z : Band m B) :=
  bill e (g*l) (bind x z) =
    bill e g x * l.size m B + g.size m A * bill e l z

namespace Weaves

theorem symm (h : Weaves e g l x z) (hx : Ready e g x) (hz : Ready e l z) :
    Weaves e l g z x := by
  unfold Weaves
  rw [Lot.mul_comm,← hx.bind_swap hz,(hx.bound hz).value_frame (m.frame_mat _)]
  exact h.trans (by ring)


/-- Any projected plane against a presentation: restrict after tensoring. -/
theorem frayed (hp : Frayed e g p) (hz : Ready e l z) :
    Weaves e g l (sheet p) z := by
  obtain ⟨C,u,hu,rfl⟩ := hz.out
  let s := m.split_left B C
  have hf := s.right hu.fits
  unfold Weaves
  rw [hp.ready.bind_pull' hu.ready s,bind_sheet,
    ((hp.ten hu).bid_pull (s.kronL A)).value,
    hp.value,(hu.bid_pull s).value,
    kron_ten,act_one,hp.full.V_ten hu.full,hp.full.V_ten (hu.proj s).full,
    Lot.size_add hz.fits hf]
  ring

/-- Two pure restrictions: use their dual projections. -/
theorem pair (hp : Aligned e g p) (hu : Aligned e l u)
    {i : Mat A C K} {r : Mat A' A K} (s : m.Split i r)
    {j : Mat B D K} {a : Mat B' B K} (t : m.Split j a) :
    Weaves e g l (pull i (sheet p)) (pull j (sheet u)) := by
  obtain ⟨_,hp⟩ := hp; obtain ⟨_,hu⟩ := hu
  obtain ⟨_,k⟩ := s.kronIncl t
  unfold Weaves
  rw [bind_presentation s t,(hp.ten hu).constraint k,
    hp.constraint s,hu.constraint t,
    tr_kron,kron_ten,(hp.flip.aligned.frayed.proj s.tr).full.V_ten
      (hu.flip.aligned.frayed.proj t.tr).full]
  ring


/-- Given additivity for a presentation and its projection vs fixed z,
additivity for its restriction is exactly vanishing of the projection gap. -/
theorem gap (hx : Ready e g x) (hz : Ready e l z)
    {i : Mat A C K} {r : Mat D A K} (s : m.Split i r)
    (h : Weaves e g l x z) (h' : Weaves e g l (push r x) z) :
    Weaves e g l (pull i x) z ↔
      bill e (g*l) (push (r ⍟ (1 : Mat B B K)) (bind x z)) =
      bill e (g*l) (bind (push r x) z) := by
  have k := (hx.bound hz).grade (s.kronR B)
  unfold Weaves at *
  rw [← hx.bind_pull hz s,h,s.size hx.fits,
    ← hx.grade s] at k
  constructor <;> intro he <;> linarith

theorem gap_frayed (hp : Frayed e g p) (hz : Ready e l z)
    {i : Mat A C K} {r : Mat D A K} (s : m.Split i r) :
    Weaves e g l (pull i (sheet p)) z ↔
      bill e (g*l) (push (r ⍟ (1 : Mat B B K)) (bind (sheet p) z)) =
      bill e (g*l) (bind (push r (sheet p)) z) :=
  gap hp.ready hz s (frayed hp hz)
    (by rw [s.pushes]; exact frayed (hp.proj s) hz)


/-- Bootstrap from all pure restrictions against z to all x against z.
Indeed every x is restriction of a projected aligned plane; so by
`gap_frayed` it suffices to show vanishing of the projection gap (on
that projected plane). But it is bounded by that for the composite
projection from the aligned plane. -/
theorem bootstrap (hx : Ready e g x) (hz : Ready e l z)
    (h : ∀ {C D E} {p : Plane m D}, Aligned e g p →
      ∀ {i : Mat D C K} {r : Mat E D K}, m.Split i r →
        Weaves e g l (pull i (sheet p)) z) :
    Weaves e g l x z := by
  obtain ⟨C,p,hp,rfl⟩ := hx.out
  let s := m.split_left A C
  rw [gap_frayed hp hz s]
  have L := (hp.ready.bound hz).proj (s.kronR B)
  apply (L.mono ((hp.ready.proj s).bound hz) (bind_push_L s.hp.limited _ _)).antisymm
  obtain ⟨D,q,hq,rfl⟩ := hp.out
  let t := m.split_right (A+C) D
  obtain ⟨_,k⟩ := t.proj s
  have hk := (gap_frayed hq.frayed hz k).mp (h hq k)
  rw [← t.pushes, push_push, ← hk]

  rw [← t.pushes] at L
  have R := (hq.frayed.ready.bound hz).proj (k.kronR B)
  apply R.mono L
  simpa [kron_mm] using push_mono (snd A C K ⍟ (1 : Mat B B K))
    (bind_push_L t.hp.limited (sheet q) z)

theorem all (hx : Ready e g x) (hz : Ready e l z) : Weaves e g l x z := by
  apply bootstrap hx hz
  intro _ _ _ _ hp _ _ s
  have hy := hp.frayed.ready.restrict s
  apply symm _ hz hy
  apply bootstrap hz hy
  intro _ _ _ _ hu _ _ t
  exact pair hu hp t s

end Weaves

namespace Ready

theorem value_bind (hx : Ready e g x) (hz : Ready e l z) :
    bill e (g*l) (bind x z) = bill e g x * l.size m B + g.size m A * bill e l z :=
  Weaves.all hx hz

/-- Vanishing of projection gaps. Thus for projection of a bound pair,
`bind_push_L` has equality of values. Cf. `bind_pull` (even literal
equality for restriction). Thus also the ordered-product
form of additivity: one can bind with ungraded first factor and
then do that factor's grading (restriction, then projection). -/
theorem value_bind_proj (hx : Ready e g x) (hz : Ready e l z)
    {i : Mat A C K} {r : Mat D A K} (s : m.Split i r) :
    bill e (g*l) (push (r ⍟ (1 : Mat B B K)) (bind x z)) =
    bill e (g*l) (bind (push r x) z) :=
  (Weaves.gap hx hz s (Weaves.all hx hz) (Weaves.all (hx.proj s) hz)).mp
    (Weaves.all (hx.restrict s) hz)

theorem value_bind_sup_push {y : Band m C}
    (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e l z)
    {a : Mat A C K} (ha : m.Limited a) :
    bill e (g*l) (bind x z ⊔ push (a ⍟ (1 : Mat B B K)) (bind y z)) =
    bill e (g*l) (bind (x ⊔ push a y) z) := by
  have h := ((hx.blocks hy).basis ha.shear).value_bind_proj hz (m.split_right A C)
  have k := bind_basis ha.shear (m.frame_one B).basis (blockSum x y) z
  rw [push_one] at k
  rw [← k,bind_blocks,push_push,kron_mm] at h
  simpa [kron_mm] using h

theorem value_bind_sup (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e l z) :
    bill e (g*l) (bind x z ⊔ bind y z) = bill e (g*l) (bind (x ⊔ y) z) := by
  simpa using hx.value_bind_sup_push hy hz (m.limited_one _)

end Ready

/-- Thus gain even across shapes commutes with tensoring. In particular
zero gain is preserved. -/
theorem gain.tensor {y : Band m C}
    (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e l z)
    {a : Mat C A K} (ha : m.Limited a) :
    gain e (g*l) (bind x z) (a ⍟ (1 : Mat B B K)) (bind y z) =
    gain e g x a y * l.size m B := by
  unfold gain
  rw [hy.value_bind_sup_push hx hz ha,(hy.sup_push hx ha).value_bind hz,hy.value_bind hz]
  ring

theorem gain.bind_id (hx : Ready e g x) (hy : Ready e g y) (hz : Ready e l z) :
    gain e (g*l) (bind x z) 1 (bind y z) = gain e g x 1 y * l.size m B := by
  simpa using gain.tensor hx hy hz (m.limited_one _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
