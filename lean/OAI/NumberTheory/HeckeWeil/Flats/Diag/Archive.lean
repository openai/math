module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Compile
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Panel

/-!
# Archive: paged IO

Per page, pack exterior and scratch chunks into rows. Use Feedback's
lane order (Unlane) here; the permutation may be complicated, so for
converting addresses use even an explicit lookup table.
The bulk cost for fetching payload bits is in `hydrate_cost`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable (c : Scale)

/-- Exterior rows per page. -/
@[oom_hint] def per := c.extFill / (c.H / c.q)

/-- Scratch rows per page. -/
@[oom_hint] def privatePer := c.innerFill / (c.H / c.q)

/-- Exterior rows. -/
@[oom_inline] abbrev Surface := c.Page × Fin (per c)

/-- Scratch rows. -/
@[oom_inline] abbrev Hidden := c.Page × Fin (privatePer c)

/-- Combined rows in page. -/
@[oom_inline] abbrev Band := Fin (per c + privatePer c)

lemma per_mul : per c * (c.H / c.q) = c.extFill :=
  Nat.div_mul_cancel (Nat.dvd_sub (by oom) (by oom))

lemma privatePer_mul : privatePer c * (c.H / c.q) = c.innerFill := by oom

/-- Split exterior page address. -/
def surface : Fin c.extFill ≃ Fin (per c) × c.Slice :=
  (finCongr (per_mul c).symm).trans finProdFinEquiv.symm

/-- Split scratch page address. -/
def hidden : Fin c.innerFill ≃ Fin (privatePer c) × c.Slice :=
  (finCongr (privatePer_mul c).symm).trans finProdFinEquiv.symm

/-- Exterior layout. -/
def ports : c.Outer ≃ Surface c × c.Slice :=
  ((Equiv.refl _).prodCongr (surface c)).trans (Equiv.prodAssoc ..).symm

/-- Scratch layout. -/
def sockets : c.Inner ≃ Hidden c × c.Slice :=
  ((Equiv.refl _).prodCongr (hidden c)).trans (Equiv.prodAssoc ..).symm

/-- Exterior pin embedding. -/
def plaza := (ports c).toEmbedding

variable {c}

/-- Reinterpret rows as chunks. -/
def chunks {I R : Type} (e : I ≃ R × c.Slice) (u : c.Unlane) :
    (c.Lane → R → Bool) ≃ (I → Bits c.q) where
  toFun y i j := y (u.symm ((e i).2, j)) (e i).1
  invFun x l r := x (e.symm (r, (u l).1)) (u l).2
  left_inv y := by funext; simp
  right_inv x := by funext; simp

/-- Scratch packing. -/
def scratch (u : c.Unlane) : (c.Lane → Hidden c → Bool) ≃ c.Scratch :=
  chunks (sockets c) u

/-- Exterior packing. -/
def face (u : c.Unlane) : (c.Lane → Surface c → Bool) ≃ c.Exterior :=
  chunks (ports c) u

lemma pick_face (u : c.Unlane) (x : c.Exterior) (r : Surface c) (l : c.Lane) :
    pick (plaza c) u x r l = (face u).symm x l r := by
  let i := (ports c).symm (r, (u l).1)
  have hi : plaza c i = (r, (u l).1) := (ports c).apply_symm_apply _
  unfold pick
  rw [← hi, (plaza c).injective.extend_apply]; rfl

/-- Exterior and scratch together, for reading payloads by address. -/
def archive (u : c.Unlane) (x : c.Exterior) (y : c.Lane → Hidden c → Bool)
    (l : c.Lane) (p : c.Page) : Band c → Bool :=
  Fin.append (fun r => (face u).symm x l (p, r)) (fun r => y l (p, r))

/-- Split page address into row and slice. -/
def segment (a : c.Addr) : Band c × c.Slice :=
  if h : a.val < c.extFill then
    let z := surface c ⟨a.val, h⟩
    (Fin.castAdd _ z.1, z.2)
  else
    let z := hidden c ⟨a.val - c.extFill, by omega⟩
    (Fin.natAdd _ z.1, z.2)

lemma fetch_archive (u : c.Unlane) (x : c.Exterior) (y : c.Lane → Hidden c → Bool)
    (p : c.Page) (a : c.Addr) (i : Fin c.q) :
    fetch x (scratch u y) p a i =
      archive u x y (u.symm ((segment a).2, i)) p (segment a).1 := by
  induction a using Fin.addCases with
  | left j =>
    simp [segment, archive, fetch]
    exact (congrFun (congrFun ((face u).apply_symm_apply x) (p, j)) i).symm
  | right j =>
    simp [segment, archive, fetch]
    rfl

@[wire_rule] lemma segment_cost : Gates (@segment c) c.s := by
  have S : Gates (surface c) (c.s / 64) := by
    change Gates (fun i : Fin c.extFill =>
      ((⟨i.val / (c.H / c.q), (surface c i).1.isLt⟩ : Fin (per c)),
       (⟨i.val % (c.H / c.q), (surface c i).2.isLt⟩ : c.Slice))) _
    wire; oom
  have H : Gates (hidden c) (c.s / 64) := by
    change Gates (fun i : Fin c.innerFill =>
      ((⟨i.val / (c.H / c.q), (hidden c i).1.isLt⟩ : Fin (privatePer c)),
       (⟨i.val % (c.H / c.q), (hidden c i).2.isLt⟩ : c.Slice))) _
    wire; oom
  wire [segment, S, H]
  oom

variable {G : Type}

/-- Exterior surface on this lane. -/
def front (u : c.Unlane) (s : View c G) := (face u).symm s.1.1 s.2

@[wire_rule] lemma front_free : ∀ u : c.Unlane, Cost (start u (plaza c) G) (front u) 0 :=
  fun _ => (outside_free ..).congr (fun _ => funext fun _ => pick_face ..)

/-- Scratch packed from SIMD data. -/
def back (u : c.Unlane) (y : View c G → Hidden c → Bool) (t : Scene c G) : c.Scratch :=
  scratch u (fun l => y (t, l))

/-- Turn tick fields into worker inputs. -/
def hydrate (x : c.Exterior) (z : c.Scratch) (w : Batch c → Fields c) :
    Batch c → c.Input :=
  fun i => ((w i).1, fun j => fetch x z j.1 ((w i).2 j))

/-- Request indices on one page (bit within one of T chunks on each of Batch ticks). -/
@[oom_inline] abbrev Request (c : Scale) := Batch c × Fin c.T × Fin c.q

/-- Dictionary converting page requests to (row, column). -/
def ticket (u : c.Unlane) (p : c.Page) (w : Batch c → Fields c) :
    Request c → Band c × Col c :=
  let z (i : Request c) := segment ((w i.1).2 (p, i.2.1))
  let toLane := batch (fun a => laneCode c (u.symm a))
    (fun i => ((z i).2, i.2.2))
  fun i => ((z i).1, toLane i)

@[wire_rule] lemma ticket_cost (u : c.Unlane) (p : c.Page) :
    Gates (ticket u p) (per c * c.s ^ 4) := by
  wire [ticket]; oom

@[wire_rule] lemma hydrate_cost {D : Deck (View c G)} [Slides D] (u : c.Unlane)
    {y : View c G → Hidden c → Bool} {w : View c G → Batch c → Fields c}
    {k m n : ℕ}
    (hx : Cost D (front u) k) (hy : Cost D y m) (hw : Cost D w n) :
    Cost D (fun s => hydrate s.1.1 (back u y s.1) (w s))
      (k + (m + (n + c.E / c.H * c.s ^ 8))) := by
  apply hx.bind
  apply (hy.weaken _).bind
  apply ((hw.weaken _).weaken _).bind
  refine Cost.congr (x := fun s =>
    let b := fun p => gather
      (fun t => Fin.append (fun r => front u t (p, r)) (fun r => y t (p, r))) s
      (ticket u p (w s))
    fun i => ((w s i).1, fun j l => b j.1 (i, j.2, l))) ?_ ?_
  · wire; oom
  · intro s
    funext i
    apply Prod.ext
    · rfl
    funext j l
    simp only [hydrate, back, gather, ticket, batch, Function.comp_apply,
      Equiv.symm_apply_apply, fetch_archive]
    rfl

end OAI.NumberTheory.HeckeWeil.Flats.Diag
