module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Add

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Slide: shearing one centered pad with full stock
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

open Oscillator OC Literal

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type} {c : LocalScene p N}
  {K : Kit c.s p N L}

namespace Pad

@[expose] def slide (o : Var) (Z : Signal p L) (a : Offer s p N L) : Offer s p N L :=
  { a with val := fun l i ↦ shearPoly o (Z l) (a.val l i) }

@[expose] def shove (o : Var) (Z : Signal p L) (Y : Signal p L) : Signal p L :=
  fun l ↦ shearPoly o (Z l) (Y l)

variable {o : Var} {Z : Signal p L}

private theorem shove_full {x : Book N} {Y} {d} :
    slide o Z '' full c.frame x Y d = full c.frame x (shove o Z Y) d := by
  rw [full, ← Set.range_comp, full]
  congr 1
  simp only [Function.comp_def, Offer.step, slide, power, map_pow]
  rfl

private theorem shear_roll (w) (T : Stamp s p N L) :
    shearStamp o Z (roll w T) = roll (w.map (slide o Z)) (shearStamp o Z T) := by
  induction w generalizing T with
  | nil => rfl
  | cons a w ih =>
    rw [roll, ih, List.map_cons, roll]
    apply congrArg
    refine congrArg₂ (Stamp.mk _) ?_ rfl
    funext l t i
    rw [show (a.token.pair T).val l t i = a.token.val l t.1 i * T.val l t.2 i from rfl, map_mul]
    apply congrArg (· * _)
    cases t with
    | mk b u =>
      cases b
      · exact map_one _
      · rfl

theorem shear_fixed {F : Poly p Var} (h : Uses F K.osc.dom) (ho : o ∉ K.osc.dom) (z) :
    shearPoly o z F = F := by
  apply h.fixed
  intro x hx
  simp [shearPoly, ne_of_mem_of_not_mem hx ho]

variable {T : Stamp c.s p N L} {r : Port} {b : ℝ}

private theorem shear_stamp (hk : K.Good) (ho : o ∉ K.osc.dom) (ht : T.Legal K.osc) :
    shearStamp o Z T = T := by
  refine congrArg₂ (Stamp.mk T.tag) ?_ ?_
  · funext l u i
    exact shear_fixed ((ht.2 l u).dom hk.toValid i) ho _
  · refine congrArg (Rack.mk _) (funext fun j => ?_)
    refine congrArg (fun v => ({ T.rack.cell j with val := v } : Panel _ p L)) ?_
    funext l i y x
    exact shear_fixed (((ht.1 j).here l i y x).dom hk.toValid) ho _

variable (c K) in
structure Mounted (r : Port) (b : ℝ) (Z : Signal p L) : Prop where
  ready : K.Ready r Z
  live_row : K.Live r.row Z
  live_power : K.Live r.power Z
  row : K.Full c.frame (0,r.row) Z r.bRow
  power : K.Full c.frame (0,r.power) Z r.bPower
  center : K.Full c.frame (0,r.cut) Z b

theorem Mounted.extend (h : Mounted c K r b Z) {K' : Kit c.s p N L}
    (hs : K.Sub K') (hk : K.Good) (hk' : K'.Good) : Mounted c K' r b Z :=
  ⟨h.ready.extend hs hk hk', h.live_row.extend hs hk hk', h.live_power.extend hs hk hk',
   fun _ ha ↦ hs.stock (h.row ha), fun _ ha ↦ hs.stock (h.power ha),
   fun _ ha ↦ hs.stock (h.center ha)⟩

theorem insert_live (ho : o ∉ K.osc.dom) (hg : (K.insert o r Z).Good) :
    (K.insert o r Z).Live r.cut (fun _ ↦ .X o) := by
  have hm : o ∈ (K.insert o r Z).osc.dom := by simp [Kit.insert]
  have h := (hg.toGood.live_cut hm).1
  have e : (K.insert o r Z).osc.port o = r := by simp [Kit.insert, Osc.insert, Osc.union, ho]
  rw [e] at h; exact h

section

variable [Finite L] (P : Probe c.D.data L) [Nontrivial N] [GateAPI] [Process] [Helpers]
    {S S' : Set (Offer c.s p N L)}

private theorem slide_total (hk : K.Good) (ho : o ∉ K.osc.dom) (h : Mounted c K r b Z)
    (ht : T.Legal K.osc)
    (e : slide o Z '' S = S')
    (hs : (K.insert o r 0).Legal S) (hs' : (K.insert o r 0).Legal S')
    (hm : (K.insert o r Z).Legal S') :
    total c P ((K.insert o r 0).add S') T = total c P ((K.insert o r 0).add S) T := by
  subst S'
  have g := hk.insert ho (Kit.ready_zero h.ready.port)
  have g' := hk.insert ho h.ready
  have t := Kit.sub_insert.legal_stamp hk g ht
  rw [total_add_eq g hs' t, total_add_eq g hs t, iSup_usesStock_image]
  refine iSup_congr fun w ↦ iSup_congr fun hw ↦ ?_
  have eq : shearStamp o Z (roll w T) = roll (w.map (slide o Z)) T := by
    rw [shear_roll, shear_stamp hk ho ht]
  rw [← eq]
  apply (GateAPI.law c P K).shear hk ho g' h.live_row h.live_power
    (Charge.of_stock hk h.row) (Charge.of_stock hk h.power) (hw.roll_legal hs t)
  · rw [eq]; exact (hw.map _).roll_legal hs' t
  · rw [eq]; exact (hw.map _).roll_legal hm (Kit.sub_insert.legal_stamp hk g' ht)

omit [Process] [Helpers] in
private theorem recenter (hk : K.Good) (ht : T.Legal K.osc) {t} {Y}
    (hy : K.Live t Y) (hz : K.Live t Z) (hs : Supply c P K (0,t) Z b) :
    total c P (K.add (full c.frame (0,t) (Y+Z) b)) T =
      total c P (K.add (full c.frame (0,t) Y b)) T := by
  let f (A : Signal p L) := full (N := N) c.frame (0,t) A b
  have aux {A B} (hA : K.Live t A)
      (h : ∀ {H : Kit c.s p N L}, Supply c P H (0,t) A b → Supply c P H (0,t) Z b →
        H.Live t A → H.Live t Z → Supply c P H (0,t) B b) :
      total c P (K.add (f B)) T ≤ total c P (K.add (f A)) T := by
    have g : (K.add (f A)).Good := hk.add hA.isOpen.legal_full
    have u : Charge c P (K.add (f A)) (f B) 0 := h (Charge.of_stock g Set.subset_union_right)
      (Charge.extend hs Kit.sub_add g) (hA.extend Kit.sub_add hk g) (hz.extend Kit.sub_add hk g)
    have a := u.local_bound ht
    rw [Kit.add_add, EReal.coe_zero, Probe.shift_zero] at a
    exact (total_add_mono Set.subset_union_right).trans a
  refine le_antisymm (aux hy Supply.add) (aux (hy.add hz) ?_)
  intro H a z l l'
  simpa only [add_sub_cancel_right] using a.sub z l l'

private theorem slide_center (hk : K.Good) (ho : o ∉ K.osc.dom) (h : Mounted c K r b Z)
    (ht : T.Legal K.osc)
    (e : slide o Z '' S = S')
    (hs : (K.insert o r 0).Legal S) (hs' : (K.insert o r 0).Legal S')
    (hm : (K.insert o r Z).Legal S') :
    let H := (K.insert o r 0).add (full c.frame (0,r.cut) (fun _ ↦ .X o) b)
    total c P (H.add S') T = total c P (H.add S) T := by
  have g := hk.insert ho (Kit.ready_zero h.ready.port)
  have g' := hk.insert ho h.ready
  have j := g.add hs'
  have sub : K.Sub ((K.insert o r 0).add S') := Kit.sub_insert.trans Kit.sub_add
  have a := h.extend sub hk j
  let Y : Signal p L := fun _ ↦ .X o
  have y : (K.insert o r 0).Live r.cut Y := insert_live ho g
  dsimp only
  rw [Kit.add_add, Set.union_comm, ← Kit.add_add, ← recenter P j (sub.legal_stamp hk j ht)
    (y.extend Kit.sub_add g j) a.ready.isLive (Charge.of_stock j a.center),
    Kit.add_add, Set.union_comm, Kit.add_add]
  apply slide_total P hk ho h ht
  · have eq : shove o Z Y = Y + Z := by funext l; simp [Y, shove, shearPoly]
    rw [Set.image_union, e, shove_full, eq]
  · exact y.isOpen.legal_full.union hs
  · exact (y.add (h.ready.isLive.extend Kit.sub_insert hk g)).isOpen.legal_full.union hs'
  · exact ((insert_live ho g').add (h.ready.isLive.extend Kit.sub_insert hk g')).isOpen.legal_full.union hm

end

variable {J : Type} {A : Pad J} {D : J → Signal p L}

variable (A) in
abbrev coords (j : J) : Signal p L := fun _ ↦ .X (A.name j)

variable (c K A D) in
structure Vehicle : Prop where
  good : A.Good
  cut : ∀ j, (A.port j).cut = A.time
  mounted : ∀ j, Mounted c K (A.port j) (A.center j) (D j)

theorem Vehicle.extend (h : Vehicle c K A D) {K' : Kit c.s p N L}
    (hs : K.Sub K') (hk : K.Good) (hk' : K'.Good) : Vehicle c K' A D :=
  ⟨h.good, h.cut, fun j ↦ (h.mounted j).extend hs hk hk'⟩

theorem Vehicle.live (h : Vehicle c K A D) (j) : K.Live A.time (D j) :=
  h.cut j ▸ (h.mounted j).ready.isLive

variable {B : (J → Signal p L) → Set (Offer c.s p N L)}

variable (c B) in
structure Drifts : Prop where
  legal {H : Kit c.s p N L} {t} (V)
    (hv : ∀ j, H.Live t (V j)) : H.Legal (B V)
  slide (V o Z) : slide o Z '' B V = B (fun j ↦ shove o Z (V j))

section

variable [DecidableEq J]

private def partialCoords (A : Pad J) (D : J → Signal p L) (u : Finset J) (j : J) :
    Signal p L :=
  if j ∈ u then A.coords j + D j else A.coords j

private theorem Drifts.legal_partial (h : Drifts c B) (v : Vehicle c K A D)
    (live : ∀ j, K.Live A.time (A.coords j)) (u) :
    K.Legal (B (partialCoords A D u)) := by
  apply h.legal (t := A.time)
  intro j; rw [partialCoords]
  split
  · exact (live j).add (v.live j)
  · exact live j

variable [Finite J]

private theorem Vehicle.slide (v : Vehicle c K A D) (hf : A.Fresh K) (hk : K.Good)
    {j : J} {u : Finset J} (hj : j ∉ u) :
    (fun i ↦ shove (A.name j) (D j) (partialCoords A D u i)) =
      partialCoords A D (insert j u) := by
  funext i l
  have e := shear_fixed ((v.live i).dom hk.toValid l) (hf.notMem j) (D j l)
  simp only [partialCoords, Finset.mem_insert, shove]
  by_cases h : i = j
  · subst i; simp [hj, shearPoly]
  · simp only [h, false_or]
    split
    · rw [Pi.add_apply, map_add, e]
      simp [shearPoly, h]
    · simp [shearPoly, h]

variable [Finite L] (P : Probe c.D.data L) [Nontrivial N] [GateAPI] [Process] [Helpers]

private theorem Drifts.insert (h : Drifts c B) (v : Vehicle c K A D)
    (hf : A.Fresh K) (hk : K.Good) (ht : T.Legal K.osc)
    {j : J} {u : Finset J} (hj : j ∉ u) :
    total c P ((A.over c K).add (B (partialCoords A D (insert j u)))) T =
      total c P ((A.over c K).add (B (partialCoords A D u))) T := by
  let H := (A.erase j).over c K
  let F z := H.insert (A.name j) (A.port j) z
  have e : A.over c K = (F 0).add (full c.frame (0, (A.port j).cut) (A.coords j) (A.center j)) := by
    rw [over, ← A.kit_split c j, ← Kit.union_assoc, atom_kit, v.cut]; rfl
  have ge : (A.erase j).Good := v.good.sub _
  have fe : (A.erase j).Fresh K := Disjoint.mono_right (A.sub_dom _) hf
  have s : K.Sub H := (A.erase j).sub_over c K
  have g := ge.over hk fe
  have ho : A.name j ∉ H.osc.dom := by simp [H, over, hf.notMem j]
  have v' := v.extend s hk g
  have legal z (gz : (F z).Good) w : (F z).Legal (B (partialCoords A D w)) := by
    refine h.legal_partial (v'.extend Kit.sub_insert g gz) ?_ _
    intro i
    by_cases hi : i = j
    · rw [hi, ← v.cut j]; exact insert_live ho gz
    · exact (ge.live_over hk fe ⟨i,hi⟩ (ge.active _)).extend Kit.sub_insert g gz
  have m := v'.mounted j
  have g₀ := g.insert ho (Kit.ready_zero m.ready.port)
  rw [e]
  exact slide_center P g ho m (s.legal_stamp hk g ht) (by rw [h.slide, v.slide hf hk hj])
    (legal 0 g₀ _) (legal 0 g₀ _) (legal _ (g.insert ho m.ready) _)

end

variable [Finite J] [Finite L] (P : Probe c.D.data L) [Nontrivial N] [GateAPI] [Process] [Helpers]

/-- Shear a pad by a mounted translation, including the full center stocks. -/
theorem Drifts.total (h : Drifts c B) (v : Vehicle c K A D)
    (hf : A.Fresh K) (hk : K.Good) (ht : T.Legal K.osc) :
    total c P ((A.over c K).add (B (A.coords + D))) T =
      total c P ((A.over c K).add (B A.coords)) T := by
  classical
  let := Fintype.ofFinite J
  have a : partialCoords A D Finset.univ = A.coords + D := by
    funext; simp [partialCoords]
  have b : partialCoords A D ∅ = A.coords := by
    funext; simp [partialCoords]
  rw [← a]
  induction (Finset.univ : Finset J) using Finset.induction with
  | empty => rw [b]
  | insert _ _ hj ih => rw [h.insert P v hf hk ht hj, ih]

end Pad

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
