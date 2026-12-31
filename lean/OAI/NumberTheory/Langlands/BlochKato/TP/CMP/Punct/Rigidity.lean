module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Ribbon
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Square.Active
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Width
import Mathlib.Basic.ENNReal.Operations

/-!
# No first active edge: the rigidity contradiction

Induct on slot depth in increments `v`. At a first failure of
stillness at depth r (on edge i,j), use transverse edge k,l.
Select a nonzero pocket of active reps for i,j, invariant under
transverse operations. The two-input test embeds two copies of
a `5v` gate pocket into the transverse slot of thickness `r+6v`
over the pocket, and lands in the kernel going down to `r-v`.
Hence 7v of width holds 10v, impossible by finite positive weight.

Cf. Synthetic II (around lines 11798); this avoids character
eigenspaces, and uses two transverse axes.
-/


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Square

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {C : Cap D} (S : Square C)
  {i j k l : ι} {r t u w : ℝ} {x y : X}

/-- Pocket supporting the width argument. -/
private structure Pocket (r : ℝ) (i j k l : ι) (p : Submodule E.R X) : Prop where
  ij : S.Edge i j
  kl : S.Edge k l
  ki : k ≠ i
  kj : k ≠ j
  li : l ≠ i
  lj : l ≠ j
  ne : p ≠ ⊥
  active : p ≤ S.active i j r
  chart : C.Chart p k l
  test {x y : X} : x ∈ p → y ∈ p → S.testMap k l (x,y) ∈ p
  fin (r : ℝ) : C.width p k l r < ⊤
  narrow (a : ℝ) : ∃ b, p ⊓ D.part (gate k a S.h) ≤ D.part (gate l b S.v)

private theorem exists_pocket (e : S.Edge i j) (f : S.Edge k l)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (hne : S.active i j r ≠ ⊥) : ∃ p, S.Pocket r i j k l p := by
  let G := S.active i j r
  have base {x} (hx : x ∈ G) : D.On x (C.band S.h) :=
    (S.here (S.active_le e hx)).left
  -- Nonzero witness cut narrow in k,l, so subtotal-rest is narrow already.
  obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨a,ha⟩ := (D.boxed_axis (base hx).right k).exists_slice (cont_axis k) S.pos hn
  have hx' := S.active_slice f.src ki kj a S.h hx
  obtain ⟨b,hb⟩ := (D.boxed_axis (base hx').right l).exists_slice (cont_axis l) S.pos ha
  let y := D.slice (axis l) b S.h (D.slice (axis k) a S.h x)
  have hy : y ∈ G := S.active_slice f.dst li lj b S.h hx'
  let c := C.b - a - b - 3*S.h
  have hyc : D.On y (window (rest k l) c (3*S.h)) := by
    have hk : D.On y (gate k a S.h) := (D.on_slice ..).slice ..
    have hl : D.On y (gate l b S.h) := D.on_slice ..
    refine ((hk.inter hl).inter (base hy)).mono ?_
    simp only [Set.subset_def, Cap.band, gate, window, strip, c, Set.mem_inter_iff,
      mem_high, mem_low, axis_apply]
    intro p hp
    constructor <;> linarith [total_pair f.ne p]
  obtain ⟨s,hs⟩ := D.cover y
  let A := aside Finset.univ k l
  let lower := {p : ι → ℝ | ∀ m ∈ A, s m ≤ p m}
  let region := window (rest k l) c (3*S.h) ∩ lower
  let p := G ⊓ D.part region
  have pne : p ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨y, ⟨hy, (hyc.inter (hs.mono (t := lower) (fun _ hp m _ => hp m))).mem⟩, hb⟩
  have hp : p ≤ S.H := inf_le_left.trans (S.active_le e)
  have chartBoth {k' l' : ι} (e' : S.Edge k' l')
      (k'i : k' ≠ i) (k'j : k' ≠ j) (l'i : l' ≠ i) (hk : k' ∉ A) (hl : l' ∉ A) :
      C.Chart p k' l' := by
    refine ⟨e'.ne, (fun _ h => (S.below (hp h)).mem), fun t u => ?_,
      fun a w => (S.active_slice e'.src k'i k'j a w).inf
        (fun _ h => ((D.mem_part.mp h).slice ..).mem)⟩
    have hc (m) (hm : m ∈ A) :=
      C.watch_R (r := t) (a := u) (ne_of_mem_of_not_mem hm hk) (ne_of_mem_of_not_mem hm hl)
    have hr := D.covered.sum hc
    have hlow : D.Honors (C.R k' l' t u) lower :=
      D.honors_fin_all (fun m hm => (hc m hm).hi _)
    exact (S.active_R e e' k'i k'j l'i ..).inf
      (((hr.interval _ _).inter hlow).keeps.stable)
  have km : k ∉ A := by simp [A]
  have lm : l ∉ A := by simp [A]
  have ck := chartBoth f ki kj li km lm
  have cl := chartBoth f.symm li lj ki lm km
  -- Bound l given a k gate.
  let next (u w : ℝ) := C.b - c - 4*S.h - (u+w)
  have bound {z : X} {u w} (hz : z ∈ p) (hk : D.On z (gate k u w)) :
      D.On z (gate l (next u w) (w + 4*S.h)) := by
    refine ((hk.inter (base hz.1)).inter (D.mem_part.mp hz.2).left).mono ?_
    simp only [Set.subset_def, Cap.band, gate, window, strip, next, Set.mem_inter_iff,
      mem_high, mem_low, axis_apply]
    intro v hv
    constructor <;> linarith [total_pair f.ne v]
  refine ⟨p, e,f,ki,kj,li,lj,pne,inf_le_left,ck,?_,?_,?_⟩
  · intro x y hx hy
    exact p.add_mem
      (p.sub_mem (S.stable_via f hp ck.slice ck.rewrite hx) hx)
      (p.sub_mem (S.stable_via f.symm hp cl.slice cl.rewrite hy) hy)
  · intro w
    classical
    rw [← ck.gate_wt 0]
    let t (m) := if m = k then (0 : ℝ) else if m = l then next 0 w else s m
    apply D.wt_finite (s := t) (b := C.b)
    intro z hz
    rw [D.part_inter]
    refine ⟨?_, ck.below hz.1⟩
    have hk := D.mem_part.mp hz.2
    have hl := bound hz.1 hk
    have ha := (D.mem_part.mp hz.1.2).right
    refine D.mem_part.mpr ?_
    refine ((hk.left.inter hl.left).inter ha).mono (fun v hv m => ?_)
    dsimp [t]
    split
    · rename_i h; rw [h]; exact hv.1.1
    split
    · rename_i _ h; rw [h]; exact hv.1.2
    rename_i h h'
    exact hv.2 m (by simp [A,h,h'])
  · intro u
    exact ⟨next u S.h, fun _ hz => ((bound hz.1 (D.mem_part.mp hz.2)).widen
      (by linarith [S.small,S.pos])).mem⟩

namespace Pocket

variable {S} {p : Submodule E.R X} {n : ℕ}

private theorem in_H (P : S.Pocket r i j k l p) : p ≤ S.H :=
  P.active.trans (S.active_le P.ij)

private theorem detect (P : S.Pocket r i j k l p) (step : Step D n)
    (ret : S.Returns n r) (hr : 0 ≤ r)
    (hx : x ∈ p) (hy : y ∈ p)
    (hg : D.On x (gate k u (5*S.v))) (hg' : D.On y (gate k u (5*S.v)))
    (h : S.Null k l (r + 6*S.v) x y) :
    x = 0 ∧ y = 0 := by
  have hv := S.vpos
  have ei : S.Edge i l := ⟨P.ij.src,P.kl.dst,P.li.symm⟩
  have ej : S.Edge j l := ⟨P.ij.dst,P.kl.dst,P.lj.symm⟩
  -- Use each endpoint.
  have via {m} (e : S.Edge m l) (km : k ≠ m) : S.Null m l (r+S.v) x y :=
    h.via P.kl e km (P.in_H hx) (P.in_H hy) hg hg'
      (by linarith) le_rfl (by linarith) (by linarith)
  -- Now slice k, then use the other endpoint.
  have z (a) : D.slice (axis k) a S.h x = 0 ∧ D.slice (axis k) a S.h y = 0 := by
    obtain ⟨b,hb⟩ := P.narrow a
    have hx' := P.chart.slice a S.h hx
    have hy' := P.chart.slice a S.h hy
    have lx := D.mem_part.mp (hb ⟨hx',(D.on_slice ..).mem⟩)
    have ly := D.mem_part.mp (hb ⟨hy',(D.on_slice ..).mem⟩)
    apply ret.detect step P.ij (P.active hx') (P.active hy')
    · have hxv := (via ei P.ki).slice P.kl.src P.ki P.kl.ne a S.h
      exact (hxv.symm.via ei.symm P.ij.symm P.lj (P.in_H hy') (P.in_H hx')
        ly lx hv.le (by linarith) hr (by linarith)).symm
    · have hxv := (via ej P.kj).slice P.kl.src P.kj P.kl.ne a S.h
      exact (hxv.symm.via ej.symm P.ij P.li (P.in_H hy') (P.in_H hx')
        ly lx hv.le (by linarith) hr (by linarith)).symm
  constructor
  · by_contra hn
    obtain ⟨a,ha⟩ := hg.boxed.exists_slice (cont_axis k) S.pos hn
    exact ha (z a).1
  · by_contra hn
    obtain ⟨a,ha⟩ := hg'.boxed.exists_slice (cont_axis k) S.pos hn
    exact ha (z a).2

private theorem impossible (P : S.Pocket r i j k l p) (step : Step D n)
    (ret : S.Returns n r) (hr : S.v ≤ r) (still : S.Still (r-S.v)) :
    False := by
  have hv := S.vpos
  let thick := C.K k l (r+6*S.v)
  let thin := C.K k l (r-S.v)
  have inj : C.width p k l (10*S.v) ≤ mass (p ⊓ thin) thick := by
    -- Two copies of a 5v gate inject into the larger slot where
    -- restriction to the smaller one is zero.
    have hw : 0 ≤ 5*S.v := by linarith
    rw [show 10*S.v = 5*S.v + 5*S.v by ring, ← P.chart.add hw hw,
      ← P.chart.gate_wt 0, ← wt_prod]
    apply wt_le_mass (S.testMap k l)
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact ⟨P.test hx.1 hy.1, still.null P.kl (P.in_H hx.1) (P.in_H hy.1)⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩ h
      obtain ⟨rfl,rfl⟩ := P.detect step ret (hv.le.trans hr) hx.1 hy.1
        (D.mem_part.mp hx.2) (D.mem_part.mp hy.2) h
      rfl
  have hw : C.width p k l (7*S.v) = mass (p ⊓ thin) thick := by
    apply (ENNReal.add_right_inj (P.fin (r-S.v)).ne).mp
    rw [P.chart.add (by linarith) (by linarith),
      show r-S.v+7*S.v = r+6*S.v by ring]
    exact (mass_add p (show thick ≤ thin from C.anti (by linarith))).symm
  rw [← hw] at inj
  exact (P.chart.lt P.ne (by linarith) (by linarith) (P.fin _)).not_ge inj

end Pocket

end Square

public theorem fresh_two {ι : Type} [Fintype ι] (h : 6 ≤ Fintype.card ι)
    (a b i j : ι) :
    ∃ k l, k ≠ l ∧ (k ≠ a ∧ k ≠ b) ∧ (l ≠ a ∧ l ≠ b) ∧
      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
  classical
  have hb : ({a,b,i,j} : Finset ι).card ≤ 4 := by
    have h₁ := Finset.card_insert_le a {b,i,j}
    have h₂ := Finset.card_insert_le b {i,j}
    have h₃ := Finset.card_insert_le i {j}
    rw [Finset.card_singleton] at h₃
    omega
  have hc : 1 < (({a,b,i,j} : Finset ι)ᶜ).card := by rw [Finset.card_compl]; omega
  obtain ⟨k,hk,l,hl,hne⟩ := Finset.one_lt_card.mp hc
  simp at hk hl
  exact ⟨k,l,hne,⟨hk.1,hk.2.1⟩,⟨hl.1,hl.2.1⟩,hk.2.2.1,hk.2.2.2,hl.2.2⟩

namespace Square

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {C : Cap D} (S : Square C) {n : ℕ}

/-- There can be no first failure of stillness up to scaled thickness. -/
public theorem rigid_step (step : Step D n) (hn : n * S.h ≤ S.v) :
    S.Still (10*(n*S.v)) := by
  have ret := S.returns_step step hn
  have hv := S.vpos
  suffices ∀ m : ℕ, m*S.v ≤ 10*(n*S.v) → S.Still (m*S.v) by
    rw [show 10*(n*S.v) = ((10*n:ℕ):ℝ)*S.v by push_cast; ring]
    apply this
    push_cast
    exact le_of_eq (by ring)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using S.still.mono (show 0 ≤ 10*S.v by linarith)
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    intro hm
    apply S.still_of_zero
    intro i j e
    by_contra hne
    obtain ⟨k,l,hne',fk,fl,ki,kj,li,lj⟩ := fresh_two step.many S.α S.ζ i j
    obtain ⟨_,hp⟩ := S.exists_pocket e ⟨fk,fl,hne'⟩ ki kj li lj hne
    have hr : S.v ≤ m*S.v + S.v := le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) hv.le)
    exact hp.impossible step (ret.mono hm) hr (by rw [add_sub_cancel_right]; exact ih (by linarith))

/-- The only partnerships at moderate displacement are literal equality. -/
public theorem coincide (step : Step D n) (hn : n * S.h ≤ S.v)
    (hs : |S.s| ≤ 10*(n*S.v)/4)
    {x y} (hx : D.On x (S.cell S.a S.b))
    (hy : D.On y (S.cell (S.a+S.s) (S.b + -S.s)))
    (he : x ≡ y [SMOD C.K S.α S.ζ (20*S.v)]) :
    x = y := by
  have hh := S.hle
  have hv := S.vpos
  obtain ⟨T⟩ := step.stretch S.ne
  obtain ⟨i,j,ne,fi,fj,_⟩ := fresh_two step.many S.α S.ζ S.α S.ζ
  by_cases hz : x = 0
  · subst x
    exact C.unique (D.on_zero _) (hy.right.left.widen (by linarith)) hx.left.right hy.left.right he
  have hr : 10*S.v ≤ 10*(n*S.v) := by
    linarith [mul_le_mul_of_nonneg_right T.large hv.le]
  obtain ⟨hl,hu⟩ := abs_le.mp ((S.rigid_step step hn).bound hr hs ⟨fi,fj,ne⟩
    (S.mem_H hx hy he) hz)
  refine C.unique (a := S.a - 2*S.v) (hx.right.left.expand ?_ ?_)
    (hy.right.left.expand ?_ ?_) hx.left.right hy.left.right he <;> linarith

end Square
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
