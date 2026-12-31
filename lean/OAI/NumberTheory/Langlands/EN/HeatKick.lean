module

public import OAI.NumberTheory.Langlands.EN.Direction
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Heating: kick and swap

Core argument of Paper 4 `heat:split`, set up to swap parts
simultaneously with mixed signs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B C M : Lab K} {L : ALab K}
variable {x : State G A} {l u t : ℝ}

lemma Low.ray {f : Map A L.lab} (h : Low L f x l) (ξ : Tits (State G A)) {r : ℝ}
    (hd : ∀ ⦃s : ℝ⦄, 0 ≤ s → Low L f (ξ.ray 0 s) (s * r)) (ht : 0 ≤ t) :
    Low L f (ξ.ray x t) (l + t * r) := by
  let θ := tensDir ξ (thermalDir G L.lab r)
  have : SendsDir (shear L f) θ θ := fun _ hs => by
    rw [tensDir_zero_ray _ _ hs, thermalDir_ray _ _ _ hs, zero_warm]
    exact hd hs
  have := this.ray (x ⊗ₑ anchor _ _ l) t
  rw [h.emit.eq, tensDir_ray, thermalDir_ray _ _ _ ht, warm_anchor] at this
  exact this

lemma High.ray {v : Shift A L} (h : High v x u) (ξ : Tits (State G A)) {r : ℝ}
    (hd : ∀ ⦃s : ℝ⦄, 0 ≤ s → High v (ξ.ray 0 s) (s * r)) (ht : 0 ≤ t) :
    High v (ξ.ray x t) (u + t * r) := by
  let θ := tensDir (thermalDir G L.lab r) ξ
  have : SendsDir v.gate θ θ := fun _ hs => by
    rw [tensDir_zero_ray _ _ hs, thermalDir_ray _ _ _ hs, zero_warm]
    exact hd hs
  have := this.ray (anchor _ _ u ⊗ₑ x) t
  rw [h.eq, tensDir_ray, thermalDir_ray _ _ _ ht, warm_anchor] at this
  exact this

/-- Gates for the swapping argument. On adjoining the fresh register B
at c, g fixes x and h fixes the heated state and direction. -/
structure HeatKick (ξ : Tits (State G A)) (x : State G A) (t : ℝ) (c : State G B)
    (g h : Gate (A.prod B) (A.prod B)) : Prop where
  fix : push g (x ⊗ₑ c) = x ⊗ₑ c
  hot : push h (ξ.ray x t ⊗ₑ c) = ξ.ray x t ⊗ₑ c
  dir ⦃s : ℝ⦄ (hs : 0 ≤ s) : push h (ξ.ray 0 s ⊗ₑ 0) = ξ.ray 0 s ⊗ₑ 0

namespace HeatKick

/-- Gate subtracting f from the fresh register. -/
def outGate (L : ALab K) (f : Map A L.lab) := (shear L f).symm

/-- Gate adding from the fresh register. -/
def inGate (v : Shift A L) := ((Gate.swap ..).trans v.gate).trans (.swap ..)

variable {f : Map A L.lab} {v : Shift A L}


private lemma out_eq (h : Low L f x l) :
    push (outGate L f) (x ⊗ₑ anchor G _ l) = x ⊗ₑ anchor G _ l :=
  calc
    _ = push (outGate L f) (push (shear L f) (x ⊗ₑ anchor G _ l)) := by rw [h.emit.eq]
    _ = _ := push_symm_push ..

private lemma in_eq (h : High v x u) :
    push (inGate v) (x ⊗ₑ anchor G _ u) = x ⊗ₑ anchor G _ u := by
  rw [inGate, push_trans, push_trans, push_swap, h.eq, push_swap]

lemma plus (ξ : Tits (State G A))
    (lo : Low L f x l) (hi : High v x u) (ht : 0 ≤ t) (hw : u - l ≤ t)
    (hd : ∀ ⦃s : ℝ⦄, 0 ≤ s → Low L f (ξ.ray 0 s) s) :
    HeatKick ξ x t (anchor G L.lab (l + t)) (inGate v) (outGate L f) where
  fix := in_eq (hi.mono (by linarith))
  hot := out_eq (by simpa using lo.ray ξ (r := 1) (by simpa using hd) ht)
  dir _ hs := by simpa using out_eq ((hd hs).mono hs)

lemma minus (ξ : Tits (State G A))
    (lo : Low L f x l) (hi : High v x u) (ht : 0 ≤ t) (hw : u - l ≤ t)
    (hd : ∀ ⦃s : ℝ⦄, 0 ≤ s → High v (ξ.ray 0 s) (-s)) :
    HeatKick ξ x t (anchor G L.lab (u - t)) (outGate L f) (inGate v) where
  fix := out_eq (lo.mono (by linarith))
  hot := in_eq (by simpa [sub_eq_add_neg] using hi.ray ξ (r := -1) (by simpa using hd) ht)
  dir _ hs := by simpa using in_eq ((hd hs).mono (neg_nonpos.mpr hs))

/-- Act by a gate on (old,B) and then one on (old,C). -/
def chain (p : Gate (A.prod B) (A.prod B)) (q : Gate (A.prod C) (A.prod C)) :
    Gate (A.prod (B.prod C)) (A.prod (B.prod C)) :=
  (Gate.assoc ..).symm.trans <|
  (p.prod (.refl _)).trans <|
  -- A B C → B (A C)
  ((Gate.swap ..).prod (.refl _)).trans <|
  (Gate.assoc ..).trans <|
  ((Gate.refl _).prod q).trans (.swap12 ..)

lemma chain_fix {p : Gate (A.prod B) (A.prod B)} {q : Gate (A.prod C) (A.prod C)}
    {b : State G B} {c : State G C}
    (hp : push p (x ⊗ₑ b) = x ⊗ₑ b) (hq : push q (x ⊗ₑ c) = x ⊗ₑ c) :
    push (chain p q) (x ⊗ₑ (b ⊗ₑ c)) = x ⊗ₑ (b ⊗ₑ c) := by
  simp only [chain, push_trans, push_assoc_symm, push_prod, push_refl, hp, push_swap,
    push_assoc, hq, push_swap12]


lemma prod {ξ : Tits (State G A)} {g h : Gate (A.prod B) (A.prod B)}
    {g' h' : Gate (A.prod C) (A.prod C)} {b : State G B} {c : State G C}
    (hb : HeatKick ξ x t b g h) (hc : HeatKick ξ x t c g' h') :
    HeatKick ξ x t (b ⊗ₑ c) (chain g g') (chain h h') where
  fix := chain_fix hb.fix hc.fix
  hot := chain_fix hb.hot hc.hot
  dir _ hs := by simpa using chain_fix (hb.dir hs) (hc.dir hs)

private lemma cost {ξ : Tits (State G A)} {g h : Gate (A.prod B) (A.prod B)}
    {c : State G B} (k : HeatKick ξ x t c g h) (ht : 0 ≤ t) :
    let z := ξ.ray x t ⊗ₑ c
    let w := push ((h.trans g).trans h) z
    dist z w ^ 2 ≤ 2 * t * ((tensDir ξ 0).busemann 0 w - ξ.busemann 0 (ξ.ray x t)) := by
  let d := tensDir ξ (0 : Tits (State G B))
  let y := x ⊗ₑ c
  intro z w
  have sh : SendsDir h d d := fun _ hs => by
    rw [tensDir_zero_ray _ _ hs, Tits.zero_ray, k.dir hs]
  have wz : w = push h (push g z) := by unfold w; rw [push_trans, push_trans, k.hot]
  have dy : d.ray y t = z := by rw [tensDir_ray, Tits.zero_ray]
  have h₁ : dist y (push g z) = t * dist d 0 := by
    conv_lhs => lhs; rw [← (show push g y = y from k.fix)]
    rw [dist_push, ← dy, dist_comm, d.dist_ray_base _ ht]

  have h₂ : ξ.busemann 0 (ξ.ray x t) = d.busemann 0 y - t * dist d 0 ^ 2 := by
    rw [← d.busemann_ray' _ _ ht, dy]
    simp [d, z, busemann_tensDir]
  have e := d.dist_ray_sq_le y (push g z) ht
  rw [dy, h₁, ← Tits.busemann_sub _ 0] at e
  rw [wz, h₂, sh.busemann]
  conv_lhs => lhs; lhs; rw [← (show push h z = z from k.hot)]
  rw [dist_push]
  linarith


private lemma turn [Split G] (θ : Tits (State G B))
    (w : Gate ((B.prod M).prod B) ((B.prod M).prod B)) (e : Gate B B)
    (hw : ∀ a m b, w ((a, m), b) = ((b, m), e a))
    (z : State G (B.prod M)) (c : State G B) :
    (split (push w (z ⊗ₑ c))).1 = c ⊗ₑ (split z).2 ∧
    (tensDir (tensDir θ 0) 0).busemann 0 (push w (z ⊗ₑ c)) = θ.busemann 0 c := by
  have ew : w = (Gate.swap ..).trans
      (((Gate.refl _).prod ((Gate.swap ..).trans ((Gate.refl _).prod e))).trans
        (Gate.assoc ..).symm) := Gate.ext fun _ => hw ..
  constructor
  · rw [ew, push_trans, push_swap, push_trans, push_prod, push_refl,
      (splitRetraction_split G).prepend_fst, push_trans, split_push_prod, split_push_swap]
    simp
  · have wd : SendsDir w (tensDir 0 θ) (tensDir (tensDir θ 0) 0) := by
      intro _ hs
      rw [ew, tensDir_zero_ray _ _ hs, tensDir_zero_ray _ _ hs, tensDir_zero_ray _ _ hs]
      simp only [Tits.zero_ray, push_trans, push_swap, push_prod, push_refl, push_zero]
      exact (by simpa using push_assoc_symm _ 0 0)
    rw [wd.busemann, busemann_tensDir, Tits.zero_busemann, zero_add]


/-- Swap: the kick yields a bound on the splitting error in terms
of the residual Busemann deficit. -/
lemma swap [Split G] {ξ : Tits (State G (B.prod M))} {x : State G (B.prod M)}
    {g h : Gate ((B.prod M).prod B) ((B.prod M).prod B)}
    {c : State G B} (k : HeatKick ξ x t c g h) (ht : 0 ≤ t)
    (e : Gate B B) (hw : ∀ a m b, h (g (h ((a, m), b))) = ((b, m), e a))
    (θ : Tits (State G B)) (hξ : ξ = tensDir θ 0) :
    let z := ξ.ray x t
    dist z (c ⊗ₑ (split z).2) ^ 2 ≤
      2 * t * (θ.busemann 0 c - ξ.busemann 0 x + t * dist θ 0 ^ 2) := by
  intro z
  let w := (h.trans g).trans h
  have r := turn θ w e hw z c
  rw [← hξ] at r
  have b := k.cost ht
  change dist (z ⊗ₑ c) (push w _) ^ 2 ≤ _ at b
  have sp : dist ξ 0 ^ 2 = dist θ 0 ^ 2 := by simp [hξ, speed_tensDir]
  rw [r.2, ξ.busemann_ray' _ _ ht, sp, sub_sub_eq_add_sub] at b
  have hp := pow_le_pow_left₀ dist_nonneg
    (dist_split_fst_le (z ⊗ₑ c) (push w (z ⊗ₑ c))) 2
  rw [split_tens, r.1] at hp
  exact hp.trans (b.trans (le_of_eq (by ring)))

end HeatKick

end OAI.NumberTheory.Langlands.EN
