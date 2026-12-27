module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Platter

/-!
# Rolls

Through-lengths relative to the pivot. The input starts on time;
the output may sag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}

variable [Subsingleton W.α] {i j : W.I} {t : W.T}

namespace Msg

variable (m)

/-- Pivot depth `J`, starts `d` early. -/
abbrev sag (i : W.I) (t : W.T) (d J : Cut ℝ) :=
  m.groove i (t + m.drift i d.val) (J+d)

lemma sag_short (d : Cut ℝ) {J u} (p : u ≤ J) :
    (m.sag i t d J).Up (m.sag i t d u) :=
  m.short (show u.val+d.val ≤ _ from add_le_add_left (α := ℝ) p d.val)

lemma delay (d : Cut ℝ) {u K} (p : u ≤ K) :
    (m.groove i t K).Up (m.sag i t d u) :=
  m.grow d rfl (add_le_add_left (α := ℝ) p d.val)

end Msg

structure Pace (L K J : Cut ℝ) (c : ℝ) : Prop where
  span : L ≤ J
  give : J ≤ K
  cost : c + J.val/2 ≤ K.val

namespace Reel

variable {L K J d : Cut ℝ} {c : ℝ}

/-- Behavior on one lane at one probe, assuming input's domain. -/
structure Rule (p : Pace L K J c) (z : ℤ) (B : b.Lane)
    (f : ((m.groove i t K).node R n).Reads)
    (g : ((m.sag i t d J).node R n).Reads) : Prop where
  dom : B.Dom g
  short (r) : B.ok r →
    (m.sag_short d p.span).see.go (g r) =
    z • (m.delay d (p.span.trans p.give)).see.go (f (r * b.turn))
  depth {u v : Cut ℝ} (hu : u ≤ J) (hv : v ≤ K) :
    c + u.val/2 ≤ v.val →
    (∀ r, B.ok r → (m.short hv).see.go (f r) = 0) →
     ∀ r, B.ok r → (m.sag_short d hu).see.go (g r) = 0

def RollTo (R : Reel W b) (i : W.I) (t : W.T) (p : Pace L K J c) (cut : ℝ) :=
  ∃ (d : Cut ℝ) (z : ℤ), z ≠ 0 ∧
    ∀ x : (m.groove i t K).col R (m.word i 0), Wrote x →
    ∃ y : (m.sag i t d J).col R (m.word i cut), Wrote y ∧ ∀ (n) (B : b.Lane),
      B.Dom (recd (here n x)) → Rule p z B (recd (here n x)) (recd (here n y))

end Reel

namespace Platter

variable (P : Platter m i j) {a j' : ℝ}

lemma end_sag {u} (d : Cut ℝ) (le : time (j'-a) ≤ u) :
    (m.sag i (P.t a) d u).Up (P.arc (a-d.val) j') := by
  have fee := P.fee a (a-d.val)
  rw [sub_sub_cancel] at fee
  rw [sag,arc,fee]
  apply m.short
  change max _ 0 ≤ u.val + d.val
  refine max_le ?_ (add_nonneg u.2 d.2)
  have := (le_max_left (j'-a) 0).trans (show (time (j'-a)).val ≤ u.val from le)
  linarith

variable [Nonempty W.α]

lemma loops (rolls : ∀ L : Cut ℝ, 1 ≤ L.val → ∃ c, 0 ≤ c ∧
    ∀ (K J) (p : Pace L K J c) a, R.RollTo i (P.t a) p 0) :
    (P.tape R).Loops := by
  intro l lh
  let L : Cut ℝ := ⟨l,zero_le_one.trans lh⟩
  obtain ⟨c,c0,g⟩ := rolls L lh
  refine ⟨c,c0,?_⟩
  intro a j k jk jl cost
  let J := time (j-a)
  let K := time (k-a)
  have ej : J.val = j-a := time_eq (by linarith)
  have ek : K.val = k-a := time_eq (by linarith)
  have p : Pace L K J c :=
    ⟨show l ≤ J.val by linarith,time_mono (by linarith),by rw [ej,ek]; exact cost⟩
  obtain ⟨d,z,nz,g⟩ := g K J p a
  let a' := a-d.val
  have h : a' ≤ a := sub_le_self _ d.2
  refine ⟨a',h,z,nz,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rule⟩ := g x hx
  let end_ := P.end_sag (a := a) (j' := j) d le_rfl
  let f := P.log R (end_.go y)
  have fe (r n) : f r n = end_.see.go (recd (here n y) r) :=
    end_.see.recd_go m.hears m.hears _ r
  refine ⟨f,⟨_,end_.write hy,rfl⟩,?_⟩
  have go (B : b.Lane) (dom : B.Dom (P.log R x)) (n) :=
    rule n B (fun r q => congrFun (dom r q) n)
  constructor
  · intro B dom r q
    funext n
    exact (fe r n).trans (by rw [(go B dom n).dom r q,map_zero]; rfl)
  · intro B dom u uj ua ul r q
    funext n
    have e := (go B dom n).short r q
    have le : time (u-a) ≤ L := show max _ 0 ≤ l by exact max_le (by linarith) L.2
    have e := congrArg (P.end_sag d le).see.go e
    rw [map_zsmul,Node.Up.chain,Node.Up.chain] at e
    change (P.shift (le_refl a') uj).see.go (f r n) =
      z • (P.shift h (uj.trans jk)).see.go _
    rw [fe,Node.Up.chain]
    exact e
  · intro B dom u v uj vk ua dv z r q
    funext n
    have d' : c + (time (u-a)).val/2 ≤ (time (v-a)).val := by
      rw [time_eq (sub_nonneg.mpr ua)]
      exact dv.trans (le_max_left ..)
    have e := (go B dom n).depth (time_mono (by linarith)) (time_mono (by linarith)) d'
      (fun r ok => congrFun (z r ok) n) r q
    have e := congrArg (P.end_sag d le_rfl).see.go e
    rw [map_zero,Node.Up.chain] at e
    change (P.shift (le_refl a') uj).see.go (f r n) = 0
    rw [fe,Node.Up.chain]
    exact e


end Platter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
