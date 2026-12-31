module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Valley

/-!
# Finite jet convergence by fresh lifting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section Topology Filter
open scoped ENNReal

variable {D : DivSys} {F : Fam D} {L U : F}

structure Fragment (L U : F) : Prop where
  le : L ≤ U
  floor (d) : F.cut d L = L
  finite (w) : F.ell w U L < ∞

namespace Fragment

def cost (U Y : F) (w : Width) := (F.ell w U Y).toReal

variable (v : Fragment L U)
include v

lemma low (d) : L ≤ F.cut d U := (v.floor d) ▸ (F.cut d).monotone v.le

lemma stripe {p} (hp : 0 ≤ p) (w) :
    cost U (F.cut p U) w = cost U L w - cost U L (w - D.deg p) := by
  have h := (F.ell w).add (F.cut_le hp U) (v.low p)
  have k := F.ell_cut w p U L
  rw [v.floor] at k
  rw [k] at h
  have fin := ENNReal.add_ne_top.mp (h.symm ▸ (v.finite w).ne)
  unfold cost
  rw [← h, ENNReal.toReal_add fin.1 fin.2]
  ring

lemma rectangle {p q} (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (kos : F.cut q U ⊓ F.cut p U = F.cut q (F.cut p U)) (w) :
    cost U (F.cut p U ⊔ F.cut q U) w =
      cost U (F.cut p U) w - cost U (F.cut p U) (w-D.deg q) := by
  have h := (F.ell w).split' (F.cut_le hq U) (F.cut p U)
  rw [← (F.ell w).inf (F.cut q U), kos, F.ell_cut,sup_comm] at h
  have fin := ((F.ell w).anti_right (v.low p)).trans_lt (v.finite w)
  rw [h] at fin
  obtain ⟨k,l⟩ := ENNReal.add_ne_top.mp fin.ne
  unfold cost
  rw [h, ENNReal.toReal_add k l]
  ring

lemma lift {p q} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (kos : F.cut q U ⊓ F.cut p U = F.cut q (F.cut p U)) (w)
    {Y} (hy : F.cut p U ≤ Y) :
    cost U Y w - cost U Y (w-D.deg q) ≤
      cost U (F.cut p U) w - cost U (F.cut p U) (w-D.deg q) := by
  rw [← v.rectangle hp hq kos,sub_le_iff_le_add]
  let g := F.ell w
  have e : g U Y ≤ g U (F.cut p U ⊔ F.cut q U) + F.ell (w-D.deg q) U Y := by
    apply (g.triangle _ (F.cut p U ⊔ F.cut q U) _).trans
    rw [sup_comm,g.trim_sup _ hy, ← F.ell_cut]
    gcongr
    exact g.anti_right (F.cut_le hq Y)
  have k := (g.anti_right ((v.low p).trans (le_sup_left (b := F.cut q U)))).trans_lt (v.finite w)
  have l := ((F.ell (w-D.deg q)).anti_right ((v.low p).trans hy)).trans_lt (v.finite _)
  unfold cost
  rw [← ENNReal.toReal_add k.ne l.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨k.ne,l.ne⟩) e

/-- Width limit on arbitrary subobjects in a rectangle. -/
theorem stable {J} (h : Hooks (cost U L) J)
    {Y} (fresh : ∀ i : Bool, ∃ (p : D.pr) (A : ℝ), 0 ≤ p ∧ 0 ≤ A ∧ D.deg p = wp i A 0 ∧ F.cut p U ≤ Y ∧
      ∀ s : ℝ, 0 ≤ s → ∃ q : D.pr, 0 ≤ q ∧ D.deg q = wp i s 0 ∧
        F.cut q U ⊓ F.cut p U = F.cut q (F.cut p U)) :
    Coherent (cost U Y) := by
  choose p A pp ap deg sub fresh using fresh
  apply h.coherent _ (fun _ => ENNReal.toReal_nonneg) A ap
  intro i a b c ab
  obtain ⟨q,qp,qd,kos⟩ := fresh i _ (sub_nonneg.mpr ab)
  have z := v.lift (pp i) qp kos (wp i b c) (sub i)
  rw [qd,show wp i b c - wp i (b-a) 0 = wp i a c from by
      ext j; cases i <;> cases j <;> simp [wp],v.stripe (pp i), v.stripe (pp i), deg] at z
  exact z

end Fragment

/-- Gap compatible with all successful width limits. -/
structure MeanGap (g : Gap F) : Prop where
  invariant (p x y) : g (F.cut p x) (F.cut p y) = g x y
  limit {x y} {l : ℝ≥0∞}
      (h : ∀ v, Tendsto (fun t => F.ell (diag t + v) x y) atTop (𝓝 l)) :
      g x y = l

namespace MeanGap
variable {g : Gap F} (m : MeanGap g)
include m

lemma read {x y : F} {l} (finite : ∀ w, F.ell w x y < ∞)
    (lim : ∀ u, Tendsto (fun t => Fragment.cost x y (diag t + u)) atTop (𝓝 l)) :
    g x y = ENNReal.ofReal l :=
  m.limit fun u => (ENNReal.tendsto_ofReal (lim u)).congr
    (fun _ => ENNReal.ofReal_toReal (finite _).ne)

private lemma both {x y : F} (finite : ∀ w, F.ell w x y < ∞)
    (h : Coherent (Fragment.cost x y)) :
    g x y < ∞ ∧ ∀ u, Tendsto (fun t => F.ell (diag t + u) x y) atTop (𝓝 (g x y)) := by
  obtain ⟨l,j⟩ := h
  rw [m.read finite j]
  exact ⟨ENNReal.ofReal_lt_top,fun u => (ENNReal.tendsto_ofReal (j u)).congr
    (fun _ => ENNReal.ofReal_toReal (finite _).ne)⟩

lemma stable {S} (fin : ∀ w, F.ell w U S < ∞)
    (h : ∀ z, S ≤ z → Coherent (Fragment.cost U z))
    {x y} (xu : x ≤ U) (ys : S ≤ y) (v) :
    Tendsto (fun t => F.ell (diag t + v) x y) atTop (𝓝 (g x y)) := by
  have f {z} (k : S ≤ z) w := ((F.ell w).anti_right k).trans_lt (fin w)
  have a := m.both (f ys) (h _ ys)
  have k : S ≤ x ⊔ y := ys.trans le_sup_right
  have b := m.both (f k) (h _ k)
  have t := ENNReal.Tendsto.sub (a.2 v) (b.2 v) (.inl a.1.ne)
  have e (g : Gap F) (n : g U (x ⊔ y) < ∞) :
      g U y - g U (x ⊔ y) = g x y := by
    rw [g.split' xu, ENNReal.add_sub_cancel_left n.ne]
  rw [e _ b.1] at t
  exact t.congr fun _ => e _ (f k _)

end MeanGap

end OAI.NumberTheory.Langlands.BlochKato.Sheets
