module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Max

/-!
# Projection principle on a complete length lattice

Call a cut "fractional" if we know only its overlaps with honest cuts,
subject to supermodularity and the obvious unit slope bounds. We show
any objective like those used below (e.g. aggregates of interactions with
given scores) has a genuine-cut optimizer. The rounding proof peels
fractional cuts at half height via a supermodular envelope.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter
open scoped Topology

open BSD.SharedCat

variable {L : Type*} [Lattice L] [BoundedOrder L]

def Fractional (b f : L → ℝ) : Prop :=
  f ⊥ = 0 ∧ Monotone f ∧
  (∀ x y, x ≤ y → f y - f x ≤ b y - b x) ∧ IsSuper f

namespace Fractional

variable {b f : L → ℝ}

lemma bot (h : Fractional b f) : f ⊥ = 0 := h.1

lemma mono (h : Fractional b f) : Monotone f := h.2.1

lemma inc (h : Fractional b f) {x y} (hle : x ≤ y) :
    f y - f x ≤ b y - b x := h.2.2.1 x y hle

lemma supm (h : Fractional b f) : IsSuper f := h.2.2.2

lemma le (h : Fractional b f) (hb : IsVol b) (x) : f x ≤ b x := by
  simpa [h.bot, hb.bot] using h.inc (bot_le (a := x))

lemma compact (hb : IsVol b) : IsCompact {f | Fractional b f} := by
  have hc : IsClosed {f | Fractional b f} := by
    simp only [Fractional, IsSuper, Monotone, _root_.Set.ofPred_and, _root_.Set.ofPred_forall]
    have e (x : L) : Continuous (fun f : L → ℝ => f x) := continuous_apply x
    refine (isClosed_eq (e _) continuous_const).inter
      ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le (e x) (e y)).inter
      ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le ((e y).sub (e x)) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((e x).add (e y))
          ((e _).add (e _)))))
  refine (isCompact_Icc (a := (0 : L → ℝ)) (b := b)).of_isClosed_subset hc ?_
  intro f (hf : Fractional b f)
  exact ⟨fun _ => hf.bot.ge.trans (hf.mono bot_le), hf.le hb⟩

lemma joint (hb : IsVol b) (x y u v : L) :
    b (x ⊓ u) + b (y ⊓ v) ≤ b ((x ⊓ y) ⊓ (u ⊓ v)) + b ((x ⊔ y) ⊓ (u ⊔ v)) := by
  rw [←hb.modular]
  exact add_le_add (hb.mono (by rw [inf_inf_inf_comm]))
    (hb.mono (sup_le (inf_le_inf le_sup_left le_sup_left)
      (inf_le_inf le_sup_right le_sup_right)))

lemma overlap_mono (hb : IsVol b) {x y u v : L} (h : x ≤ y) (k : u ≤ v) :
    b (y ⊓ u) - b (x ⊓ u) ≤ b (y ⊓ v) - b (x ⊓ v) := by
  have t := joint hb y x u v
  rw [inf_of_le_right h, sup_of_le_left h, inf_of_le_left k, sup_of_le_right k] at t
  linarith only [t]

lemma exactCut (hb : IsVol b) (u : L) : Fractional b (fun x => b (x ⊓ u)) := by
  refine ⟨by simp [hb.bot], fun _ _ h => hb.mono (inf_le_inf h le_rfl),
    fun x y h => ?_, fun x y => ?_⟩
  · simpa using overlap_mono hb h (le_top (a := u))
  · simpa using joint hb x y u u

private lemma envelope (hb : IsVol b) (w : L → ℝ) (hs : IsSuper w)
    (hn : ∀ x, w x ≤ 0) (e : L) (he : w e = 0)
    (z : L) (hz : ∀ x, w x + b x ≤ w z + b z) :
    ∃ h, Fractional b h ∧ h ⊤ = w z + b z ∧ ∀ x y, w y + b (x ⊓ y) ≤ h x := by
  let h (x) := ⨆ y, w y + b (x ⊓ y)
  have hl (x y) : w y + b (x ⊓ y) ≤ h x := by
    refine le_ciSup (f := fun y => w y + b (x ⊓ y)) ⟨b x, ?_⟩ y
    rintro _ ⟨a, rfl⟩
    exact (add_le_of_nonpos_left (hn _)).trans (hb.mono inf_le_left)
  have ht : h ⊤ = w z + b z := by
    refine le_antisymm (ciSup_le fun y => ?_) ?_
    · simpa using hz y
    · simpa using hl ⊤ z
  refine ⟨h, ⟨?_, fun _ _ h => ?_, fun x y hxy => ?_, fun x y => ?_⟩, ht, hl⟩
  · refine le_antisymm (ciSup_le fun y => ?_) ?_
    · simpa [hb.bot] using hn y
    · simpa [he, hb.bot] using hl ⊥ e
  · exact ciSup_le fun u => (add_le_add le_rfl (hb.mono (inf_le_inf h le_rfl))).trans (hl _ u)
  · apply sub_le_iff_le_add.mpr
    refine ciSup_le fun u => ?_
    linear_combination hl x u + (exactCut hb u).inc hxy
  · rw [←le_sub_iff_add_le]
    refine ciSup_le fun u => ?_
    rw [le_sub_comm]
    refine ciSup_le fun v => ?_
    linear_combination joint hb x y u v + hs u v + hl (x ⊓ y) (u ⊓ v) + hl (x ⊔ y) (u ⊔ v)

private lemma halfMax (hb : IsFull b) (hf : Fractional b f) :
    ∃ z, ∀ x, 2*f x - b x ≤ 2*f z - b z := by
  let := hb.isSize.metricSpace
  let := hb.isSize.lengthLattice
  let : CompleteSpace L := hb.complete
  let : CompleteLattice L := LengthLattice.completeLattice
  have hLip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_one, one_mul]
    have ht := hf.inc (show x ⊓ y ≤ x ⊔ y from inf_le_left.trans le_sup_left)
    exact ⟨(sub_le_sub (hf.mono le_sup_left) (hf.mono inf_le_right)).trans ht,
      (sub_le_sub (hf.mono le_sup_right) (hf.mono inf_le_left)).trans ht⟩
  let d : MaxProblem L :=
    { dom := Set.univ
      deg := fun x => 2*f x - b x
      nonempty := Set.univ_nonempty
      bounded := ⟨b ⊤, fun x _ => by
        linear_combination 2 * hf.le hb.vol x + hb.vol.mono (le_top (a := x))⟩
      closed := by
        intro t
        apply isClosed_univ.inter
        exact isClosed_le continuous_const
          ((continuous_const.mul hLip.continuous).sub continuous_size)
      inf_mem := by simp
      sup_mem := by simp
      supermodular := fun x y _ _ => by
        linear_combination 2 * hf.supm x y + hb.vol.modular x y }
  obtain ⟨z, hz⟩ := d.winners_nonempty
  exact ⟨z, fun x => (d.le_value (x := x) trivial).trans hz.2.ge⟩

private lemma peel (hb : IsFull b) (hf : Fractional b f) :
    ∃ g h z, Fractional b g ∧ Fractional b h ∧
    f+f ≤ g+h ∧ (f+f) ⊤ = (g+h) ⊤ ∧ g ⊤ = 2*f z - b z := by
  obtain ⟨z, hz⟩ := halfMax hb hf
  obtain ⟨g, hg, gt, gl⟩ := envelope hb.vol (fun x => 2*f x - 2*b x)
    (fun x y => by linear_combination 2 * hf.supm x y + 2 * hb.vol.modular x y)
    (fun x => by linear_combination 2 * hf.le hb.vol x)
    ⊥ (by rw [hf.bot, hb.vol.bot]; ring) z
    (fun x => by linear_combination hz x)
  obtain ⟨h, hh, ht, hl⟩ := envelope hb.vol (fun x => 2*f x - b x - (2*f z - b z))
    (fun x y => by linear_combination 2 * hf.supm x y + hb.vol.modular x y)
    (fun x => sub_nonpos.mpr (hz x)) z (sub_self _) ⊤
    (fun x => by linear_combination 2 * hf.mono (le_top (a := x)))
  refine ⟨g, h, z, hg, hh, fun x => ?_, ?_, ?_⟩
  · have hg' := gl x (x ⊓ z)
    have hh' := hl x (x ⊔ z)
    rw [inf_of_le_right inf_le_left] at hg'
    rw [inf_of_le_left le_sup_left] at hh'
    simp only [Pi.add_apply]
    linear_combination hg' + hh' + 2 * hf.supm x z + hb.vol.modular x z
  · simp only [Pi.add_apply, gt, ht]
    ring
  · rw [gt]
    ring

/-- Honest cut optimum among all fractional cuts. -/
lemma optimum (hb : IsFull b) (A : (L → ℝ) → ℝ)
    (cont : Continuous A) (add : ∀ f g, A (f+g) = A f + A g)
    (compare : ∀ f g : L → ℝ, f ≤ g → f ⊥ = g ⊥ → f ⊤ = g ⊤ → A f ≤ A g) :
    ∃ z, ∀ f, Fractional b f → A f ≤ A (fun x => b (x ⊓ z)) := by
  obtain ⟨p, hp, hmax⟩ := (compact hb.vol).exists_isMaxOn
    ⟨(fun x => b (x ⊓ ⊥)), exactCut hb.vol ⊥⟩ cont.continuousOn
  obtain ⟨f, ⟨hf, hf'⟩, hmin⟩ := ((compact hb.vol).inter_right
    (isClosed_le (continuous_const (y := A p)) cont)).exists_isMinOn
    ⟨p, hp, le_refl (A p)⟩ (continuous_apply ⊤).continuousOn
  change Fractional b f at hf
  change A p ≤ A f at hf'
  obtain ⟨g, h, z, hg, hh, hs, ht, gt⟩ := peel hb hf
  have hgp : A p ≤ A g := by
    have hcomp := compare _ _ hs (by simp [hf.bot, hg.bot, hh.bot]) ht
    rw [add, add] at hcomp
    linarith only [hcomp, hf', show A h ≤ A p from hmax hh]
  have hdec : f ⊤ ≤ g ⊤ := hmin ⟨hg, hgp⟩
  have hzt := hf.mono (le_top (a := z))
  have he : f = fun x => b (x ⊓ z) := by
    funext x
    apply le_antisymm
    · linear_combination hf.supm x z + hf.le hb.vol (x ⊓ z) +
        hf.mono (le_top (a := x ⊔ z)) + hdec + gt + hf.le hb.vol z
    · linear_combination hf.inc (show x ⊓ z ≤ z from inf_le_right) +
        hf.mono (show x ⊓ z ≤ x from inf_le_left) + hzt + hdec + gt
  exact ⟨z, fun _ h => by rw [←he]; exact (hmax h).trans hf'⟩

variable {K : Type*} [Lattice K] [BoundedOrder K] {c : K → ℝ}

lemma comp {g : K → ℝ} (hg : Fractional c g) (i : BoundedLatticeHom L K)
    (hi : ∀ x, c (i x) = b x) : Fractional b (fun x => g (i x)) := by
  have hm := OrderHomClass.monotone i
  refine ⟨by simp [hg.bot], hg.mono.comp hm, fun x y h => ?_, fun x y => ?_⟩
  · simpa [hi] using hg.inc (hm h)
  · simpa using hg.supm (i x) (i y)

/-- Conditioning on a starting cut inducing a modular overlap. -/
lemma diff (hc : IsVol c) (i : BoundedLatticeHom L K) (hi : ∀ x, c (i x) = b x)
    {u v : K} (hu : IsMod (fun x => c (i x ⊓ u))) (hle : u ≤ v) :
    Fractional b (fun x => c (i x ⊓ v) - c (i x ⊓ u)) := by
  have hm := OrderHomClass.monotone i
  have hv := (exactCut hc v).comp i hi
  refine ⟨by simp, fun x y h => ?_, fun x y h => ?_, fun x y => ?_⟩
  · linear_combination overlap_mono hc (hm h) hle
  · linear_combination hv.inc h + (exactCut hc u).mono (hm h)
  · linear_combination hv.supm x y + hu x y

end Fractional
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
