module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.PieCut

/-!
# Light: prior-term gap estimate in every finite window

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


section
open Studio.RR
variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A] [Clear E A]
  {W U T M : Submodule E.R A} {I : Type} {K : I → Submodule E.R A}

/-- Bound a gap via a larger ambient window. -/
lemma Peb.via (t : Peb T) (u : Peb U) (w : Peb W)
    (h : U ≤ W) (k : T ≤ W) :
    spanLen T - spanLen (T ⊓ U) ≤ spanLen W - spanLen U := by
  linarith only [t.val u,(t.sup u).mono w (sup_le k h)]

end

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


namespace Lit
variable (l : p.Lit R)
include l

variable {c : Bool → Pole K} {q : Pins K}

variable [R.Valid] {I : Type} [Fintype I] {H : I → Profile K}

open Filter in
private lemma rates (law : SealLaw R) (f : Gentle F) (g : ∀ i, Gentle (H i))
    (n : Pairwise fun i j => ¬Contact q.v (H i) (H j)) :
    ∃ r, R.Rated F r ∧ (∀ i, R.Rated (H i) r) ∧
      ∀ t, p.Wide r (t - p.y q.b) → p.Splits true q.b H t := by
  have h {G} (k : Gentle G) : ∀ᶠ r in atTop, R.Rated G r :=
    let z := k.exists_rated R
    (eventually_ge_atTop z.choose).mono fun _ => z.choose_spec.increase
  have s (i : I) : ∀ᶠ r in atTop, ∀ t, p.Wide r (t - p.y q.b) →
      ∃ y, y ⊓ q.b = 0 ∧ Pole.width y + Pole.width q.b ≤ p.v t ∧
      p.w (t - p.y y) ≤ p.z (H i) t ⊔ rest (p.w t) (fun j => p.z (H j) t) i := by
    obtain ⟨G,j,k,y,u,r,a⟩ := law.against Gentle.zero g n i
    rw [zero_add,zero_add] at a
    filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (Pole.width y)]
      with _ hr hy t w
    have v := l.widen_y q.nb (w.mono hr)
    refine ⟨y,(inf_comm ..).trans (q.off_b u),?_,?_⟩
    · rw [← le_sub_iff_add_le,← l.v_y]
      exact hy.trans w.2.le
    have m := l.guard a (g i) j Gentle.zero v.1 v.2
    simp only [cut_y,l.z_zero,cut_zero,sub_zero] at m
    exact m.trans (sup_le_sup le_rfl (le_rest (l.z_le j t)
      (fun i t => l.z_anti (g i) j (k i t) _)))
  obtain ⟨r,x,y,z⟩ := ((h f).and
    ((eventually_all.mpr (fun i => h (g i))).and (eventually_all.mpr s))).exists
  exact ⟨r,x,y,fun t w i => z i t w⟩

lemma channel_gap (law : SealLaw R) (f : Gentle F)
    (g : ∀ i, Gentle (H i)) (n : Pairwise fun i j => ¬Contact q.v (H i) (H j))
    (k : ∀ i, H i ≤ F)
    {T} (t : Peb T) (tw : T ≤ p.w d) (tc : ∀ i, T ≤ p.channel q (H i) d) :
    spanLen T - spanLen (T ⊓ p.channel q F d) ≤
      (F.mass - ∑ i, (H i).mass) * q.y * p.f d := by
  have := l.clear
  obtain ⟨r,x,y,z⟩ := l.rates law f g n
  obtain ⟨c,s,w⟩ := l.high_room q d r
  have m := l.holes_y x y k q.na q.nb w z
  have u : p.f (d + p.cut c) = p.f d := by
    simpa using (l.f_cut (d + p.cut c) c).symm
  rw [q.wb,u] at m
  have p' := tw.trans (l.grow s.nonneg _)
  refine le_trans ?_ m
  rw [← l.move_channel f s d,← inf_eq_left.mpr p']
  nth_rw 1 [inf_eq_left.mpr p']
  rw [inf_assoc,l.read_channel x w]
  refine t.via (l.peb_joint f _ _ _) (l.peb_holes g _ _ _)
    (l.le_holes f g k q.na q.nb _) (le_inf p' (le_iInf (fun i => ?_)))
  rw [← l.read_channel (y i) w,l.move_channel (g i) s d]
  exact le_inf p' (tc i)

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
