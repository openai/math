module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Sweep
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Slate

/-!
# AV Peel: linear interpolation

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Shore
namespace Shore.Slate

open scoped unitInterval
open RR

variable {s : Shore K} {p : Port K} {R : Rates K} (h : s.Slate p R)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma cut0 (a b) : s.look p a b ≤ s.look p a 1 ⊔ s.look p 1 b :=
  sup_le ((show s.Z .. ≤ _ from Z_le_J).trans le_sup_right)
    (W_le_J.trans le_sup_left)

include h

lemma trim_span (a b) :
    s.page p a b ⊔ (s.look p a b ⊓ s.page p 1 1) = s.page p 1 1 := by
  rw [← sup_inf_assoc_of_le _ (h.pm unitInterval.le_one' unitInterval.le_one'),
    h.span,inf_eq_right.mpr (h.intoW ..)]

lemma trim_cut (a b) :
    s.look p a b ⊓ s.page p 1 1 ≤
      (s.look p a 1 ⊓ s.page p 1 1) ⊔ (s.look p 1 b ⊓ s.page p 1 1) := by
  let K' := s.look p 1 1
  let T := s.page p 1 1
  let A := s.look p a 1
  let B := s.look p 1 b
  have m : B ≤ (B ⊓ T) ⊔ K' := by
    apply le_trans _ (inf_sup_le_assoc_of_le T (show K' ≤ B from h.jm le_rfl le_top))
    exact le_inf le_rfl ((h.intoW' ..).trans (h.span ..).ge)
  have u : s.look p a b ≤ A ⊔ (B ⊓ T) :=
    (cut0 a b).trans (sup_le le_sup_left
      (m.trans (sup_le le_sup_right ((h.jm le_top le_rfl).trans le_sup_left))))

  change _ ⊓ T ≤ A ⊓ T ⊔ (B ⊓ T)
  rw [inf_comm,inf_comm A T]
  exact (inf_le_inf le_rfl u).trans (inf_sup_le_assoc_of_le _ inf_le_right)

variable [Clear s.D.E s.A]

private def chart : Biview (Pebble s.D.E s.A) where
  x a b := (show Peb (s.page p a b) from h.lit.small _).obj
  j a b := (h.peb a b).obj
  r := p.ℓ * p.F.moment * s.film.f p.t
  zero := Valley.zero
  mx e i := h.pm e i
  mj e i := inf_le_inf (h.jm e i) le_rfl
  small a b := Pebble.ext_sub (bot_unique
    ((inf_le_inf le_rfl inf_le_left).trans (h.small a b).le))
  span a b := Pebble.ext_sub (h.trim_span a b)
  len := h.page_len
  sep a b := by
    change s.page p 1 b ≤ s.page p a b ⊔ s.look p a 1 ⊓ s.page p 1 1
    rw [← sup_inf_assoc_of_le _ (h.pm unitInterval.le_one' unitInterval.le_one')]
    exact le_inf ((h.suffix_page a b).trans (sup_le_sup le_rfl (narrow a))) (h.pm le_rfl le_top)
  cut := h.trim_cut

private lemma fill {u} (hu : u ∈ s.W p.f 0) :
    ∃ v, s.Packet p u v := by
  obtain ⟨y,i,z,j,rfl⟩ := Submodule.mem_sup.mp ((h.span 1 1).ge hu)
  obtain ⟨v,w,x,t,rfl⟩ :=
    Submodule.mem_sup.mp ((Pebble.sub_le.mpr h.chart.span_diag.ge) i)

  refine ⟨v, ?_, fun a => (Pebble.sub_le.mpr (h.chart.side a)) w, fun a => ?_⟩
  · rw [← full]
    exact Pebble.sub_le.mpr h.chart.lef w
  · rw [add_assoc,add_sub_cancel_left]
    exact (s.look ..).add_mem ((Pebble.sub_le.mpr (h.chart.test a)) t).1 (h.jm le_top le_top j)

private lemma in_left {u v} (i : s.Packet p u v) : v ∈ h.chart.left.sub := by
  rw [Biview.left,Pebble.sub_meet]
  exact (Submodule.mem_iInf _).mpr i.corner

private lemma prefix_test {z : s.A} (l : z ∈ h.chart.left.sub) (c)
    (k : ∀ a ≤ c, z ∈ s.look p a (σ a)) : z ∈ s.look p c 1 := by
  suffices z ∈ (h.chart.j c 1).sub from this.1
  apply Pebble.sub_le.mpr (h.chart.thin_tests c)
  rw [Pebble.sub_inf,Pebble.sub_meet]
  exact ⟨l, (Submodule.mem_iInf _).mpr
    (fun a => ⟨k _ a.property, Pebble.sub_le.mpr h.chart.lef l⟩)⟩

lemma interpolates : s.Interpolates p where
  fill := h.fill
  unique {u v w} i j := by
    have l := Submodule.sub_mem _ (h.in_left i) (h.in_left j)
    have z := h.prefix_test l 1 (fun a _ => by
      rw [← sub_sub_sub_cancel_left w v u]
      exact Submodule.sub_mem _ (j.spot a) (i.spot a))
    exact sub_eq_zero.mp ((h.small 1 1).le ⟨Pebble.sub_le.mpr h.chart.lef l,z⟩)

  track v a b k := by
    have z : (a:ℝ) + b < 1 := by exact_mod_cast k
    let i : I := ⟨a,a.2,(le_add_of_nonneg_right (by positivity)).trans z.le⟩
    let j : I := ⟨b,b.2,(le_add_of_nonneg_left (by positivity)).trans z.le⟩
    have t : j ≤ σ i := by change (b:ℝ) ≤ 1 - a; linarith
    exact h.jm (le_refl i) t (v.spot i)
  read {u v} i r hr kr w b g := by
    let c : I := ⟨r,hr,kr⟩
    have w' : w ∈ s.page p c (σ c) := by
      rw [page,← slip_half]; exact b
    have l := Submodule.sub_mem _ (h.in_left i) ((Pebble.sub_le.mpr (h.chart.corner c)) w')
    have agr : u - w ∈ s.look p c 1 := by
      rw [look,nib_one,one_smul]; exact g
    have z := h.prefix_test l c (fun a d => by
      rw [← sub_sub_sub_cancel_left w v u]
      exact Submodule.sub_mem _ (h.jm d (show σ a ≤ 1 from le_top) agr) (i.spot a))
    exact h.narrow' c ⟨z,Pebble.sub_le.mpr h.chart.lef l⟩

end Shore.Slate

theorem linearAPI {R : Rates K} (m : MarkAPI R) : LinearAPI R := by
  intro s _ l p i
  let := l.clear
  exact (show s.Slate p R from ⟨i,l,m l⟩).interpolates

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
