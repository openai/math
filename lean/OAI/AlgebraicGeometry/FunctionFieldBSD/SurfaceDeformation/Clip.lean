module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Gauge

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation.Gauge

variable {X : Scheme.{0}} {U V : X.Opens}

open LineBundle

private lemma piece (g : Gauge X) (cov : ∀ x, x ∈ U ∨ x ∈ V) (h : U ⊓ V ≤ g.good) :
    ∃ d : Gauge X, V ≤ d.good ∧ (∀ x ∈ U, d.t x = g.t x) ∧
      ∀ x ∈ U, ∀ u : X.Rawˣ, g.L.RegAt x (u : X.Raw) → d.L.RegAt x (u : X.Raw) := by
  classical
  let a : Atlas X.𝒪 := {
    Frame := fun x u => (x ∈ U ∧ g.L.RegAt x u) ∨ (x ∈ V ∧ u = 1)
    eventually := by
      rintro x u (⟨hx,r⟩ | ⟨hx,e⟩)
      · filter_upwards [U.isOpen.mem_nhds hx,r.eventually] with y hy ry using .inl ⟨hy,ry⟩
      · filter_upwards [V.isOpen.mem_nhds hx] with y hy using .inr ⟨hy,e⟩
    cover := fun x => by
      rcases cov x with hx | hx
      · obtain ⟨u,r⟩ := g.L.exists_frame x; exact ⟨u,.inl ⟨hx,r⟩⟩
      · exact ⟨1,.inr ⟨hx,rfl⟩⟩
    compat := by
      rintro x u v (⟨hx,r⟩ | ⟨hx,rfl⟩) (⟨hy,s⟩ | ⟨hy,rfl⟩)
      · exact r.frame_iff.mp s
      · exact r.frame_iff.mp (g.regAt_good _ (h ⟨hx,hy⟩))
      · exact (RegAt.frame_iff (u := 1) (g.regAt_good _ (h ⟨hy,hx⟩))).mp s
      · simpa using X.𝒪.regAt_one x }
  let t : X.Raw := fun x => if x ∈ U then g.t x else 1
  have l x (hx : x ∈ U) : t x = g.t x := ite_eq_left hx
  have r x (hx : x ∈ V) : t x = 1 := by
    by_cases hu : x ∈ U
    · exact (l x hu).trans (g.norm _ ((g.mem_good _).mp (h ⟨hu,hx⟩)))
    exact ite_eq_right hu
  let d : Gauge X := {
    L := a.line
    t := t
    reg := fun x => by
      rcases cov x with hx | hx
      · obtain ⟨u,ru⟩ := g.L.exists_frame x
        have ru' : a.line.RegAt x u := a.regAt_line (.inl ⟨hx,ru⟩)
        rw [ru'.frame_iff, ← ru.frame_iff]
        apply (g.reg x).congr
        filter_upwards [U.isOpen.mem_nhds hx] with y hy using (l y hy).symm
      · apply (a.regAt_line (u := 1) (.inr ⟨hx,rfl⟩)).congr
        filter_upwards [V.isOpen.mem_nhds hx] with y hy using (r y hy).symm
    norm := fun x => by
      rcases cov x with hx | hx
      · rw [l x hx]; exact g.norm _
      · exact fun _ => r x hx }
  refine ⟨d, ?_, l, fun _ hx _ ru => a.regAt_line (.inl ⟨hx,ru⟩)⟩
  exact fun x hx => (d.mem_good _).mpr (show IsUnit (t x) by rw [r x hx]; exact isUnit_one)

lemma split (g : Gauge X) (cov : ∀ x, x ∈ U ∨ x ∈ V) (h : U ⊓ V ≤ g.good) :
    ∃ d e : Gauge X, g = d * e ∧ V ≤ d.good ∧ U ≤ e.good := by
  obtain ⟨d,ld,td,rd⟩ := g.piece cov h
  obtain ⟨e,le,te,re⟩ := g.piece (U := V) (V := U) (fun x => (cov x).symm) (by rwa [inf_comm])
  refine ⟨d,e, Gauge.ext (ext_frame ?_) ?_, ld,le⟩
  · intro x
    obtain ⟨u,ru⟩ := g.L.exists_frame x
    refine ⟨u,ru,?_⟩
    rcases cov x with hx | hx
    · simpa using (rd x hx u ru).mul (e.regAt_good _ (le hx))
    · simpa using (d.regAt_good _ (ld hx)).mul (re x hx u ru)
  · funext x
    rw [mul_t,Pi.mul_apply]
    rcases cov x with hx | hx
    · rw [td x hx,e.norm x ((e.mem_good _).mp (le hx)),mul_one]
    · rw [te x hx,d.norm x ((d.mem_good _).mp (ld hx)),one_mul]

lemma clip (g : Gauge X) (cov : ∀ x, x ∈ U ∨ x ∈ V) (h : g.good = U ⊓ V)
    {i : Gauge X} (hi : i ∣ g) (vi : V ≤ i.good) :
    ∃ δ : Gauge X, i ∣ δ ∧ δ ∣ g ∧ δ.good = V ∧ δ.pull U.ι = g.pull U.ι := by
  obtain ⟨m,rfl⟩ := hi
  obtain ⟨d,e,rfl,vd,ue⟩ := m.split cov (by rw [← h,good_mul]; exact inf_le_right)
  rw [← mul_assoc] at h ⊢
  refine ⟨i * d,dvd_mul_right ..,dvd_mul_right .., le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    rcases cov x with hu | hv
    · rw [good_mul] at h
      exact (show x ∈ U ⊓ V from h ▸ ⟨hx,ue hu⟩).2
    · exact hv
  · rw [good_mul]
    exact le_inf vi vd
  · rw [pull_mul (i*d),(e.pull_eq_one U.ι).mpr (fun z => ue z.prop),mul_one]

end Deformation.Gauge
end OAI.AlgebraicGeometry.FunctionFieldBSD
