module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Plug
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Beacon
import OAI.NumberTheory.Langlands.Price.Display

/-! # Pullbacks via switches -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
open CategoryTheory

variable {C D : TriCat.{0}} {a : Bow C} {b : Bow D}
  {F : C ⥤ D} {S : Set (C ⥤ D)} {k : ℝ} {X : C}

section
variable {P : Price C} {Q : Price D}

lemma Switch.half_beta (l : Switch P a Q b S k) (hf : F ∈ S) (X : C) :
    ∃ H ∈ S, Half Q (H.map (a.β.app X)) (b.β.app (F.obj X)) := by
  obtain ⟨H,h,half⟩ := l.half F hf (𝟙 X)
  exact ⟨H,h,by simpa [Bow.act] using half⟩

lemma Switch.src (l : Switch P a Q b S k) (hs : S.Nonempty)
    (h : Q.Sends Q b.A 0) : P.Sends P a.A 0 where
  ge _ X hx := by
    obtain ⟨F,hf⟩ := hs
    obtain ⟨H,hh,e,_⟩ := l.half_beta hf X
    exact (l.shows _ hh).ge.mp (fun _ p =>
      Q.high_iso (h.ge ((l.shows _ hf).ge.mpr hx) p) e.symm)
  low _ X hx := by
    obtain ⟨F,hf⟩ := hs
    obtain ⟨H,hh,e,_⟩ := l.half_beta hf X
    exact (l.shows _ hh).low.mp (Q.low_iso (h.low ((l.shows _ hf).low.mpr hx)) e.symm)

lemma Switch.loss (l : Switch P a Q b S k) (hs : S.Nonempty)
    {δ : ℝ} (h : Loss Q b.T δ) : Loss P a.T δ := by
  obtain ⟨F,hf⟩ := hs
  have f := l.shows F hf
  refine ⟨⟨fun p X hx => ?_, fun p X hx => ?_⟩, fun X => ?_⟩
  · obtain ⟨H,hh,_,_,R,_,d,t,_⟩ := l.half_beta hf X
    exact (l.shows _ hh).ge.mp (d.ge_iff.mp (fun _ hp =>
      R.high_iso (d.ge_iff.mpr (h.phase.ge (f.ge.mpr hx)) hp) t.symm))
  · obtain ⟨H,hh,_,_,R,_,d,t,_⟩ := l.half_beta hf X
    exact (l.shows _ hh).low.mp (d.low_iff.mp
      (R.low_iso (d.low (h.phase.low (f.low.mpr hx))) t.symm))
  · obtain ⟨H,hh,_,_,R,_,d,t,_⟩ := l.half_beta hf X
    apply le_of_mul_le_mul_left _ f.pos
    rw [← (l.shows _ hh).mass, ← d.mass, R.mass_iso t, d.mass, mul_left_comm k, ← f.mass]
    exact h.mass _

end

variable {P : ℝ → Price C} {Q : ℝ → Price D} {G : Grid} {g : ℕ}
  {s r r' c u : ℝ} {j : ℕ}

lemma Rate.switch (h : Rate Q g b r)
    (l : ∀ u, 1 ≤ u → Switch (P u) a (Q u) b S k)
    (hs : S.Nonempty) : Rate P g a r where
  nonneg := h.nonneg
  src u hu := (l u hu).src hs (h.src u hu)
  loss u δ hu p d w := (l u hu).loss hs (h.loss u δ hu p d w)

lemma Switch.rate_rank (l : Switch (P u) a (Q u) b S k) (hf : F ∈ S)
    (h : Rate Q g b r) (hu : 1 ≤ u) (hj : 0 < j) (w : r*(128*j)^g ≤ u)
    {p : ℝ} (hx : (P u).Low (p+3/4) X) :
    ρ (Q u) b j p (F.obj X) = k * ρ (P u) a j p X := by
  have ji : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp : (0:ℝ) < j := by linarith
  let δ := (128*(j:ℝ))⁻¹
  have dp : 0 < δ := by unfold δ; positivity
  have d := h.loss u δ hu dp ((inv_le_one₀ (by positivity)).mpr (by linarith)) (by
    unfold δ
    rw [inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
    exact w)
  refine l.rank hf (l.loss ⟨_,hf⟩ d).phase d.phase dp.le ?_ hx
  unfold δ; field_simp; norm_num

lemma Socket.switch (h : Socket Q g b r s)
    (l : ∀ u, 1 ≤ u → Switch (P u) a (Q u) b S k)
    (hs : S.Nonempty) : Socket P g a r s := by
  have rate := h.toRate.switch l hs
  obtain ⟨F,hf⟩ := hs
  refine ⟨rate,h.pos,?_,?_⟩
  · intro u hu X
    obtain ⟨_,hh,e,_⟩ := (l u hu).half_beta hf X
    have f := (l u hu).shows F hf
    apply smul_right_injective ℂ f.pos.ne'
    dsimp only
    rw [← ((l u hu).shows _ hh).z, (Q u).Z_iso e, h.z u hu, f.z, smul_comm s]
  · intro u hu j hj w p q pq X hx
    obtain ⟨_,hh,e,_⟩ := (l u hu).half_beta hf X
    have f := (l u hu).shows F hf
    apply mul_left_cancel₀ f.pos.ne'
    have ha : (P u).Low (p+3/4) (a.A.obj X) :=
      (P u).low_mono ((rate.src _ hu).low hx) (by linarith)
    rw [← (l u hu).rate_rank hh h.toRate hu hj w ha, ρ_iso _ _ _ _ e,
      h.rank u hu j hj w p q pq _ (f.low.mpr hx),
      (l u hu).rate_rank hf h.toRate hu hj w ((P u).low_mono hx pq.le), mul_left_comm s]

/-- Build a Socket from self-switches implementing passive operations. -/
lemma Socket.of_self (h : Rate P g a r)
    {S : Set (C ⥤ C)} (l : ∀ u, 1 ≤ u → Switch (P u) a (P u) a S s) (hs : S.Nonempty)
    (src : ∀ X, ∃ F ∈ S, Nonempty (a.A.obj X ≅ F.obj X)) :
    Socket P g a r s where
  toRate := h
  pos := hs.elim fun _ hf => ((l 1 le_rfl).shows _ hf).pos
  z u hu X := by
    obtain ⟨_,hf,⟨e⟩⟩ := src X
    rw [(P u).Z_iso e, ((l u hu).shows _ hf).z]
  rank u hu j hj w p q pq X hx := by
    obtain ⟨_,hf,⟨e⟩⟩ := src X
    rw [ρ_iso _ _ _ _ e]
    exact (l u hu).rate_rank hf h hu hj w ((P u).low_mono hx pq.le)

lemma Socket.pull (h : Socket Q g b r s)
    (l : ∀ u, 1 ≤ u → Plug (P u) a (Q u) b F k) :
    Socket P g a r s :=
  h.switch (fun u hu => (l u hu).switch) ⟨_,rfl⟩

variable {χ : D → ℝ}

/-- Pullback without normalization (so effective cost multiplied by k). -/
lemma Beam.switch {t} (h : Beam Q G b χ r c t)
    (l : ∀ u, 1 ≤ u → Switch (P u) a (Q u) b S k)
    (hf : F ∈ S) (rate : Rate Q G.g b r) (ht : 1/4 ≤ t) :
    Beam P G a (χ ∘ F.obj) r (c*k) t := by
  intro i j hj w p X hx
  have hi := G.one_pow i
  have f := (l _ hi).shows _ hf
  have rank := (l _ hi).rate_rank hf rate hi hj (by
    refine le_trans ?_ w
    gcongr
    · exact rate.nonneg
    · norm_num) ((P _).low_mono hx.2 (by linarith : _ ≤ p+3/4))
  unfold ρ at rank
  have e := h i j hj w (p := p) ⟨f.ge.mpr hx.1, f.low.mpr hx.2⟩
  rw [rank] at e
  simp only [zero_mul, add_zero] at e ⊢
  exact e.trans (by ring_nf; exact le_rfl)

lemma Rate.mono (h : Rate P g a r) (hr : r ≤ r') : Rate P g a r' where
  nonneg := h.nonneg.trans hr
  src := h.src
  loss u δ hu d d' w := h.loss u δ hu d d' (hr.trans w)

lemma Beacon.switch (h : Beacon Q G b χ)
    (l : ∀ u, 1 ≤ u → Switch (P u) a (Q u) b S k)
    (hf : F ∈ S) (rate : Rate Q G.g b r) :
    Beacon P G a (χ ∘ F.obj) := by
  obtain ⟨r',_,h⟩ := h
  exact ⟨max r r',_, (h.weaken (le_max_right ..) le_rfl le_rfl).switch l hf
    (rate.mono (le_max_left ..)) (by norm_num)⟩

lemma Beacon.pull (h : Beacon Q G b χ)
    (l : ∀ u, 1 ≤ u → Plug (P u) a (Q u) b F k) (rate : Rate Q G.g b r) :
    Beacon P G a (χ ∘ F.obj) :=
  h.switch (fun u hu => (l u hu).switch) rfl rate

lemma Lamp.pull (h : Lamp Q G b χ s)
    (l : ∀ u, 1 ≤ u → Plug (P u) a (Q u) b F k) (rate : Rate Q G.g b r) :
    Lamp P G a (χ ∘ F.obj) s where
  beacon := h.beacon.pull l rate
  charge := fun _ _ _ t => h.charge (t.map (l 1 le_rfl).display.exact)
  passive X := by
    obtain ⟨_,hf,e,_⟩ := (l 1 le_rfl).switch.half_beta rfl X
    cases hf
    exact (h.charge.iso e).trans (h.passive _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
