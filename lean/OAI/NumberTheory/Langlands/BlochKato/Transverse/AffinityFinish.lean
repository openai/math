module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Existence
public import OAI.NumberTheory.Langlands.BlochKato.Spectrum

/-! # Concluding affine-intercept laws -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [RRAPI] [AxisAPI]
  (resp : F.Responses) (h : HasSpectra F)

section
include resp h

private lemma free [BasicAPI] : F.free.spectral ⊤ = 0 := by
  apply Surface.ext_inner h.dense 0
  intro d hd
  have t := resp.line_lower d
  have e : F.line d = twist d F.free := by rw [← F.line_zero,F.basic.twist_line,add_zero]
  rw [e, ← EReal.coe_toReal (F.ax.chi_ne_top _) (h.twist resp.free d).finite,
    EReal.coe_le_coe_iff, h.chi_twist resp.free, hd,F.ax.chi_free] at t
  simp [polar] at t
  rw [inner_zero_left]
  linarith only [t]

variable {M N : F.Model}

omit [AxisAPI] in
private lemma axis (hm : M.Admissible) (hn : N.Admissible) (hle : M ≤ N)
    {i a} (ha : 0 ≤ a) (he : Near (B.axis i a) M N) :
    M.spectral ⊤ = N.spectral ⊤ := by
  symm
  apply Surface.ext_inner h.dense 0
  intro d hd
  have hc := F.rr.regular_bot.cell F.rr.regular_top bot_le
  have q := resp.center_axis hle ha he hd
  unfold Model.chi at q
  rw [← coe_euler hm.finite hc, ← coe_euler hn.finite hc,
    ← coe_euler (h.twist hm d).finite hc,
    ← coe_euler (h.twist hn d).finite hc,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    (h.all hm).center hd,(h.all hn).center hd] at q
  linarith only [q]

variable [OrdinaryAPI] {x : F.Generic}

private lemma axis_pref (hm : M.Admissible) (hn : N.Admissible) (hle : M ≤ N)
    {i a} (ha : 0 ≤ a) (he : Near (B.axis i a) M N) (hx : F.Regular x) :
    M.spectral x = N.spectral x := by
  rw [eq_comm, ← sub_eq_zero, ← h.splice hm hn hle hx, sub_eq_zero]
  symm
  exact axis resp h hm (hm.spec hn hle hx) (le_spec ..) ha
    ⟨.of_le (le_spec ..),(LeOff.of_le (spec_le hle)).trans he.2⟩

private lemma axes_pref (hm : M.Admissible) (hn : N.Admissible) (hle : M ≤ N)
    {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : Near (B.axis true b + B.axis false a) M N)
    (hx : F.Regular x) :
    M.spectral x = N.spectral x := by
  obtain ⟨r,hr,k⟩ := he.2
  rw [smul_add,twist_add] at k
  have hl := h.inf hn (h.twist hm (r • B.axis false a))
  have le := le_inf hle (twist_ge (smul_nonneg hr ((B.axis false).nonneg ha)) M)
  rw [axis_pref resp h hm hl le ha
      ⟨.of_le le, ⟨r,hr,inf_le_right⟩⟩ hx]
  refine axis_pref (i := true) resp h hl hn inf_le_left hb ⟨.of_le inf_le_left,⟨r,hr,?_⟩⟩ hx
  rw [OrderIso.map_inf]
  exact le_inf (twist_ge (smul_nonneg hr ((B.axis true).nonneg hb)) _) k

private lemma axes (hm : M.Admissible) (hn : N.Admissible)
    {d} (hd : 0 ≤ d) (hz : B.age d = 0) (he : Near d M N)
    (hx : F.Regular x) :
    M.spectral x = N.spectral x := by
  have ha := (B.side false).nonneg hd
  have hb := (B.side true).nonneg hd
  have k : Near d (M ⊓ N) N := by simpa using he.inf (.refl N) hd
  rw [← B.decomp true d,hz,map_zero,zero_add] at k he
  rw [← axes_pref resp h (h.inf hm hn) hn inf_le_right ha hb k hx,
    ← axes_pref resp h (h.inf hm hn) hm inf_le_left ha hb (k.trans he.symm) hx]

end

include resp

lemma affine [SecondCountableTopology G] [BasicAPI] [OrdinaryAPI] {R : Radar F}
    (jet : R.JetLaws) (hs : B.score.Sound) (hk : B.goodᶜ.Finite) :
    F.Affine := by
  have k : HasSpectra F :=
    ⟨resp.toAdmFacts, hs.dense, fun {_} hm {_ _} hc => spectral_exists resp hm hc jet hs hk⟩
  exact ⟨k.toAdmFacts,fun {_} hm {_ _} hc => k.formula hm hc,k.bot,
    fun {_} hm d {_} hx => k.shifted hm d hx,free resp k,
    fun {_ _} hm hn {_} hd hz he {_} hx => axes resp k hm hn hd hz he hx,
    fun hm hn => k.modular hm hn,
    fun {_} hm {_ _} hd => k.diamond hm hd⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse
