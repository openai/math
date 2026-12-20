module
public import OAI.NumberTheory.BSD.C07.Pair.One.Rich
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Transport of pair systems

Lattice similarities (including length multiplier zero) and isomorphisms.
Also the constructor via a family of lattices with slot and paired panels.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.BSD OAI.NumberTheory.BSD.C07 OAI.NumberTheory.HeckeWeil.AR

universe u
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {G H : Type*} {B : Box} {slot : Box → L} {slot' : Box → M}
variable {p : Coupling L G} {q : Coupling M G}

namespace OAI.NumberTheory.ShaFiniteness.Embed

variable {c : ℝ} {f : L → M} (h : Embed c f)
include h

private theorem through_sup (s : Finset G) (x : G → L) :
    f (s.sup x) = s.sup fun i => f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using h.bot
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, h.sup, ih]

def panel (h : Embed c f) (P : Panel L G) : Panel M G where
  width := P.width
  pos := P.pos
  pkt g d := f (P.pkt g d)
  mono g := h.mono.comp (P.mono g)
  law s d := by rw [← h.through_sup, h.len_eq, P.law, ← h.top, h.len_eq, mul_assoc]

@[simp] theorem panel_width (P : Panel L G) : (h.panel P).width = P.width := rfl

@[simp] theorem panel_pkt (P : Panel L G) (g : G) (d : ℝ) :
    (h.panel P).pkt g d = f (P.pkt g d) := rfl

theorem panel_stable {P : Panel L G} {x : L} (hx : P.Stable x) :
    (h.panel P).Stable (f x) := by
  intro s d hd
  simpa only [h.through_sup, h.inf, panel_pkt] using congrArg f (hx s d hd)

theorem panel_comm {P : Panel L G} {Q : Panel L H} (hPQ : P.Comm Q) :
    (h.panel P).Comm (h.panel Q) :=
  fun g d => h.panel_stable (hPQ g d)

theorem boxLaw (hB : BoxLaw B slot) : BoxLaw B (f ∘ slot) where
  mono hb hb' := h.mono (hB.mono hb hb')
  apart hb hb' hb'' := by
    rw [disjoint_iff, Function.comp_apply, Function.comp_apply, ← h.inf,
      (hB.apart hb hb' hb'').eq_bot, h.bot]
  law hb := by
    rw [Function.comp_apply, h.len_eq, hB.law hb]
    unfold total
    rw [← h.top, h.len_eq, mul_assoc]

def coupling (h : Embed c f) (p : Coupling L G) : Coupling M G :=
  ⟨h.panel p.v, h.panel p.h⟩

@[simp] theorem coupling_v : (h.coupling p).v = h.panel p.v := rfl
@[simp] theorem coupling_h : (h.coupling p).h = h.panel p.h := rfl

theorem map_rect (g : G) (b c : ℝ) :
    f (p.rect g b c) = (h.coupling p).rect g b c :=
  h.inf ..

theorem globalFits (hp : p.GlobalFits B slot) :
    (h.coupling p).GlobalFits B (f ∘ slot) where
  law := h.boxLaw hp.law
  vh := h.panel_comm hp.vh
  stable hb := ⟨h.panel_stable (hp.stable hb).1, h.panel_stable (hp.stable hb).2⟩

theorem map_withAge (I : Band) (t : ℝ) :
    f (withAge slot I t) = withAge (f ∘ slot) I t := by
  unfold withAge
  split
  · rfl
  · exact h.bot

theorem globalUpper (hp : p.GlobalUpper B slot) :
    (h.coupling p).GlobalUpper B (f ∘ slot) := by
  intro I hI u cap T hu huc hc ht
  have hdiag :
      (h.coupling p).plainDiag (f ∘ slot) I cap T ≤ f (p.plainDiag slot I cap T) := by
    unfold Coupling.plainDiag
    refine iSup_le fun g => iSup_le fun t => iSup_le fun ht₀ => iSup_le fun ht' =>
      iSup_le fun b => iSup_le fun hb => iSup_le fun d => iSup_le fun hd =>
      iSup_le fun hbd => ?_
    rw [← h.map_withAge, ← h.map_rect, ← h.inf]
    apply h.mono
    exact le_iSup_of_le g (le_iSup_of_le t (le_iSup_of_le ht₀ (le_iSup_of_le ht'
      (le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le d (le_iSup_of_le hd
      (le_iSup_of_le hbd le_rfl))))))))
  apply (gap_mono hdiag le_rfl).trans
  simp only [← h.map_withAge, h.gap_eq, h.len_eq, coupling_v, coupling_h, panel_width]
  apply (mul_le_mul_of_nonneg_left (hp I hI u cap T hu huc hc ht) h.nonneg).trans
  simp only [mul_div_assoc, mul_assoc]; exact le_rfl

theorem directAt {lo hi : L} (hp : p.DirectAt lo hi) :
    (h.coupling p).DirectAt (f lo) (f hi) := by
  intro s b d g hg a ha ha' hb hd hbd hs
  simp only [← h.map_rect]
  simp only [coupling_v, coupling_h, panel_pkt, panel_width,
    ← h.inf, ← h.through_sup, ← h.sup, h.gap_eq, h.len_eq]
  rw [hp s b d g hg a ha ha' hb hd hbd hs, ← mul_sub, mul_assoc, mul_div_assoc c]

end OAI.NumberTheory.ShaFiniteness.Embed

namespace OAI.NumberTheory.BSD.C07.Coupling

open ShaFiniteness

variable {f : L → M} {g : G} {d : ℝ}

theorem ShortensBox.change_target (h : p.ShortensBox B slot slot' q g d f)
    (e : RIso M N) :
    p.ShortensBox B slot (e ∘ slot') (e.embed.coupling q) g d (e ∘ f) where
  width := h.width
  map_sup x y := by simp only [Function.comp_apply, h.map_sup, e.embed.sup]
  len_map x := (e.len_eq _).trans (h.len_map x)
  pkt c := congrArg e (h.pkt c)
  pkt_of_ne i hi c := congrArg e (h.pkt_of_ne i hi c)
  vwidth := h.vwidth
  vpkt i b := congrArg e (h.vpkt i b)
  map_slot hb := congrArg e (h.map_slot hb)

theorem ShortensBox.change_source (h : p.ShortensBox B slot slot' q g d f)
    (e : RIso L N) :
    (e.embed.coupling p).ShortensBox B (e ∘ slot) slot' q g d (f ∘ e.symm) where
  width := h.width
  map_sup x y := by simp only [Function.comp_apply, e.symm.embed.sup, h.map_sup]
  len_map x := by
    rw [Function.comp_apply, h.len_map, ← one_mul (gap _ _), ← e.embed.gap_eq,
      e.apply_symm_apply]
    rfl
  pkt c := by simpa using h.pkt c
  pkt_of_ne i hi c := by simpa using h.pkt_of_ne i hi c
  vwidth := h.vwidth
  vpkt i b := by simpa using h.vpkt i b
  map_slot hb := by simpa using h.map_slot hb


theorem AppendsTrialBox.change_source {Y : Panel M G} {w : ℝ}
    (h : p.AppendsTrialBox B slot slot' q Y w f) (e : RIso L N) :
    (e.embed.coupling p).AppendsTrialBox B (e ∘ slot) slot' q Y w (f ∘ e.symm) where
  map_sup x y := by simp only [Function.comp_apply, e.symm.embed.sup, h.map_sup]
  map_inf x y := by simp only [Function.comp_apply, e.symm.embed.inf, h.map_inf]
  len_map x := by rw [Function.comp_apply, h.len_map, e.symm.len_eq]
  vwidth := h.vwidth
  vpkt i b := by simpa using h.vpkt i b
  hwidth := h.hwidth
  hpkt i b := by simpa using h.hpkt i b
  width := h.width
  map_slot hb := by simpa using h.map_slot hb
  vy := h.vy
  xy := h.xy
  stable := h.stable
  direct := h.direct

end OAI.NumberTheory.BSD.C07.Coupling

namespace OAI.NumberTheory.BSD.C07

open ShaFiniteness

/-- A pairing with slots. -/
structure PairSite (G : Type*) where
  L : Type u
  [rankLat : RankLat L]
  slot : Box → L
  p : Coupling L G

attribute [instance] PairSite.rankLat

namespace PairSite

variable {ι : Type*}

def CanShorten (B : Box) (s t : PairSite G) (d : ℝ) : Prop :=
  ∀ g : G, ∃ f, s.p.ShortensBox B s.slot t.slot t.p g d f

def CanAppend (B : Box) (s t : PairSite G) (w : ℝ) : Prop :=
  ∃ Y f, s.p.AppendsTrialBox B s.slot t.slot t.p Y w f

/-- A generator family for richness, indexing models up to isomorphism. -/
structure RichFamily (B : Box) (s : ι → PairSite G) : Prop where
  fits i : (s i).p.GlobalFits B (s i).slot
  upper i : (s i).p.GlobalUpper B (s i).slot
  widen i (d : ℚ) (hd : 0 < d) : ∃ j, (s j).CanShorten B (s i) d
  narrow i (d : ℚ) (hd : 0 < d) (hd' : (d : ℝ) < (s i).p.h.width) :
    ∃ j, (s i).CanShorten B (s j) d
  trial i (w : ℚ) (hw : 0 < w) : ∃ j, (s i).CanAppend B (s j) w

variable {s : ι → PairSite.{u} G}

def RichFamily.system (h : RichFamily B s) : PairSystem.{u} G B where
  valid {M} _ t q :=
    ∃ (i : ι) (e : RIso (s i).L M), t = e ∘ (s i).slot ∧ q = e.embed.coupling (s i).p
  fits := by
    rintro M _ _ _ ⟨i,e,rfl,rfl⟩
    exact e.embed.globalFits (h.fits i)
  upper := by
    rintro M _ _ _ ⟨i,e,rfl,rfl⟩
    exact e.embed.globalUpper (h.upper i)
  widen := by
    rintro M _ _ _ ⟨i,e,rfl,rfl⟩ d hd
    obtain ⟨j,hj⟩ := h.widen i d hd
    refine ⟨(s j).L, inferInstance, (s j).slot, (s j).p, ⟨j, .refl _, rfl, rfl⟩, fun g => ?_⟩
    obtain ⟨f,hf⟩ := hj g
    exact ⟨_, hf.change_target e⟩
  narrow := by
    rintro M _ _ _ ⟨i,e,rfl,rfl⟩ d hd hd'
    obtain ⟨j,hj⟩ := h.narrow i d hd hd'
    refine ⟨(s j).L, inferInstance, (s j).slot, (s j).p, ⟨j, .refl _, rfl, rfl⟩, fun g => ?_⟩
    obtain ⟨f,hf⟩ := hj g
    exact ⟨_, hf.change_source e⟩
  trial := by
    rintro M _ _ _ ⟨i,e,rfl,rfl⟩ w hw
    obtain ⟨j,Y,f,hf⟩ := h.trial i w hw
    exact ⟨(s j).L, inferInstance, (s j).slot, (s j).p, Y, _,
      ⟨j, .refl _, rfl, rfl⟩, hf.change_source e⟩

theorem RichFamily.rich (h : RichFamily B s) (i : ι)
    {M : Type u} [RankLat M] (e : RIso (s i).L M) :
    PairRich B (e ∘ (s i).slot) (e.embed.coupling (s i).p) :=
  ⟨h.system, i, e, rfl, rfl⟩

end PairSite
end OAI.NumberTheory.BSD.C07
