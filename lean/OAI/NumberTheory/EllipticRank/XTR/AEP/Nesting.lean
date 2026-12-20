module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Oak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- First code reading factors through second. -/
@[internal] def Subblock (c d : Block E) : Prop := ★(XTR.AEP.Sub c d)

variable (h : Horn E V)

private lemma keep (c : Block E) (b : Recoder E)
    (x : Broad c) (y : Broad b)
    (k : XTR.Preserves (b * (ifst c)⁻¹) (isnd c)) :
    sun h c = note h b (red (isnd c)) ∧ moon h c = note h b (shade (isnd c)) := by
  refine ⟨note_eq h (h.keep_red _ _ (by brief) k),
    note_eq h (h.keep_blue _ _ (by brief) ?_)⟩
  have o (s : MaskBits E) : XTR.oppSet (XTR.oppSet s) = s := by
    standardize; ext; simp
  rwa [o]

private lemma rotate (s : MaskBits E) (p : HPerm (Button E)) (b : Recoder E) :
    note h ((XTR.sew p)⁻¹ * b) (red s) = note h b (red (XTR.himage p s)) ∧
    note h ((XTR.sew p)⁻¹ * b) (shade s) = note h b (shade (XTR.himage p s)) := by
  have e : b * ((XTR.sew p)⁻¹ * b)⁻¹ = XTR.sew p := by simp
  constructor
  · apply note_eq
    rw [e,h.spin p (audible (red_box _))]
    congr 1
    standardize; funext i
    obtain ⟨i,rfl⟩ := p.surjective i
    simp
  · apply note_eq
    rw [e,h.spin p (audible (shade_box _))]
    congr 1
    standardize; funext i
    obtain ⟨i,rfl⟩ := p.surjective i
    simp

@[internal] private def fix (g : Recoder E) (s : MaskBits E) : Prop :=
  ∀ x y, (∀ u ∈ s, g x u = g y u) ↔ (∀ u ∈ s, x u = y u)

@[internal] private def Aligned (c d : Block E) (p : HPerm (Button E)) (b : Recoder E) :=
  (∀ i ∈ isnd c, p i ∈ isnd d) ∧
  fix ((XTR.sew p)⁻¹ * b * (ifst c)⁻¹) (isnd c) ∧
  fix (b * (ifst d)⁻¹) (isnd d)

/-- Pairing relations for nested codes, by alignment to same frame. -/
lemma below {c d : Block E} (x : Broad c) (y : Broad d) (k : Subblock c d) :
    Below h c d := by
  have a : ∃ p b, Aligned c d p b := by
    standardize with k
    exact align k
  obtain ⟨p,bp,w⟩ : ∃ p, Broad p ∧ ∃ b, Aligned c d p b :=
    ⟨★(Classical.choose a), by brief, ★(Classical.choose_spec a)⟩
  obtain ⟨b,bb,v⟩ : ∃ b, Broad b ∧ Aligned c d p b :=
    ⟨★(Classical.choose w), by brief, ★(Classical.choose_spec w)⟩
  obtain ⟨le,g,f⟩ := v
  have u := keep h c ((XTR.sew p)⁻¹ * b) x (by brief) g
  rw [(rotate h _ p b).1, (rotate h _ p b).2] at u
  have t := keep h d b y bb f
  refine below_of h ?_ u.1 u.2 t.1 t.2
  standardize with le
  intro i; obtain ⟨i,rfl⟩ := p.surjective i
  simpa using le i

lemma below_pull {c d : Block E} (x : Broad c) (y : Broad d)
    {p : Recoder E} (b : Broad p) (m : moved p ≤ hexp (-pad)) (k : Subblock (pullback c p) d) :
    Below h c d := by
  obtain ⟨u,v⟩ := stable h c p m
  obtain ⟨i,j,l⟩ := below h (by brief) y k
  rw [u] at i l
  rw [v] at j
  exact ⟨i,j,l⟩

variable {h}

/-- Forces equality of both rays if gain doesn't increase. -/
lemma Below.join {c d : Block E} (k : Below h c d) (w : gain d ≤ gain c) :
    sun h c = sun h d ∧ moon h c = moon h d := by
  constructor
  · apply ((sun h c).d_eq_zero _).mp
    rw [← sq_nonpos_iff]
    rw [(sun h c).d_sq_pair, k.sun_pair, sun_self,sun_self]; linarith
  · symm
    apply ((moon h d).d_eq_zero _).mp
    rw [← sq_nonpos_iff]
    rw [(moon h d).d_sq_pair, k.moon_pair, moon_self,moon_self]; linarith
