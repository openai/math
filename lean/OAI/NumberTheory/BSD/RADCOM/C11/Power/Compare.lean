module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Horizontal
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Correction
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.SheetSig
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Move
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Tight
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Diag
universe u

variable [Coh.ChartTheory] [Deg.CompareSheet]

section
variable {D : Coh} [D.Here] {γ : Type} [Fintype γ] {f : D.G.Fil γ}
  {s : γ → ℝ} {β : ℝ} {A B : D.C.Ob} {d d' : Deg D.G.Cut ℝ}
  {v v' : Set D.G.Cut} {c c' : ℝ}

private lemma BundleGrade.compared (h : BundleGrade f s A B) (hc : f.Chainable)
    (hd : d.Law) (hf : d.Filters f) (hd' : d'.Same (d.gradeFil f s))
    (he : ∀ x, d.Reg x → d.deg x = D.deg A x)
    (hv : ∀ x, d.Reg x → x ∈ v)
    (hv' : ∀ x ∈ v', f.stack.Split x ∧ ∀ i, f.pull i x ∈ v)
    (hb : 0 < β)
    (hc' : c' = c + (1-β) * ∑ i, (2 * s i * (d.deg (f.hi i) - d.deg (f.lo i))
      + s i ^ 2 * (len (f.hi i) - len (f.lo i))))
    (q : Deg.Compare (L := f.base.Lat) (d.comap Subtype.val) ((D.D A).comap Subtype.val)
      (Subtype.val ⁻¹' v) β c) :
    Deg.Compare (L := f.gr.Lat) (d'.comap Subtype.val) ((D.D B).comap Subtype.val)
      (Subtype.val ⁻¹' v') β c' := by
  obtain ⟨_, hc⟩ := hc
  have q₁ : Deg.Compare _ _ _ _ _ := Deg.CompareSheet.gradeFil q hb hc hd h.base.bundle.law hf h.filters
    hv he (fun x hx _ => hv' x hx) s
  rw [← hc'] at q₁
  have q₂ : Deg.Compare _ _ _ _ _ := q₁.congr (hd'.symm.comap _) (.refl _)
  let R (x : f.gr.Lat) : f.gr.Lat :=
    ⟨f.stack.echelon x, f.stack.echelon_le_full x.property⟩
  refine fun {_ _ _} => q₂.retract (R := R) (h' := (D.D B).comap Subtype.val) hb ?_
    (fun x hx => Subtype.ext (hv' _ hx).1.echelon_eq) ?_
    (Deg.gradeFil_deg_bot ..) h.form.bundle.deg_bot (h.deg (h.filters.reg_full s)).symm
  · refine ⟨zero_le_one, Subtype.ext f.stack.split_full.echelon_eq,
      fun _ _ le => f.stack.echelon_mono le, fun x => ?_⟩
    rw [one_mul]
    exact f.stack.len_echelon x.property
  · intro x hx
    obtain ⟨hr, le⟩ := h.echelon hx
    have hs := f.stack.split_echelon x.property
    have hg : ((D.D A).gradeFil f s).Reg (R x) := ⟨hs, (h.reg_split hs).mp hr⟩
    exact ⟨hg, le.trans_eq (h.deg hg)⟩

end

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} {L : Joint U T D} [Shifted L]
  {G : QGroup} {P γ : Type} [Zero P] [Fintype γ] {f : D.G.Fil γ}
  {t : P → Z G → P} {σ : P → γ → ℝ} {r r' : Realize G F L P}
  {w : Words f.base P} {w' : Words f.gr P}
  [FreeUl U] [Pack.Theory.{u}]

lemma RealStep.compared {β : ℝ} {v : Vis f.base} {c c' : Corr P}
    (h : RealStep f t σ w w' r r') (hf : f.Chainable)
    (hb : 0 < β) (hv : v.Valid w) (hc : c.Grades β w f σ c')
    (q : r.Compared w t β c v) :
    r'.Compared w' t β c' (v.grade f) where
  cmp {I} _ _ _ B m := by
    let p := WaveCfg.probes U t m
    let A := (f.base.word I).colsCol B.I
    have ha := (h.grade.valid.power I).colAmp_toCol B
    have ch : ((f.power I).toCol B).Chainable := by
      obtain ⟨_, ch⟩ := hf.power I
      exact (ha.chain ch).chainable
    refine fun {_ _ _} => (h.amp B m).bundle.compared
      (v := {x | v.mem A x}) (v' := {x | (v.grade f).mem B x})
      (c := c.on p A) (c' := c'.on p B)
      ch ((h.law.law p).law (A := A) trivial)
      (h.grade.toCol_filters p B) (h.grade.toCol_same p B)
      (fun _ => h.agrees.eq A m) (fun _ => hv.reg) (fun _ hx => hx)
      hb ?_ (q.cmp A m)
    rw [Corr.on, Corr.on, hc.eq p, mul_add, mul_left_comm _ (1 - β), Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (congrArg ((1 - β) * ·)
      (Finset.sum_congr rfl (fun i _ => ?_)))
    have e := (h.law.columns p).cell_degree (h.law.law p) (h.grade.link p).filters
      (A := A) ha i
    rw [Chart.cell_len ha i, ← Chart.deg, ← Chart.deg, e]
    ring

end OAI.NumberTheory.BSD.RADCOM.C11
