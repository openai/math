module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Pad
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Pack
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Label
import OAI.NumberTheory.BSD.RADCOM.C12.Line.Amp
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible

/-! Visible conditioned actions by padding. -/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion
section

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D}
  {G : QGroup} {Φ : CoreAction W G} {R : Rig F L Φ}
  {a : ℕ} {I : Type} [Fintype I]
  {c : CalBase D a I (ZSeq G ι)} {s : ZSeq G ι → ℍ} {p : c.Packs F L}

open Filter in
omit [D.Here] in
private lemma spectator [W.Scaled] (F : W.Strong V) (L : Joint U V D)
    {r : ℝ} (hr : 0 < r) :
    ∃ Q : Pack F L, Q.NL ∧ D.r Q.tgt = r := by
  obtain ⟨A,_,_,ha,_,h,_⟩ := Scaled.exists_scale (W := W) _ hr
  let b := L.bLink (Adm.const U (F.bundle ha.bundle))
  exact ⟨⟨b, fun _ => A, .of_ae (.of_forall fun _ => ⟨ha, F.eta_ob A⟩)⟩, ⟨.of_forall fun _ => rfl⟩,
    tendsto_nhds_unique b.r (tendsto_const_nhds.congr fun _ => ((F.r A).trans h).symm)⟩

variable [FreeUl U] [BareTheory.{1}] [D.C.Linear KB]
  {l : c.FineLabel} {d : c.Condition}
  (hc : c.Good s) (hp : p.Valid R) (hl : c.FineAction l) (hw : FineWitness p l)
  (hd : d.Good l)
  (J : Set c.S.Fine)
include hc hp hw hd

open Arr Ob LineAction

include hl in
lemma hor_incl [ChartTheory] (Q : Pack F L) (q) (m : AG.Line c.X) :
    ∃ P : Pack F L,
      P.tgt = (d.unary (.hor q) J).obj m * (p.P*Q).tgt ∧
      P.Tight (p.H q m * (p.P*Q)) (c.B.incl (l.cut J) * (p.P*Q).base.id) ∧
      (c.B.incl (l.cut J) * (p.P*Q).base.id).Mono := by
  let i := c.B.incl (l.cut J)
  let r := l.cutProj J
  have h := hl.unary (.hor q) J
  have hd₁ : D.IRetract ((d.unary (.hor q) J).obj m) (p.H q m).tgt i r := by
    rw [hp.tgt_hor, hd.pre, ← h.onEvent_obj]
    exact h.onEvent.obj m
  have hd₂ := hd₁.mul (IRetract.refl (p.P*Q).bundle)
  rw [← Pack.tgt_mul] at hd₂
  have eq : i ⊚ r = l.proj J := l.comp_cutProj J
  have base : p.P.base = c.B := by rw [Pack.base,hp.tgt,hc.gen]
  have he : (p.H q m * (p.P*Q)).Graph (p.H q m * (p.P*Q))
      (i * (p.P*Q).base.id ⊚ r * (p.P*Q).base.id) := by
    rw [← comp_mul_id, eq, Pack.base_mul, base, Ob.id_mul, ← mul_assoc, ← mul_assoc]
    · exact (hw.hor q m J).mul (Pack.Graph.id Q)
    · exact hd₁.proj.on.tgt.trans hd₁.inc.on.src.symm
  obtain ⟨P,e,hP⟩ := he.retract hd₂
  exact ⟨P,e,hP,hd₂.gen.mono⟩

variable [F.Here] [Shifted L] [Φ.Optimal]

lemma vert_block (q) :
    (∀ m, R.Ready (p.shift q) (p.P.pre (l.cut J))
      (fun z => (d.unary (.vert q z) J).obj m)) ∧
    ∀ (m n : AG.Line c.X) t, t ∈ (n-m).sects →
      ∃ g, (p.P.pre (l.cut J)).Graph (p.P.pre (l.cut J)) g ∧
        ∀ z, D.η.arr ((d.unary (.vert q z) J).map m n t) = g := by
  have w := hw.wit J
  have rd m : R.Ready (p.shift q) (p.P.pre (l.cut J))
      (fun z => (d.unary (.vert q z) J).obj m) := by
    simp only [hd.pre]
    exact (hp.ready q m).pre w ((hd.unary _ J).reg m)
  refine ⟨rd, ?_⟩
  intro m n t ht
  let i := c.B.incl (l.cut J)
  have mono : i.Mono := mono_incl ..
  have tight : (p.P.pre (l.cut J)).Tight p.P i := by
    simpa only [Pack.base, hp.tgt, hc.gen] using w.incl
  let f z := D.η.arr ((d.unary (.vert q z) J).map m n t)
  obtain ⟨g,hg,e⟩ := hp.map_vert q m n ht
  have eq z : i ⊚ f z = g ⊚ i := by rw [← e z]; exact hd.map _ J _ _ ht
  let B := (p.P.pre (l.cut J)).base
  have ty z : f z :ₒ B ⟶ B := by
    have a := D.η.arr_on ((d.unary (.vert q z) J).map_on m n t)
    rw [(rd m).eta z, (rd n).eta z] at a
    exact a
  refine ⟨f 1, tight.cancel_mono mono (ty 1) ?_, fun z => mono.cancel
    ((ty z).tgt.trans tight.on.src.symm) ((ty 1).tgt.trans tight.on.src.symm)
    ((eq z).trans (eq 1).symm)⟩
  rw [eq]
  exact hg.comp tight.graph

variable [ChartTheory]
include hl

lemma padded_visible {Q : Pack F L} (hn : Q.NL) (ψ : ℍˣ → ℍˣ) :
    Visible R (fun ρ => (d.unary (ρ.remap ψ id) J).amp (p.P*Q).tgt) := by
  let T := p.P * Q
  have idT := Pack.Graph.id T
  constructor
  · intro q
    let r := ψ q
    let i := c.B.incl (l.cut J)
    choose P tgt tight mono using hor_incl hc hp hl hw hd J Q r
    refine ⟨P, tgt, ?_⟩
    intro m n t ht
    let f := D.η.arr ((d.unary (.hor r) J).map m n t)
    let g := D.η.arr ((c.F (.hor r)).map m n t)
    let f' := D.η.arr (((d.unary (.hor r) J).amp T.tgt).map m n t)
    have eq : f' = f * T.base.id := by
      unfold f'
      rw [amp_map, D.η.arr_mul, D.η.arr_idT]
      all_goals exact D.η.dom_all _
    have hmap : i ⊚ f = g ⊚ i := hd.map _ J m n ht
    have ty : f' :ₒ (P m).base ⟶ (P n).base := by
      rw [Pack.base, Pack.base, tgt, tgt]
      exact D.η.arr_on (map_on ..)
    refine (tight n).cancel_mono (mono n) ty ?_
    have gen := hc.over (.hor r)
    have fi : f.tgt = i.src := by
      dsimp only [f, i]
      rw [D.η.tgt_arr, tgt_map, hd.pre,
        ((hd.unary _ J).reg n).eta_pre, gen, src_incl]
    have ig : i.tgt = g.src := by
      dsimp only [i,g]
      rw [D.η.src_arr, src_map, gen, tgt_incl]
    change (P m).Graph _ (i * T.base.id ⊚ f')
    rw [eq, ← comp_mul_id fi, hmap, comp_mul_id ig]
    exact ((hp.map_hor r m n ht).mul idT).comp (tight m).graph
  · intro q
    obtain ⟨rd, g⟩ := vert_block hc hp hw hd J (ψ q)
    refine ⟨_, _, fun m => (rd m).mul (R.blank (hp.nl.mul hn)), ?_⟩
    intro m n t ht
    obtain ⟨f,hf,e⟩ := g m n t ht
    refine ⟨_, hf.mul idT, fun z => ?_⟩
    change D.η.arr (((d.unary (.vert (ψ q) z) J).amp T.tgt).map m n t) = _
    rw [amp_map, D.η.arr_mul, D.η.arr_idT, e z]
    all_goals exact D.η.dom_all _

lemma pad [W.Scaled] (g : Gauges c.S (ZSeq G ι)) : CanPad d g (Visible R) := by
  intro J hJ
  have hr : 0 < D.r p.P.tgt := by
    change 0 < (D.η.ob p.P.tgt).rk
    rw [hp.tgt, hc.gen]
    exact hc.pos
  obtain ⟨Q,nl,e⟩ := spectator F L (inv_pos.mpr (mul_pos hJ.pos hr))
  refine ⟨_, (hp.nl.mul nl).neutral, ?_, padded_visible hc hp hl hw hd J nl⟩
  rw [Pack.tgt_mul, D.r_mul, ← mul_assoc, e, mul_inv_cancel₀ (mul_pos hJ.pos hr).ne']

end

public theorem padding [BareTheory.{1}] [ChartTheory] : PadThm where
  pad := by
    intros
    rename_i hc hp hl hw hd _
    exact pad hc hp hl hw hd _

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
