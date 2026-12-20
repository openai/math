module

public import OAI.NumberTheory.BSD.C10.Variation.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Query.API
import OAI.NumberTheory.BSD.C10.Variation.Launch
import OAI.NumberTheory.BSD.C10.Variation.Station
import OAI.NumberTheory.BSD.C10.Match.Lit
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C10.Outer.Basic
import OAI.NumberTheory.BSD.C10.Project.Rays
import OAI.NumberTheory.BSD.C10.Seat.Transfer
import OAI.NumberTheory.BSD.C10.Stage.Return

noncomputable section
namespace OAI.NumberTheory.BSD.C10.Var

open ShaFiniteness HeckeWeil.AR Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {e : Engine} {Ω : Sample} {X : XSystem e Ω}
  {M : Stage} [M.Tensor] [M.Full] {P : Carrier e.L M}
  {O : Outer X P} [O.Good] {π : P.Profile}
  {I : Idx} [Nonempty I] {E : e.External}

private def station (O : Outer X P) (I : Idx) (E : e.External) (j : X.Sel) :
    Station I (P.cube I E.lim).Cut (X.Tpl j I E) :=
  ⟨O.embed j,(X.space j I).rho,(X.space j I).W⟩

-- Repeat of `Outer.Film.lit_embed` to limit imports
private theorem lit (hf : O.Film π) (j : X.Sel) :
    (X.space j I).Lit π (O.embed j (E := E)) :=
  ⟨hf.toSound,hf.reg_embed j,hf.F_embed j⟩

variable {Y : QHerm I}

variable [DSL] [e.Good] [e.N.Master]

private theorem ordinary (hf : O.Film π) (hY : 0 ≤ Y) (i : X.Sel) :
    (station O I E i).Ordinary Y ((π.D I E.lim).scalar Y hY) := by
  intro Z hZ
  obtain ⟨r⟩ := X.exists_return i I Z hZ
  refine ⟨_,(O.embed_mono r.j).comp r.mono,fun U =>
    ⟨(O.embed_mono r.j (r.map_le U)).trans_eq (O.embed_lift r.le U),
      hf.reg_embed r.j _, ((O.len_embed r.j _).trans (r.rho_zero U)).symm, fun c hc => ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin, hf.rate r.j (r.map U) hY hc] with t ht e
  change 0 < t at ht
  rw [r.rho ((X.space r.j I).legal_of_nonneg (smul_nonneg ht.le hY)), r.rho_zero] at e
  exact (div_lt_iff₀' ht).mpr e

omit [Nonempty I] in
private theorem lip (i : X.Sel) (U : X.Tpl i I E) :
    RadLip ((X.space i I).rho · U) :=
  (X.space i I).rho_locallyLipschitzOn U |>.mono
    (fun _ hz => (X.space i I).legal_of_nonneg hz) (show 0 ∈ Ici 0 from self_mem_Ici)

omit [Nonempty I] in
private theorem eff (i : X.Sel) (U : X.Tpl i I E) (d : QHerm I)
    (h : ∀ Z, 0 ≤ Z →
      HasDerivWithinAt (fun t : ℝ => (X.space i I).rho (t • Z) U) ⟪d,Z⟫ (Ici 0) 0) :
    effective ((X.space i I).rho · U) Y = ⟪d,Y⟫ := by
  refine (lip i U).effective_eq (innerSL ℝ d) (fun Z hZ => ?_) Y
  simpa only [zero_smul, innerSL_apply_apply] using Project.hasRightDeriv_iff.mp (h Z hZ)

omit [Nonempty I] in
private theorem eff_line (i : X.Sel) (U : X.Tpl i I E) (d : QHerm I)
    (h : ∀ Z, HasLineDerivAt ℝ ((X.space i I).rho · U) ⟪d,Z⟫ 0 Z) :
    effective ((X.space i I).rho · U) Y = ⟪d,Y⟫ := by
  refine eff i U d fun Z _ => HasDerivAt.hasDerivWithinAt ?_
  simpa only [HasLineDerivAt, zero_add] using h Z

private theorem recover (hf : O.Film π) (j : X.Sel) (Y : QHerm I)
    {u} (hu : (π.D I E.lim).reg u) {ε} (hε : 0 < ε) :
    ∀ᶠ i : Ici j in atTop, ∃ V : X.Tpl i I E, dist (O.embed i.val V) u < ε ∧
      dist (effective ((X.space i.val I).rho · V) Y) ⟪(π.D I E.lim).d u,Y⟫ < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (continuous_id.inner continuous_const |>.continuousAt
      (x := (π.D I E.lim).d u) (f := fun d => ⟪d,Y⟫)) ε hε
  obtain ⟨k,jk,V,d,v,ve,de,_⟩ := hf.approx j I E hu (lt_min hε hδ)
  filter_upwards [eventually_ge_atTop (⟨k,jk⟩ : Ici j)] with i hi
  change k ≤ i.val at hi
  refine ⟨X.lift hi V, (O.embed_lift hi V) ▸ (lt_min_iff.mp ve).1, ?_⟩
  rw [effective_congr (r' := ((X.space k I).rho · V)),
    eff k V d (fun _ hZ => v.deriv hZ)]
  · exact h (lt_min_iff.mp de).2
  · filter_upwards [((X.space i.val I).legal_zero.eventually).filter_mono nhdsWithin_le_nhds]
      with Z hZ using X.rho_lift hi hZ V

variable [QueryAPI] [e.Queryable]

private theorem charged (hf : O.Film π) (hY : 0 ≤ Y) (i : X.Sel) :
    (station O I E i).Charged e.a Y ((π.D I E.lim).scalar Y hY) := by
  intro x v b p l A hl Z hZ
  obtain ⟨j,ij,f,m,F⟩ := launch_capture X i x v b p l A hl
  obtain ⟨g,n,G⟩ := ordinary hf hY j Z hZ
  refine ⟨_,n.comp m, fun C hC =>
    ⟨(G (f C)).1.trans ((O.embed_mono j (F C hC).1).trans_eq (O.embed_lift ij C)),
      (G (f C)).2.congr hY hZ (F C hC).2⟩⟩

private theorem basic (hf : O.Film π) (hY : 0 ≤ Y) (i : X.Sel) :
    (station O I E i).Basic e.a Y ((π.D I E.lim).scalar Y hY) where
  lip := lip i
  cont U := ((X.space i I).rho_continuousOn U).mono fun _ => (X.space i I).legal_of_nonneg
  val U V Z := (X.space i I).rho_val Z U V
  contV p := ((X.space i I).W_continuousOn p).mono fun _ => (X.space i I).legal_of_nonneg
  ok h x := (X.space i I).W_ok ((X.space i I).legal_of_nonneg h) x
  bdd := ⟨_,fun Z _ => (X.space i I).rho_le Z _⟩
  reg := hf.reg_embed i
  inf := O.embed_inf i
  sup := O.embed_sup i
  read U := (O.len_embed i U).symm
  ordinary := ordinary hf hY i
  charged := charged hf hY i

variable (hf : O.Film π)
  {m : QHerm I → ℝ} {j : X.Sel} {K T : X.Tpl j I E}
  (hc : (X.space j I).Caps m K T) (hm : GoodRank m)
  {A : M.Obj} {s : (P.cube I E.lim).Subquot A}
  (hk : O.embed j K = s.pull ⊥) (ht : O.embed j T = s.pull ⊤)
  {q : QHerm I} {D W}
  (ag : (Carrier.Seat.mk E.lim s q).Agrees π D W)
include hf hc hm hk ht ag

omit hm [DSL] [QueryAPI] [e.Good] [e.N.Master] [e.Queryable] in
private theorem mean (Y : QHerm I) :
    fderiv ℝ m 0 Y = m 0 * ⟪q,Y⟫ := by
  have c : (π.D I E.lim).d (s.pull ⊤) - (π.D I E.lim).d (s.pull ⊥) = A.vol • q :=
    ag.centered
  rw [hc.deriv (lit hf j), hc.rank_zero, ← O.len_embed j, ← O.len_embed j, hk, ht,
    s.len_pull, A.len_top, c, real_inner_smul_left]

omit ag [QueryAPI] [e.Queryable] in
private theorem ends (hY : 0 ≤ Y) :
    (station O I E j).Ends e.a m s.pull Y ((π.D I E.lim).scalar Y hY) K T :=
  ⟨hc.le, hk, ht, eff_line j K _ (hc.line_lo (lit hf j) hm),
    eff_line j T _ (hc.line_hi (lit hf j)),
    hc.rank.filter_mono nhdsWithin_le_nhds, hc.cap.filter_mono nhdsWithin_le_nhds⟩

private theorem stock (hY : 0 ≤ Y) :
    Stock e.a q m D W s.pull Y ((π.D I E.lim).scalar Y hY) atTop
      (fun i : Ici j => (station O I E i).canvas Y (X.lift i.2 K) (X.lift i.2 T)) := by
  have g : Station.House q m D W s.pull Y ((π.D I E.lim).scalar Y hY) (π.W I E.lim) :=
    ⟨hm,hf.regularUSC I E.lim Y hY,hY,ag.crops_scalar Y hY,ag.pressure⟩
  have : IsDirectedOrder (Ici j) := ⟨fun k l => by
    obtain ⟨u,a,b⟩ := exists_ge_ge k.1 l.1
    exact ⟨⟨u,le_trans k.2 a⟩,a,b⟩⟩
  refine ⟨g.usc,hY,g.crop,fun i => ?_,inferInstance,
    fun _ hu _ hε => recover hf j Y hu hε⟩
  exact (basic hf hY i).good
    (ends hf (hc.lift i.2) hm ((O.embed_lift i.2 K).trans hk) ((O.embed_lift i.2 T).trans ht) hY)
    (hf.W_embed i) g

private theorem conclusion (bx : BoxField e.a D W) :
    DualVariation e.a D W (generalized m - m 0 • contract e.a q) :=
  Theater.dual bx hm (mean hf hc hk ht ag) fun _ hY =>
    ⟨_,(stock hf hc hm hk ht ag hY).theater⟩

end OAI.NumberTheory.BSD.C10.Var

namespace OAI.NumberTheory.BSD.C10

public theorem variationAPI [DSL] [QueryAPI] : Variation where
  dual := by
    intro e _ _ _ Ω X M _ _ P O _ π hf I _ j E m K T hc hm A s hk ht q D W ag bx
    exact Var.conclusion hf hc hm hk ht ag bx

end OAI.NumberTheory.BSD.C10
