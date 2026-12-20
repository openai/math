module

public import OAI.NumberTheory.BSD.C10.Stage.Template
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C09.Quaternion.Calculus

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External
open scoped Matrix Matrix.Norms.Frobenius Quaternion Topology NNReal

variable {Ω Λ : Sample} {I J : Idx}

namespace XStage

variable (s : XStage I Ω)

theorem lipschitz_varX {Y : Type*} [PseudoMetricSpace Y] {f : QHerm s.A → Y}
    (hf : LocallyLipschitzOn {X | s.p.OK X} f)
    {K} (hK : IsCompact K) (h : ∀ Z ∈ K, s.Legal Z) :
    ∃ C, ∀ x : Ω, LipschitzOnWith C (fun Z => f (s.varX Z x)) K := by
  have hc := (hK.prod isCompact_univ).image s.continuous_varX
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc (hf.mono (by
    rintro _ ⟨p,hp,rfl⟩
    exact h p.1 hp.1 p.2))
  let L := QHerm.congCLM s.B
  refine ⟨C * ‖L‖₊, fun x => hC.comp (f := fun Z => s.varX Z x) ?_
    (fun Z hZ => ⟨(Z,x), ⟨hZ, Set.mem_univ _⟩, rfl⟩)⟩
  refine fun Z _ W _ => ?_
  simp only [varX, edist_add_left]
  exact L.lipschitzWith Z W

theorem locallyLipschitzOn_mean {f : QHerm s.A → ℝ}
    (hf : LocallyLipschitzOn {X | s.p.OK X} f) :
    LocallyLipschitzOn {Z | s.Legal Z} fun Z => Ω.mean fun x => f (s.varX Z x) := by
  intro Z hZ
  obtain ⟨K,hK,hi,h⟩ := exists_compact_subset s.isOpen_legal hZ
  obtain ⟨C,hC⟩ := s.lipschitz_varX hf hK (fun _ hz => h hz)
  exact ⟨C,K,nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hi), Ω.lipschitzOnWith_mean hC⟩

end XStage

variable [DSL] {e : Engine} [e.Good] [e.N.CenterBasic] {E F : e.External}

namespace XStage

variable (s : XStage I Ω)

theorem rho_top (Z : QHerm I) :
    s.rho Z (⊤ : Formula e s.cfg E) = E.lim.vol :=
  s.rho_top_of_pos Z e.sec_pos

theorem rho_const (Z : QHerm I) (u : E.Cut) :
    s.rho Z (.const e _ u) = len u.lim :=
  s.rho_const_of_pos Z e.sec_pos u

end XStage

variable [e.N.SpreadBase]

namespace XStage

variable (s : XStage I Ω)

theorem rho_locallyLipschitzOn (u : Formula e s.cfg E) :
    LocallyLipschitzOn {Z | s.Legal Z} (fun Z => s.rho Z u) :=
  s.locallyLipschitzOn_mean (s.p.rank_locallyLipschitzOn u)

theorem rho_continuousOn (u : Formula e s.cfg E) :
    ContinuousOn (fun Z => s.rho Z u) {Z | s.Legal Z} :=
  (s.rho_locallyLipschitzOn u).continuousOn

theorem rho_continuousAt (u : Formula e s.cfg E) {Z} (hZ : s.Legal Z) :
    ContinuousAt (fun W => s.rho W u) Z :=
  (s.rho_continuousOn u).continuousAt hZ.eventually

theorem rank_continuous {Z} (hZ : s.Legal Z) (u : Formula e s.cfg E) :
    Continuous (fun x => s.p.rank (s.varX Z x) u) :=
  (s.p.rank_continuousOn u).comp_continuous (s.continuous_varX_right Z) hZ

theorem rank_integrable {Z} (hZ : s.Legal Z) (u : Formula e s.cfg E) :
    MeasureTheory.Integrable (fun x => s.p.rank (s.varX Z x) u) Ω.law :=
  Ω.integrable_cont (s.rank_continuous hZ u)

theorem rank_continuous_zero (u : Formula e s.cfg E) :
    Continuous (fun x => s.p.rank (s.X x) u) := by
  simpa using s.rank_continuous s.legal_zero u

theorem rho_antitone (u : Formula e s.cfg E) {Z W} (hZ : s.Legal Z) (h : Z ≤ W) :
    s.rho W u ≤ s.rho Z u :=
  Ω.mean_mono (s.rank_continuous (hZ.mono h) u) (s.rank_continuous hZ u)
    (fun x => s.p.rank_antitone u (hZ x) (s.varX_mono h x))

namespace Emb

variable {s} {t : XStage I Ω}

theorem rank_tr (f : s.Emb t) {Z} (hZ : t.Legal Z) (x : Ω)
    (u : Formula e s.cfg E) :
    t.p.rank (t.varX Z x) (u.tr f.hom) = s.p.rank (s.varX Z x) u := by
  rw [f.emb.rank_tr (hZ x), f.varX]

theorem rho_tr (f : s.Emb t) {Z} (hZ : t.Legal Z) (u : Formula e s.cfg E) :
    t.rho Z (u.tr f.hom) = s.rho Z u :=
  Ω.mean_congr fun x => f.rank_tr hZ x u

end Emb

namespace Aligned

variable {s} {t : XStage J Λ} {f : s.p.Emb t.p} {M : Matrix I J ℍ} {π : Λ → Ω}

theorem rank_tr (h : s.Aligned t f M π) {Z} (hZ : t.Legal Z) (x : Λ)
    (u : Formula e s.cfg E) :
    t.p.rank (t.varX Z x) (u.tr f.hom) = s.p.rank (s.varX (Z.cong M) (π x)) u := by
  rw [f.rank_tr (hZ x), h.varX]

theorem rho_tr (h : s.Aligned t f M π) {Z} (hZ : t.Legal Z) (u : Formula e s.cfg E) :
    t.rho Z (u.tr f.hom) = s.rho (Z.cong M) u :=
  (Λ.mean_congr fun x => h.rank_tr hZ x u).trans
    (Λ.mean_pull Ω h.law (s.rank_integrable (h.legal hZ) u))

variable {a : I → J}

theorem rank_tr_sub (h : s.Aligned t f (qpush a)ᴴ π) {Z} (hZ : t.Legal Z) (x : Λ)
    (u : Formula e s.cfg E) :
    t.p.rank (t.varX Z x) (u.tr f.hom) = s.p.rank (s.varX (Z.submatrix a) (π x)) u := by
  rw [h.rank_tr hZ, cong_qpushH]

theorem rho_tr_sub (h : s.Aligned t f (qpush a)ᴴ π) {Z} (hZ : t.Legal Z)
    (u : Formula e s.cfg E) :
    t.rho Z (u.tr f.hom) = s.rho (Z.submatrix a) u := by
  rw [h.rho_tr hZ, cong_qpushH]

end Aligned
end XStage

namespace XSystem

variable (S : XSystem e Ω) {i j : S.Sel}

theorem rank_lift (h : i ≤ j) {Z} (hZ : (S.space j I).Legal Z) (x)
    (u : S.Tpl i I E) :
    (S.space j I).p.rank ((S.space j I).varX Z x) (S.lift h u) =
      (S.space i I).p.rank ((S.space i I).varX Z x) u := by
  rw [lift_apply, PConfig.rank_grow (r := 1), mul_one, (S.stepPow h I).rank_tr hZ]
  simp only [total_vol, mul_one]

theorem rho_lift (h : i ≤ j) {Z} (hZ : (S.space j I).Legal Z)
    (u : S.Tpl i I E) :
    (S.space j I).rho Z (S.lift h u) = (S.space i I).rho Z u :=
  (Ω.pow I).mean_congr fun x => S.rank_lift h hZ x u

theorem rank_push (a : I ↪ J) (p : E.Slot F) {Z} (hZ : (S.space i J).Legal Z) (x)
    {r : ℝ} (hv : F.lim.vol = E.lim.vol * r) (u : S.Tpl i I E) :
    (S.space i J).p.rank ((S.space i J).varX Z x) (S.push i a p u) =
      (S.space i I).p.rank ((S.space i I).varX (Z.submatrix a) (fun n => x (a n))) u * r := by
  rw [push_apply, PConfig.rank_grow, ((S.stage i).aligned_inj I J a).rank_tr_sub hZ]
  simpa only [total_vol] using hv

theorem rho_push (a : I ↪ J) (p : E.Slot F) {Z} (hZ : (S.space i J).Legal Z)
    {r : ℝ} (hv : F.lim.vol = E.lim.vol * r) (u : S.Tpl i I E) :
    (S.space i J).rho Z (S.push i a p u) =
      (S.space i I).rho (Z.submatrix a) u * r := by
  rw [push_apply, XStage.rho_grow, ((S.stage i).aligned_inj I J a).rho_tr_sub hZ]
  simpa only [total_vol] using hv

namespace Widen

variable {S} {t : XStage I (Ω.pow I)}
    {f : (S.space i I).Emb t} (w : S.Widen f F)

theorem rank_capture {Z} (hZ : (S.space w.j I).Legal Z) (x)
    (u : Formula e t.cfg (S.total i I E ⊗ₓ F)) :
    (S.space w.j I).p.rank ((S.space w.j I).varX Z x) (w.capture u) =
      t.p.rank (t.varX Z x) u / F.lim.vol := by
  rw [capture_apply, div_eq_mul_inv, PConfig.rank_grow _ _ _ (w.vol E),
    w.emb.rank_tr hZ]

theorem rho_capture {Z} (hZ : (S.space w.j I).Legal Z)
    (u : Formula e t.cfg (S.total i I E ⊗ₓ F)) :
    (S.space w.j I).rho Z (w.capture u) = t.rho Z u / F.lim.vol := by
  rw [capture_apply, div_eq_mul_inv, XStage.rho_grow _ _ _ (w.vol E),
    w.emb.rho_tr hZ]

end Widen
end XSystem
end OAI.NumberTheory.BSD.C10
