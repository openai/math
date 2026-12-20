module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Clamp
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Append
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# The jump along positive rays

Build a query on fresh anchors with a prescribed link, width, and coefficient
of variation. This realizes jumps along an entire ray by template ranks,
and gives antitonicity for both finite and limiting jumps.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Filter

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

namespace RayConstruction

variable [Fintype D]

def ones : QCol D := .ofMatrix (Matrix.of fun _ _ => 1)

lemma ones_ne [Nonempty D] : (ones : QCol D) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty D›
  intro h
  simpa [ones] using congrArg (fun z : QCol D => z i ()) h

lemma fit (a : D → C) (x : QCol D) :
    ∃ P : QMat D D, P.Colored a a ∧ P * (ones : QCol D) = x := by
  classical
  refine ⟨.diag (fun i => x i ()), ⟨?_, fun _ _ => trivial⟩, ?_⟩
  · intro i j hij
    by_contra he
    exact hij (by rw [QMat.diag_apply, ite_eq_right (ne_of_apply_ne _ he)])
  · exact QMat.ext fun i _ => by simp [QMat.diag_mul_apply, ones]

variable (s) {G : Geo Ω a}

/-- Query on all appended rows. -/
lemma use_append (A : G.Append a) (t : ℝ)
    (hb : 0 ≤ s.a * A.bot.quad ones + t)
    {x w : QCol D} (hx : A.cross * (ones : QCol D) = G.B * x) (hw : A.B.adj * (ones : QCol D) = w) :
    ∃ v : Ind A.geo.I, A.extension.pe.Fresh v.ask ∧
      v.b = s.a * A.bot.quad ones + t ∧ A.geo.B.adj * v.col = w ∧
      Linked s A.extension v 0 x t := by
  let v : Ind (G.I ⊕ D) := ⟨Sum.elim 0 (fun _ => .std 1), _, _, hb, le_rfl⟩
  have hcol : v.col = QMat.vcat 0 ones :=
    QMat.ext (by rintro (i|i) j <;> simp [v, Ind.col, ones])
  have hc (ω) : A.geo.cov 0 ω = (G.cov 0 ω).block A.cross A.bot := by
    simp [A.geo_cov]
  refine ⟨v, ⟨fun j => ⟨j, rfl⟩, fun _ => rfl⟩, rfl, ?_, A.geo.zero_mem_dom, fun ω => ?_, fun ω => ?_⟩
  · change (G.B.vcat A.B).adj * v.col = _
    rw [hcol, ← hw]
    hmat
  · rw [hc]
    change QMat.select Sum.inl * (((G.cov 0 ω).block A.cross A.bot).mat * v.col) = _
    rw [hcol, ← hx]
    hmat
  · rw [Kit.M, hc]
    suffices ((G.cov 0 ω).block A.cross A.bot).quad v.col = A.bot.quad ones by
      rw [this]
    rw [hcol]
    hmat

lemma exists_link [Nonempty D] {Z} (hZ : Z ∈ G.dom)
    (x : QCol D) (t : ℝ) (w : QCol D) (b : ℝ) :
    ∃ (H : Geo Ω a) (e : G.Ext H) (v : Ind H.I), e.pe.Fresh v.ask ∧
      b ≤ v.b ∧ H.B.adj * v.col = w ∧ Linked s e v Z x t := by
  let x₀ := x - Z.mat * w
  let t₀ := t + s.a * Z.quad w
  obtain ⟨P, hP, hPx⟩ := fit a x₀
  obtain ⟨W, hW, hWw⟩ := fit a w
  have hex := Geo.Append.of_large G (Y := 0) (G.B_color.mul hP)
    QMat.Graded.zero hW.adj hZ
  have hlim : Tendsto (fun u => (s.a : ℝ) * (u * ‖(ones : QCol D)‖ ^ 2) + t₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (.const_mul_atTop (by exact_mod_cast s.pos)
      (tendsto_id.atTop_mul_const (pow_pos (norm_pos_iff.mpr ones_ne) _)))
  obtain ⟨u, hb, A, hc, hy, hw, hz⟩ :=
    ((hlim.eventually (eventually_ge_atTop (max 0 b))).and hex).exists
  have hb' : max 0 b ≤ (s.a : ℝ) * A.bot.quad ones + t₀ := by
    rw [hy, zero_add, HMat.smul_quad, HMat.one_quad]; exact hb
  obtain ⟨v, hf, hv, hvw, hl⟩ := use_append s A t₀ (max_le_iff.mp hb').1
    (x := x₀) (w := w) (by rw [hc, QMat.mul_assoc, hPx]) (by rwa [hw, QMat.adj_adj])
  refine ⟨_, _, v, hf, (max_le_iff.mp hb').2.trans_eq hv.symm, hvw, ?_⟩
  simpa [x₀, t₀] using hl.shift hvw (Y := Z) (by simpa using hz)

end RayConstruction

public section
namespace Stage

variable [s.Law] [Finite D] [Nonempty D] {ι : Type} [Fintype ι]
  (S : Stage s Ω a) {p : Pens ι S.Tpl} (hp : p.Nonneg)
  {l : ℝ} (hl : 0 < l) {Z} (hZ : Z ∈ S.dom)
include hp hl hZ

lemma jump_ray (A : S.Tpl) (x : QCol D) (t : ℝ) (w : QCol D) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (U : S.Tpl → T.Tpl), Monotone U ∧
      (∀ B, A ≤ B → U B ≤ e.lift B) ∧ Z ∈ T.dom ∧
      ∀ Y, 0 ≤ Y → ∀ B, A ≤ B →
        S.jump p l A B (Z + Y) (x + Y.mat * w) (t - s.a * Y.quad w) =
          l * T.ρ (Z + Y) (U B) := by
  let := Fintype.ofFinite D
  obtain ⟨H, e, v, hf, hb, hw, h⟩ :=
    RayConstruction.exists_link s hZ x t w (l + p.mass)
  obtain ⟨T, f, U, hm, hu, he⟩ := S.link_jump hp hl A e hf hb
  exact ⟨T, f, U, hm, hu, (he Z x t h).1, fun _ hy =>
    (he _ _ _ (h.shift hw (H.mem_dom_of_le h.dom (le_add_of_nonneg_right hy)))).2⟩

lemma jump_anti {A B : S.Tpl} (hle : A ≤ B)
    (x : QCol D) (t : ℝ) (w : QCol D) {Y : HMat D} (hy : 0 ≤ Y) :
    S.jump p l A B (Z + Y) (x + Y.mat * w) (t - s.a * Y.quad w) ≤ S.jump p l A B Z x t := by
  obtain ⟨T, _, U, _, _, hz, he⟩ := S.jump_ray hp hl hZ A x t w
  have h := he 0 le_rfl B hle
  simp at h
  rw [he Y hy B hle, h]
  have hz' : Z ≤ Z + Y := le_add_of_nonneg_right hy
  exact mul_le_mul_of_nonneg_left
    (T.antitoneOn_ρ (U B) hz (T.mem_dom_of_le hz hz') hz') hl.le

lemma jumpLim_anti [s.CostLimit] {K T A B : S.Tpl} (hK : K ≤ T) (hle : A ≤ B)
    (x : QCol D) (t : ℝ) (w : QCol D) {Y : HMat D} (hy : 0 ≤ Y) :
    S.jumpLim K T p l A B (Z + Y) (x + Y.mat * w) (t - s.a * Y.quad w) ≤
      S.jumpLim K T p l A B Z x t := by
  have hZ' := S.mem_dom_of_le hZ (le_add_of_nonneg_right hy)
  refine le_of_tendsto_of_tendsto (S.tendsto_jump hZ' _ hp _ hK hl.le A B)
    (S.tendsto_jump hZ _ hp _ hK hl.le A B) ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_add_eq_add_sub]
  exact S.jump_anti ((hp.push hr K).push hr T) hl hZ hle x _ w hy

end Stage
end
end OAI.NumberTheory.BSD.RADCOM.C10
