module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-! Controlled families of spokes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {w w' : I → Spoke}

/-- A family at a fixed level with controlled time support and derivatives. -/
structure Ctrl (u : I → ℝ) (w : I → Spoke) : Prop where
  level : ∃ F, ∀ i, (w i).AtLevel F
  radius : ∃ L : I → ℝ, Lin u L ∧ ∀ i g t, 0 < w i g t → |t| ≤ L i
  deriv (k : ℕ) : ∃ C : I → ℝ, ExpLin u C ∧ ∀ i g t, |iteratedDeriv k (w i g) t| ≤ C i

namespace Ctrl

lemma valid (h : Ctrl u w) (i) : (w i).Valid :=
  h.level.imp fun _ a => a i

lemma short (h : Ctrl u w) : Seam.Short u (fun i => (w i).seam) := by
  obtain ⟨L,hL,b⟩ := h.radius
  refine ⟨L,hL,fun i z hz => b i z.g z.t ?_⟩
  exact ((w i z.g).nonneg z.t).lt_of_ne' (by simpa [(h.valid i).apply] using hz)

lemma deriv_chain (h : Ctrl u w) (k : ℕ) :
    ∃ C : I → ℝ, ExpLin u C ∧ ∀ i l, l ≤ k →
      ∀ g t, |iteratedDeriv l (w i g) t| ≤ C i := by
  induction k with
  | zero => simpa using h.deriv 0
  | succ k ih =>
    obtain ⟨C,hC,b⟩ := ih
    obtain ⟨D,hD,e⟩ := h.deriv (k+1)
    refine ⟨_, hC.max hD, fun i l hl g t => ?_⟩
    rcases lt_or_eq_of_le hl with hl|rfl
    · exact le_max_of_le_left (b i l (by omega) g t)
    exact le_max_of_le_right (e i g t)

private lemma raw {w : Spoke} (h : w.Valid) (g) :
    w.profile.rawFibers g = w g := funext fun t => h.apply ⟨t,g⟩

lemma seam (h : Ctrl u w) : Controlled u (fun i => (w i).seam) := by
  refine h.short.controlled (a := -(1/2)) (h.level.imp fun _ l i => (l i).seam)
    ⟨fun i => (w i).decay _, fun k => ?_⟩
  obtain ⟨C,hC,b⟩ := h.deriv_chain k
  refine Seam.expLin_norm_of_le ((ExpLin.const u (3^k)).mul hC) (fun i => ?_)
  simp only [seam_toProfile]
  refine (Profile.decayNorm_le_raw ?_ k).trans ?_
  · convert ((w i).decay (1/2)).rawFibers using 1
    ring
  · gcongr
    rw [neg_add_cancel]
    apply P1.decayNorm_le
    · exact le_trans (abs_nonneg _) (b i k le_rfl 1 0)
    intro l hl g t
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
      raw (h.valid i)] using b i l hl g t

lemma of_seam (hv : ∀ i, (w i).Valid)
    (hp : Controlled u (fun i => (w i).seam))
    (hs : Seam.Short u (fun i => (w i).seam)) : Ctrl u w where
  level := hp.seam_level.imp fun F hh i g g' h => by
    ext t
    simpa only [seam_toProfile, (hv i).apply] using
      hh i (show F.resTime ⟨t,g⟩ = F.resTime ⟨t,g'⟩ from TimeType.ext rfl h)
  radius := hs.imp fun _ => And.imp_right fun b i g t ht => b i ⟨t,g⟩ (by
    simpa only [seam_toProfile, (hv i).apply] using ht.ne')
  deriv k := ⟨_, (ExpLin.const u (3^k)).mul ((hp.seam_decay_of_le le_rfl).norm k),
    fun i g t => by
      apply le_trans _ (((w i).decay (1/2)).norm_rawFibers k)
      simpa only [sub_self, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs,
        raw (hv i)] using (((w i).decay (1/2)).rawFibers.le_norm (le_refl k) g t)⟩

lemma const (u : I → ℝ) {w : Spoke} (h : w.Valid) : Ctrl u (fun _ => w) :=
  of_seam (fun _ => h) (.const ..) (.const _ w.compact)

lemma zero (u : I → ℝ) : Ctrl u (fun _ => 0) := const u valid_zero

lemma reindex (h : Ctrl u w) (r : J → I) (hr : Lin v (u ∘ r)) :
    Ctrl v (fun j => w (r j)) :=
  of_seam (fun _ => h.valid _) (h.seam.reindex r hr) (h.short.reindex r hr)

lemma comp (h : Ctrl u w) (r : J → I) : Ctrl (fun j => u (r j)) (fun j => w (r j)) :=
  h.reindex r (Lin.refl _)

lemma mono (h : Ctrl u w) {v : I → ℝ} (hv : Lin v u) : Ctrl v w := h.reindex id hv

lemma congr (h : Ctrl u w) (e : ∀ i, w i = w' i) : Ctrl u w' := funext e ▸ h

lemma ite (h : Ctrl u w) (h' : Ctrl u w') (p : I → Prop) [DecidablePred p] :
    Ctrl u (fun i => if p i then w i else w' i) := by
  refine of_seam ?_ ((h.seam.ite h'.seam p).congr ?_) (h.short.of_support₂ h'.short ?_)
  · intro i; split <;> [exact h.valid i; exact h'.valid i]
  · intro i; split <;> rfl
  intro i z e e'
  split <;> assumption

lemma zoom (h : Ctrl u w) {z : I → ℝ} (hz : ExpLin u z)
    (e : ∀ i, Zoom (z i) (w i) (w' i)) : Ctrl u w' :=
  of_seam (fun i => (e i).valid (h.valid i)) ((h.seam.seam_smul hz).congr fun i => (e i).seam.symm)
    (h.short.of_support fun i _ he => by rw [(e i).seam]; simp only [Seam.toProfile_smul,
      Profile.smul_apply, he, mul_zero])


lemma endpoints (h : Ctrl u w) : Lin u (fun i => (w i).lo) ∧ Lin u (fun i => (w i).hi) := by
  obtain ⟨L,hL,b⟩ := h.radius
  have B (i) : |(w i).lo| ≤ |L i| ∧ |(w i).hi| ≤ |L i| := by
    by_cases hz : w i = 0
    · simp [hz]
    have T := times_nonempty.mpr hz
    have lo : - |L i| ≤ (w i).lo := le_csInf T (by
      rintro t ⟨g,p⟩; exact (abs_le.mp ((b i g t p).trans (le_abs_self _))).1)
    have hi : (w i).hi ≤ |L i| := csSup_le T (by
      rintro t ⟨g,p⟩; exact (abs_le.mp ((b i g t p).trans (le_abs_self _))).2)
    have lh := (h.valid i).lo_le_hi
    exact ⟨abs_le.mpr ⟨lo, lh.trans hi⟩, abs_le.mpr ⟨lo.trans lh, hi⟩⟩
  exact ⟨hL.abs.of_le' (fun i => (B i).1), hL.abs.of_le' (fun i => (B i).2)⟩

lemma lo (h : Ctrl u w) : Lin u (fun i => (w i).lo) := h.endpoints.1

lemma hi (h : Ctrl u w) : Lin u (fun i => (w i).hi) := h.endpoints.2

lemma span (h : Ctrl u w) : Lin u (fun i => (w i).span) := h.hi.sub h.lo

end Ctrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke
