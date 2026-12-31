module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Run
import OAI.NumberTheory.Langlands.Tensor.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Record support and test support
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory Tensor
open scoped ENNReal RealInnerProductSpace

namespace Game

variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D]
variable {G : Game p X D} {c : LocalScene p N} {ap : Apt N}
variable {s : State c.D.data X} {g j d : Plane → ℝ}

def axis (t : ℝ) : Plane := ⟨0,t⟩

lemma site_axis (ap : Apt N) (t : ℝ) : ap.site (axis t) = (0,t) := by
  simp [Apt.site, axis]

lemma inner_axis (t : ℝ) (q : Plane) : ⟪axis t,q⟫ = t*q.im := by
  simp [Complex.inner, axis, mul_comm]

lemma atTime_sub_axis (ap : Apt N) (t : ℝ) (v : Plane) :
    ap.atTime t (v - axis t) = ap.site v := by
  simp [Apt.atTime, Apt.site, axis]

lemma record_le_id (c : LocalScene p N) (z) (x : X → D) :
    c.D.record z x ≤ c.D.record z id :=
  c.D.record_le z fun _ _ => congrArg x

/-- Record support from a finite set containing a vertical site. -/
def Sites (ap : Apt N) (c : LocalScene p N)
    (s : State c.D.data X) (x : X → D) (g : Plane → ℝ) : Prop :=
  ∃ (S : Finset Plane) (t : ℝ), axis t ∈ S ∧ g = suppFun S ∧
    ∀ v ∈ S, c.D.record (ap.site v) x ≤ s

namespace Sites

variable {x : X → D}

lemma center {t} (hc : c.D.record (0,t) x ≤ s) :
    Sites ap c s x (fun q => t*q.im) := by
  refine ⟨{axis t}, t, Finset.mem_singleton_self _, ?_, ?_⟩
  · funext; rw [suppFun_singleton, real_inner_comm, inner_axis]
  · simpa [site_axis]

lemma mono (h : Sites ap c s x g) {s'} (hle : s ≤ s') : Sites ap c s' x g := by
  obtain ⟨_,_,hS,rfl,h⟩ := h
  exact ⟨_,_,hS,rfl, fun v hv => (h v hv).trans hle⟩

lemma of_id (h : Sites ap c s id g) (x : X → D) : Sites ap c s x g := by
  obtain ⟨_,_,hS,rfl,h⟩ := h
  exact ⟨_,_,hS,rfl, fun v hv => (record_le_id ..).trans (h v hv)⟩

lemma insert (h : Sites ap c s x g) {v} (hc : c.D.record (ap.site v) x ≤ s) :
    Sites ap c s x (g ⊔ fun q => ⟪v,q⟫) := by
  classical
  obtain ⟨S,_,hS,rfl,h⟩ := h
  refine ⟨insert v S, _, Finset.mem_insert_of_mem hS, ?_, ?_⟩
  · funext
    rw [suppFun_insert ⟨_,hS⟩, real_inner_comm v, max_comm]; rfl
  · simpa only [Finset.forall_mem_insert] using And.intro hc h

lemma sup (h : Sites ap c s x g) {s' g'} (h' : Sites ap c s' x g') :
    Sites ap c (s ⊔ s') x (g ⊔ g') := by
  classical
  obtain ⟨S,_,hS,rfl,h⟩ := h
  obtain ⟨T,_,hT,rfl,h'⟩ := h'
  refine ⟨S ∪ T, _, Finset.mem_union_left _ hS, ?_, fun v hv => ?_⟩
  · exact funext fun q => (suppFun_union ⟨_,hS⟩ ⟨_,hT⟩ q).symm
  · rcases Finset.mem_union.mp hv with hv|hv
    · exact (h v hv).trans le_sup_left
    · exact (h' v hv).trans le_sup_right

end Sites

variable [VerticalSystem] [Nontrivial N]

namespace Run

variable (h : G.Run c ap s g j d)
include h

lemma sites : Sites ap c s id g := by
  induction h with
  | center => exact .center le_rfl
  | record _ _ ih => exact (ih.mono le_sup_left).insert le_sup_right
  | spectator _ _ ih => exact ih.mono le_sup_left
  | test _ _ _ _ _ _ _ _ ih => exact ih.mono le_sup_left
  | sup _ _ ih ih' => exact ih.sup ih'

lemma sideSites : Sites ap c s G.side d := by
  induction h with
  | center => exact .center (record_le_id ..)
  | record _ _ ih =>
    exact (ih.mono le_sup_left).insert ((record_le_id ..).trans le_sup_right)
  | spectator _ _ ih => exact (ih.mono le_sup_left).insert le_sup_right
  | test _ _ _ _ _ _ _ _ ih => exact ih.mono le_sup_left
  | sup _ _ ih ih' => exact ih.sup ih'

lemma g_le_j : g ≤ j := by
  induction h with
  | center => exact le_rfl
  | record _ _ ih => exact sup_le_sup_right ih _
  | spectator _ _ ih => exact ih
  | test _ _ _ _ _ _ _ _ ih => exact ih.trans le_sup_left
  | sup _ _ ih ih' => exact sup_le_sup ih ih'

lemma g_le_d : g ≤ d := by
  induction h with
  | center => exact le_rfl
  | record _ _ ih => exact sup_le_sup_right ih _
  | spectator _ _ ih => exact ih.trans le_sup_left
  | test _ _ _ _ _ _ _ _ ih => exact ih
  | sup _ _ ih ih' => exact sup_le_sup ih ih'

lemma origin : ∃ t, c.D.record (0,t) id ≤ s ∧ ∀ q : Plane, t*q.im ≤ g q := by
  obtain ⟨_,t,ht,rfl,hc⟩ := h.sites
  exact ⟨t, site_axis ap t ▸ hc _ ht,
    fun q => by rw [← inner_axis, real_inner_comm]; exact le_suppFun ht q⟩

lemma ig (hv : G.Valid) : Integrable g G.μ := by
  obtain ⟨_,_,_,rfl,_⟩ := h.sites
  exact hv.integrable_supp _

lemma iD (hv : G.Valid) : Integrable d G.μ := by
  obtain ⟨_,_,_,rfl,_⟩ := h.sideSites
  exact hv.integrable_supp _

lemma ij (hv : G.Valid) : Integrable j G.μ := by
  induction h with
  | center => exact hv.integrable_im.const_mul _
  | record _ _ ih => exact ih.sup (hv.integrable_inner _)
  | spectator _ _ ih => exact ih
  | test h t _ ht _ _ hi _ ih =>
    refine (ih.sup (hi.add (hv.integrable_im.const_mul t))).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sup_apply, Pi.add_apply, posPart_def, sup_add, zero_add]
    rw [← sup_assoc, sup_eq_left.mpr (((ht q).trans (h.g_le_j q)).trans le_sup_left)]
  | sup _ _ ih ih' => exact ih.sup ih'

variable [TestAPI] [Nonempty X] {t : ℝ}

omit h [Finite D] in
lemma profile_at (ht : c.Held s (0,t) id) {v}
    (he : c.D.record (ap.site v) id ≤ s) {r} (hr : Reading.Valid r) (q) :
    ENNReal.ofReal (⟪v,q⟫ - t*q.im) ≤ (c.spectrum s).profile ap t id r q := by
  rw [← inner_axis, ← inner_sub_left]
  rw [← atTime_sub_axis _ t] at he
  exact (c.spectrum s).profile_site ht (c.held_iff.mpr he) hr q

lemma profile_g (ht : c.Held s (0,t) id) {r} (hr : Reading.Valid r) (q) :
    ENNReal.ofReal (g q - t*q.im) ≤ (c.spectrum s).profile ap t id r q := by
  obtain ⟨_,_,hS,rfl,hp⟩ := h.sites
  obtain ⟨v,hv,hq⟩ := suppFun_attain ⟨_,hS⟩ q
  rw [hq, real_inner_comm]
  exact profile_at ht (hp v hv) hr q

omit h [VerticalSystem] [TestAPI] in
private lemma ofReal_max_sub (a b c : ℝ) (d : ℝ≥0∞)
    (h : ENNReal.ofReal (a-c) ≤ d) (h' : ENNReal.ofReal (b-c) ≤ d) :
    ENNReal.ofReal (max a b - c) ≤ d := by
  rcases le_total a b with hab|hab
  · rwa [max_eq_right hab]
  · rwa [max_eq_left hab]

lemma profile_j (hv : G.Valid) {S} (hs : s ≤ S) (ht : c.Held S (0,t) id) :
    ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (j q - t*q.im) ≤ (c.spectrum S).profile ap t id G.r q := by
  induction h with
  | center u =>
    refine ae_of_all _ fun q => ?_
    simp only [← inner_axis u]
    exact profile_at (ap := ap) ht (by rwa [site_axis]) hv.valid q
  | record _ _ ih =>
    filter_upwards [ih (le_sup_left.trans hs)] with q hq
    exact ofReal_max_sub _ _ _ _ hq (profile_at ht (le_sup_right.trans hs) hv.valid q)
  | spectator _ _ ih => exact ih (le_sup_left.trans hs)
  | @test _ _ _ _ _ u _ _ _ hf f he _ _ ih =>
    have hac := (c.etest_le_iff (x := id) (s := S) (a := ap) (t := u) hv.valid hf).mp (by
      rw [State.pull_id]
      exact le_sup_right.trans hs)
    filter_upwards [ih (le_sup_left.trans hs), hac.2, he] with q hq hfq heq
    refine ofReal_max_sub _ _ _ _ hq ?_
    rw [show f q + u*q.im - t*q.im = f q - (t-u)*q.im by ring,
      ← (c.spectrum S).profile_transport hac.1 ht ap hv.valid, ← heq]
    exact hfq
  | sup _ _ ih ih' =>
    filter_upwards [ih (le_sup_left.trans hs), ih' (le_sup_right.trans hs)] with q hq hq'
    exact ofReal_max_sub _ _ _ _ hq hq'

end Run
end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
