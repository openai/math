module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark

/-!
# Color interpolation law
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open GroupTheory.Langlands

/-- A locally constant function of labels on active axes. -/
structure Over {A : Type} (s : Finset ℕ) (f : Labels → A) : Prop where
  lc : IsLocallyConstant f
  depends : ∀ g g', (∀ i ∈ s, g i = g' i) → f g = f g'

def OverLoc {A : Type} (v : VPlace) (s : Finset ℕ) (f : Labels → A) :=
  Over s f ∧ ∀ g σ, f (fun i => g i * v.loc.galMap σ) = f g

def OverGlob {A : Type} (S : Finset VPlace) (s : Finset ℕ) (f : Labels → A) :=
  Over s f ∧ (∀ g k, f (fun i => g i * k) = f g) ∧
    ∀ g g' : Labels, (∀ i, GS.pi S (g i) = GS.pi S (g' i)) → f g = f g'

variable {R : Type} [Ring R] {W : Nominal R} {M T : Coef}
namespace Album
variable (B : Album W)

/-- Section gluing a function of colors. -/
def Shows {X : Test} {v} (f : Labels → W.val M) (y : (B.curve M X).L v) :=
  ∀ g, B.At g y (B.nomL M X v (f g))

def showAt (X : Test) (v) (f : Labels → W.val M) : (B.curve M X).L v :=
  if h : ∃ y : (B.curve M X).L v, B.Shows f y then h.choose else 0

structure Sky : Prop where
  loc {M : Coef} (X : Test) (v) (f : Labels → W.val M) :
    OverLoc v X.face f → B.Shows f (B.showAt X v f)
  glob {M : Coef} (X : Test) {S h} (f : Labels → W.val M) :
    Scene S h → X.Short h → OverGlob S X.face f →
      ∃ z ∈ (B.fil M X).mer S, ∀ v, B.Shows f ((B.curve M X).ev v z)
  tail_vertex {M : Coef} (r v) (f : Labels → W.val M) : OverLoc v {r} f →
    B.showAt (Fan.vertex r).test v f ∈ (B.fil M (Fan.vertex r).test).tail v 0
  vertex_at {M : Coef} {r v g} {x y : W.val M} :
    B.At g (B.nomL M (Fan.vertex r).test v x) (B.nomL M (Fan.vertex r).test v y) → x = y

variable {B} {X : Test} {v : VPlace} {f : Labels → W.val M}

lemma Shows.unique {x y : (B.curve M X).L v} (hx : B.Shows f x) (o : B.Basic)
    (hy : B.Shows f y) : x = y :=
  o.at_ext fun g => (hx g).trans (hy g).symm

lemma over_eval {f : Labels → T →+ M} {s} (hf : OverLoc v s f) (x : W.val T) :
    OverLoc v s (fun g => W.map (f g) x) :=
  ⟨⟨hf.1.lc.comp (fun k => W.map k x), fun g g' h => by rw [hf.1.depends g g' h]⟩,
    fun g σ => by dsimp only; rw [hf.2 g σ]⟩

lemma At.smul {x y : (B.curve M X).L v} {g} (h : B.At g x y) (c : R) :
    B.At g (c • x) (c • y) := by
  unfold At; rw [← smul_sub]; exact Submodule.smul_mem _ _ h

lemma Sky.beam_at (s : B.Sky) (o : B.Basic) {f : Labels → T →+ M}
    (hf : OverLoc v X.face f) :
    ∀ g x, B.At g (B.beam X v f x) (B.nomL M X v (W.map (f g) x)) := by
  let y x := B.showAt X v (fun g => W.map (f g) x)
  have h x g : B.At g (y x) (B.nomL M X v (W.map (f g) x)) :=
    s.loc _ _ _ (over_eval hf x) g
  have p : ∃ r, B.Illuminates X v f r := by
    refine ⟨⟨⟨y, ?_⟩, ?_⟩, fun g x => h x g⟩
    · intro a b; refine o.at_ext fun g => (h _ g).trans ?_
      rw [map_add, map_add]
      exact ((h a g).add (h b g)).symm
    · intro c a; refine o.at_ext fun g => (h _ g).trans ?_
      rw [map_smul, map_smul]
      exact ((h a g).smul c).symm
  rw [beam, dite_eq_left p]; exact p.choose_spec

lemma Sky.beam_vertex (s : B.Sky) (o : B.Basic) {r} {f : Labels → T →+ M}
    (hf : OverLoc v {r} f) (x) :
    B.beam (Fan.vertex r).test v f x ∈ (B.fil M (Fan.vertex r).test).tail v 0 := by
  have h := s.loc (Fan.vertex r).test _ _ (over_eval hf x)
  rw [← h.unique o (fun g => s.beam_at o hf g x)]
  exact s.tail_vertex _ _ _ (over_eval hf x)

end Album

lemma Curve.Fil.Good.light_inj {C : Curve R} {F : C.Fil} (h : F.Good)
    {S : Finset VPlace} (hS : 2 ≤ S.card) (v : ↥S) :
    Function.Injective (F.light S v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, _, hz⟩ := mkP_zero.mp hx
  have : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [Fintype.card_coe])
  obtain ⟨w, nw⟩ := exists_ne v
  have : z = 0 := h.inj w (by simpa [nw] using hz w)
  simpa [this] using (hz v).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
