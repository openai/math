module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Sustain

/-! Prediction on hierarchical escapes in a single movie. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open Pulse Filter FundamentalCurve WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {X : B.R.N} {G J : Type}
variable [Finite J]

def castAxis (pos : G → T.Z) (s : J → G) : Option J → T.Z
  | none => 1
  | some j => pos (s j)

/-- Predict all unary archived flags at once from a finite product flag.
We only ask when all motions tend to infinity, with the specified
hierarchy (first index on list moves the fastest). -/
def Spools (l : Filter G) (pos : G → T.Z) (js : List J)
    (z : (J → G) → L.unary.Flag X) (x : (L.prod (Option J)).Flag X) : Prop :=
  ∀ {I : Type} (U : UFrame I) (s : I → J → G), Hier (fun _ => l) U.f s js →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∃ g,
      L.Places (fun j => L.shift (castAxis pos (s i) j)) g ∧
      dist (g.flag x) (z (s i)) ≤ ε

variable {l : Filter G} {pos : G → T.Z} {js : List J}
variable {z : (J → G) → L.unary.Flag X} {x : (L.prod (Option J)).Flag X}
variable {D : WireSys B.R.N} [D.Complete] {p : ℕ} [Fact p.Prime] (r : Recording L D p)
variable [L.CanFold] [RankQuotients.{0}] [T.SecantLaws]

theorem from_spool (sp : Spools l pos js z x) (all : ∀ j, j ∈ js)
    (a : J → T.Z) (t : ℤ → ℤ) (ht : Tendsto t atTop atTop) (hi : Function.Injective t)
    (s : J → ℤ → G) (hs : ∀ j, Tendsto (s j) atTop l)
    (ep : ∀ j n, pos (s j n) = a j * r.F ^ t n)
    (f : (J → Cyc.Pt p) → D.Flag X) {e e' : ℝ} (he : e < e')
    (hf : ∀ᶠ n : J → ℤ in atTop,
      dist (r.still.flag (z (fun j => s j (n j)))) (f (lagPt p ∘ t ∘ n)) ≤ e) :
    ∃ V : UFrame ℤ, V.f ≤ atTop ∧ Hierarchical (r.Recovered a f x) V js e' := by
  let V : UFrame ℤ := ⟨Ultrafilter.of (map t atTop)⟩
  have hv : V.f ≤ map t atTop := Ultrafilter.of_le _
  let b := Function.invFun t
  have hb : Function.LeftInverse b t := Function.leftInverse_invFun hi
  have cut : ∀ᶠ k in V.f, t (b k) = k :=
    hv (eventually_map.mpr (Eventually.of_forall fun n => congrArg _ (hb n)))
  have hb' : Tendsto b V.f atTop := by
    refine tendsto_map'_iff.mpr ?_ |>.mono_left hv
    rw [hb.id]; exact tendsto_id
  refine ⟨V, hv.trans ht, ?_⟩
  intro I U k hk hier
  let n := fun i => b ∘ k i
  have hn (j) : Tendsto (fun i => n i j) U.f atTop :=
    hb'.comp (hier.tendsto_coord j (all j))
  have tn : Tendsto n U.f atTop := by
    refine tendsto_atTop.2 fun m => ?_
    exact eventually_all.mpr fun j => tendsto_atTop.1 (hn j) (m j)
  let q := fun i j => s j (n i j)
  have hq : Hier (fun _ => l) U.f q js :=
    hier.map _ (fun j => (hs j).comp hb')
  have eq : ∀ᶠ i in U.f, t ∘ n i = k i :=
    (eventually_all.mpr fun j => (hier.tendsto_coord j (all j)).eventually cut).mono fun _ => funext
  obtain ⟨e₁,h₁,h₂⟩ := exists_between he
  refine r.recover a f x hk h₂ ?_
  filter_upwards [sp U q hq (e₁-e) (by linarith), eq, tn.eventually hf] with i h eq ef
  obtain ⟨g,hg,hx⟩ := h
  refine ⟨r.still.spec.comp g, ?_, ?_⟩
  · have hq' : castAxis pos (q i) = r.turn a (k i) := by
      rw [← eq]
      funext j
      cases j
      · rfl
      · exact ep _ _
    intro j Y y
    rw [Spec.comp_sp, hg, hq']
    rfl
  · rw [Spec.comp_flag, Emb.spec_flag, ← eq]
    refine (dist_triangle _ (r.still.flag (z (q i))) _).trans ?_
    rw [r.still.isometry_flag.dist_eq]
    exact (add_le_add hx ef).trans (by linarith)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
