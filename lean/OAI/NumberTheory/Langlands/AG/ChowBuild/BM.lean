module

public import OAI.NumberTheory.Langlands.AG.BuildTransport
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Geometry

/-!
# Building BM by descent
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

namespace Descent

/-- Transport along a roof, between any two models. -/
def send (M : Model X) (N : Model Y) (f : X ⟶ Y) :
    G.all M.S →ₗ[ℚ] G.all N.S :=
  Classical.epsilon fun s => ∀ (S : Space k) [QP S] (a : S ⟶ M.S) (b : S ⟶ N.S),
    Roof M N f a b → ∀ x : G.all S, s (fwd a x) = fwd b x

lemma pe_proper [Geometry k] [QP X] [QP Y] {f : X ⟶ Y} (h : PerfectEquiv p f) :
    Proper f := Geometry.proper (pe_uc h)

section

variable [Geometry k] [GPushAPI k] [GModelAPI k]
variable {M : Model X} {N : Model Y} {O : Model Z} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma send_roof (h : UniversallyClosed f) [QP S] {a : S ⟶ M.S} {b : S ⟶ N.S}
    (r : Roof M N f a b) (x : G.all S) :
    send M N f (fwd a x) = fwd b x := by
  let good (s : G.all M.S →ₗ[ℚ] G.all N.S) :=
    ∀ (T : Space k) [QP T] (c : T ⟶ M.S) (d : T ⟶ N.S),
    Roof M N f c d → ∀ y : G.all T, s (fwd c y) = fwd d y
  suffices ∃ s, good s from Classical.epsilon_spec this S a b r x
  let e := LinearEquiv.ofBijective (fwd a) (GModelAPI.bijective r.1)
  refine ⟨fwd b ∘ₗ e.symm.toLinearMap,?_⟩
  intro T _ c d t y
  obtain ⟨U,_,i,j,hi,hj,ei,ej⟩ := r.joint t
  obtain ⟨z,rfl⟩ := (GModelAPI.bijective hj).2 y
  change fwd b (e.symm _) = _
  rw [← fwd_comp (pe_proper hj) (pe_proper t.1), ← ei, fwd_comp (pe_proper hi) (pe_proper r.1),
    ← fwd_comp (pe_proper hj) (Geometry.proper (t.uc.mp h)), ← ej,
    fwd_comp (pe_proper hi) (Geometry.proper (r.uc.mp h))]
  exact congrArg _ (e.symm_apply_apply _)

lemma send_arrow (h : UniversallyClosed f) {a : M.S ⟶ N.S}
    (s : ModelArrow M N f a) (x : G.all M.S) :
    send M N f x = fwd a x := by
  simpa only [fwd_id] using send_roof h s.roof x

lemma send_id (M : Model X) (x : G.all M.S) : send M M (𝟙 X) x = x := by
  simpa only [fwd_id] using send_roof (pe_uc (.of_isIso p _)) (.id M) x

lemma send_comp [Zariski Y] [Zariski Z] (M : Model X) (N : Model Y) (O : Model Z)
    (hf : UniversallyClosed f) (hg : UniversallyClosed g) (x : G.all M.S) :
    send M O (f ≫ g) x = send N O g (send M N f x) := by
  obtain ⟨S,_,a,b,r⟩ := Roof.exists_roof M N f
  obtain ⟨T,_,c,d,s⟩ := Roof.exists_roof N O g
  obtain ⟨U,i,j,t⟩ := obtain_pb b c
  have := Refinement.pullback t
  have e := r.comp s t
  have hj := Geometry.proper ((r.uc.mp hf).base t)
  obtain ⟨x,rfl⟩ := (GModelAPI.bijective e.1).2 x
  rw [send_roof (hf.comp hg) e,
    send_roof hf (r.refine (s.1.base t.flip)), t.w, fwd_comp hj (pe_proper s.1),
    send_roof hg s, fwd_comp hj (Geometry.proper (s.uc.mp hg))]

lemma send_bijective [Zariski Y] (M : Model X) (N : Model Y) (h : PerfectEquiv p f) :
    Function.Bijective (send M N f) := by
  obtain ⟨S,_,a,b,r⟩ := Roof.exists_roof M N f
  have ha := GModelAPI.bijective r.1
  have hb := GModelAPI.bijective (r.pe h)
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := ha.2 x
    obtain ⟨y,rfl⟩ := ha.2 y
    rw [send_roof (pe_uc h) r, send_roof (pe_uc h) r] at e
    rw [hb.1 e]
  · intro z
    obtain ⟨x,rfl⟩ := hb.2 z
    exact ⟨_,send_roof (pe_uc h) r x⟩

lemma send_grade [GSplitAPI k] [Zariski Y] {M : Model X} {N : Model Y}
    (h : UniversallyClosed f) ⦃i : ℤ⦄ ⦃x : G.all M.S⦄ (hx : x ∈ G.grading M.S i) :
    send M N f x ∈ G.grading N.S i := by
  obtain ⟨S,_,a,b,r⟩ := Roof.exists_roof M N f
  have ha := GModelAPI.bijective r.1
  obtain ⟨x,rfl⟩ := ha.2 x
  rw [send_roof h r]
  exact GModelAPI.fwd_grade (Geometry.proper (r.uc.mp h))
    ((G.split _).reflects (G.split _) _ (fun _ _ => GModelAPI.fwd_grade (pe_proper r.1)) ha.1 hx)

end

/-- Arbitrary choices, so our homology types are defined even on non-good spaces. -/
structure Presenter (X : Space k) where
  scheme : Space k
  qp : Nice X → QP scheme
  map : Nice X → (scheme.perfection p ⟶ X)
  pe (h : Nice X) : PerfectEquiv p (map h)

lemma presenter_nonempty (X : Space k) : Nonempty (Presenter X) := by
  by_cases h : Nice X
  · obtain ⟨M⟩ := h.2
    exact ⟨M.S, fun _ => by infer_instance, fun _ => M.m, fun _ => M.pe⟩
  · exact ⟨X, fun t => (h t).elim, fun t => (h t).elim, fun t => (h t).elim⟩

opaque presenter (X : Space k) : Presenter X := Classical.choice (presenter_nonempty X)

abbrev chosen (h : Nice X) : Model X :=
  ⟨_,(presenter X).qp h, _, (presenter X).pe h⟩

variable (k) in
open Classical in
/-- BM data. -/
@[instance_reducible]
def theory : BM (Space k) where
  good := Nice
  bproper := NProper
  CH X := G.all (presenter X).scheme
  grade X := G.grading (presenter X).scheme
  push {X Y} f :=
    if h : Nice X ∧ Nice Y then send (chosen h.1) (chosen h.2) f else 0

attribute [local instance] theory

local instance : GeoBM k where
  nice _ := ⟨fun ⟨h⟩ => h,fun h => ⟨h⟩⟩
  proper _ := Iff.rfl

local instance (X : Space k) [Good X] : QP (presenter X).scheme :=
  (presenter X).qp (nice X)

lemma split [GSplitAPI k] (X : Space k) [Good X] : SplitGrading (grade X) :=
  G.split (chosen (nice X)).S

lemma push_eq [Good X] [Good Y] (f : X ⟶ Y) :
    push f = send (chosen (nice X)) (chosen (nice Y)) f := by
  classical
  change (if h : Nice X ∧ Nice Y then send (chosen h.1) (chosen h.2) f else (0 : CH X →ₗ[ℚ] CH Y)) = _
  rw [dite_eq_left ⟨nice X, nice Y⟩]

open Classical in
def trans (M : Model X) : G.all M.S →ₗ[ℚ] CH X :=
  if h : Nice X then send M (chosen h) (𝟙 X) else 0

lemma trans_eq [Good X] (M : Model X) :
    trans M = send M (chosen (nice X)) (𝟙 X) := by
  rw [trans, dite_eq_left (nice X)]

variable [Geometry k] [GPushAPI k] [GModelAPI k] [GSplitAPI k]

lemma laws : BMLaws (Space k) where
  rep_good := rep_good
  proper_rep := fun h => NProper.rep h
  proper_iso := by intro _ _ f _; exact NProper.closed (.of_isIso f)
  proper_comp hf hg := NProper.comp hf hg
  proper_base h s := NProper.base h s
  push_id x := by rw [push_eq]; exact send_id (chosen (nice _)) x
  push_comp := by
    intro X Y Z _ _ _ f g hf hg x
    rw [push_eq, push_eq, push_eq]
    have := zar Y
    have := zar Z
    exact send_comp (chosen (nice X)) (chosen (nice Y)) (chosen (nice Z)) (bp_uc hf) (bp_uc hg) x
  push_grade := by
    intro X Y _ _ f hf i x hx
    rw [push_eq]
    have := zar Y
    exact send_grade (M := chosen (nice X)) (N := chosen (nice Y)) (bp_uc hf) hx

lemma modelAPI : ChowModelAPI k := by
  apply chowModelAPI
  intro X Y _ _ f hf
  have := zar Y
  rw [push_eq]
  have h := send_bijective (chosen (nice X)) (chosen (nice Y)) hf
  exact ⟨h, fun _ _ => (G.split _).reflects (G.split _) _ (send_grade (pe_uc hf)) h.1⟩

@[instance_reducible]
def comparison : ModelBM k where
  τ := trans
  split := split
  bijective := by
    intro X _ M
    have := zar X
    rw [trans_eq]
    exact send_bijective _ _ (.of_isIso p _)
  mem := by
    intro X _ M i x
    have := zar X
    rw [trans_eq]
    have e := PerfectEquiv.of_isIso p (𝟙 X)
    exact ⟨(G.split _).reflects (G.split _) _ (send_grade (pe_uc e))
      (send_bijective M (chosen (nice X)) e).1,
      fun hx => send_grade (M := M) (N := chosen (nice X)) (pe_uc e) hx⟩
  natural := by
    intro X Y _ _ M N f a s h x
    have := zar X
    have := zar Y
    have i (X : Space k) : UniversallyClosed (𝟙 X) := pe_uc (.of_isIso p _)
    rw [push_eq, trans_eq, trans_eq, ← send_arrow (bp_uc h) s,
      ← send_comp M (chosen (nice X)) (chosen (nice Y)) (i X) (bp_uc h),
      ← send_comp M N (chosen (nice Y)) (bp_uc h) (i Y), Category.comp_id, Category.id_comp]

variable (k) in
theorem result : ∃ (_ : BM (Space k)),
    BMLaws (Space k) ∧ ProperCancel (Space k) ∧ ChowModelAPI k ∧ Nonempty (ModelBM k) :=
  ⟨theory k, laws, properCancel, modelAPI, ⟨comparison⟩⟩

end Descent
end ChowBuild
end OAI.NumberTheory.Langlands.AG
