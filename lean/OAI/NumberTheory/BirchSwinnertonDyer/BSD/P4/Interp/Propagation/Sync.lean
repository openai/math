module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Drift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
Drift between nearby embeddings produces synchronized low scenes.
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open BasisRatio AlgebraicGeometry
namespace Propagation
local notation "Ω" => AlgebraicClosure ℚ
variable {T : Tower} {Y : Sch ℚ} {σ τ : Emb}


abbrev Pair := Emb × Emb

def close : Filter Pair where
  sets := {u | ∃ s : Set Ω, s.Finite ∧ ∀ p : Pair, EqOn p.1 p.2 s → p ∈ u}
  univ_sets := ⟨_,finite_empty,fun _ _ => trivial⟩
  sets_of_superset := fun ⟨s,hs,h⟩ h' => ⟨s,hs,fun p e => h' (h p e)⟩
  inter_sets := fun ⟨_,hs,h⟩ ⟨_,ht,k⟩ => ⟨_,hs.union ht,fun p e =>
    ⟨h p (e.mono subset_union_left),k p (e.mono subset_union_right)⟩⟩

lemma matches_on (x : Ω) : ∀ᶠ p in close, p.1 x = p.2 x :=
  ⟨_,finite_singleton x,fun _ e => e rfl⟩

variable {X Z : Sch Ω}

def slide (h : X.Close τ σ) : X.pt τ → X.pt σ := h.hom.onPts ℂ

lemma nat (f : X ⟶ Z) (hx : X.FP) (hz : Z.FP) :
    ∀ᶠ p in close, ∀ (h : X.Close p.1 p.2) (k : Z.Close p.1 p.2), ∀ x,
      f.app p.2 (slide h x) = slide k (f.app p.1 x) := by
  filter_upwards [Sch.eventually_close_naturality f hx hz matches_on] with p hp h k x
  exact congrArg (fun g => g.onPts ℂ x) (hp h k).symm

lemma same {a b c : ℚ →+* ℂ} (h : Y.Close a b) (x : Y.pt a) (e : b = c) (e' : a = c) :
    Y.transport e (h.hom.onPts ℂ x) = Y.transport e' x := by
  subst a b; rw [Sch.Close.hom_refl]; rfl

lemma fixed (f : X ⟶ Y.bc (algebraMap ℚ Ω)) (hx : X.FP) (hy : Y.FP) :
    ∀ᶠ p in close, ∀ (h : X.Close p.1 p.2) (x),
      target f p.2 (slide h x) = target f p.1 x := by
  have hz := hy.bc (algebraMap ℚ Ω)
  filter_upwards [nat f hx hz,hz.eventually_close matches_on,
    hy.eventually_close_bc (algebraMap ℚ Ω) matches_on] with p hp k e h x
  have h' : Y.Close (p.1.comp (algebraMap ℚ Ω)) (p.2.comp (algebraMap ℚ Ω)) := by
    rw [Subsingleton.elim (p.1.comp (algebraMap ℚ Ω)) (p.2.comp (algebraMap ℚ Ω))]
    exact .refl ..
  rw [target_eq,target_eq,hp h k,slide,e k h']
  exact same ..

lemma fp_open (u : X ⟶ Z) [IsOpenImmersion u.scheme.left] (hz : Z.FP) : X.FP := by
  have := hz
  obtain ⟨_,_,_⟩ := this
  have := LocallyOfFiniteType.isLocallyNoetherian Z.scheme.hom
  exact hz.of_map u

lemma fp_ga : (GS.Ga ℚ).space.FP := Sch.fp_of_ft _

lemma ga (f : X ⟶ (GS.Ga ℚ).space.bc (algebraMap ℚ Ω)) (σ : Emb) (x : X.pt σ) :
    (target f σ x : ℂ) = f.app σ x := by
  have h {a b : ℚ →+* ℂ} (e : a = b) (y : ℂ) : (GS.Ga ℚ).space.transport e y = y := by
    subst b; rw [Sch.transport_rfl]
  rw [target_eq]
  exact h _ _

lemma coord {L : LineBundle X} (s t : L.Section) (hx : X.FP) :
    ∀ᶠ p in close, ∀ (h : X.Close p.1 p.2), ∀ x, On s x →
      On s (slide h x) ∧ ratio s t (slide h x) = ratio s t x := by
  let u := s.basicOpen.ι
  have hz := fp_open u hx
  let f : _ ⟶ (GS.Ga ℚ).space.bc (algebraMap ℚ Ω) := grMorphism s (t.pow 1)
  filter_upwards [fixed f hz fp_ga,nat u hz hx,hz.eventually_close matches_on]
    with p hf hn k h x hx
  let y : s.basicOpen.obj.pt p.1 := ⟨x,hx⟩
  rw [show slide h x = _ from (hn k h y).symm]
  have e := hf k y
  rw [ga,ga] at e
  rw [ratio_pow_one,ratio_pow_one]
  exact ⟨(slide k y).prop,e⟩

def constant (x : X.pts Ω) : Sch.trivial Ω ⟶ X where
  app f _ := X.map f rfl x
  naturality i h _ := by cases h; exact (X.map_map _ rfl i rfl x).symm

lemma fixedPt (x : X.pts Ω) (hx : X.FP) :
    ∀ᶠ p in close, ∀ (h : X.Close p.1 p.2), slide h (X.map p.1 rfl x) = X.map p.2 rfl x := by
  have hz := Sch.fp_trivial Ω
  filter_upwards [nat (constant x) hz hx,hz.eventually_close matches_on] with p hn k h
  exact (hn k h ()).symm

attribute [local instance] Sch.proper_curve Tower.j_open

lemma fpC (T : Tower) : T.C.FP := Sch.fp_of_ft _

public lemma fpO (T : Tower) : T.O.FP := fp_open T.j (fpC T)

lemma synced (U : DivTable T) : ∀ᶠ p in close, ∀ (L : Link T p.1 p.2)
    (h : T.C.Close p.1 p.2) (k : T.O.Close p.1 p.2),
    L.compactMap = slide h → L.openMap = slide k → L.Sync U := by
  filter_upwards [coord T.refLow U.low (fpC T),coord U.low T.refLow (fpC T),
    eventually_all.mpr (fun a => fixedPt (U.pt a) (fpO T))] with p hr hu hp L h k e e'
  constructor
  · intro a; rw [e']; exact hp a k
  · intro x hx; rw [e]; exact (hu h x hx).1
  · intro x hx; rw [e]; exact (hr h x hx).2
  · intro x hx; rw [e]; exact (hu h x hx).2

open scoped BSD.Common.Analytic

public lemma nearby_links (S : DivTable T) {ι : Type} [Finite ι] (V : ι → DivTable T) :
    ∃ s : Set Ω, s.Finite ∧ ∀ p : Emb × Emb, EqOn p.1 p.2 s →
      ∃ L : Link T p.1 p.2, L.Sync S ∧ (∀ i, L.Sync (V i)) ∧
        ∃ h : T.O.Close p.1 p.2, L.openMap = h.hom.onPts ℂ := by
  change ∀ᶠ p in close, ∃ L : Link T p.1 p.2, L.Sync S ∧ (∀ i, L.Sync (V i)) ∧
    ∃ h : T.O.Close p.1 p.2, L.openMap = slide h
  filter_upwards [synced S,eventually_all.mpr (fun i => synced (V i)),
    (fpC T).eventually_close matches_on,(fpO T).eventually_close matches_on,
    nat T.j (fpO T) (fpC T),
    coord T.refLow T.refLow (fpC T)] with p hs hv h k hj hr
  refine ⟨{
    compactMap := slide h
    openMap := slide k
    isoOpen := ⟨k.iso,rfl⟩
    isoCompact := ⟨h.iso,rfl⟩
    continuousC := h.hom.continuous_app _
    continuousO := k.hom.continuous_app _
    analytic := fun {_ z} hd => Sch.AnalyticPtAt.app (X:=T.O.bc p.1) (f:=.id ℂ) (a:=z) hd k.hom
    comm := hj k h
    ref := fun hx => (hr h _ hx).1
  },hs _ h k rfl rfl, fun i => hv i _ h k rfl rfl,k,rfl⟩

lemma links (S : DivTable T) {ι : Type} [Finite ι] (V : ι → DivTable T) (hy : Y.FP)
    (f : T.O ⟶ Y.bc (algebraMap ℚ Ω)) :
    ∀ᶠ p in close, ∃ L : Link T p.1 p.2, L.Sync S ∧ (∀ i, L.Sync (V i)) ∧ L.Agrees f := by
  have h : ∀ᶠ p in close, ∃ L : Link T p.1 p.2, L.Sync S ∧ (∀ i, L.Sync (V i)) ∧
      ∃ h, L.openMap = slide h := nearby_links S V
  filter_upwards [h,fixed f (fpO T) hy] with p e hf
  obtain ⟨L,j,w,k,h⟩ := e
  exact ⟨L,j,w,fun x => by rw [h]; exact hf k x⟩

lemma reps {s : Set Ω} (hs : s.Finite) :
    ∃ r : Emb → Emb, (range r).Finite ∧ (∀ τ, EqOn (r τ) τ s) ∧
      ∀ τ σ : Emb, EqOn τ σ s → r τ = r σ := by
  have := hs.to_subtype
  let f (τ : Emb) (x : s) := τ x
  have hf : (range f).Finite := by
    let : Algebra ℚ Ω := @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)
    refine (Finite.pi' (fun x : s => (minpoly ℚ x.val).rootSet_finite ℂ)).subset ?_
    rintro _ ⟨τ,rfl⟩ x
    let σ : Ω →ₐ[ℚ] ℂ := ⟨τ,fun x => DFunLike.congr_fun
      (Subsingleton.elim (τ.comp (algebraMap ℚ Ω)) (algebraMap ℚ ℂ)) x⟩
    exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
      minpoly.aeval_algHom ℚ σ _⟩
  have := hf.to_subtype
  choose g hg using fun x : range f => x.prop
  exact ⟨g ∘ rangeFactorization f,(finite_range g).subset (range_comp_subset_range ..),
    fun τ x hx => congrFun (hg _) ⟨x,hx⟩,
    fun τ σ e => congrArg g (Subtype.ext (funext fun x => e x.prop))⟩

public theorem venues (S : DivTable T)
    {ι : Type} [Finite ι] (V : ι → DivTable T)
    [LocallyOfFiniteType Y.scheme.hom] [QuasiCompact Y.scheme.hom]
    (f : T.O ⟶ Y.bc (algebraMap ℚ Ω))
    (K : ∀ τ : Emb, Set (T.O.pt τ)) (hK : ∀ τ, IsCompact (K τ)) :
    ∃ w : Emb → Venue S V, (range w).Finite ∧
      (∃ s : Set Ω, s.Finite ∧ ∀ σ τ : Emb, EqOn σ τ s → w σ = w τ) ∧
      (∀ σ, K (w σ).scene.τ ⊆ (w σ).scene.π '' interior (w σ).scene.core) ∧
      ∀ σ, ∃ L : Link T (w σ).scene.τ σ,
        L.Sync S ∧ (∀ i, L.Sync (V i)) ∧ L.Agrees f := by
  obtain ⟨s,hs',h⟩ := links S V (Sch.fp_of_ft Y) f
  obtain ⟨r,hr,e,e'⟩ := reps hs'
  choose v hv' hc using venue S V K hK
  refine ⟨v ∘ r,by rw [range_comp]; exact hr.image v,
    ⟨s,hs',fun _ _ h => congrArg v (e' _ _ h)⟩,fun _ => hc _, fun σ => ?_⟩
  rw [Function.comp_apply,hv']
  exact h (_,_) (e σ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
