module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Sluice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Cross.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Stencil

/-! # Transfer from Feeds and the pencil test -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Sing Function

variable {p : Nat.Primes}
local notation "C" => Cp p

variable {k : Type} [Field k] {B : Vista k} {X Y : QP k}
  {i : k →+* Cp p} {f : X ⟶ Y} {e : Spot Y} {I : Type}

namespace Intake

variable (s : Intake B i)

lemma map_mark (f : X ⟶ Y) (x : X.space.pt i) :
    B.map f (s.mark x) = s.mark (f.hom.app i x) :=
  f.hom.naturality s.foam _ _

private lemma split (R : Route B f e) (z : R.V.space.pt i)
    (w : I → R.W.space.pt i) (x : I → X.space.pt i)
    (wi : ∀ j, R.i.hom.app i (w j) = x j)
    (wg : ∀ j, R.g.hom.app i (w j) = z)
    (l : Vet.Labels B f (s.mark (R.j.hom.app i z)) (s.mark ∘ x)) :
    Vet.Labels B R.g (s.mark z) (s.mark ∘ w) := by
  refine ⟨?_,fun u => ⟨fun hu => ?_,?_⟩⟩
  · intro j k e
    replace e := congrArg (B.map R.i) e
    simp only [comp_apply,map_mark,wi] at e
    exact l.inj e
  · obtain ⟨j,h⟩ := (l.all (B.map R.i u)).mp
      (((R.pb.top B.emb).w u).trans ((congrArg _ hu).trans (s.map_mark ..)))
    exact ⟨j,(R.pb.top B.emb).ext (by simp [map_mark,wi]; exact h)
      (by simp [hu,map_mark,wg])⟩
  · rintro ⟨j,rfl⟩
    simp [map_mark,wg]

def Bank (f : X ⟶ Y) (c : B.pt Y) (a : Stack p B.emb X) (b : Stack p B.emb Y) : Prop :=
  ∀ (y : Y.space.pt i), s.mark y ≠ c → Light f (s.mark y) →
    ∀ (u : Y.space.Tangent y)
    {I : Type} (x : I → X.space.pt i), Vet.Labels B f (s.mark y) (s.mark ∘ x) →
    ∀ (e : ∀ j, f.hom.app i (x j) = y) (v : ∀ j, X.space.Tangent (x j)),
    (∀ j, f.hom.tangentTo (e j) (v j) = u) →
    ∑ᶠ j, s.tap a (x j) (v j) = s.tap b y u

variable (dx : X.Dim 1) (dy : Y.Dim 1) {a : Stack p B.emb X} {b : Stack p B.emb Y}
include dx dy

private lemma bank_slip (R : Route B f e)
    (ha : Flows a) (hb : Flows b)
    (h : ∀ n, R.slip (a n) = b.pull R.j n) :
    s.Bank f (glow B e) a b := by
  intro y ne lt u I x l e v hu
  obtain ⟨z,rfl⟩ : y ∈ Set.range (R.j.hom.app i) := by
    have h := (R.range _).mpr ⟨ne,lt⟩
    rwa [R.j.hom.range_app_local, mark, Sch.support_map, ← R.j.hom.range_app_local] at h
  choose w wi wg using fun j => R.pb.lift _ _ (e j)
  obtain ⟨u,rfl⟩ := (et_tangent R.j (x := z) rfl).2 u
  choose t ht using fun j => (et_tangent R.i (wi j)).2 (v j)
  have tg (j) : R.g.hom.tangentTo (wg j) (t j) = u := by
    apply (et_tangent R.j rfl).1
    rw [← hu j, ← ht]
    exact Sch.Split.ext (congr($(R.pb.w).app _ (t j).val)).symm
  have labs := s.split R z w x wi wg l
  have := labs.finite R.et
  let := Fintype.ofFinite I
  have dv := dy.of_etale R.j
  have dw := dx.of_etale R.i
  rw [finsum_eq_sum_of_fintype, ← s.tap_pull dv dy R.j hb rfl u,
    s.tap_tr dw dv R.et (ha.pull _) (hb.pull _) h z w wg labs u t tg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.tap_pull dw dx R.i ha (wi j), ht]

lemma bank_pour {c : B.pt Y} (he : glow B e = c) (hf : Feed B f c)
    (ha : Flows a) (hb : Flows b) (da : Level a 1)
    (h : ∀ n, hf.pour _ (a n) = b n) :
    s.Bank f c a b := by
  subst c
  obtain ⟨R⟩ := exists_route dx dy rfl hf
  refine s.bank_slip dx dy R ha hb fun n => ?_
  rw [R.slip_eq rfl hf (da n), h]; rfl

omit dy in
lemma bank_flat (h : FlatTarget B.emb f e)
    (ha : Flows a) (da : Level a 1) :
    s.Bank f (glow B e) a 0 := by
  obtain ⟨R⟩ := exists_route dx h.dim rfl (flat_feed dx h)
  exact s.bank_slip dx h.dim R ha flows_zero fun n =>
    (R.slip_flat h dx (da n)).trans (map_zero _).symm

end Intake

local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap K C

namespace Intake
variable {j : k →+* PadicAlgCl p} (s : Intake B ((algebraMap (PadicAlgCl p) (Cp p)).comp j))

def drip (a : Stack p B.emb X) (x : X.space.pt j) :
    X.space.Tangent x →ₗ[K] C where
  toFun t := s.tap a _ (X.space.tangentMap ι rfl rfl t)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' z t := by
    rw [LinearMap.map_smulₛₗ, map_smul]
    rw [RingHom.id_apply, Algebra.smul_def z]; rfl

abbrev snow : K →+* ℂ := s.foam.comp ι

abbrev ice : X.space.pt j → B.pt X := X.space.map s.snow s.foam_over

lemma mark_map (x : X.space.pt j) :
    s.mark (X.space.map ι rfl x) = s.ice x := Sch.map_map ..

lemma drip_def (a : Stack p B.emb X) (x : X.space.pt j) (t) :
    s.drip a x t = s.tap a _ (X.space.tangentMap ι rfl rfl t) := rfl

lemma drip_cup (d : X.Dim 1) {a m : Stack p B.emb X} {w} (ha : Flows a) (h : Dye m w)
    (x : X.space.pt j) (v : X.space.Tangent x) :
    s.drip (a.cup m) x v = algebraMap ℚ_[p] C (w (s.ice x)) * s.drip a x v := by
  rw [drip_def,s.tap_cup d ha h,s.mark_map,drip_def]

lemma drip_zero (d : X.Dim 1) (x : X.space.pt j) :
    s.drip 0 x = 0 :=
  LinearMap.ext fun t => by rw [drip_def,s.tap_zero d]; rfl

variable {s}

lemma Bank.drip {a b} {c} (h : s.Bank f c a b) (y : Y.space.pt j)
    (ne : s.ice y ≠ c) (lt : Light f (s.ice y)) (u : Y.space.Tangent y)
    (x : I → X.space.pt j) (l : Vet.Labels B f (s.ice y) (s.ice ∘ x))
    (e : ∀ i, f.hom.app j (x i) = y) (v : ∀ i, X.space.Tangent (x i))
    (hu : ∀ i, f.hom.tangentTo (e i) (v i) = u) :
    ∑ᶠ i, s.drip a (x i) (v i) = s.drip b y u := by
  refine h _ ?_ ?_ _ _ ?_ (fun i => by rw [f.hom.naturality,e]) _ ?_
  · rwa [mark_map]
  · rwa [mark_map]
  · simpa only [Function.comp_def, mark_map]
  · intro i
    rw [f.hom.tangentTo_map (e i) _ _ _ _ rfl, hu]

private lemma spills_id {X : QP K} (dx : X.Dim 1) (v : K →+* ℂ)
    (E : Vista K) (r : Intake E ((ι).comp (.id K)))
    (hv : v = E.emb)
    {a : Stack p E.emb X} (ha : Flows a) (da : Level a 1) :
    FlatTest v (fun x => r.drip a x) := by
  subst v
  have over : r.snow = E.emb := r.over
  have ice {X : QP K} (x : Spot X) : r.ice x = glow E x :=
    X.space.map_congr over x
  refine ⟨fun x u a => map_smul ..,?_⟩
  intro Y f e h b ne c u vx hv
  refine ((r.bank_flat dx h ha da).drip b ?_ ?_ u _ ?_ _ vx hv).trans ?_
  · rw [ice]
    exact glow_inj.ne ne
  · rw [ice]; exact c.1
  · simp only [comp_def, ice]; exact clear_labels c
  · rw [r.drip_zero h.dim]; rfl

private lemma spills_before (E : Vista K) (t : E.Step k) (r : Intake E ((ι).comp (.id K)))
    (dx : X.Dim 1) {a : Stack p t.src.emb X} (ha : Flows a) (da : Level a 1) :
    let s : Intake t.src ((ι).comp t.map) := r.before t
    FlatTest (Y := X.bc t.map) s.snow (fun x => s.drip a x) := by
  intro s
  have eq : s.drip a = r.drip (X := X.bc t.map) a :=
    funext fun _ => LinearMap.ext fun _ => tap_bc r t dx ha _ _
  rw [eq]
  exact spills_id (dx.bc _) _ E r r.over ha da

lemma spills (s : Intake B ((ι).comp j))
    (dx : X.Dim 1) {a : Stack p B.emb X} (ha : Flows a) (da : Level a 1) :
    FlatTest (Y := X.bc j) s.snow (fun x => s.drip a x) := by
  obtain ⟨ρ,inj,over⟩ := s
  let v : K →+* ℂ := ρ.comp (nozzle ι)
  let := v.toAlgebra
  let l : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let E : Vista K := ⟨v,l.toRingHom,RingHom.ext l.commutes⟩
  obtain ⟨t,ht,he⟩ : ∃ t : E.Step k, t.map = j ∧ t.src = B :=
    ⟨⟨j,B.inc,B.comp.trans over.symm⟩, rfl, Vista.ext rfl⟩
  subst j B
  exact spills_before E t ⟨ρ,inj,rfl⟩ dx ha da

end Intake
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
