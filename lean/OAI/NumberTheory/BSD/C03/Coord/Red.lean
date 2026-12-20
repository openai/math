module

public import OAI.NumberTheory.BSD.C03.Coord.Local
public import OAI.NumberTheory.BSD.C03.Coord.Place
public import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.C03.Lit.Approx
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.C03.Place.Unit
import OAI.NumberTheory.BSD.C03.RegularOps
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Form.Embed

/-!
## Models for generic maps

A reduced arrow that completely tracks a generic map on spans. Construction
for good matrices; deduction of compatibility for local matrices.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace BarePlace

variable (v : A.BarePlace) (t : ℝ) {B D E : A.Bundle}

/-- Reduction of a bundle arrow (abbreviation to aid inference). -/
abbrev Rmap (f : B ⟶ᵦ D) : v.R t B ⟶ₒ v.R t D :=
  (v.red t).map f.obj

theorem Rmap_comp (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    v.Rmap t (g ∘ᵦ f) = v.Rmap t g ∘ₒ v.Rmap t f :=
  (v.red t).map_comp _ _

theorem Rmap_id : v.Rmap t B.id = (v.R t B).id :=
  (v.red t).map_id _

theorem Rmap_zero : v.Rmap t (0 : B ⟶ᵦ D) = 0 :=
  (v.red t).map_zero

theorem Rmap_add (f g : B ⟶ᵦ D) :
    v.Rmap t (f + g) = v.Rmap t f + v.Rmap t g :=
  (v.red t).map_add _ _

/-- Conditions on a generic map admitting a good reduction, with
lifts after modifications on either side. -/
structure Models (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) (φ : v.R t B ⟶ₒ v.R t D) : Prop where
  span : ∃ (L : A.Bundle) (a : L ⟶ᵦ B) (p : L ⟶ᵦ D),
    f ∘ₒ a.fiber = p.fiber ∧ Function.Bijective (v.Rmap t a)
  cospan : ∃ (M : A.Bundle) (b : D ⟶ᵦ M) (q : B ⟶ᵦ M),
    b.fiber ∘ₒ f = q.fiber ∧ Function.Bijective (v.Rmap t b)
  test {L M : A.Bundle} (a : L ⟶ᵦ B) (b : D ⟶ᵦ M) (p : L ⟶ᵦ M)
    (e : b.fiber ∘ₒ f ∘ₒ a.fiber = p.fiber) :
    v.Rmap t b ∘ₒ φ ∘ₒ v.Rmap t a = v.Rmap t p

namespace Models

variable {v t}
variable {f g : B.fiber ⟶ₒ D.fiber} {φ ψ ρ : v.R t B ⟶ₒ v.R t D}

theorem pre (h : v.Models t B D f φ) (a : E ⟶ᵦ B) (p : E ⟶ᵦ D)
    (e : f ∘ₒ a.fiber = p.fiber) :
    φ ∘ₒ v.Rmap t a = v.Rmap t p := by
  have k := h.test a D.id p e
  rwa [Rmap_id, Hom.id_comp] at k

theorem post (h : v.Models t B D f φ) (b : D ⟶ᵦ E) (q : B ⟶ᵦ E)
    (e : b.fiber ∘ₒ f = q.fiber) :
    v.Rmap t b ∘ₒ φ = v.Rmap t q := by
  have k := h.test B.id b q e
  rwa [Rmap_id, Hom.comp_id] at k

theorem eq_Rmap (h : v.Models t B D f φ) (a : B ⟶ᵦ D) (e : f = a.fiber) :
    φ = v.Rmap t a := by
  rw [← h.post D.id a e, Rmap_id, Hom.id_comp]

theorem uniq (hf : v.Models t B D f φ) (hg : v.Models t B D f ψ) : φ = ψ := by
  obtain ⟨L, a, p, e, ha⟩ := hf.span
  rw [← Hom.cancel_right ha.2, hf.pre a p e, hg.pre a p e]

theorem add_eq (hf : v.Models t B D f φ) (hg : v.Models t B D g ψ)
    (h : v.Models t B D (f+g) ρ) : ρ = φ + ψ := by
  obtain ⟨L, a, p, e, ha⟩ := hf.span
  obtain ⟨M, b, q, d, hb⟩ := hg.cospan
  rw [← Hom.cancel_right ha.2, ← Hom.cancel_left hb.1,
    h.test a b (b ∘ᵦ p + q ∘ᵦ a) (by
      rw [Hom.add_comp, Hom.comp_add, e, ← Hom.assoc _ g, d]; rfl)]
  rw [Hom.add_comp, Hom.comp_add, hf.pre a p e, ← Hom.assoc _ ψ, hg.post b q d,
    Rmap_add, Rmap_comp, Rmap_comp]

theorem comp_eq {g : D.fiber ⟶ₒ E.fiber} {ψ : v.R t D ⟶ₒ v.R t E} {ρ : v.R t B ⟶ₒ v.R t E}
    (hg : v.Models t D E g ψ) (hf : v.Models t B D f φ)
    (h : v.Models t B E (g ∘ₒ f) ρ) : ρ = ψ ∘ₒ φ := by
  obtain ⟨L, a, p, e, ha⟩ := hf.span
  obtain ⟨M, b, q, d, hb⟩ := hg.cospan
  rw [← Hom.cancel_right ha.2, ← Hom.cancel_left hb.1,
    h.test a b (q ∘ᵦ p) (by rw [Hom.assoc, e, ← Hom.assoc, d]; rfl),
    Hom.assoc, hf.pre a p e, ← Hom.assoc, hg.post b q d, Rmap_comp]

theorem shorter_eq {s : ℝ} {ψ : v.R s B ⟶ₒ v.R s D}
    (hf : v.Models t B D f φ) (hg : v.Models s B D f ψ) (hst : s ≤ t) :
    v.shorter hst _ ∘ₒ φ = ψ ∘ₒ v.shorter hst _ := by
  obtain ⟨L, a, p, e, ha⟩ := hf.span
  rw [← Hom.cancel_right ha.2, Hom.assoc, Hom.assoc, hf.pre a p e]
  rw [Rmap, Rmap, v.shorter_natural, v.shorter_natural, ← Hom.assoc, hg.pre a p e]

theorem map_sp_le (h : v.Models t B D f φ) {U : B.Cut} {V : D.Cut}
    (hU : B.Good U) (hV : D.Good V) (hf : f.map U ≤ V) :
    φ.map (v.sp t B U) ≤ v.sp t D V := by
  have ex := v.red_short t (D.short V hV) (D.quot V hV).free
  change φ.map (v.Rmap t (B.incl U hU)).range ≤ ((v.red t).map (D.incl V hV).obj).range
  rw [ex.exact.range, ← Hom.range_comp, Hom.range_le_ker]
  have e : V.proj ∘ₒ f ∘ₒ U.incl = 0 := by
    rwa [← Hom.range_le_ker, Hom.range_comp, Cut.range_incl, Cut.ker_proj]
  exact (h.test (B.incl U hU) (D.proj V hV) 0 e).trans (v.Rmap_zero t)

theorem sync [A.Tensor] (h : v.Models t B D f φ) (d : v.Spec) :
    (⟨v,d⟩ : A.Place).Sync t B D f φ := by
  let w : A.Place := ⟨v,d⟩
  obtain ⟨L, a, p, e, ha⟩ := h.span
  have le : (a.fiber.prod p.fiber).map ⊤ ≤ f.graph :=
    Hom.map_le.mpr fun x _ => DFunLike.congr_fun e x
  have k := (SyncChart.Sync.prod (w.sync_map t a) (w.sync_map t p)).respect' le
  rw [SyncChart.spec'_top] at k
  apply SyncChart.sync_of_ge
  refine le_trans ?_ k
  rintro ⟨y,z⟩ (hz : φ y = z)
  obtain ⟨x,rfl⟩ := ha.2 y
  have hz' : v.Rmap t p x = z := (DFunLike.congr_fun (h.pre a p e) x).symm.trans hz
  rw [← hz']
  exact ((v.Rmap t a).prod (v.Rmap t p)).map_mem (show x ∈ (⊤ : (v.R t L).Cut) from trivial)

section
variable [A.Tensor] {X Y S T : A.Bundle}

private theorem project {p : v.R t S ⟶ₒ v.R t B ⊗ₒ v.R t X}
    (i : S ⟶ᵦ B ⊗ᵦ X)
    (hp : p ∘ₒ v.proj t _ = v.proj t _ ⊗ₕ v.proj t _ ∘ₒ i.obj)
    (a : T ⟶ᵦ S) (b : B ⟶ᵦ D) (c : X ⟶ᵦ Y) :
    (v.Rmap t b ⊗ₕ v.Rmap t c ∘ₒ p ∘ₒ v.Rmap t a) ∘ₒ v.proj t _ =
    v.proj t _ ⊗ₕ v.proj t _ ∘ₒ (b ⊗ₕᵦ c ∘ᵦ i ∘ᵦ a).obj := by
  rw [Hom.assoc, Hom.assoc, Rmap, Rmap, Rmap, red_map_comp_proj, ← Hom.assoc p, hp,
    Hom.assoc (_ ⊗ₕ _) i.obj, ← Hom.assoc, ← Hom.tens_comp,
    red_map_comp_proj, red_map_comp_proj, Hom.tens_comp, Hom.assoc]
  rfl

/-- An intertwiner equation with the tensor product of two modelled maps.
Does not require the place itself to have monoidal structure. -/
theorem tens_eq {g : X.fiber ⟶ₒ Y.fiber} {h : S.fiber ⟶ₒ T.fiber}
    {ψ : v.R t X ⟶ₒ v.R t Y} {ρ : v.R t S ⟶ₒ v.R t T}
    (hf : v.Models t B D f φ) (hg : v.Models t X Y g ψ) (hh : v.Models t S T h ρ)
    (i : S ⟶ᵦ B ⊗ᵦ X) (j : T ⟶ᵦ D ⊗ᵦ Y)
    (e : j.fiber ∘ₒ h = f ⊗ₕ g ∘ₒ i.fiber)
    {p : v.R t S ⟶ₒ v.R t B ⊗ₒ v.R t X}
    {q : v.R t T ⟶ₒ v.R t D ⊗ₒ v.R t Y}
    (hp : p ∘ₒ v.proj t _ = v.proj t _ ⊗ₕ v.proj t _ ∘ₒ i.obj)
    (hq : q ∘ₒ v.proj t _ = v.proj t _ ⊗ₕ v.proj t _ ∘ₒ j.obj) :
    q ∘ₒ ρ = φ ⊗ₕ ψ ∘ₒ p := by
  obtain ⟨L, a, a', ea, ha⟩ := hh.span
  obtain ⟨M, b, b', eb, hb⟩ := hf.cospan
  obtain ⟨N, c, c', ec, hc⟩ := hg.cospan
  have inj : Function.Injective (v.Rmap t b ⊗ₕ v.Rmap t c) :=
    (Iso.tens ⟨_, hb⟩ ⟨_, hc⟩).injective
  have sq : b ⊗ₕᵦ c ∘ᵦ j ∘ᵦ a' = b' ⊗ₕᵦ c' ∘ᵦ i ∘ᵦ a := by
    apply Bundle.Hom.ext_fiber
    change b.fiber ⊗ₕ c.fiber ∘ₒ j.fiber ∘ₒ a'.fiber = _
    rw [← ea, ← Hom.assoc _ h, e, Hom.assoc (_ ⊗ₕ _) i.fiber,
      ← Hom.assoc, ← Hom.tens_comp, eb, ec]
    rfl
  rw [← Hom.cancel_right ha.2, Hom.assoc, hh.pre a a' ea, Hom.assoc,
    ← Hom.cancel_left inj, ← Hom.assoc _ (φ ⊗ₕ ψ), ← Hom.tens_comp,
    hf.post b b' eb, hg.post c c' ec, ← Hom.cancel_right (v.proj_surjective t _),
    project j hq, project i hp, sq]

end

end Models
end BarePlace

namespace Coord
open Lit Space

variable [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
variable {r : Region Ω}
variable {B D : A.Bundle} {d : Budget Ω} {f : B.fiber ⟶ₒ D.fiber}

/-- Source modification clearing denominators away from the region. -/
theorem span_away (hf : B.Integral (c.tw d D) f)
    (hd : 0 ≤ d) (hr : ∀ w ∈ r, d w = 0) :
    ∃ (L : A.Bundle) (a : L ⟶ᵦ B) (p : L ⟶ᵦ D),
      f ∘ₒ a.fiber = p.fiber ∧ ∀ t, Function.Bijective ((c.here r).Rmap t a) := by
  refine ⟨_, c.ofTw (neg_nonpos.mpr hd) B, (c.twUndo d D).hom ∘ᵦ hf.lift.tw (c.line (-d)),
    rfl, fun t => c.bijective_red_ofTw _ ?_ t B⟩
  intro w hw
  rw [Budget.neg_apply, hr w hw, neg_zero]

/-- Reduce a map allowed denominators away from the region. -/
theorem models_away (hf : B.Integral (c.tw d D) f)
    (hd : 0 ≤ d) (hr : ∀ w ∈ r, d w = 0) (t : ℝ) :
    ∃ φ, (c.here r).Models t B D f φ := by
  let e : (c.here r).R t D ≅ₒ (c.here r).R t (c.tw d D) :=
    ⟨(c.here r).Rmap t (c.toTw hd D), c.bijective_red_toTw hd hr t D⟩
  refine ⟨e.symm.hom ∘ₒ (c.here r).Rmap t hf.lift, ?_, ?_, ?_⟩
  · obtain ⟨L, a, p, ha, hp⟩ := c.span_away hf hd hr
    exact ⟨L, a, p, ha, hp t⟩
  · exact ⟨_, c.toTw hd D, hf.lift, rfl, e.bijective⟩
  · intro L M a b p hp
    have nat : (c.here r).Rmap t (c.toTw hd M) ∘ₒ (c.here r).Rmap t b =
        (c.here r).Rmap t (b.tw (c.line d)) ∘ₒ e.hom := by
      change _ = _ ∘ₒ (c.here r).Rmap t (c.toTw hd D)
      rw [← BarePlace.Rmap_comp, ← BarePlace.Rmap_comp]
      exact congrArg ((c.here r).Rmap t) (Bundle.Hom.ext_fiber rfl)
    have hM : Function.Injective ((c.here r).Rmap t (c.toTw hd M)) :=
      (c.bijective_red_toTw hd hr t M).1
    rw [← Hom.cancel_left hM, ← Hom.assoc, nat, Hom.assoc, Hom.assoc,
      ← Hom.assoc e.hom, Iso.hom_symm_comp, Hom.id_comp,
      ← BarePlace.Rmap_comp, ← BarePlace.Rmap_comp, ← BarePlace.Rmap_comp]
    exact congrArg ((c.here r).Rmap t) (Bundle.Hom.ext_fiber hp)

theorem range_ofTw_here {t : ℝ} (ht : 0 ≤ t) (h : (-t) • r.budget ≤ 0) (B : A.Bundle) :
    (c.ofTw h B).obj.range = (c.here r).ideal t B.obj := by
  rw [← (c.here r).observe_shift_neg_max, max_eq_left ht, shift_here, c.range_ofTw]

theorem Rmap_ofTw_here {t : ℝ} (ht : 0 ≤ t) (h : (-t) • r.budget ≤ 0) (B : A.Bundle) :
    (c.here r).Rmap t (c.ofTw h B) = 0 := by
  rw [← Hom.cancel_right ((c.here r).proj_surjective t _), Hom.zero_comp, BarePlace.Rmap,
    BarePlace.red_map_comp_proj, ← Hom.range_le_ker, BarePlace.ker_proj, range_ofTw_here c ht]

theorem models_eq_zero {t : ℝ} {φ} (h : (c.here r).Models t B D f φ)
    (ht : 0 ≤ t) (hf : B.Integral (c.tw ((-t) • r.budget + d) D) f)
    (hd : 0 ≤ d) (hr : ∀ w ∈ r, d w = 0) : φ = 0 := by
  have hs : (-t) • r.budget ≤ 0 :=
    smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) r.nonneg
  have hb : Function.Injective ((c.here r).Rmap t (c.toTw hd D)) :=
    (c.bijective_red_toTw hd hr t D).1
  rw [← Hom.cancel_left hb, Hom.comp_zero, h.post _ (c.ofTw hs _ ∘ᵦ
    (c.twAdd rfl D).hom ∘ᵦ hf.lift) rfl, BarePlace.Rmap_comp, Rmap_ofTw_here c ht, Hom.zero_comp]

variable {X Y : Space}

omit [A.Tensor] in
private theorem cost_away {g : X.Mat Y} {s : ℝ} (hg : g.Good Ω) (hs : g.LocalCost r s) :
    ∃ d : Budget Ω, 0 ≤ d ∧ (∀ w ∈ r, d w = 0) ∧ g.Cost (s • r.budget + d) := by
  obtain ⟨e, he, hi, ho⟩ := hg.cost_with_local hs
  refine ⟨e - s • r.budget, ?_, ?_, by rwa [add_sub_cancel]⟩
  · intro w
    change 0 ≤ (e - s • r.budget) w
    rw [Budget.sub_apply, Budget.smul_apply]
    by_cases hw : w ∈ r
    · rw [hi w hw, Region.budget_mem hw, mul_one, sub_self]
    · rw [Region.budget_notMem hw, mul_zero, sub_zero]
      exact ho w hw
  · intro w hw
    rw [Budget.sub_apply, Budget.smul_apply, hi w hw, Region.budget_mem hw, mul_one, sub_self]

variable {g : X.Mat Y}

theorem span_map (hg : g.Good Ω) (hs : g.LocalCost r 0) :
    ∃ (L : A.Bundle) (a : L ⟶ᵦ c.obj X) (p : L ⟶ᵦ c.obj Y),
      c.map g ∘ₒ a.fiber = p.fiber ∧ ∀ t, Function.Bijective ((c.here r).Rmap t a) := by
  obtain ⟨d, hd, hr, h⟩ := cost_away hg hs
  rw [zero_smul, zero_add] at h
  exact c.span_away (c.integral hg.1 h) hd hr

theorem models_map (hg : g.Good Ω) (hs : g.LocalCost r 0) (t : ℝ) :
    ∃ φ, (c.here r).Models t (c.obj X) (c.obj Y) (c.map g) φ := by
  obtain ⟨d, hd, hr, h⟩ := cost_away hg hs
  rw [zero_smul, zero_add] at h
  exact c.models_away (c.integral hg.1 h) hd hr t

theorem models_map_deep {t : ℝ} (ht : 0 ≤ t)
    (hg : g.Good Ω) (hs : g.LocalCost r (-t)) :
    (c.here r).Models t (c.obj X) (c.obj Y) (c.map g) 0 := by
  obtain ⟨φ, hφ⟩ := c.models_map hg (hs.mono (neg_nonpos.mpr ht)) t
  obtain ⟨d, hd, hr, h⟩ := cost_away hg hs
  rw [← c.models_eq_zero hφ ht (c.integral hg.1 h) hd hr]
  exact hφ

theorem models_map_congr {g' : X.Mat Y} {t : ℝ} {φ}
    (h : (c.here r).Models t (c.obj X) (c.obj Y) (c.map g) φ)
    (ht : 0 ≤ t) (hg : g.Good Ω) (hg' : g'.Good Ω) (hs' : g'.LocalCost r 0)
    (e : (g - g').LocalCost r (-t)) :
    (c.here r).Models t (c.obj X) (c.obj Y) (c.map g') φ := by
  obtain ⟨ψ, h'⟩ := c.models_map hg' hs' t
  have hz := c.models_map_deep ht (hg.sub hg') e
  rw [hz.add_eq (ρ := φ) h' (by rwa [← c.map_add (hg.sub hg') hg', sub_add_cancel]), zero_add]
  exact h'

variable {m : X.Mat Y}

private theorem local_of_close {t : ℝ} (ht : 0 ≤ t) (hm : m.LocalCost r 0)
    (e : (m - g).LocalCost r (-t)) : g.LocalCost r 0 := by
  simpa only [sub_sub_cancel] using hm.sub (e.mono (neg_nonpos.mpr ht))

theorem compatible_lmap_aux (t : ℝ) (hm : m.LocalCost r 0) :
    c.Compatible r t m (c.lmap r t m) := by
  apply c.compatible_lmap_of_exists
  rcases le_total t 0 with ht|ht
  · refine ⟨0, ?_⟩
    intro g _ _ B D _ _ _ _
    exact Hom.ext fun _ => ((c.here r).subsingleton_red ht D.obj).allEq _ _
  by_cases k : ∃ g : X.Mat Y, g.Good Ω ∧ (m - g).LocalCost r (-t)
  · obtain ⟨g, hg, e⟩ := k
    obtain ⟨φ, h⟩ := c.models_map hg (local_of_close ht hm e) t
    refine ⟨φ, ?_⟩
    intro g' hg' e' B D a b p hp
    have q := e'.sub e
    rw [sub_sub_sub_cancel_left] at q
    exact (c.models_map_congr h ht hg hg' (local_of_close ht hm e') q).test a b p hp
  · refine ⟨0, ?_⟩
    intro g hg e
    exact (k ⟨g, hg, e⟩).elim

theorem models_approx {t : ℝ}
    (hm : m.LocalCost r 0) (hg : g.Good Ω) (hs : g.LocalCost r 0)
    (e : (m - g).LocalCost r (-t)) :
    (c.here r).Models t (c.obj X) (c.obj Y) (c.map g) (c.lmap r t m) := by
  obtain ⟨_, h⟩ := c.models_map hg hs t
  exact ⟨h.span, h.cospan, c.compatible_lmap_aux t hm hg e⟩

theorem models_lmap (t : ℝ) (hg : g.Good Ω) (hs : g.LocalCost r 0) :
    (c.here r).Models t (c.obj X) (c.obj Y) (c.map g) (c.lmap r t g) :=
  c.models_approx hs hg hs (by rw [sub_self]; exact .zero)

end Coord
end OAI.NumberTheory.BSD.AC
end
end

/-!
## The API

Proof of the `LocalAPI` for all coordinate structures. Recall that the
action `lmap` was defined by a criterion for comparing against global
approximation. We have now proved (`Models`) it satisfies this criterion;
we use here the literal approximation theorem and the calculus of such
models.

To read exact scalar depth d, the key is the lower bound on the range.
Via composition we can compare with a chosen scalar z of that same depth,
for which the inverse gives an actual integral arrow out of the −d twist.
Its composite with the map of z reads the reduction of the canonical
arrow from that twist.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Filter

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit Space

section

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
variable {r : Region Ω} {X Y Z W : Space} {f g : X.Mat Y}

private theorem approx (t : ℝ) (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    ∃ g : X.Mat Y, g.Good Ω ∧ g.LocalCost r 0 ∧ (f - g).LocalCost r (-t) := by
  obtain ⟨g, hg, e⟩ := hf.approx ((-t) ⊓ 0) h
  refine ⟨g, hg, ?_, e.mono inf_le_left⟩
  simpa only [sub_sub_cancel] using hf.sub (e.mono inf_le_right)

private theorem zero' (r : Region Ω) (t : ℝ) (h : X.grade = Y.grade) :
    c.lmap r t (0 : X.Mat Y) = 0 := by
  rw [(c.models_lmap t (.zero h) .zero).eq_Rmap 0 (c.map_zero h), BarePlace.Rmap_zero]

private theorem add' (t : ℝ) (h : X.grade = Y.grade)
    (hf : f.LocalCost r 0) (hg : g.LocalCost r 0) :
    c.lmap r t (f + g) = c.lmap r t f + c.lmap r t g := by
  obtain ⟨f', hf', hf0, e⟩ := approx t h hf
  obtain ⟨g', hg', hg0, d⟩ := approx t h hg
  apply (c.models_approx hf hf' hf0 e).add_eq (c.models_approx hg hg' hg0 d)
  rw [← c.map_add hf' hg']
  apply c.models_approx (hf.add hg) (hf'.add hg') (hf0.add hg0)
  rw [add_sub_add_comm]
  exact e.add d

private theorem neg' (t : ℝ) (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    c.lmap r t (-f) = -c.lmap r t f := by
  rw [eq_neg_iff_add_eq_zero, ← add' c t h hf.neg hf, neg_add_cancel, zero' c r t h]

private theorem mul' (t : ℝ) {g : Y.Mat Z} (h' : Y.grade = Z.grade) (h : X.grade = Y.grade)
    (hg : g.LocalCost r 0) (hf : f.LocalCost r 0) :
    c.lmap r t (g * f) = c.lmap r t g ∘ₒ c.lmap r t f := by
  obtain ⟨f', hf', hf0, e⟩ := approx t h hf
  obtain ⟨g', hg', hg0, d⟩ := approx t h' hg
  apply (c.models_approx hg hg' hg0 d).comp_eq (c.models_approx hf hf' hf0 e)
  rw [← c.map_mul hg' hf']
  apply c.models_approx (hg.mul_zero_left hf) (hg'.mul hf') (hg0.mul_zero_left hf0)
  simpa only [Mat.sub_mul, Mat.mul_sub, sub_add_sub_cancel]
    using (d.mul_zero_right hf).add (hg0.mul_zero_left e)

private theorem tens' {t : ℝ} {g : Z.Mat W} (h : X.grade = Y.grade) (h' : Z.grade = W.grade)
    (hf : f.LocalCost r 0) (hg : g.LocalCost r 0)
    {p} {q} (hp : c.IsTensorProjection r t X Z p) (hq : c.IsTensorProjection r t Y W q) :
    q ∘ₒ c.lmap r t (f.tens g) = c.lmap r t f ⊗ₕ c.lmap r t g ∘ₒ p := by
  obtain ⟨f', hf', hf0, e⟩ := approx t h hf
  obtain ⟨g', hg', hg0, d⟩ := approx t h' hg
  have he : (f.tens g - f'.tens g').LocalCost r (-t) := by
    simpa only [Mat.sub_tens, Mat.tens_sub, sub_add_sub_cancel]
      using (e.tens_zero_right hg).add (hf0.tens_zero_left d)
  exact (c.models_approx hf hf' hf0 e).tens_eq (c.models_approx hg hg' hg0 d)
    (c.models_approx (hf.tens_zero_left hg) (hf'.tens hg') (hf0.tens_zero_left hg0) he)
    (c.tensIso X Z).hom (c.tensIso Y W).hom (c.tens_nat hf' hg') hp hq

private theorem shorter' {s t : ℝ} (hst : s ≤ t) (h : X.grade = Y.grade)
    (hf : f.LocalCost r 0) :
    (c.here r).shorter hst _ ∘ₒ c.lmap r t f = c.lmap r s f ∘ₒ (c.here r).shorter hst _ := by
  obtain ⟨g, hg, hg0, e⟩ := approx t h hf
  exact (c.models_approx hf hg hg0 e).shorter_eq
    (c.models_approx hf hg hg0 (e.mono (neg_le_neg hst))) hst

private theorem congr' {t : ℝ} (h : X.grade = Y.grade) (hf : f.LocalCost r 0)
    (hd : (f - g).LocalCost r (-t)) : c.lmap r t f = c.lmap r t g := by
  rcases le_total t 0 with ht|ht
  · exact Hom.ext fun _ => ((c.here r).subsingleton_red ht _).allEq _ _
  have hg : g.LocalCost r 0 := by
    simpa only [sub_sub_cancel] using hf.sub (hd.mono (neg_nonpos.mpr ht))
  obtain ⟨f', hf', hf0, e⟩ := approx t h hg
  exact (c.models_approx hf hf' hf0 (by simpa only [sub_add_sub_cancel] using hd.add e)).uniq
    (c.models_approx hg hf' hf0 e)

private theorem vanishes {t : ℝ} (h : X.grade = Y.grade) (hd : f.LocalCost r (-t)) :
    c.lmap r t f = 0 :=
  (congr' c h .zero (show (0 - f).LocalCost r (-t) by rw [zero_sub]; exact hd.neg)).symm.trans
    (zero' c r t h)

variable {d t : ℝ}

private theorem exists_balancer (r : Region Ω) (hd : 0 ≤ d) :
    ∃ e : Budget Ω, e.degree = 0 ∧ (-d) • r.budget ≤ e ∧ ∀ w ∈ r, e w = -d := by
  obtain ⟨p, hp⟩ := r.exists_notMem_support
  refine ⟨(-d) • r.budget + (d * r.budget.degree) • Budget.rat (some p), ?_, ?_, ?_⟩
  · simp
  · exact le_add_of_nonneg_right (smul_nonneg
      (mul_nonneg hd (Budget.degree_pos r.pos).le) (Budget.rat_nonneg _))
  · intro w hw
    have h : w.base ≠ some p := fun he => hp (he ▸ Region.support_of_mem hw)
    simp [Region.budget_mem hw, h]

private theorem range_lower (r : Region Ω) (X : Space) (hd : 0 ≤ d) (hdt : d ≤ t) :
    ∃ z, (Mat.scalar X z).LocalCost r (-d) ∧
      ((c.here r).shorter hdt (c.obj X).obj).ker ≤
      (c.lmap r t (.scalar X z)).range := by
  obtain ⟨e, he, hle, hr⟩ := exists_balancer r hd
  obtain ⟨z, hne, hz⟩ := Mat.principal e he
  have hzi : (Mat.scalar X z⁻¹).Cost (0 - (-d) • r.budget) := by
    rw [zero_sub]
    exact (hz.scalar_inv he).scalar.mono (neg_le_neg hle)
  have hg : (Mat.scalar X z).Good Ω := hz.scalar.good rfl
  have hl : (Mat.scalar X z).LocalCost r (-d) := hz.scalar.region fun w hw => (hr w hw).le
  refine ⟨z, hl, ?_⟩
  let a := (c.twZero _).hom ∘ᵦ (c.integral_map_tw _ _ rfl hzi).lift
  have hd' : (-d) • r.budget ≤ 0 :=
    smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) r.nonneg
  have ham : c.map (.scalar X z) ∘ₒ a.fiber = (c.ofTw hd' (c.obj X)).fiber := by
    have m : z * z⁻¹ = 1 := funext fun D => mul_inv_cancel₀ (hne D)
    change c.map _ ∘ₒ c.map (.scalar X z⁻¹) = (c.obj X).fiber.id
    rw [← c.map_mul hg (hzi.good rfl), Mat.scalar_mul_scalar, m, Mat.scalar_one, c.map_one]
  have eq := (c.models_lmap t hg (hl.mono (neg_nonpos.mpr hd))).pre a _ ham
  rw [BarePlace.ker_shorter,
    ← (c.here r).map_ideal d ((c.here r).proj_surjective t _),
    ← range_ofTw_here c hd hd', ← Hom.range_comp, ← BarePlace.red_map_comp_proj]
  change ((c.here r).Rmap t (c.ofTw hd' _) ∘ₒ _).range ≤ _
  rw [← eq, Hom.assoc, Hom.range_comp]
  exact Hom.map_le_range _ _

variable {s : ℕ+ → ℂ}

private theorem range' (X : Space) (hd : 0 ≤ d) (hdt : d ≤ t)
    (hne : ∀ᶠ D in dlarge, s D ≠ 0)
    (hs : (Mat.scalar .unit s).LocalCost r (-d))
    (hi : (Mat.scalar .unit s⁻¹).LocalCost r d) :
    (c.lmap r t (.scalar X s)).range = ((c.here r).shorter hdt (c.obj X).obj).ker := by
  have hs0 : (Mat.scalar X s).LocalCost r 0 := hs.scalar.mono (neg_nonpos.mpr hd)
  apply le_antisymm
  · rw [Hom.range_le_ker, shorter' c hdt rfl hs0, vanishes c rfl hs.scalar, Hom.zero_comp]
  obtain ⟨z, hz, le⟩ := range_lower c r X hd hdt
  have hratio : (Mat.scalar X s⁻¹ * Mat.scalar X z).LocalCost r 0 := by
    simpa only [add_neg_cancel] using hi.scalar.mul hz
  apply le.trans
  have e : (Mat.scalar X z - Mat.scalar X s *
      (Mat.scalar X s⁻¹ * Mat.scalar X z)).LocalCost r (-t) := by
    rw [Mat.scalar_mul_scalar, Mat.scalar_mul_scalar, ← Mat.scalar_sub]
    refine Mat.LocalCost.zero.congr ?_
    filter_upwards [hne] with D hD
    ext
    simp [mul_inv_cancel_left₀ hD]
  rw [congr' c rfl (hz.mono (neg_nonpos.mpr hd)) e, mul' c t rfl rfl hs0 hratio, Hom.range_comp]
  exact Hom.map_le_range _ _

private theorem dlen_shorter (r : Region Ω) (B : A.Bundle) (hd : 0 ≤ d) (hdt : d ≤ t) :
    A.dlen ((c.here r).shorter hdt B.obj).ker = (c.here r).n * (t - d) * B.rank := by
  have e := A.dlen_range_add_ker ((c.here r).shorter hdt B.obj)
  rw [Hom.range_eq_top.mpr ((c.here r).shorter_surjective hdt _), A.dlen_top,
    (c.here r).degree_R _ B, (c.here r).degree_R _ B,
    max_eq_left hd, max_eq_left (hd.trans hdt)] at e
  rw [mul_sub, sub_mul]
  exact eq_sub_of_add_eq' e

private theorem ker' (X : Space) (hd : 0 ≤ d) (hdt : d ≤ t)
    (hne : ∀ᶠ D in dlarge, s D ≠ 0)
    (hs : (Mat.scalar .unit s).LocalCost r (-d))
    (hi : (Mat.scalar .unit s⁻¹).LocalCost r d) :
    (c.lmap r t (.scalar X s)).ker =
    ((c.here r).shorter (sub_le_self t hd) (c.obj X).obj).ker := by
  symm
  have hd' : 0 ≤ t - d := sub_nonneg.mpr hdt
  apply A.eq_of_dlen
  · obtain ⟨z, hz, le⟩ := range_lower c r X hd' (sub_le_self t hd)
    apply le.trans
    rw [Hom.range_le_ker, ← mul' c t rfl rfl (hs.scalar.mono (neg_nonpos.mpr hd))
      (hz.mono (neg_nonpos.mpr hd'))]
    exact vanishes c rfl (by simpa only [← neg_add, add_sub_cancel] using hs.scalar.mul hz)
  · rw [BarePlace.len_red, BarePlace.len_red]
  · have e := A.dlen_range_add_ker (c.lmap r t (.scalar X s))
    rw [range' c X hd hdt hne hs hi, dlen_shorter c r _ hd, BarePlace.degree_R,
      max_eq_left (hd.trans hdt)] at e
    rw [eq_sub_of_add_eq' e, dlen_shorter c r _ hd', mul_sub _ t (t - d), sub_mul]

end

public theorem localAPI : LocalAPI where
  compatible_lmap c _ _ t _ _ _ hf := compatible_lmap_aux c t hf
  exists_span c _ _ _ _ _ hg hf := c.span_map hg hf
  lmap_one c _ r t X := by
    rw [(c.models_lmap t .one .one).eq_Rmap (c.obj X).id (c.map_one X), BarePlace.Rmap_id]
  lmap_zero c _ r t _ _ h := zero' c r t h
  lmap_add c _ _ t _ _ _ _ h hf hg := add' c t h hf hg
  lmap_neg c _ _ t _ _ _ h hf := neg' c t h hf
  lmap_sub c _ _ t _ _ _ _ h hf hg := by
    rw [sub_eq_add_neg, add' c t h hf hg.neg, neg' c t h hg, sub_eq_add_neg]
  lmap_mul c _ _ t _ _ _ _ _ h' h hg hf := mul' c t h' h hg hf
  lmap_congr c _ _ _ _ _ _ _ h hf hd := congr' c h hf hd
  lmap_eq_zero c _ _ _ _ _ _ h hd := vanishes c h hd
  shorter_lmap c _ _ _ _ hst _ _ _ h hf := shorter' c hst h hf
  map_sp_lmap_le c _ _ t _ _ _ hg hf _ _ hU hV h :=
    (c.models_lmap t hg hf).map_sp_le hU hV h
  sync_lmap c _ _ d t _ _ _ hg hf := (c.models_lmap t hg hf).sync d
  lmap_tens c _ _ _ _ _ _ _ _ _ h h' hf hg _ _ hp hq := tens' c h h' hf hg hp hq
  ker_lmap_scalar c _ _ X _ _ _ hd hdt hne hs hi := ker' c X hd hdt hne hs hi
  range_lmap_scalar c _ _ X _ _ _ hd hdt hne hs hi := range' c X hd hdt hne hs hi

end OAI.NumberTheory.BSD.AC.Coord
end

/-!
## More on reduction in literal coordinates

Coprimality; local tensor constraint; and regularity criteria using
any extended specialization of a coordinate place.

-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit Space

attribute [local instance] localAPI

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
variable {r : Region Ω}

theorem coprime_here {q : Region Ω} (h : ∀ w, w ∈ r → w ∉ q) :
    (c.here r).coprime (c.here q) :=
  (c.here r).coprime_of_unit (c.here q)
    (fun _ _ _ _ => BarePlace.shift_commute ..)
    (fun _ hs _ ht => c.ideal_join_here h hs.le ht.le)

theorem coprime_place {p q : Option Nat.Primes} (h : p ≠ q) :
    (c.place p).coprime (c.place q) :=
  c.coprime_here fun _ hp hq => h
    (((Region.mem_rat _).mp hp).symm.trans ((Region.mem_rat _).mp hq))

theorem coprime_loc {F : Amb} [NumberField F] {p : Option Nat.Primes}
    {v u : Spot F p} (h : v ≠ u) (hF : F ≤ Ω) :
    (c.loc v hF).coprime (c.loc u hF) :=
  c.coprime_here fun w hv hu => h (Spot.ext fun x =>
    ((v.mem_region hF w).mp hv x).trans ((u.mem_region hF w).mp hu x).symm)

/-! ### Local tensor constraint -/

section
variable (r) (t : ℝ)

@[expose] def ltensIso (X Y : Space) :
    (c.here r).R t (c.obj (X.tens Y)) ≅ₒ
    (c.here r).R t (c.obj X) ⊗ₒ (c.here r).R t (c.obj Y) :=
  (((c.here r).red t).mapIso (c.tensIso X Y).obj).trans ((c.here r).redTens t _ _)

theorem ltensIso_hom (X Y : Space) :
    (c.ltensIso r t X Y).hom = ((c.here r).redTens t (c.obj X).obj (c.obj Y).obj).hom ∘ₒ
      ((c.here r).red t).map (c.tensIso X Y).obj.hom := rfl

theorem ltensIso_comp_proj (X Y : Space) :
    (c.ltensIso r t X Y).hom ∘ₒ (c.here r).proj t _ =
      (c.here r).proj t _ ⊗ₕ (c.here r).proj t _ ∘ₒ (c.tensIso X Y).obj.hom := by
  rw [ltensIso_hom, Hom.assoc, BarePlace.red_map_comp_proj, ← Hom.assoc,
    BarePlace.redTens_comp_proj]

theorem ltensIso_shorter {s} (h : s ≤ t) (X Y : Space) :
    (c.ltensIso r s X Y).hom ∘ₒ (c.here r).shorter h _ =
    (c.here r).shorter h _ ⊗ₕ (c.here r).shorter h _ ∘ₒ (c.ltensIso r t X Y).hom := by
  rw [ltensIso_hom, ltensIso_hom, Hom.assoc, ← BarePlace.shorter_natural,
    ← Hom.assoc, BarePlace.redTens_shorter, Hom.assoc]

theorem ltens_nat {r : Region Ω} (t : ℝ)
    {X Y X' Y' : Space} {f : X.Mat X'} {g : Y.Mat Y'}
    (h : X.grade = X'.grade) (h' : Y.grade = Y'.grade)
    (hf : f.LocalCost r 0) (hg : g.LocalCost r 0) :
    (c.ltensIso r t X' Y').hom ∘ₒ c.lmap r t (f.tens g) =
      c.lmap r t f ⊗ₕ c.lmap r t g ∘ₒ (c.ltensIso r t X Y).hom :=
  c.lmap_tens h h' hf hg (c.ltensIso_comp_proj ..) (c.ltensIso_comp_proj ..)

end

/-! ### More basic rules -/

section
variable {X Y : Space} {f g : X.Mat Y}

theorem lmap_sum (t : ℝ) {ι : Type*} {s : Finset ι} {k : ι → X.Mat Y}
    (h : X.grade = Y.grade) (hk : ∀ i ∈ s, (k i).LocalCost r 0) :
    c.lmap r t (∑ i ∈ s, k i) = ∑ i ∈ s, c.lmap r t (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, c.lmap_zero r t h]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hk
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      c.lmap_add t h hk.1 (.sum hk.2), ih hk.2]

theorem lmap_eventuallyEq (t : ℝ) (h : X.grade = Y.grade) (hf : f.LocalCost r 0)
    (e : ∀ᶠ D in dlarge, f D = g D) : c.lmap r t f = c.lmap r t g := by
  apply c.lmap_congr h hf
  refine Mat.LocalCost.zero.congr ?_
  filter_upwards [e] with D hD
  simp [hD]

theorem lmap_global (t : ℝ) (hg : f.Good Ω) (hf : f.LocalCost r 0)
    (a : c.obj X ⟶ᵦ c.obj Y) (e : c.map f = a.fiber) :
    c.lmap r t f = ((c.here r).red t).map a.obj :=
  (c.models_lmap t hg hf).eq_Rmap a e

end

/-! ### Regularity from integrality -/

variable {d : Budget Ω} {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}

omit [c.HasPlaces] in
private theorem enlarge {e : Budget Ω}
    (hf : B.Integral (c.tw d D) f) (h : d ≤ e) :
    B.Integral (c.tw e D) f :=
  (c.twUp h D).integral.comp hf

private theorem regular_models
    (hd : ∀ x ∈ r, d x ≤ 0)
    (hf : B.Integral (c.tw d D) f)
    (t : ℝ) :
    ∃ φ, (c.here r).Models t B D f φ :=
  c.models_away (enlarge c hf (le_sup_left (b := 0))) le_sup_right
    (fun x hx => by rw [Budget.sup_apply, Budget.zero_apply, sup_eq_right.mpr (hd x hx)]) t

theorem regular_of_integral_tw (w : A.Place) (hw : w.toBarePlace = c.here r)
    (hd : ∀ x ∈ r, d x ≤ 0)
    (hf : B.Integral (c.tw d D) f) :
    w.Regular B D f := by
  rcases w with ⟨w, sw⟩
  change w = _ at hw
  subst w
  intro t
  obtain ⟨φ, h⟩ := regular_models c hd hf t
  exact ⟨φ, h.sync sw⟩

theorem sync_zero_of_integral_tw (w : A.Place) (hw : w.toBarePlace = c.here r) {t : ℝ}
    (hd : ∀ x ∈ r, d x ≤ -t)
    (hf : B.Integral (c.tw d D) f) :
    w.Sync t B D f 0 := by
  rcases le_total t 0 with ht|ht
  · exact Place.sync_of_nonpos ht
  rcases w with ⟨w, sw⟩
  change w = _ at hw
  subst w
  have h0 (x) (hx : x ∈ r) := (hd x hx).trans (neg_nonpos.mpr ht)
  obtain ⟨φ, h⟩ := regular_models c h0 hf t
  have he (x) (hx : x ∈ r) : (d ⊔ 0) x = 0 := by
    rw [Budget.sup_apply, Budget.zero_apply, sup_eq_right.mpr (h0 x hx)]
  have le : d ≤ (-t) • r.budget + (d ⊔ 0) := by
    intro x
    change d x ≤ ((-t) • r.budget + (d ⊔ 0)) x
    rw [Budget.add_apply, Budget.smul_apply]
    by_cases hx : x ∈ r
    · rw [he x hx, Region.budget_mem hx, mul_one, add_zero]
      exact hd x hx
    · rw [Region.budget_notMem hx, mul_zero, zero_add, Budget.sup_apply]
      exact le_sup_left
  have e := c.models_eq_zero h ht (enlarge c hf le) le_sup_right he
  subst φ
  exact h.sync sw

theorem bireg_tw (w : A.Place) (hw : w.toBarePlace = c.here r)
    (hd : ∀ x ∈ r, d x = 0) (B : A.Bundle) :
    w.Bireg B (c.tw d B) (.refl _) :=
  Place.bireg_iff.mpr
    ⟨c.regular_of_integral_tw w hw (d := -d)
      (fun x hx => by rw [Budget.neg_apply, hd x hx, neg_zero]) (by
        have h := (c.twUndo d B).symm.hom.integral
        change B.Integral (c.tw (-d) (c.tw d B)) (Iso.refl B.fiber).symm.hom at h
        erw [Iso.symm_refl] at h
        exact h),
    c.regular_of_integral_tw w hw (fun x hx => (hd x hx).le) (by
      erw [Iso.symm_refl]; exact (c.tw d B).id.integral)⟩

end OAI.NumberTheory.BSD.AC.Coord
