module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainLaws
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicGroup

/-!
# Flags in reduced domains

Transport and local holomorphic lifting/recognition.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups Analytic
open Pink Pink.Hodge Set Filter Topology
open scoped Plot

variable [DomainLaws] {G : QGrp} {a b : G} {h h' h'' : Hodge G}

lemma align_mul (ha : Align a h' h'') (hb : Align b h h') : Align (a*b) h h'' := by
  rw [DomainLaws.align_iff] at *
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨x*y,by simpa [mul_assoc] using hx.mul hy⟩

lemma align_inv (ha : Align a h h') : Align a⁻¹ h' h := by
  rw [DomainLaws.align_iff] at *
  obtain ⟨x,hx⟩ := ha
  exact ⟨x⁻¹,by simpa [mul_assoc] using hx.inv⟩

omit [DomainLaws] in
lemma align_one : Align 1 h h' ↔ h.F = h'.F := by
  simp [Align,QGrp.mat,funext_iff,SetLike.ext_iff]

lemma align_of_eq (ha : ∀ s, h' s = a * h s * a⁻¹) : Align a h h' := by
  rw [DomainLaws.align_iff]
  simp only [ha, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel,mul_one]
  exact ⟨a,tendsto_const_nhds⟩

lemma align_cancel (ha : Align a h h') (hb : Align a h h'') : h'.F = h''.F := by
  have := align_mul hb (align_inv ha)
  rwa [mul_inv_cancel,align_one] at this

variable {m : PointedDomain}

lemma align_unique (inj : Function.Injective m.D.h)
    {h : Hodge m.P} {a : m.P} {x y} (ha : Align a h (m.h x)) (hb : Align a h (m.h y)) :
    x = y := Subtype.ext (inj (DomainLaws.h_inj _ _ _ (align_cancel ha hb)))

lemma align_act {a} (ha : a ∈ m.moves) (x) : Align a (m.h x) (m.h (m.act a x)) :=
  align_of_eq (PointedDomain.h_act ha x)

lemma align_recognize (inj : Function.Injective m.D.h) {a} (ha : a ∈ m.D.plus)
    {x y} (h : Align a (m.h x) (m.h y)) : a ∈ m.moves ∧ m.act a x = y := by
  let g : m.D.plus := ⟨a,ha⟩
  have h' : Align a (m.h x) (m.D.h (g • x.val)) :=
    align_of_eq (m.D.equivariant g x.val)
  have e : g • x.val = y.val := inj (DomainLaws.h_inj _ _ _ (align_cancel h' h))
  have hg := (DomainLaws.moves_iff m g x).mpr (by rw [e]; exact y.property)
  exact ⟨hg,align_unique inj (align_act hg x) h⟩

variable {T : Type} [TopologicalSpace T] [Plots T] {t : T}

/-- Given a family of flags k(s) varying holomorphically (as witnessed by
u), and post-transformations a(s) also holomorphic, assume a(t)k(t) matches
the flag at x. Then a(s)k(s) matches the flag of a holomorphically varying
point. -/
lemma align_family (k : T → Hodge m.P) (u : T → m.P) (hut : u t = 1)
    (hu : HolAt u t) (he : ∀ᶠ s in 𝓝 t, Align (u s) (k t) (k s))
    {a : T → m.P} (ha : HolAt a t)
    {x} (hx : Align (a t) (k t) (m.h x)) :
    ∃ f, HolAt f t ∧ ∀ᶠ s in 𝓝 t, Align (a s) (k s) (m.h (f s)) := by
  let v (s : T) := a s * u s * (a t)⁻¹
  have hv : HolAt v t := QGrp.regAt_mul (QGrp.regAt_mul ha hu) regAt_const
  obtain ⟨p,-,hp,hep⟩ := DomainLaws.flag_open x
  rw [← show v t = 1 by simp [v,hut]] at hp hep
  refine ⟨p ∘ v,hp.comp hv,?_⟩
  filter_upwards [he,hv.continuousAt.eventually hep] with s hs hs'
  have := align_mul hs' (align_mul hx (align_inv hs))
  rwa [show v s * (a t * (u s)⁻¹) = a s by unfold v; group] at this

lemma align_act_hol (inj : Function.Injective m.D.h)
    {a : T → m.P} {x : T → m.dom} (ha : HolAt a t) (hx : HolAt x t)
    (he : ∀ᶠ s in 𝓝 t, a s ∈ m.moves) :
    HolAt (fun s => m.act (a s) (x s)) t := by
  obtain ⟨u,hut,hu,hu'⟩ := DomainLaws.flag_chart (x t)
  obtain ⟨f,hf,hf'⟩ := align_family (m.h ∘ x) (u ∘ x) hut (hu.comp hx)
    (hx.continuousAt.eventually hu') ha (align_act he.self_of_nhds (x t))
  apply hf.congr
  filter_upwards [hf',he] with s hs hs' using align_unique inj hs (align_act hs' _)

end OAI.AlgebraicGeometry.ZilberPink.Boundary
