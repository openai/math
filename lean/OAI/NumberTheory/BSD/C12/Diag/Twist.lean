module

public import OAI.NumberTheory.BSD.C12.Diag.Tensor
import OAI.NumberTheory.BSD.C03.Transport.PlaceOps
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.Form.LatTensor
import OAI.NumberTheory.BSD.C03.Form.LatProd
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice

/-!
# Twisting interval diagrams

A relational action. This avoids having to get definitional or
propositional commutation of twists (`Bundle` structure, not just
`Form`) with tensors and sums; we use arbitrary representatives with
the requisite forms, and these can just be tensored directly.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Deck.Screen.Rep
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj}

/-- Replacements for bundles, shifting by `a` (adjusted by frequency). -/
structure Change (r : s.Rep f X) (a : ℝ) where
  val (i : I) (z : f.Param G) : D.A.RawForm (r.val i z).fiber
  out : f.Zs I G → s.B.RawForm X
  link (z : f.Zs I G) : s.tr.Link (fun i => (val i (z i)).bundle) (out z).bundle
  link_fiber (z) : (link z).fiber = (r.link z).fiber
  val_form (i z) : (val i z).bundle.form =
    D.v.shift (a * (f.label z).freq) (r.val i z).form
  form (z) : (out z).bundle.form = s.v.shift (a * (z.lim s.u).freq) (r.form z)

variable {r r' : s.Rep f X} {t t' : s.Rep f Y} {a b : ℝ}

@[implicit_reducible] def Change.rep (d : Change r a) : s.Rep f X where
  amb := r.amb
  val i z := (d.val i z).bundle
  base := r.base
  pose := r.pose
  out := d.out
  link := d.link
  sync := r.sync

/-- Twisting relation: component and output forms shift by `a`
times the frequency in that view. Presentations may change,
but poses and generic rotation links are unchanged. -/
public def Twist (r t : s.Rep f X) (a : ℝ) : Prop :=
  ∃ d : Change r a, d.rep = t

private theorem tendsto_dur (s : D.Screen I) (a : ℝ) (z : f.Zs I G) :
    Tendsto (fun i => a * (f.label (z i)).freq) s.u (𝓝 (a * (z.lim s.u).freq)) :=
  tendsto_const_nhds.mul ((Z.continuous_freq.tendsto _).comp (z.tendsto s.u))

def Change.standard (r : s.Rep f X) (a : ℝ) : Change r a where
  val i z := (D.v.tw (a * (f.label z).freq) (r.val i z)).raw
  out z := (s.v.tw (a * (z.lim s.u).freq) (r.bundle z)).raw
  link z := (r.link z).twLim s.v_link (tendsto_dur s a z)
  link_fiber _ := rfl
  val_form _ _ := D.v.form_tw ..
  form z := s.v.form_tw _ (r.bundle z)

public theorem exists_twist (r : s.Rep f X) (a : ℝ) :
    ∃ t, r.Twist t a :=
  ⟨_, Change.standard r a, rfl⟩

namespace Twist

public theorem form (h : r.Twist r' a) (z : f.Zs I G) :
    r'.form z = s.v.shift (a * (z.lim s.u).freq) (r.form z) := by
  obtain ⟨d, rfl⟩ := h
  exact d.form z

public theorem valid {b} (h : r.Twist r' a) (hr : r.Valid b) :
    r'.Valid (fun i => b i + a) := by
  obtain ⟨d, rfl⟩ := h
  constructor
  intro hf i z
  rw [add_comm (b i), add_mul, D.v.shift_add]
  exact (d.val_form i z).trans (congrArg _ (hr.shift hf i z))

public theorem refl (r : s.Rep f X) : r.Twist r 0 :=
  ⟨{ val := fun i z => (r.val i z).raw
     out := r.out
     link := r.link
     link_fiber := fun _ => rfl
     val_form := fun i z => by rw [zero_mul, D.v.shift_zero]; rfl
     form := fun z => by rw [zero_mul, s.v.shift_zero]; rfl }, rfl⟩

public theorem symm (h : r.Twist r' a) : r'.Twist r (-a) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨{
    val := fun i z => (r.val i z).raw
    out := r.out
    link := r.link
    link_fiber := fun z => (d.link_fiber z).symm
    val_form := fun i z => by
      have e : (d.rep.val i z).form = _ := d.val_form i z
      rw [e, neg_mul, D.v.shift_neg_shift]; rfl
    form := fun z => by
      have e : d.rep.form z = _ := d.form z
      rw [e, neg_mul, s.v.shift_neg_shift]; rfl
  }, rfl⟩

public theorem trans {r''} (h : r.Twist r' a) (h' : r'.Twist r'' b) :
    r.Twist r'' (a + b) := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := h'
  exact ⟨{
    val := e.val
    out := e.out
    link := e.link
    link_fiber := fun z => (e.link_fiber z).trans (d.link_fiber z)
    val_form := fun i z => by
      rw [add_comm a, add_mul, D.v.shift_add]
      exact (e.val_form i z).trans (congrArg _ (d.val_form i z))
    form := fun z => by
      rw [add_comm a, add_mul, s.v.shift_add]
      exact (e.form z).trans (congrArg _ (d.form z))
  }, rfl⟩

/-! ### Witness preservation -/

private theorem shift_good_price {A : AC} (v : A.ShiftDatum) (hv : v.n = 1)
    (B : A.Bundle) (L : A.RawForm B.fiber) (t : ℝ)
    (h : L.bundle.form = v.shift t B.form) (U : B.Cut) (hu : B.Good U) :
    L.bundle.Good U ∧ L.bundle.price U = B.price U + t * len U := by
  have g : B.form.Good U := (B.form_good _).mpr hu
  rw [← Bundle.form_good, ← Bundle.form_price, h,
    v.good_shift, v.price_shift _ _ g, hv, one_mul, B.form_price]
  exact ⟨g, rfl⟩

private theorem recover (d : Change r a) (z : f.Zs I G)
    {c : ∀ i, (r.val i (z i)).Cut} {U : X.Cut}
    (h : (r.link z).Recover c U) : (d.link z).Recover c U := by
  have comp (i) := shift_good_price _ D.v_n _ _ _ (d.val_form i (z i)) _ (h.all i)
  have out := shift_good_price _ s.v_n (r.bundle z) _ _ (d.form z) _ h.good
  refine ⟨fun i => (comp i).1, ?_, out.1, ?_⟩
  · exact (d.link_fiber z) ▸ h.rel
  · rw [out.2]
    have hl : Tendsto (fun i => len (c i)) s.u (𝓝 (len U)) := by
      simpa only [Pi.one_apply, one_mul] using s.tr.limit.tendsto_len h.rel
    exact (h.tendsto.add ((tendsto_dur s a z).mul hl)).congr (fun i => (comp i).2.symm)

public theorem witness (h : r.Twist r' a) {U} (g : r.Witness U) :
    r'.Witness U := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨c, hc⟩ := g
  exact ⟨c, hc.sync, fun z => recover d z (hc.recovers z)⟩

public theorem witness_iff (h : r.Twist r' a) (U) :
    r'.Witness U ↔ r.Witness U :=
  ⟨h.symm.witness, h.witness⟩

/-! ### Operations -/

public theorem prod (h : r.Twist r' a) (g : t.Twist t' a) :
    (r.prod t).Twist (r'.prod t') a := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := g
  exact ⟨{
    val := fun i z => ((d.val i z).bundle ×ᵦ (e.val i z).bundle).raw
    out := fun z => ((d.out z).bundle ×ᵦ (e.out z).bundle).raw
    link := fun z => (d.link z).prod (e.link z)
    link_fiber := fun z => congrArg₂ ShaFiniteness.Stage.Transport.Link.prod (d.link_fiber z) (e.link_fiber z)
    val_form := fun i z => by
      change ((d.val i z).bundle ×ᵦ (e.val i z).bundle).form =
        D.v.shift _ (r.val i z ×ᵦ t.val i z).form
      rw [Bundle.prod_form, d.val_form, e.val_form, Bundle.prod_form, D.v.shift_prod]
    form := fun z => by
      change ((d.out z).bundle ×ᵦ (e.out z).bundle).form = _
      rw [Bundle.prod_form, d.form, e.form, prod_form, s.v.shift_prod]
  }, rfl⟩

public theorem tens (h : r.Twist r' a) (g : t.Twist t' b) :
    (r.tens t).Twist (r'.tens t') (a + b) := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := g
  exact ⟨{
    val := fun i z => ((d.val i z).bundle ⊗ᵦ (e.val i z).bundle).raw
    out := fun z => ((d.out z).bundle ⊗ᵦ (e.out z).bundle).raw
    link := fun z => (d.link z).tens (e.link z)
    link_fiber := fun z => congrArg₂ ShaFiniteness.Stage.Transport.Link.tens (d.link_fiber z) (e.link_fiber z)
    val_form := fun i z => by
      change ((d.val i z).bundle ⊗ᵦ (e.val i z).bundle).form =
        D.v.shift _ (r.val i z ⊗ᵦ t.val i z).form
      rw [Bundle.tens_form, d.val_form, e.val_form, Bundle.tens_form, add_mul, D.v.shift_tens_add]
    form := fun z => by
      change ((d.out z).bundle ⊗ᵦ (e.out z).bundle).form = _
      rw [Bundle.tens_form, d.form, e.form, tens_form, add_mul, s.v.shift_tens_add]
  }, rfl⟩

public theorem pi {α : Type} [Finite α] {B : α → s.B.G.Obj}
    {m n : ∀ j, s.Rep f (B j)} (h : ∀ j, (m j).Twist (n j) a) :
    (Rep.pi m).Twist (Rep.pi n) a := by
  choose d hd using h
  rw [← funext hd]
  exact ⟨{
    val := fun i z => (Bundle.pi fun j => ((d j).val i z).bundle).raw
    out := fun z => (Bundle.pi fun j => ((d j).out z).bundle).raw
    link := fun z => AC.Transport.Link.pi fun j => (d j).link z
    link_fiber := fun z => congrArg ShaFiniteness.Stage.Transport.Link.pi (funext fun j => (d j).link_fiber z)
    val_form := fun i z => by
      change (Bundle.pi fun j => ((d j).val i z).bundle).form =
        D.v.shift _ (Bundle.pi fun j => (m j).val i z).form
      rw [Bundle.pi_form, Bundle.pi_form, D.v.shift_pi]
      exact congrArg Form.pi (funext fun j => (d j).val_form i z)
    form := fun z => by
      change (Bundle.pi fun j => ((d j).out z).bundle).form = _
      rw [Bundle.pi_form, pi_form, s.v.shift_pi]
      exact congrArg Form.pi (funext fun j => (d j).form z)
  }, rfl⟩

public theorem good {k} (h : r.Twist r' a) (g : t.Twist t' a)
    (hk : r.Good t k) : r'.Good t' k where
  integral z := by
    rw [h.form, g.form, s.v.integral_shift_shift_iff]
    exact hk.integral z
  witness := (h.prod g).witness hk.witness

public theorem good_iff {k} (h : r.Twist r' a) (g : t.Twist t' a) :
    r'.Good t' k ↔ r.Good t k :=
  ⟨h.symm.good g.symm, h.good g⟩

public theorem goodIso {e} (h : r.Twist r' a) (g : t.Twist t' a)
    (he : r.GoodIso t e) : r'.GoodIso t' e :=
  ⟨h.good g he.hom, g.good h he.inv⟩

end Twist

end OAI.NumberTheory.BSD.Deck.Screen.Rep
