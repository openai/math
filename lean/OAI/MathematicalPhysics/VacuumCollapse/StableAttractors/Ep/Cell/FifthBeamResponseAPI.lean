module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceBare

-- internal

/-!
# Bare in-cell law

Single-slot propagation gives both a profile at end of cell
(`Cell.pass`) and a field along the way (`Cell.response`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open scoped Price

open Fifth
open BP -- internal

variable [Epoch]

/-- Law of single-tone propagation within a cell. -/
theorem responseLaw [BeamOK] {c : ℋ Cell} {i : ℋ Addr} {n : ℋ ℤ}
    (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs)) (hn : Tone n) (e : ℝ) :
    ResponseLaw c i n e := /-impl-/ by
  have h := good_one hc hi hn
  have ha : Ev ((Mask.one i n).A = {i}) := Ev.all rfl
  constructor
  case small =>
    intro f hf v hv
    refine null_sub hf.cap (cap_ping h hf hv) (cap_response h hf hv) fun x hx => ?_
    simpa only [response_apply, Mask.test, one_feed] using!
      h.small hf (h.space hx) .zero (.const hv)
  case band =>
    intro f hf b v hv
    refine (reg c hf.cap).renew_bd (cap_response h hf hv)
      ((View.bd_bare (d := view c)).mpr fun x hx => ?_)
    simp only [response_apply]
    refine (h.bound hf (h.space hx) .zero (.const hv)).mono ?_
    simp only [Mask.one, size_one, BP.p]
    price
  case add =>
    intro f hf b b' v w hv hw
    have hp := (hv.mono le_rfl (min_le_left b b')).add (hw.mono le_rfl (min_le_right b b'))
    apply null_sub hf.cap (cap_response h hf hp)
    · exact (cap_response h hf hv).add (cap_response h hf hw)
    · intro x hx; simp only [Pi.add_apply, response_apply]
      exact h.add_one hf (h.space hx) .zero ha hv hw
  case smul =>
    intro f hf b v hv s hs
    obtain ⟨_, hr⟩ := hs
    apply null_sub hf.cap (cap_response h hf (hv.smul hr))
    · exact (cap_response h hf hv).const_smul hr.modt
    · intro x hx; simp only [Pi.smul_apply, response_apply]
      exact h.smul_one hf (h.space hx) .zero ha hv hr.modt
  case flip =>
    intro f hf b v hv
    have h' : Good c (.one i (-n)) := h.flip
    apply null_sub hf.cap (cap_response h' hf hv.star)
    · exact (cap_response h hf hv).star
    · intro x hx
      have hh : Ev (∀ z : Entry, field ((Mask.one i (-n)).charge c) x z.flip =
          star (field ((Mask.one i n).charge c) x z)) := by
        evt []; intro z
        change star (z (.harm _ (- -n)) x) = _
        rw [neg_neg]; rfl
      simpa only [Pi.star_apply, response_apply, one_flip, reflect_zero] using!
        h.star_rel (h'.space hx) hh hf .zero (.const hv)
  case sync =>
    intro f f' hf hf' b b' v v' hv hv' τ he hvv x hx ht
    have hx' : (view (c.shift τ.epochs)).has (x + τ.offset) := (view_shift _).mpr hx
    simp only [response_apply]
    exact h.sync (h.space hx) ((h.shift _).space hx')
      (fun _ _ hz => hz _ h.charge x hx ht)
      hf hf' .zero .zero (.const hv) (.const hv') he .refl (fun t _ _ => hvv t)
  case plot =>
    intro m f hf b v hv pf pv x hx; simp only [response_apply]
    exact h.plot (h.space hx) hf (fun _ _ => .zero) (fun t ht => .const (hv t ht))
      pf .zero (fun _ _ => pv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
