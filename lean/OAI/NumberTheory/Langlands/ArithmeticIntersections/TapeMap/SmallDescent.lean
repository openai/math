module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.MotionProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber

/-!
# Return fixing of coordinates; descent in small extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open scoped Ac
open Arith Filter Cardinal

variable {R S : Arith} {m : Map R S}
variable {v : R.Place} {w : S.Place}

/-- The `reads` equality also holds on nonlocal objects since locality is reflected. -/
theorem Evaluates.len (e : Evaluates m v w) (h : m.place v = w) (x : w.Eval) (X : R.C) :
    (m.eval v w x).len X = x.len (m.c X) := by
  by_cases hx : v.IsLocal X
  · simpa only [one_mul] using (e.reads x X hx).symm
  · rw [Place.Eval.len_off _ hx, x.len_off ((m.isLocal_iff h X).not.mpr hx)]

theorem back_len (h : m.place v = w) (r : Return m) (k : r.place w = v)
    (e : Evaluates m v w) (e' : Evaluates r.toMap w v)
    (X : R.C) (i : (r.backC X).IsIso) (x : v.Eval) :
    (m.eval v w (r.eval w v x)).len X = x.len X := by
  by_cases hx : v.IsLocal X
  · rw [e.len h, e'.len k]
    exact x.len_iso_aux hx i.iso
  · rw [Place.Eval.len_off _ hx, x.len_off hx]

variable {P : PrimePlaces R} {Q : PrimePlaces S}

theorem eventually_matches {θ} (F : ReturnFilter m θ) (hc : 𝔠 < θ)
    {D} (h : m.Matches P Q D) :
    ∀ᶠ r in F.l, r.toMap.Matches Q P D := by
  have k : ∀ᶠ r in F.l, ∀ p : D, r.place (Q.place p.val) = P.place p.val :=
    (eventually_cardinal_forall
      (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans hc))).mpr
      fun p => F.place_eq (h.eq p.property) hc
  exact k.mono fun r e => ⟨r.strong, h.target, h.source, fun {p} hp => e ⟨p,hp⟩⟩

theorem descends_of_return (E : EvalAssumption) [PhaseAPI] [Ambient R] [Ambient S]
    {θ} (F : ReturnFilter m θ) (hc : 𝔠 < θ) (h : m.Matches P Q Set.univ) :
    Descends m P Q := by
  intro L t G _ _ _ _ _ _ _ _ l d ht hd xs hx
  have := hx.to_subtype
  have k : ∀ᶠ r in F.l, ∀ X : xs, (r.backC X.val).IsIso :=
    (eventually_cardinal_forall
      (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans hc))).mpr
      fun X => F.isoC X.val
  obtain ⟨r,hr,hi⟩ := ((eventually_matches F hc h).and k).exists
  have hm := hr.mono (Set.subset_univ t.uses)
  refine ⟨t.map r.toMap P, l.map r.toMap P, d.extend r.toMap P,
    TapeAPI.full_map hm ht, PhaseAPI.phase_map hm hd, rfl, ?_⟩
  intro p _ y
  have hp := h.eq (Set.mem_univ p)
  have rp := hr.eq (Set.mem_univ p)
  have e := E _ h.strong hp
  have e' := E _ r.strong rp
  obtain ⟨x,rfl⟩ := e'.surjective y
  exact ⟨x,rfl,fun X hX => (back_len hp r rp e e' X (hi ⟨X,hX⟩) x).symm⟩

theorem descends_small (E : EvalAssumption) [PhaseAPI] [Ambient R] [Ambient S]
    {Λ} [Full S] (ec : R.EC Λ) (st : S.Trimmed) (sz : S.SizeLE Λ)
    (h : m.Matches P Q Set.univ) :
    Descends m P Q :=
  let ⟨F⟩ := ec.returns m h.strong st sz
  descends_of_return E F ec.large.cof_gt h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
