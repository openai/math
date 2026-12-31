module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSolver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Localization and symmetry lemmas

Restrict the uniqueness argument of Solver to lateral subregions.
This is an API to prove an agreement when one has the requisite
geometry on the harmonic rays and suitable input agreement,
or already knows the harmonic agreement. In particular it applies
around an isolated aperture in the early part of an interaction.
See `solve_local`, `solve_early`. Also reality symmetry lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false

-- Keep cell validity explicit in the public API.

set_option linter.unusedVariables false
noncomputable section
public section

open Fifth

variable [Epoch] [BeamOK] {c : ℋ Cell} {p : ℋ Port} {e : ℝ} {f : ℋ LF} {u v u' v' : ℋ Feed}

-- begin internal

/-- Package the boundary and ray tests for solving locally on d.
Here z is a difference field, with corresponding incoming trace u. -/
private theorem isolated {d : View K (X 4)} (P : Room d c e) {z : ℋ Entry} (ht : Takes c z u)
    (rule : ∀ (x : ℋ (X 4)) (p : ℋ Port) (n : ℋ ℤ),
      d.has x → On (.harm p n) x →
        ((∀ t : ℋ ℝ, Shorter c ((c.tube p).time x) t →
          d.has (c.spot p t ((c.tube p).labels x))) ∧
        (Loaded c p → K.Negl (u (c.slot p) n ((c.inCut p).label x)))) ∨
        K.Negl (z (.harm p n) x)) :
    Within d c z ∧ ∀ b, Initial d c b z := by
  constructor
  · refine ⟨fun hp hx ho => ?_⟩
    rcases rule _ _ _ hx ho with hk|hz
    · refine .inl fun {s} hs => P.region.stable (hk.1 s ?_) ?_
      · evt [hs, hp.time] with hs he
        rwa [he]
      · evt [hp.labels] with he
        rw [he]
    · exact .inr hz
  · intro b p n Y hj hl hx
    rcases rule _ _ _ hx (hj.on hl) with hk|hz
    · refine ((ht hj hl b).add (hk.2 hl b)).congr ?_
      evt [hj.label] with he
      rw [he, sub_add_cancel]
    · exact (has_inCut hj.port).grab_negl (fun _ => hz) b

-- end internal

/-- Two solves agree on a part of the view.
This is a domain-of-dependence statement: thick at elliptic reach;
and on each allowed harmonic, get the interval back along the ray
to the initial cut, with incoming agreement there if loaded (note
that Y is the initial profile label). The latter test is waived
if one already has agreement on the harmonic itself, e.g.,
from spatial localization. -/
theorem solve_local (hc : Ev c.Ok)
    (hf : BeamLF e f) (hu : disk c e u) (hv : disk c e v)
    (hu' : disk c e u') (hv' : disk c e v')
    (D : ℋ (X 4) → Prop)
    (hsub : ∀ x : ℋ (X 4), D x → (view c).has x)
    (hball : ∀ x y : ℋ (X 4), D x → K.Bd (-(Ep.e / 2)) (y - x) → D y)
    (hback : ∀ (x : ℋ (X 4)) (p : ℋ Port) (n : ℋ ℤ),
      D x → K.Allowed carrier (.harm p n) x →
      let Y : ℋ (X 3) := (c.inCut p).label x
      ((∀ t : ℋ ℝ, Ev (t ∈ Set.uIcc c.lo ((c.tube p).time x)) →
        D ((c.tube p).emb (X.cons t ((c.tube p).labels x)))) ∧
      (Ev (c.slot p ∈ c.inputs) →
        K.Negl (u (c.slot p) n Y - u' (c.slot p) n Y) ∧
        K.Negl (v (c.slot p) n Y - v' (c.slot p) n Y))) ∨
      ∀ r : FieldTag, ¬ r.lowOnly →
        K.Negl ((c.solve f u v r - c.solve f u' v' r) (.harm p n) x))
    (r : FieldTag) :
    ((view c).restrict D).EnvNull carrier (c.solve f u v r - c.solve f u' v' r) := /-impl-/ by
  let d : View K (X 4) := ⟨D, fun _ => 1⟩
  have P : Room d c e :=
    ⟨⟨fun x hx => ⟨hsub x hx, .refl⟩, hf.cap⟩, fun hx hd => ⟨hball _ _ hx hd, .refl⟩⟩
  have h := tickets hf hu hv
  have k := tickets hf hu' hv'
  obtain ⟨wa, ia⟩ := isolated P (Takes.sub h.takes.1 k.takes.1) fun x p n hx ho =>
    (hback x p n hx ho).imp (fun h => ⟨h.1, fun hl => (h.2 hl).1⟩) (fun h => h .act id)
  obtain ⟨wc, ic⟩ := isolated P (Takes.sub h.takes.2 k.takes.2) fun x p n hx ho =>
    (hback x p n hx ho).imp (fun h => ⟨h.1, fun hl => (h.2 hl).2⟩) (fun h => h .cmp id)
  exact ((h.record.restrict P.sub).unique P hf (k.record.restrict P.sub)
    solve_link solve_link wa wc ia ic r).restrict (fun _ hx => ⟨hx.2, .refl⟩)

-- begin internal

section
open scoped Price
variable {x : ℋ (X 4)} {t : ℋ ℝ} {p' : ℋ Port}

private theorem EarlyOn.only (hl : Ev (c.leg = none)) (hp : Ev (c.Has p)) (hp' : Ev (c.Has p'))
    (hx : EarlyOn c p x) (hx' : Near c p' x) : Ev (p = p') := by
  have hv := hx.1.view hp
  by_contra he
  have hb : -a ≤ -0.9994*a := by price only [a_pos]
  have hd : -0.9994*a < -0.998*a := by price only [a_pos]
  have ht := clock_loc hl hv hb hd.le
    ((SceneOK.bounds (ok_of_has hp)).proximity hl (view_loc hl hv)
      hp hp' (Ev.not_iff.mpr he) hb hx.1.opening.bd hx'.opening.bd)
  obtain ⟨_, r, hr, h⟩ := hx
  have hz : Ev False := by
    evt [narrower ht hd cut_mag.lo (Ev.all cut_pos) (half_pos hr), h]
    price [cut_pos]
  exact hz.exists.choose_spec

private theorem EarlyOn.shorter (hl : Ev (c.leg = none)) (hp : Ev (c.Has p))
    (hx : EarlyOn c p x) (ht : Shorter c ((c.tube p).time x) t) :
    EarlyOn c p (c.spot p t ((c.tube p).labels x)) := by
  obtain ⟨hn, r, hr, hx⟩ := hx
  have h := (passage hp (hn.view hp) hn).shorter ht
  refine ⟨h.near, min r 1, lt_min hr zero_lt_one, ?_⟩
  evt [view_clock hl h.at_view hp, h.time, view_clock hl (hn.view hp) hp, hx, ht, hl]
    with hs he hc hx ht hl
  rw [← hs, he]
  rw [(int_ends hl).1, hc] at ht
  rcases Set.mem_uIcc.mp ht with hk|hk <;> price [cut_pos]

end

-- end internal

/-- Early in an interaction, on one aperture the solution
needs only that port's inputs. -/
theorem solve_early (hc : Ev c.Ok) (hp : Ev (c.Has p)) (hl : Ev (c.leg = none))
    (hf : BeamLF e f) (hu : disk c e u) (hv : disk c e v)
    (hu' : disk c e u') (hv' : disk c e v')
    (su : Ev (c.slot p ∈ c.inputs) → K.TrSimilar (u (c.slot p)) (u' (c.slot p)))
    (sv : Ev (c.slot p ∈ c.inputs) → K.TrSimilar (v (c.slot p)) (v' (c.slot p)))
    (r : FieldTag) :
    ((view c).restrict (EarlyOn c p)).EnvNull carrier
      (c.solve f u v r - c.solve f u' v' r) := /-impl-/ by
  refine solve_local hc hf hu hv hu' hv' _
    (fun _ hx => hx.1.view hp)
    (fun _ _ hx hd => hx.ball hp hl (hd.mono (neg_le_neg a_reach))) ?_ r
  intro x q n hx ho
  have hv := hx.1.view hp
  obtain ⟨hq, _, hy, _⟩ := (charge hv).harmonic.mp ho
  have he := hx.only hl hp hq ((view_near hv hq).mpr (opening_a hy))
  refine .inl ⟨fun t ht => ?_, fun hm => ?_⟩
  · refine (hx.shorter hl hp (t := t) ?_).ball hp hl (.congr .zero ?_)
    · evt [ht, he]; rwa [he]
    · evt [he]; rw [he, spot, sub_self]
  · have hm' : Loaded c p := by evt [hm, he]; rwa [he]
    exact ⟨(su hm' n ((c.inCut q).label x)).congr (by evt [he]; rw [he]; rfl),
      (sv hm' n ((c.inCut q).label x)).congr (by evt [he]; rw [he]; rfl)⟩

/-! ## Flipping -/

theorem solve_flip (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : disk c e u) (hv : disk c e v) (r : FieldTag) :
    (view c).EnvNull carrier
      (c.solve f (fun i => (u i).flip) (fun i => (v i).flip) r - (c.solve f u v r).flip) := /-impl-/
  tickets_mirror (tickets hf hu hv) (tickets hf (disk_flipped hu) (disk_flipped hv))
    .refl .refl r

theorem raw_flip (hc : Ev c.Ok) (hf : BeamLF e f) (hu : disk c e u) :
    (view c).EnvNull carrier (c.raw f (fun i => (u i).flip) - (c.raw f u).flip) := /-impl-/ by
  simpa only [solve_cmp] using solve_flip hc hf hu hu .cmp

theorem give_flip (c : ℋ Cell) :
    Ev (∀ (z : Entry) i, c.give z.flip i = (c.give z i).flip) := /-impl-/ by
  simp only [give_grab]
  exact Ev.forall_iff.mpr fun z => Ev.forall_iff.mpr fun i =>
    (grab_flip _).mono fun h => h z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
